use std::collections::HashMap;

use cranelisp_types::{
    Binding, CranelispError, Decl, ErrorLocation, FQTraitName, Scheme, Span, Symbol, TraitBound,
    TraitDecl, TraitHead, TraitMethodKind, TraitMethodRecord, TraitMethodSig, TraitName,
    TraitRecord, Type, TypeId,
};

use super::*;
use crate::checker::{CheckState, TypeCheckEnv};

// ---------------------------------------------------------------------------
// Active Constraints (tracked during body checking)
// ---------------------------------------------------------------------------

/// Tracks trait constraints on type variables during inference.
/// Populated when a constrained scheme is instantiated, consulted during generalize.
#[derive(Debug, Clone, Default)]
pub struct ActiveConstraints {
    /// Each variable's bounds. An impl-fixed bound carries its binding, which
    /// shares type variables with the inferred types.
    pub(crate) constraints: HashMap<TypeId, Vec<TraitBound>>,
    /// The span of the site that introduced each bound, index-aligned with
    /// `constraints` (traits §1.5): written only by [`Self::add`].
    spans: HashMap<TypeId, Vec<Span>>,
}

impl ActiveConstraints {
    /// Add a bound on a type variable, introduced at `span` (idempotent — an
    /// equal bound is ignored and keeps its first span).
    pub fn add(&mut self, var_id: TypeId, bound: TraitBound, span: Span) {
        let bounds = self.constraints.entry(var_id).or_default();
        if !bounds.contains(&bound) {
            bounds.push(bound);
            self.spans.entry(var_id).or_default().push(span);
        }
    }

    /// Every bound with the span that introduced it.
    pub(crate) fn all_with_spans(&self) -> impl Iterator<Item = (TypeId, &TraitBound, Span)> {
        self.constraints.iter().flat_map(|(var, bounds)| {
            let spans = self.spans.get(var);
            bounds.iter().enumerate().map(move |(index, bound)| {
                let span = spans
                    .and_then(|spans| spans.get(index))
                    .copied()
                    .unwrap_or(Span::SYNTHETIC);
                (*var, bound, span)
            })
        })
    }

    /// Get constraints for a type variable.
    pub fn get(&self, var_id: TypeId) -> Option<&Vec<TraitBound>> {
        self.constraints.get(&var_id)
    }

    /// Clear all active constraints (between top-level forms).
    #[allow(dead_code)]
    pub fn clear(&mut self) {
        self.constraints.clear();
        self.spans.clear();
    }

    /// Iterate over all (var_id, bounds) pairs.
    pub fn all(&self) -> impl Iterator<Item = (&TypeId, &Vec<TraitBound>)> {
        self.constraints.iter()
    }
}

// ---------------------------------------------------------------------------
// Trait Registration
// ---------------------------------------------------------------------------

/// A `Constructor`-headed trait's methods, each with its `hkt_param_index`
/// set, and their records, built with nothing written.
type HktMethodEntries = (Vec<TraitMethodSig>, Vec<(Symbol, TraitMethodRecord)>);

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Register a trait declaration.
    ///
    /// - Stores the TraitDecl in the trait registry
    /// - Registers each method as a constrained polymorphic symbol
    /// - Registers the trait name in the symbol table as TraitDecl
    pub(crate) fn register_trait_decl(
        &self,
        state: &mut CheckState,
        decl: &TraitDecl,
    ) -> Result<(), CranelispError> {
        // Same-module idempotency probe. A RAW current-module table probe
        // (`probe_module_entry_owned`: no chain-follow, no prelude hop) answers
        // same-module IDENTITY — does THIS module already declare this trait?
        // It is not a scope question: an imported or prelude-provided spelling
        // of the same name is a distinct candidate (spec §8.6.4).
        //
        // The cluster orchestration retries a module's typecheck FROM THE TOP
        // with no saved resume index when a declared submodule must be loaded
        // (`src/process_form.rs` `process_cluster_once` — "each pass re-derives
        // from `sexps`"). On the retry pass the parent's structural decls are
        // re-submitted while the prior pass's results are already committed to
        // live, so `register_trait_decl` is re-invoked for an already-registered
        // trait. A re-submission of the SAME declaration is a no-op (idempotent,
        // mirroring `deftype`; retry-from-top contract, S86 D3); a genuinely-
        // DIFFERENT same-module redeclaration of the name is rejected (spec
        // 07-traits §7.1 duplicate-trait rule, preserved for real conflicts).
        if let Some(Binding {
            declaration: Decl::Trait(TraitRecord { info: existing, .. }),
            visibility,
            ..
        }) = self.probe_module_entry_owned(&state.current_module, decl.name.as_ref())
        {
            if !(trait_decl_matches(&existing, decl)
                && self.same_interface(state, &existing, visibility, decl)?)
            {
                return Err(CranelispError::TypeError {
                    message: format!("trait {} already defined", decl.name),
                    location: ErrorLocation::from_span(decl.span),
                });
            }
            // The same interface. Declared earlier in the table this check
            // writes (a retry from the top, or twice in one input): nothing
            // to write. Declared in the live table: stage it as a first
            // declaration would, so its publication carries this
            // declaration's documentation and default bodies (row RT-1).
            if self.written_table_declares(state, decl.name.as_ref()) {
                return Ok(());
            }
        }

        let methods = self.classify_trait_methods(state, decl)?;

        // Kind is derived ONCE, HERE at declaration registration, from the head
        // shape (spec §7.1/§7.2.1; `design/typecheck/hkt.md` §5.1). A
        // parenthesized head (non-empty `type_params`) is higher-kinded IFF its
        // con_var is APPLIED `(a …)` somewhere in the method signatures; a
        // parenthesized head whose con_var is NEVER applied is MALFORMED and
        // rejected HERE, at `deftrait` (not at impl time — the old §5.4
        // "reject the bare-con_var impl-on-primitive at impl time" framing is
        // superseded). Every downstream consumer then reads `type_params` alone
        // — non-empty ⟺ HKT — never re-scanning method-body usage (Principle 24
        // "Resolve once"; the former usage-derived kind derivation here and the
        // one at `impl_check.rs` collapse onto this single declaration fact).
        if let TraitHead::Constructor(con) = &decl.head {
            let con_params = std::slice::from_ref(con);
            if let Some(method) = methods
                .iter()
                .find(|method| method_default_body(method).is_some())
            {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "higher-kinded trait `{}` method `{}` cannot have a default body",
                        decl.name, method.name
                    ),
                    location: ErrorLocation::from_span(method.span),
                });
            }
            let con_applied = methods.iter().any(|m| {
                m.params
                    .iter()
                    .any(|(_, p)| type_expr_uses_con_var(p, con_params))
                    || method_result_constraint(m)
                        .is_some_and(|ret| type_expr_uses_con_var(ret, con_params))
            });
            if !con_applied {
                // §7.2.1 malformed: a head type variable that is never applied is
                // not the higher-kinded form, and there is no kind-`*` trait with
                // a head type variable — conventional traits use the bare head and
                // `self`. Naming the fix (spec §7.1 example).
                let example_method = decl.methods.first().map(|m| m.name.as_ref()).unwrap_or("m");
                return Err(CranelispError::TypeError {
                    message: format!(
                        "trait `{}`'s type parameter `{con}` is never applied \
                         `({con} …)`; a trait that returns the implementing type \
                         uses the bare head and `self`: \
                         `(deftrait {} ({example_method} [] self))`.",
                        decl.name, decl.name,
                    ),
                    location: ErrorLocation::from_span(decl.span),
                });
            }
            // Genuinely higher-kinded (con_var applied) — the declaration-derived
            // kind. `register_hkt_trait` only ever sees an applied-con_var decl.
            return self.register_hkt_trait(state, decl, con, methods);
        }

        // §7.1.1 OCCURRENCE RULE (S115 W4, FIXME 0709; `design/typecheck/traits.md`
        // §2 "Occurrence-rule enforcement"). CONVENTIONAL (bare-head, kind-`*`)
        // traits only — the HKT branch above already returned, so §7.2 methods are
        // exempt by construction, not by a flag. Every method signature MUST
        // mention the implementing type at least once, in parameter or return
        // position; a method that mentions it NOWHERE has nothing to dispatch on.
        //
        // Declaration-time, per method, BEFORE the trait entry is written
        // (Principle 18 — the invariant is enforced at the seam where the
        // malformed form is representable). This subsumes the downstream
        // check-gate leak: `(deftrait Zeroable (zed [] Int))` no longer registers,
        // so `(zed)` can never reach codegen as an `undefined function`.
        //
        // The occurrence forms are exactly the three §7.1.1 spellings, and they
        // are ONE syntactic signal: the frontend lowers a BARE param to
        // `TypeExpr::SelfType` (`ast_builder::build_method_sig`), a `:self`
        // annotation to `TypeExpr::SelfType` (`parse_annotation_name`), and a
        // `self` return to `TypeExpr::SelfType` (`build_type_expr`) — so the
        // predicate is a single `SelfType` search over the signature's type
        // expressions, the same signal `build_method_type` substitutes.
        //
        // BOUNDARY (the over-reach guard): reject on the CONJUNCTION
        // no-param-occurrence ∧ no-self-return, never on "concrete return" alone
        // and never on "nullary" alone. `(size [x] Int)` has an occurrence via its
        // bare param and is ACCEPTED; `(zed [] self)` has one via its return and is
        // ACCEPTED; `(cvt [:String s] Int)` has neither and is REJECTED.
        //
        // **SCOPE — by OCCURRENCE, not by parameter count (S115 W8; user ruling
        // 2026-07-21, scribed at §7.1.1 "The occurrence rule is broad, not a
        // nullary corner").** W4 shipped the narrow nullary-only guard pending
        // that ruling (FIXME 0770); the ruling widened it, and this is the
        // widening. A non-empty parameter list does NOT rescue a signature whose
        // every parameter is annotated with a type other than the implementing
        // type: `(deftrait Conv (cvt [:String s] Int))` is rejected on exactly
        // the same ground as `(deftrait Zeroable (zed [] Int))`. Cranelisp has no
        // explicit-qualification call syntax (no `<Foo as Trait>::method`), so
        // such a method is undispatchable BY CONSTRUCTION — no argument position
        // selects the impl, and the §3.3.3 return-ascription escape hatch needs a
        // `self` return this signature does not have. Accepting it merely defers
        // the fault to a misleading call-site `no impl of trait T for type X`
        // (0805) when the impl exists and nothing could ever dispatch.
        //
        // METHOD-LEVEL TYPE VARIABLES ARE UNAFFECTED: the rule bites only on the
        // ABSENCE of the implementing type. `(map-val [:(Fn [a] b) f x] self)` is
        // well-formed — `x` is bare and the return is `self`.
        // An applied parameter annotation reads as a bound when its head is
        // no type and names a trait, the one being declared included, as
        // the parameter path reads it (spec §3.9.3, type before trait).
        // The head is read where it was written (typecheck §3.10, MH-1): a
        // template's `Q` is its own module's, never the trait declared here.
        let reads_as_bound = |head: &cranelisp_types::TypeRef| {
            self.type_head_identity(state, head, decl.span).is_err()
                && ((head.module.is_none()
                    && match &head.scope {
                        cranelisp_types::ReferenceScope::Enclosing => true,
                        cranelisp_types::ReferenceScope::Module(m) => *m == state.current_module,
                    }
                    && head.name.as_ref() == decl.name.as_ref())
                    || self
                        .resolve_annotation_trait(
                            state,
                            &cranelisp_types::TypeExpr::Named(head.clone()),
                            decl.span,
                        )
                        .is_some())
        };
        for method in &methods {
            if !method_mentions_self(method, reads_as_bound) {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "trait `{}` method `{}`: no occurrence of the implementing \
                         type to dispatch on — a trait method MUST mention the \
                         implementing type at least once: either a parameter \
                         carries it (a bare name `[x …]` or a `:self` annotation), \
                         or the return type is `self`",
                        decl.name, method.name,
                    ),
                    location: ErrorLocation::from_span(method.span),
                });
            }
        }

        // The implementing type, and for an impl-fixed head the binder: two
        // trait-wide variables every method signature shares (traits §3.3.1).
        let (_, type_var_id) = self.fresh_var_id();
        let binder = match &decl.head {
            TraitHead::ImplFixed(name) => Some((name.clone(), self.fresh_var_id().1)),
            TraitHead::Plain | TraitHead::Constructor(_) => None,
        };

        // The trait is installed before its methods resolve, so a method's
        // signature may bound a variable by the trait itself (`:Eq2 y`, cell
        // A3). A method that fails to resolve retracts it: the retry probe
        // above never meets a trait whose methods are missing.
        let trait_symbol = Symbol::from(decl.name.as_ref());
        self.current_symbol_table_mut(state)
            .install_binding(
                trait_symbol.clone(),
                Binding::new(
                    Decl::Trait(TraitRecord::new(
                        cranelisp_types::TraitDeclInfo {
                            name: decl.name.clone(),
                            head: decl.head.clone(),
                            methods: methods.clone(),
                        },
                        decl.docstring.clone(),
                    )),
                    decl.visibility,
                ),
            )
            .map_err(crate::result::lifecycle_error)?;

        // Register each method with a constrained polymorphic scheme. The
        // method binding inherits the trait's visibility (a Private trait's
        // methods are Private Defs) so a private trait does not leak its
        // operators as bare names through the prelude fallback
        // (`/review` I-1); within the trait's own subtree they stay reachable
        // (the `cranelisp_types::resolve` visibility check honours `in_subtree`).
        let method_entries = methods
            .iter()
            .map(|method| {
                self.build_trait_method_entry(
                    state,
                    &decl.name,
                    method,
                    type_var_id,
                    binder.as_ref(),
                    decl.span,
                )
                .map(|record| (method.name.clone(), record))
            })
            .collect::<Result<Vec<_>, _>>();
        let method_entries = match method_entries {
            Ok(entries) => entries,
            Err(error) => {
                self.current_symbol_table_mut(state)
                    .remove_non_callable(&trait_symbol)
                    .map_err(crate::result::lifecycle_error)?;
                return Err(error);
            }
        };
        for (name, record) in method_entries {
            self.current_symbol_table_mut(state)
                .install_trait_method(name, record, decl.visibility)
                .map_err(crate::result::lifecycle_error)?;
        }
        Ok(())
    }

    /// Whether `decl`, whose method names and arities agree with the
    /// registered `existing`, declares the same interface (traits §2
    /// "Interface identity"; spec §7.1.6): the incoming method schemes are
    /// built as registration builds them, nothing written, and compared with
    /// the registered records under one renaming across the whole interface,
    /// receiver to receiver and binder to binder. Visibility is compared
    /// first, then each method's classification, before the head is read; the
    /// head's kind and the method names already agree.
    fn same_interface(
        &self,
        state: &mut CheckState,
        existing: &cranelisp_types::TraitDeclInfo,
        existing_visibility: cranelisp_types::Visibility,
        decl: &TraitDecl,
    ) -> Result<bool, CranelispError> {
        if existing_visibility != decl.visibility {
            return Ok(false);
        }
        let methods = self.classify_trait_methods(state, decl)?;
        // Each method is required or has a default, as registered, before the
        // head is read: a higher-kinded head builds its records only for
        // required methods (traits §2, row TD7).
        let classified_alike = methods.iter().all(|written| {
            existing
                .methods
                .iter()
                .find(|registered| registered.name == written.name)
                .is_some_and(|registered| {
                    method_default_body(written).is_some()
                        == method_default_body(registered).is_some()
                })
        });
        if !classified_alike {
            return Ok(false);
        }
        let binder = match &decl.head {
            TraitHead::Constructor(con) => {
                let (_, entries) = self.build_hkt_method_entries(state, decl, con, methods)?;
                let mut renaming = Renaming::default();
                for (name, incoming) in entries {
                    let Some(record) = self.registered_method(state, decl, &name) else {
                        return Ok(false);
                    };
                    if !renaming.records(&record, &incoming) {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            TraitHead::ImplFixed(name) => Some((name.clone(), self.fresh_var_id().1)),
            TraitHead::Plain => None,
        };
        let (_, type_var_id) = self.fresh_var_id();
        let mut renaming = Renaming::default();
        for written in &methods {
            let incoming = self.build_trait_method_entry(
                state,
                &decl.name,
                written,
                type_var_id,
                binder.as_ref(),
                decl.span,
            )?;
            let Some(record) = self.registered_method(state, decl, &written.name) else {
                return Ok(false);
            };
            if !renaming.records(&record, &incoming) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The current module's record of `decl`'s method `method`.
    fn registered_method(
        &self,
        state: &CheckState,
        decl: &TraitDecl,
        method: &Symbol,
    ) -> Option<TraitMethodRecord> {
        let key = cranelisp_types::member_key(decl.name.as_ref(), method.as_ref());
        self.probe_module_entry_owned(&state.current_module, key.as_ref())
            .and_then(|binding| binding.trait_method().cloned())
    }

    /// Register an HKT trait where type_params are type constructor variables.
    /// E.g., `(deftrait (Functor f) (fmap [(Fn [a] b) (f a)] (f b)))`
    fn register_hkt_trait(
        &self,
        state: &mut CheckState,
        decl: &TraitDecl,
        con: &Symbol,
        methods: Vec<TraitMethodSig>,
    ) -> Result<(), CranelispError> {
        let (methods, method_entries) = self.build_hkt_method_entries(state, decl, con, methods)?;
        for (name, record) in method_entries {
            self.current_symbol_table_mut(state)
                .install_trait_method(name, record, decl.visibility)
                .map_err(crate::result::lifecycle_error)?;
        }

        // Register in symbol table as TraitDecl entry (with hkt_param_index)
        self.current_symbol_table_mut(state)
            .install_binding(
                Symbol::from(decl.name.as_ref()),
                Binding::new(
                    Decl::Trait(TraitRecord::new(
                        cranelisp_types::TraitDeclInfo {
                            name: decl.name.clone(),
                            head: decl.head.clone(),
                            methods,
                        },
                        decl.docstring.clone(),
                    )),
                    decl.visibility,
                ),
            )
            .map_err(crate::result::lifecycle_error)?;

        Ok(())
    }

    /// The method records of a `Constructor`-headed trait, built with nothing
    /// written, and its methods with each `hkt_param_index` set. Registration
    /// and the interface comparison share it (traits §2).
    fn build_hkt_method_entries(
        &self,
        state: &mut CheckState,
        decl: &TraitDecl,
        con: &Symbol,
        methods: Vec<TraitMethodSig>,
    ) -> Result<HktMethodEntries, CranelispError> {
        let con_params = std::slice::from_ref(con);
        let (_, con_id) = self.fresh_var_id();
        let con_var_map: HashMap<Symbol, TypeId> = HashMap::from([(con.clone(), con_id)]);
        let module = state.current_module.clone();

        // Build a modified decl with hkt_param_index set on each method
        let mut methods = methods;

        let mut method_entries = Vec::with_capacity(methods.len());
        for mi in 0..methods.len() {
            let method = methods[mi].clone();

            // Create fresh regular type vars for any type variables in the signature
            // that are NOT constructor params
            let mut type_var_map: HashMap<Symbol, TypeId> = HashMap::new();

            let param_tys: Vec<Type> = method
                .params
                .iter()
                .map(|(_, p)| {
                    self.resolve_hkt_sig_type_expr(
                        p,
                        &mut type_var_map,
                        &module,
                        &con_var_map,
                        decl.span,
                    )
                    .map_err(|failure| failure.into_form_error(state))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let ret_ty = self
                .resolve_hkt_sig_type_expr(
                    method_result_constraint(&method).expect("HKT methods are required"),
                    &mut type_var_map,
                    &module,
                    &con_var_map,
                    decl.span,
                )
                .map_err(|failure| failure.into_form_error(state))?;

            // The parameter that carries the type constructor, judged after the
            // signature resolves so a bad written type reports itself. A method whose
            // constructor variable occurs only in its result is refused at the
            // method (spec §7.2.2, S125-Q3; ACT-0985 item 3).
            let Some(param_idx) = find_hkt_param_index(&method.params, con_params) else {
                let variables = format!("`{con}`");
                return Err(CranelispError::TypeError {
                    message: format!(
                        "method `{}` of higher-kinded trait `{}` applies its constructor \
                         variable {variables} in no parameter; a parameter must carry it \
                         (spec §7.2.2)",
                        method.name, decl.name
                    ),
                    location: ErrorLocation::from_span(method.span),
                });
            };
            methods[mi].hkt_param_index = Some(param_idx);

            // Collect all var IDs (constructor + regular)
            let mut all_vars: Vec<TypeId> = con_var_map.values().copied().collect();
            all_vars.extend(type_var_map.values());
            all_vars.sort();
            all_vars.dedup();

            // The constructor variable is the receiver, bounded by the trait.
            let fq_trait_name = FQTraitName::new(state.current_module.clone(), decl.name.clone());
            let constraints: HashMap<TypeId, Vec<TraitBound>> = HashMap::from([(
                con_id,
                vec![TraitBound {
                    trait_name: fq_trait_name.clone(),
                    binding: None,
                }],
            )]);

            let method_scheme = Scheme {
                type_vars: all_vars,
                constraints,
                ty: Type::Fn(param_tys, Box::new(ret_ty)),
            };

            // Register the method name as a symbol with trait_origin. The method
            // inherits the trait's visibility (I-1 — see `register_trait_decl`).
            let record = TraitMethodRecord::new(
                method_scheme,
                con_id,
                method.params.iter().map(|(n, _)| n.clone()).collect(),
                method.docstring.clone(),
                fq_trait_name.clone(),
            )
            .ok_or_else(|| receiver_not_bound(&decl.name, &method))?;
            method_entries.push((method.name.clone(), record));

            // trait_origin is already set on the ModuleEntry::Def above,
            // so no separate reverse lookup registration is needed.
        }
        Ok((methods, method_entries))
    }

    /// Register a single trait method with its constrained polymorphic scheme.
    ///
    /// The implementing-type variable `type_var_id` is the record's receiver
    /// and carries the trait's bound. Under an impl-fixed head that bound's
    /// binding is the trait-wide `binder` variable, which the scheme
    /// quantifies whether or not the method's type mentions it.
    fn build_trait_method_entry(
        &self,
        state: &mut CheckState,
        trait_name: &TraitName,
        method: &TraitMethodSig,
        type_var_id: TypeId,
        binder: Option<&(Symbol, TypeId)>,
        span: Span,
    ) -> Result<TraitMethodRecord, CranelispError> {
        let (method_type, declared) =
            self.build_method_type(state, method, type_var_id, binder, span)?;

        // Build FQTraitName using the current module (where the trait is being defined)
        let fq_trait_name = FQTraitName::new(state.current_module.clone(), trait_name.clone());

        let mut constraints: HashMap<TypeId, Vec<TraitBound>> = HashMap::from([(
            type_var_id,
            vec![TraitBound {
                trait_name: fq_trait_name.clone(),
                binding: binder.map(|(_, id)| Type::Var(*id)),
            }],
        )]);
        // A bound written inside the signature is part of the method's
        // contract and joins the scheme on its subject (traits §3.3.4).
        for (subject, bound) in declared {
            let bucket = constraints.entry(subject).or_default();
            if !bucket.contains(&bound) {
                bucket.push(bound);
            }
        }
        // Every variable of the signature is quantified, a variable that
        // occurs only in a bound's binding included, so each call
        // instantiates it afresh (traits §3.3.4).
        let binding_vars = constraints
            .values()
            .flatten()
            .filter_map(|bound| bound.binding.as_ref())
            .flat_map(cranelisp_types::free_vars);
        let mut type_vars: Vec<TypeId> = cranelisp_types::free_vars(&method_type)
            .into_iter()
            .chain(binding_vars)
            .chain(binder.map(|(_, id)| *id))
            .collect();
        type_vars.sort();
        type_vars.dedup();

        let method_scheme = Scheme {
            type_vars,
            constraints,
            ty: method_type,
        };

        // The method inherits the trait's visibility at installation (I-1 —
        // see `register_trait_decl`).
        TraitMethodRecord::new(
            method_scheme,
            type_var_id,
            method
                .params
                .iter()
                .map(|(n, _)| n.clone())
                .collect::<Vec<_>>(),
            method.docstring.clone(),
            fq_trait_name,
        )
        .ok_or_else(|| receiver_not_bound(trait_name, method))
    }

    /// Build the function type for a trait method.
    ///
    /// Resolves `Self` type expressions to the type variable. An impl-fixed
    /// binder resolves to its trait-wide variable; other TypeVars get fresh
    /// type variables (I3 fix). Each bound written on a type variable inside
    /// the signature is returned resolved, with its subject variable: it is
    /// declared at this site (traits §3.3.4).
    fn build_method_type(
        &self,
        state: &mut CheckState,
        method: &TraitMethodSig,
        type_var_id: TypeId,
        binder: Option<&(Symbol, TypeId)>,
        span: Span,
    ) -> Result<(Type, Vec<(TypeId, TraitBound)>), CranelispError> {
        // FIXME 0590: route through the ONE resolver via the trait-sig wrapper.
        // `Self` and every trait type-parameter name (`trait_type_params`)
        // substitute `self_type` (here a var `Type::Var(type_var_id)`). Free
        // lowercase names mint into `var_map` for co-reference. A qualified type
        // ref (`:primitives/Int`) resolves canonically against the named module
        // through the shared `scope_resolve_in` seam (FIXME 0436 / spec §8.5).
        let self_type = Type::Var(type_var_id);
        let module = state.current_module.clone();
        let mut var_map: HashMap<Symbol, TypeId> = binder.cloned().into_iter().collect();
        let trait_type_params: &[Symbol] = &[];
        let written_bounds = std::cell::RefCell::new(Vec::new());

        // A parameter resolves through the one parameter-annotation path
        // (traits §3.3.5): a bound it writes, on a fresh variable or on a
        // written one, is part of the method's contract.
        let mut declared = Vec::new();
        let mut param_types = Vec::with_capacity(method.params.len());
        for (_, written) in &method.params {
            let annotation = self.resolve_param_annotation(
                state,
                written,
                &mut var_map,
                Some(&self_type),
                span,
            )?;
            declared.extend(annotation.bounds);
            param_types.push(annotation.ty);
        }

        let ret_type = if let Some(result_constraint) = method_result_constraint(method) {
            self.resolve_trait_sig_type_expr(
                result_constraint,
                &mut var_map,
                &module,
                &self_type,
                trait_type_params,
                &written_bounds,
                span,
            )
            .map_err(|failure| failure.into_form_error(state))?
        } else {
            self.fresh_var()
        };

        for written in written_bounds.into_inner() {
            let bound = self.resolve_bound(state, &written.bound, &mut var_map, &module, span)?;
            declared.push((written.subject_var, bound));
        }
        Ok((Type::Fn(param_types, Box::new(ret_type)), declared))
    }

    fn classify_trait_methods(
        &self,
        state: &CheckState,
        decl: &TraitDecl,
    ) -> Result<Vec<TraitMethodSig>, CranelispError> {
        decl.methods
            .iter()
            .map(|method| {
                let kind = match &method.tail {
                    cranelisp_types::Sexp::Annotated {
                        annotation,
                        subject,
                        ..
                    } => TraitMethodKind::Default {
                        body: cranelisp_frontend::build_expr(subject)?,
                        result_constraint: Some(build_tail_type_expr(annotation)?),
                    },
                    tail => {
                        let parsed = build_tail_type_expr(tail).ok();
                        if let Some(ret_type) = parsed.filter(|ty| {
                            self.probe_trait_sig_type_expr(
                                &method.params,
                                ty,
                                &state.current_module,
                                &decl.head,
                                method.span,
                            )
                        }) {
                            TraitMethodKind::Required { ret_type }
                        } else {
                            TraitMethodKind::Default {
                                body: cranelisp_frontend::build_expr(tail)?,
                                result_constraint: None,
                            }
                        }
                    }
                };
                Ok(TraitMethodSig {
                    name: method.name.clone(),
                    docstring: method.docstring.clone(),
                    params: method.params.clone(),
                    kind,
                    span: method.span,
                    hkt_param_index: method.hkt_param_index,
                })
            })
            .collect()
    }
}

/// A method tail read as a type expression, built from the written form so
/// every reference keeps the scope it was written in (typecheck §3.10): a
/// template's `T` read at its module stays read there. The frontend's type
/// builder is reached through the annotation of an expression.
fn build_tail_type_expr(
    tail: &cranelisp_types::Sexp,
) -> Result<cranelisp_types::TypeExpr, CranelispError> {
    let span = tail.span();
    let carrier = cranelisp_types::Sexp::Annotated {
        annotation: Box::new(tail.clone()),
        subject: Box::new(cranelisp_types::Sexp::Bool(true, span)),
        span,
    };
    match cranelisp_frontend::build_expr(&carrier)? {
        cranelisp_types::Expr::Annotate { annotation, .. } => Ok(annotation),
        _ => unreachable!("an annotated form builds an annotation"),
    }
}

/// The located internal error for a method record whose scheme does not
/// quantify and bound its receiver: registration resolved `self` somewhere the
/// occurrence check did not see (traits §3.3.1). No declaration reaches it.
fn receiver_not_bound(trait_name: &TraitName, method: &TraitMethodSig) -> CranelispError {
    CranelispError::TypeError {
        message: format!(
            "internal error: trait `{trait_name}` method `{}`: the method's scheme does not \
             bound its receiver by the trait",
            method.name
        ),
        location: ErrorLocation::from_span(method.span),
    }
}

#[cfg(test)]
mod tests;

/// One renaming of variables between two declarations of a trait, shared by
/// every method so the receiver and the binder correspond across the whole
/// interface (traits §2 "Interface identity").
#[derive(Default)]
pub(super) struct Renaming {
    forward: HashMap<TypeId, TypeId>,
    reverse: HashMap<TypeId, TypeId>,
}

impl Renaming {
    fn bind(&mut self, left: TypeId, right: TypeId) -> bool {
        match (self.forward.get(&left), self.reverse.get(&right)) {
            (None, None) => {
                self.forward.insert(left, right);
                self.reverse.insert(right, left);
                true
            }
            (Some(mapped), Some(back)) => *mapped == right && *back == left,
            _ => false,
        }
    }

    /// Whether two types are equal under this renaming.
    pub(super) fn types(&mut self, left: &Type, right: &Type) -> bool {
        match (left, right) {
            (Type::Var(l), Type::Var(r)) => self.bind(*l, *r),
            (Type::TyConApp(l, la), Type::TyConApp(r, ra)) => self.bind(*l, *r) && self.all(la, ra),
            (Type::Fn(lp, lr), Type::Fn(rp, rr)) => self.all(lp, rp) && self.types(lr, rr),
            (Type::ADT(ln, la), Type::ADT(rn, ra)) => ln == rn && self.all(la, ra),
            (Type::Int, Type::Int)
            | (Type::Bool, Type::Bool)
            | (Type::String, Type::String)
            | (Type::Float, Type::Float) => true,
            _ => false,
        }
    }

    fn all(&mut self, left: &[Type], right: &[Type]) -> bool {
        left.len() == right.len() && left.iter().zip(right).all(|(l, r)| self.types(l, r))
    }

    /// The two records' schemes under this renaming, receiver to receiver.
    fn records(&mut self, left: &TraitMethodRecord, right: &TraitMethodRecord) -> bool {
        left.trait_name == right.trait_name
            && self.bind(left.receiver(), right.receiver())
            && self.schemes(&left.scheme, &right.scheme)
    }

    /// Whether two schemes are equal under this renaming: the types first,
    /// then the bounds, each matched on a variable the renaming has reached,
    /// until no further variable is reached.
    pub(super) fn schemes(&mut self, left: &Scheme, right: &Scheme) -> bool {
        if left.type_vars.len() != right.type_vars.len()
            || left.constraints.len() != right.constraints.len()
            || !self.types(&left.ty, &right.ty)
        {
            return false;
        }
        let mut pending: Vec<&TypeId> = left.constraints.keys().collect();
        // One order, whatever the map's (traits §7.0.11).
        pending.sort();
        loop {
            let before = pending.len();
            let mut unreached = Vec::new();
            for var in pending {
                let Some(mapped) = self.forward.get(var).copied() else {
                    unreached.push(var);
                    continue;
                };
                let (Some(lb), Some(rb)) =
                    (left.constraints.get(var), right.constraints.get(&mapped))
                else {
                    return false;
                };
                if lb.len() != rb.len() || !self.bounds(lb, rb) {
                    return false;
                }
            }
            if unreached.is_empty() {
                return true;
            }
            if unreached.len() == before {
                return false;
            }
            pending = unreached;
        }
    }

    /// Each left bound meets a right bound of its trait whose binding agrees.
    fn bounds(&mut self, left: &[TraitBound], right: &[TraitBound]) -> bool {
        left.iter().all(|lb| {
            right.iter().any(|rb| {
                lb.trait_name == rb.trait_name
                    && match (&lb.binding, &rb.binding) {
                        (None, None) => true,
                        (Some(l), Some(r)) => self.types(l, r),
                        _ => false,
                    }
            })
        })
    }
}
