//! Expression type inference: one method per Expr variant.
//!
//! `infer_expr` dispatches to per-variant helpers. Each helper is typically
//! 10-40 lines, independently testable. Addresses audit HIGH-1 (monolithic infer_expr).

use cranelisp_types::{
    ApplyRef, Binding, CallableOrigin, CranelispError, Decl, ErrorLocation, Expr, FQSymbol,
    MatchArm, Pattern, ResolvedCall, Span, Symbol, TraitBound, Type, TypeExpr, VarRef,
};

use crate::checker::{CheckState, TypeCheckEnv};
use crate::scheme::mono;

/// What a free (not lexically bound) value spelling denotes: the outcome of
/// [`TypeCheckEnv::classify_free_value`] (`design/typecheck/traits.md` §4.1).
pub(crate) enum FreeValue<C: cranelisp_types::CodeStore> {
    /// A dotted `Parent.member`, resolved through its parent.
    Member(FQSymbol, Box<Binding<C>>),
    /// Several terminals: these value candidates await selection.
    Contested(Vec<FQSymbol>),
    /// One declared scheme.
    Declared(cranelisp_types::Scheme),
    /// An overload family, which the call gate takes.
    Family,
    /// Resolution refused the spelling (a rejected parent, a private name).
    Refused(CranelispError),
    /// Nothing the spelling could denote is in scope.
    Undefined,
    /// A qualified spelling whose module is not yet typechecked.
    Gap(cranelisp_types::ResolutionGap),
}

/// What a pattern's constructor reference denotes before its scrutinee is
/// typed: [`TypeCheckEnv::classify_pattern_constructor`].
pub(crate) enum PatternConstructor {
    /// A constructor, a candidate set, or a refusal inference reports.
    Defined,
    /// No constructor the reference could name is in scope.
    Undefined,
    /// A qualified reference whose module is not yet typechecked.
    Gap(cranelisp_types::ResolutionGap),
}

/// A resolution refusal located at the reference that met it.
fn located(error: cranelisp_types::ResolveError, span: Span) -> CranelispError {
    CranelispError::TypeError {
        message: error.message(),
        location: ErrorLocation::from_span(span),
    }
}

/// A family's clauses as `CheckState::overloads` holds them, by label and
/// arity.
type OverloadKeys = Vec<(Symbol, usize)>;
/// A family's clauses as `CheckState::resolved_overloads` holds them.
type OverloadClauses = Vec<(Vec<Type>, Type, Symbol)>;

/// A published family's clauses as a check's state holds them, each under its
/// private label.
fn overload_group<C: cranelisp_types::CodeStore>(
    name: &Symbol,
    declaration: &cranelisp_types::OverloadedCallable<C>,
) -> (OverloadKeys, OverloadClauses) {
    declaration
        .arms
        .iter()
        .filter_map(|arm| {
            let Type::Fn(params, result) = &arm.callable.scheme.ty else {
                return None;
            };
            let label = Symbol::from(format!("{name}__arm{}", arm.id.ordinal()));
            Some((
                (label.clone(), params.len()),
                (params.clone(), (**result).clone(), label),
            ))
        })
        .unzip()
}

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Infer the type of an expression. Main dispatch method.
    pub(crate) fn infer_expr(
        &self,
        state: &mut CheckState,
        expr: &Expr,
    ) -> Result<Type, CranelispError> {
        match expr {
            Expr::IntLit { span, .. } => self.infer_int_lit(state, *span),
            Expr::FloatLit { span, .. } => self.infer_float_lit(state, *span),
            Expr::BoolLit { span, .. } => self.infer_bool_lit(state, *span),
            Expr::Var {
                name, span, scope, ..
            } => self.infer_var(state, name, scope, *span),
            Expr::Let {
                bindings,
                body,
                span,
                ..
            } => self.infer_let(state, bindings, body, *span),
            Expr::If {
                cond,
                then_branch,
                else_branch,
                span,
                ..
            } => self.infer_if(state, cond, then_branch, else_branch, *span),
            Expr::Lambda {
                params, body, span, ..
            } => self.infer_lambda(state, params, body, *span),
            Expr::Apply {
                callee, args, span, ..
            } => {
                let ty = self.infer_apply(state, callee, args, *span)?;
                // Apply-side totality (S114 carrier flip, design/typecheck/ast-annotation.md §2.1): EVERY
                // checked `Apply` records a typed dispatch verdict. A dispatch
                // seam inside `infer_apply` (trait-method / sig-dispatch /
                // builtin / auto-curry) already recorded `ApplyRef::Dispatch`;
                // stamp the POSITIVE `ApplyRef::ViaCallee` for every OTHER
                // checked Apply (the identity rides the callee expression).
                // `or_insert` never clobbers a Dispatch; a later-pass dispatch
                // selection (`record_dispatch_target` in mono_collect /
                // monomorphise / register) `insert`s and overwrites this
                // ViaCallee, so the final verdict is correct regardless of the
                // pass that resolves the dispatch.
                let candidate_pending = state.body_frame.pending_name_uses.iter().any(|site| {
                    site.applications
                        .iter()
                        .any(|application| application.call_span == *span)
                });
                if !candidate_pending {
                    state
                        .method_resolutions
                        .apply_refs
                        .entry(*span)
                        .or_insert(ApplyRef::ViaCallee);
                }
                Ok(ty)
            }
            Expr::Match {
                scrutinee,
                arms,
                span,
                ..
            } => self.infer_match(state, scrutinee, arms, *span),
            Expr::Annotate {
                annotation,
                expr,
                span,
                ..
            } => self.infer_annotate(state, annotation, expr, *span),

            Expr::StringLit { span, .. } => self.infer_string_lit(state, *span),
            Expr::VecLit { elements, span, .. } => self.infer_vec_lit(state, elements, *span),
            Expr::Trace { body, span, .. } => self.infer_trace(state, body, *span),
            Expr::ParBind {
                bindings,
                body,
                span,
                ..
            } => self.infer_par_bind(state, bindings, body, *span),
            Expr::LaunchContinue {
                launched,
                continuation,
                span,
                ..
            } => self.infer_launch_continue(state, launched, continuation, *span),
            // Trigger 2 (S70 shared `instantiate_ctor` helper): the typing rule
            // for synthesised `Expr::ConstrADT` nodes inside constructor Def
            // bodies. Resolves the (type_name, tag) identity to the ctor's
            // instantiated scheme, unifies fields, and returns the ADT result.
            Expr::ConstrADT {
                type_name,
                tag,
                fields,
                span,
                ..
            } => self.infer_constradt(state, type_name, *tag, fields, *span),
        }
    }

    /// Typing rule for `Expr::ConstrADT { type_name, tag, fields, span }`.
    /// Per S70 Trigger 2 — shares the `instantiate_ctor` resolution helper
    /// with `check_constructor_pattern`. Pattern matching consumes the
    /// instantiated type as the scrutinee target; constructor-call typing
    /// consumes it as the result, with field types unified against it.
    fn infer_constradt(
        &self,
        state: &mut CheckState,
        type_name: &cranelisp_types::FQTypeName,
        tag: usize,
        fields: &[Expr],
        span: Span,
    ) -> Result<Type, CranelispError> {
        let (_fq_sym, instantiated) = self.instantiate_ctor(state, type_name, tag, span)?;
        match instantiated {
            Type::ADT(..) if fields.is_empty() => {
                self.record_expr_type(state, span, instantiated.clone());
                Ok(instantiated)
            }
            Type::Fn(field_tys, adt_ty) => {
                if fields.len() != field_tys.len() {
                    return Err(CranelispError::TypeError {
                        message: format!(
                            "constructor expects {} fields, got {}",
                            field_tys.len(),
                            fields.len()
                        ),
                        location: ErrorLocation::from_span(span),
                    });
                }
                for (f_expr, expected) in fields.iter().zip(field_tys.iter()) {
                    let f_ty = self.infer_expr(state, f_expr)?;
                    self.unify(
                        state,
                        crate::checker::Expected(expected),
                        crate::checker::Actual(&f_ty),
                        f_expr.span(),
                    )?;
                }
                let result = *adt_ty;
                self.record_expr_type(state, span, result.clone());
                Ok(result)
            }
            other => Err(CranelispError::TypeError {
                message: format!(
                    "unexpected constructor type for {}#{}: {:?}",
                    type_name.name, tag, other
                ),
                location: ErrorLocation::from_span(span),
            }),
        }
    }

    /// Trigger 2 shared helper: resolve a constructor identity to its FQ
    /// symbol + instantiated type. Used by both pattern matching and
    /// constructor-call typing. The returned `Type` is `Type::ADT(..)` for
    /// nullary constructors, `Type::Fn(field_tys, adt_ty)` for data
    /// constructors.
    pub(crate) fn instantiate_ctor(
        &self,
        state: &mut CheckState,
        type_name: &cranelisp_types::FQTypeName,
        tag: usize,
        span: Span,
    ) -> Result<(cranelisp_types::FQSymbol, Type), CranelispError> {
        let info =
            self.type_def_by_identity(type_name)
                .ok_or_else(|| CranelispError::TypeError {
                    message: format!("unknown type in constructor: {type_name}"),
                    location: ErrorLocation::from_span(span),
                })?;
        if tag >= info.constructors.len() {
            return Err(CranelispError::TypeError {
                message: format!("constructor tag {tag} out of range for {type_name}"),
                location: ErrorLocation::from_span(span),
            });
        }
        let ctor_sym = info.constructors[tag].clone();
        // Look up the ctor's scheme via its binding in the type's defining module,
        // recording the STORAGE key that hit as the sidecar identity
        // (`design/arch/dotted-ctor-canonical-keys.md` §10.1).
        // `TypeDefInfo.constructors` carries bare display names, but a sum ctor's
        // binding lives under the canonical `member_key(Type, Ctor)` key
        // (`Maybe.Some`); its bare spelling is only a candidate exposure. Probe the
        // canonical key first, then the bare key, which serves the product
        // dual-facet alone (arch §1). The backend reads the recorded key directly,
        // never re-resolving the bare name (arch §10.3).
        let canonical = cranelisp_types::member_key(&type_name.name, ctor_sym.as_ref());
        let (storage_key, scheme) = self
            .probe_module_entry_owned(&type_name.module, canonical.as_ref())
            .and_then(|e| {
                e.callable()
                    .map(|c| (canonical.clone(), c.arm.scheme.clone()))
            })
            .or_else(|| {
                self.probe_module_entry_owned(&type_name.module, ctor_sym.as_ref())
                    .and_then(|e| {
                        e.callable()
                            .map(|c| (ctor_sym.clone(), c.arm.scheme.clone()))
                    })
            })
            .ok_or_else(|| CranelispError::TypeError {
                message: format!("constructor {}.{ctor_sym} has no scheme", type_name.name),
                location: ErrorLocation::from_span(span),
            })?;
        let fq_ctor = cranelisp_types::FQSymbol {
            module: type_name.module.clone(),
            symbol: storage_key,
        };
        Ok((fq_ctor, self.instantiate(state, &scheme, span)))
    }

    // --- Per-variant inference methods ---

    fn infer_int_lit(&self, state: &mut CheckState, span: Span) -> Result<Type, CranelispError> {
        self.record_expr_type(state, span, Type::Int);
        Ok(Type::Int)
    }

    fn infer_string_lit(&self, state: &mut CheckState, span: Span) -> Result<Type, CranelispError> {
        self.record_expr_type(state, span, Type::String);
        Ok(Type::String)
    }

    fn infer_float_lit(&self, state: &mut CheckState, span: Span) -> Result<Type, CranelispError> {
        self.record_expr_type(state, span, Type::Float);
        Ok(Type::Float)
    }

    fn infer_bool_lit(&self, state: &mut CheckState, span: Span) -> Result<Type, CranelispError> {
        self.record_expr_type(state, span, Type::Bool);
        Ok(Type::Bool)
    }

    fn infer_var(
        &self,
        state: &mut CheckState,
        name: &Symbol,
        scope: &cranelisp_types::ReferenceScope,
        span: Span,
    ) -> Result<Type, CranelispError> {
        // How the spelling is checked is decided once, before any read
        // (`TypeCheckEnv::normalize_self_qualified`); only its `is_local`
        // consults the environment. A reference a macro template wrote is read
        // at its module (typecheck §3.10).
        let written: &str = name.as_ref();
        let spelling = self.normalize_self_qualified(state, written, scope);
        let name: &str = spelling.name();
        let undefined = || CranelispError::TypeError {
            message: format!("undefined variable: {name}"),
            location: ErrorLocation::from_span(span),
        };

        // Lexical bindings shadow the entire module candidate set. Any other
        // spelling is decided by the one free-value classifier the S127-Q6
        // declaration check also calls (`classify_free_value`; `traits.md`
        // §4.1).
        let local = spelling.is_local(state);
        if !local && spelling.dotted().is_some() {
            // A dotted spelling has no module qualifier, so no gap, whatever
            // its outcome.
            state.pending_gap = None;
        }
        let mut dotted_member = None;
        let (scheme, gap) = if local {
            self.lookup(state, name).map_err(|e| located(e, span))?
        } else {
            match self.classify_free_value(state, spelling, span) {
                FreeValue::Refused(error) => return Err(error),
                FreeValue::Contested(survivors) => {
                    return Ok(self.collect_pending_name_use(
                        state,
                        Symbol::from(name),
                        span,
                        survivors,
                    ));
                }
                FreeValue::Family => {
                    // The call gate takes every call of a family; what reaches
                    // here is a value use.
                    return Err(CranelispError::TypeError {
                        message: format!(
                            "multi-sig function '{name}' cannot be used as a value \
                             — it must be called with arguments"
                        ),
                        location: ErrorLocation::from_span(span),
                    });
                }
                FreeValue::Member(identity, entry) => {
                    let scheme = crate::candidate_selection::single_value_scheme(&entry).cloned();
                    dotted_member = Some((identity, *entry));
                    (scheme, None)
                }
                FreeValue::Undefined if spelling.dotted().is_some() => return Err(undefined()),
                FreeValue::Declared(scheme) => (Some(scheme), None),
                FreeValue::Undefined => (None, None),
                FreeValue::Gap(gap) => (None, Some(gap)),
            }
        };
        // Record the in-band gap (if any) so a failed qualified-name resolution
        // surfaces as `CheckError::Gap` once the per-form dispatcher reports its
        // not-found error. Always write (Some or None) to match the prior
        // clear-on-attempt / set-on-miss side-slot semantics.
        state.pending_gap = gap;
        // A bare spelling that still has several candidates here yields no
        // scheme; report it as ambiguous, listing canonical `Type.member`
        // alternatives, rather than as "undefined variable" (spec §8.6.5; field
        // accessors §5.2.6).
        if scheme.is_none()
            && dotted_member.is_none()
            && spelling.referring_module().is_none()
            && self
                .scope_resolve_candidates(state, name, span)
                .is_ok_and(|candidates| candidates.len() > 1)
        {
            // Same-cluster (`--run`): the owners were recorded on `CheckState`
            // as each accessor was synthesised in this `check_forms` call.
            // Cross-cluster (the REPL drives each form as its own cluster with a
            // FRESH `CheckState`), the map is empty by the time the bare use is
            // checked — the contributing `deftype`s ran in earlier clusters.
            // Re-derive the owners structurally from the durable symbol table so
            // both paths list the canonical alternatives (§5.2.6 gives the REPL
            // no exemption).
            let owners: Vec<cranelisp_types::FQTypeName> =
                match state.accessor_owning_types.get(name) {
                    Some(tys) if !tys.is_empty() => tys.clone(),
                    _ => self.reconstruct_accessor_alternatives(state, name),
                };
            let hint = if owners.is_empty() {
                String::new()
            } else {
                let alts: Vec<String> = owners
                    .iter()
                    .map(|t| {
                        cranelisp_types::member_key(&t.name, name)
                            .as_ref()
                            .to_string()
                    })
                    .collect();
                format!(" — use a qualified member ({})", alts.join(" or "))
            };
            return Err(CranelispError::TypeError {
                message: format!("ambiguous bare name '{name}'{hint}"),
                location: ErrorLocation::from_span(span),
            });
        }
        // Multi-sig (overloaded) functions cannot be used as bare values.
        // They must be called so the dispatch can select the correct variant.
        //
        // PS-SH1 / §11.8.7 Ruling 5 (value-position mirror) — LOCAL-SCOPE-FIRST
        // (see the constrained-value gate above). A `let`-shadowed multi-sig base
        // (`(defn g [] (let [h (fn [y] 100)] (use-hof h)))`, `h` a base) used in
        // value position (HOF arg / returned / container-stored) MUST resolve to the
        // LOCAL closure, never wrong-reject as "multi-sig cannot be used as a value".
        if !state.in_call_position
            && spelling.resolves_to_carrier_identity(state)
            && let Some(entry) = self.entry_for_spelling(state, spelling, span)
            && matches!(entry.declaration, Decl::Overloaded(_))
        {
            return Err(CranelispError::TypeError {
                message: format!(
                    "multi-sig function '{name}' cannot be used as a value \
                     — it must be called with arguments"
                ),
                location: ErrorLocation::from_span(span),
            });
        }

        let scheme = scheme.ok_or_else(undefined)?;

        // Don't instantiate special forms -- they are not callable as values.
        // Per S69 Submission 36: special forms live on `ModuleEntry::SpecialForm`,
        // not as a `DefKind` discriminator.
        if spelling.referring_module().is_none() {
            let r = self.current_symbol_table(state);
            let v = r.view();
            if let Some(Binding {
                declaration: Decl::SpecialForm(_),
                ..
            }) = v.lookup(&Symbol::from(name))
            {
                return Err(CranelispError::TypeError {
                    message: format!("{name} is a special form, not a value"),
                    location: ErrorLocation::from_span(span),
                });
            }
        }

        // Constrained polymorphic functions cannot be used as bare values
        // (spec §3.6.6). They must be called with arguments so concrete
        // types can be determined for monomorphisation.
        //
        // PS-SH1 / §11.8.7 Ruling 5 (value-position mirror) — LOCAL-SCOPE-FIRST.
        // A `let`/`fn`/param binding that lexically shadows a constrained/overload
        // base is a §4.6 LOCAL — resolving it here to the module base and rejecting
        // it as "cannot be used as a value" wrong-rejects the local (a plain closure
        // value). Consult local scope BEFORE the base reject: enter the reject only
        // when `name` is NOT locally bound at all, OR it is the genuine recursion
        // self-reference (whose recursion binding IS a local at `current_defn_frame`
        // but genuinely refers to the multi-sig/constrained base — still not a value).
        // This mirrors the call-gate discriminator (`infer_apply`, Ruling 5) to the
        // value-position gates. A shadowed name falls through to ordinary local
        // inference (the closure's own scheme — indirect value, no carrier).
        if !state.in_call_position
            && spelling.resolves_to_carrier_identity(state)
            && let Some(entry) = self.entry_for_spelling(state, spelling, span)
            // The scheme, not the lifecycle: a same-cluster definition is
            // still declared when its users are checked, and its written-back
            // scheme already carries its constraints (`determine_fn_state`).
            && entry
                .callable()
                .is_some_and(|callable| !callable.arm.scheme.constraints.is_empty())
        {
            return Err(CranelispError::TypeError {
                message: format!(
                    "constrained function '{name}' cannot be used as a value \
                     — it must be called with arguments"
                ),
                location: ErrorLocation::from_span(span),
            });
        }

        // Reference-recording feeds, placed after every rejection gate above so
        // only a successfully-typed reference records. ONE resolution serves
        // both (Principle 24 — the "Resolve once" consolidation, FIXME 0616):
        //  - S110 0583 → S114 `var_refs` (was `resolved_targets`) — the total,
        //    typed backend keyed-consumer carrier: `VarRef::Global(storage_fq)`
        //    for a table reference, `VarRef::Local` for a §4.6 local (absence is
        //    now unrepresentable — the totality flip);
        //  - S101 `Def.callees` — a `UserFn`-filtered projection of the same
        //    resolution.
        // A dotted `Type.member` form (`Maybe.Some`) resolved through the dotted
        // core, not `scope_resolve`, so record its canonical member FQ directly
        // (leg 3, carrier only — dotted refs are `callees` residue); every other
        // name goes through the shared bare/qualified recorder (which also owns
        // the local-shadow gate + the self-recursion carve-out, leg 2).
        if let Some((fq, _)) = dotted_member {
            // A dotted `Type.member` reference is a table reference — its typed
            // verdict is `VarRef::Global` with the canonical member storage FQ.
            self.record_global_reference(state, span, fq);
        } else {
            self.record_reference_target(state, spelling, span);
        }
        self.refuse_qualified_local_verdict(state, written, scope, span)?;

        let ty = if local {
            self.instantiate(state, &scheme, span)
        } else {
            self.instantiate_use(state, &scheme, span)
        };
        let resolved = self.apply_subst(state, &ty);
        self.record_expr_type(state, span, resolved.clone());
        // A local bound to a partial application keeps its callee's
        // variables in a default's reading, so the call's later arguments
        // meet them as in one step (traits §2, "One reading").
        if local && state.reading.is_some() && matches!(ty, Type::Fn(..)) {
            return Ok(ty);
        }
        Ok(resolved)
    }

    // Note: creates a new scope for let bindings, preventing variable leakage
    // into enclosing scope. This deviates from plan section 2.3 but is strictly
    // better behavior.
    fn infer_let(
        &self,
        state: &mut CheckState,
        bindings: &[(Symbol, Expr)],
        body: &Expr,
        span: Span,
    ) -> Result<Type, CranelispError> {
        // Binder provenance: the `let` node span is the binding-form span every
        // `let`-bound name shares (S114 `VarRef::Local`).
        self.push_scope(state, span);

        for (name, binding_expr) in bindings {
            let binding_ty = self.infer_expr(state, binding_expr)?;
            // Let bindings are monomorphic (spec 3.5.3)
            self.bind_local(state, name.clone(), mono(binding_ty));
        }

        let body_ty = self.infer_expr(state, body)?;
        self.pop_scope(state);

        let resolved = self.apply_subst(state, &body_ty);
        self.record_expr_type(state, span, resolved.clone());
        Ok(resolved)
    }

    /// Typing rule for `Expr::ParBind` (spec/10-io.md §10.12 transparency).
    ///
    /// A `ParBind` is produced by auto-IO scheduling (FIXME 0367) from a monadic
    /// `bind` chain over data-independent, non-`Sequential` effects. It is NOT a
    /// plain `Let`: each binding value `vᵢ` is an `IO aᵢ` action, and the bound
    /// name must be `aᵢ` (the UNWRAPPED inner type) — exactly as the sequential
    /// `(bind (IO a) (fn [name] ...))` form binds `name : a` through `bind`'s
    /// `(IO a) -> (a -> IO b) -> IO b` scheme. The body is itself an `IO U`
    /// action and the whole `ParBind` types as `IO U`. Routing through
    /// `infer_let` (which would bind `name : IO a`) is wrong — see FIXME 0400.
    ///
    /// Because this mirrors the sequential bind chain's typing exactly, the
    /// §10.12 transparency invariant holds: a chain types identically whether or
    /// not auto-scheduling grouped it into a `ParBind`.
    fn infer_par_bind(
        &self,
        state: &mut CheckState,
        bindings: &[(Symbol, Expr)],
        body: &Expr,
        span: Span,
    ) -> Result<Type, CranelispError> {
        // Binder provenance: the `ParBind` node span (S114 `VarRef::Local`).
        self.push_scope(state, span);

        for (name, binding_expr) in bindings {
            // Each binding value is an `IO aᵢ` action. Unify against `IO ?aᵢ`
            // to unwrap the `IO` constructor — the same unification the
            // sequential `bind` primitive performs via its scheme — and bind the
            // name to the inner type `aᵢ` (monomorphic, spec §3.5.3).
            let binding_ty = self.infer_expr(state, binding_expr)?;
            let inner_ty = self.fresh_var();
            let io_inner = Self::io_type(inner_ty.clone());
            self.unify(
                state,
                crate::checker::Expected(&io_inner),
                crate::checker::Actual(&binding_ty),
                binding_expr.span(),
            )?;
            let resolved_inner = self.apply_subst(state, &inner_ty);
            self.bind_local(state, name.clone(), mono(resolved_inner));
        }

        // The body is itself an `IO U` action; the ParBind result is that `IO U`.
        let body_ty = self.infer_expr(state, body)?;
        let result_inner = self.fresh_var();
        let io_result = Self::io_type(result_inner);
        self.unify(
            state,
            crate::checker::Expected(&io_result),
            crate::checker::Actual(&body_ty),
            body.span(),
        )?;
        self.pop_scope(state);

        let resolved = self.apply_subst(state, &io_result);
        self.record_expr_type(state, span, resolved.clone());
        Ok(resolved)
    }

    /// Typing rule for `Expr::LaunchContinue` (spec §10.12.7 — launch-and-continue).
    ///
    /// Semantically a sequential `Bind(launched, λ_. continuation)` for type
    /// purposes (`ast.rs` rustdoc): `launched` is an effect whose result is
    /// **discarded**, and `continuation` produces this node's value. So this
    /// types EXACTLY like a sequential bind step whose binder is unused —
    /// preserving the §10.12 transparency invariant (a chain types identically
    /// whether or not the analysis marked the step launch-eligible).
    ///
    /// - `launched` must be a real effect `IO a` (it still typechecks — it runs
    ///   as a detached strand). Its inner type `a` is discarded (no name binds
    ///   it; the continuation cannot reference it).
    /// - `continuation` is itself an `IO U` action; its type IS this node's type.
    fn infer_launch_continue(
        &self,
        state: &mut CheckState,
        launched: &Expr,
        continuation: &Expr,
        span: Span,
    ) -> Result<Type, CranelispError> {
        // The launched effect must be an `IO a` action; unify against `IO ?a` to
        // assert it (the same unwrap the sequential `bind` performs), then DISCARD
        // the inner type — no name binds it, the continuation cannot await it.
        let launched_ty = self.infer_expr(state, launched)?;
        let launched_inner = self.fresh_var();
        let io_launched = Self::io_type(launched_inner);
        self.unify(
            state,
            crate::checker::Expected(&io_launched),
            crate::checker::Actual(&launched_ty),
            launched.span(),
        )?;

        // The continuation is itself an `IO U` action; its type is this node's type.
        let cont_ty = self.infer_expr(state, continuation)?;
        let result_inner = self.fresh_var();
        let io_result = Self::io_type(result_inner);
        self.unify(
            state,
            crate::checker::Expected(&io_result),
            crate::checker::Actual(&cont_ty),
            continuation.span(),
        )?;

        let resolved = self.apply_subst(state, &io_result);
        self.record_expr_type(state, span, resolved.clone());
        Ok(resolved)
    }

    /// Construct the `primitives/IO` ADT applied to one inner type argument.
    fn io_type(inner: Type) -> Type {
        Type::ADT(
            cranelisp_types::FQTypeName::new(
                cranelisp_types::ModuleFullPath::from("primitives"),
                cranelisp_types::TypeName::from("IO"),
            ),
            vec![inner],
        )
    }

    fn infer_if(
        &self,
        state: &mut CheckState,
        cond: &Expr,
        then_branch: &Expr,
        else_branch: &Expr,
        span: Span,
    ) -> Result<Type, CranelispError> {
        let cond_ty = self.infer_expr(state, cond)?;
        self.unify(
            state,
            crate::checker::Expected(&Type::Bool),
            crate::checker::Actual(&cond_ty),
            cond.span(),
        )?;

        let then_ty = self.infer_expr(state, then_branch)?;
        let else_ty = self.infer_expr(state, else_branch)?;
        self.unify(
            state,
            crate::checker::Expected(&then_ty),
            crate::checker::Actual(&else_ty),
            span,
        )?;

        let resolved = self.apply_subst(state, &then_ty);
        self.record_expr_type(state, span, resolved.clone());
        Ok(resolved)
    }

    fn infer_lambda(
        &self,
        state: &mut CheckState,
        params: &[(Symbol, Option<TypeExpr>)],
        body: &Expr,
        span: Span,
    ) -> Result<Type, CranelispError> {
        // Binder provenance: the lambda node span every param shares (S114
        // `VarRef::Local` — per-param spans do not exist on the AST).
        self.push_scope(state, span);

        // SHARE the enclosing definition's written-var scope (spec §3.3.1
        // co-reference [S109 W6.3]): a nested `fn`'s `:a` CO-REFERS to the
        // enclosing `a`, never a fresh shadow (the 0588 seam). A standalone
        // lambda (no enclosing scope) gets a fresh one via `unwrap_or_default`. A
        // lambda's OWN fresh param vars are FLEXIBLE — a lambda is NOT a
        // generalization boundary in rank-1; its written var is quantified at the
        // enclosing definition and instantiated at application, so leaving it
        // flexible is the faithful realization (`((fn [:a x] x) 3)` → 3). No
        // bare-path id is ever rigid: rigidity lives on the constraint path, so
        // the minted ids from THIS call are never added to `state.rigid_vars`.
        //
        // A nested `fn` that DEFINES a rank-1 polymorphic function value — whether
        // returned, let-stored, or applied in place — is a legitimate syntactic
        // value (spec §3.3.4 / §3.10, W6.3 ruling): `(defn mk [] (fn [:b y] y))`
        // and `(defn mkid [] (fn [y] y))` are the SAME thing (the written `:b` is
        // irrelevant). The genuine rank-2 / multi-type-use restrictions are enforced
        // ELSEWHERE (value restriction + unification), not by an eager escape check
        // here.
        let mut var_map = state
            .body_frame
            .written_var_scope
            .take()
            .unwrap_or_default();
        // Resolve the param annotations (extending the shared `var_map`) in a
        // fallible closure so the shared scope is re-installed and the pushed env
        // frame is popped on EVERY exit (Principle 18, FIXME 0595 item 2). The
        // pre-existing `?` exits (annotation-resolution / body-inference errors)
        // skipped `pop_scope` — leaking the frame — and left `written_var_scope`
        // as `None` on the annotation-error path. Benign today (a Pass-2 error
        // aborts the whole `check_forms` call and the enclosing `check_defn_body`
        // restores its own saved scope), but the asymmetry is a trap for any
        // future continue-after-form-error mode, so it is made structural here.
        // Each parameter resolves through the one parameter-annotation path; a
        // bound it writes is declared for the lambda's body and held rigid
        // only while that body is inferred (inference §4.6).
        let mut made_rigid = Vec::new();
        let param_result = (|| -> Result<Vec<Type>, CranelispError> {
            let mut param_types = Vec::new();
            for (param_name, annotation) in params.iter() {
                let param_ty = if let Some(annotation) = annotation {
                    let annotation =
                        self.resolve_param_annotation(state, annotation, &mut var_map, None, span)?;
                    for (subject, bound) in annotation.bounds {
                        let subject_name = if annotation.ty == Type::Var(subject) {
                            crate::program::BoundSubject::Parameter(param_name.clone())
                        } else {
                            let written = var_map
                                .iter()
                                .find(|(_, id)| **id == subject)
                                .map(|(name, _)| name.clone())
                                .unwrap_or_else(|| param_name.clone());
                            crate::program::BoundSubject::WrittenVariable(written)
                        };
                        state.active_constraints.add(subject, bound.clone(), span);
                        if state.body_frame.rigid_vars.insert(subject) {
                            made_rigid.push(subject);
                        }
                        state
                            .recorded_bounds
                            .push(crate::program::RecordedBound::Lambda(
                                crate::program::DeclaredBound {
                                    subject,
                                    subject_name,
                                    bound,
                                },
                                span,
                            ));
                    }
                    annotation.ty
                } else {
                    self.fresh_var()
                };
                param_types.push(param_ty.clone());
                self.bind_local(state, param_name.clone(), mono(param_ty));
            }
            Ok(param_types)
        })();
        // Re-install the shared (param-extended) scope on EVERY path BEFORE the
        // body is inferred, so a nested annotation / lambda co-refers through the
        // same scope — and so it is never left `None` on the error path.
        state.body_frame.written_var_scope = Some(var_map);

        let result = param_result.and_then(|param_types| {
            let body_ty = self.infer_expr(state, body)?;
            let fn_type = Type::Fn(
                param_types
                    .iter()
                    .map(|t| self.apply_subst(state, t))
                    .collect(),
                Box::new(self.apply_subst(state, &body_ty)),
            );
            self.record_expr_type(state, span, fn_type.clone());
            Ok(fn_type)
        });
        // Symmetric env-frame teardown — pop the frame pushed above on both the
        // Ok and Err paths (the 0595-item-2 hardening).
        self.pop_scope(state);
        for subject in &made_rigid {
            state.body_frame.rigid_vars.remove(subject);
        }
        state.hold_rigid_in(body, &made_rigid.into_iter().collect());
        result
    }

    /// MC-X2 — lazily register an IMPORTED multi-sig base into the overload
    /// machinery. The `overloads`/`resolved_overloads` tables are populated for
    /// LOCALLY-defined bases (Pass-1 registration + the `form.rs` rehydration of
    /// the current module's `Overloaded` entries); an imported base (`(import
    /// [mlib [h]])`) is a `ModuleEntry::Import` chain-following to an `Overloaded`
    /// entry in its HOME module, invisible to those tables. Chain-follow `name`;
    /// if it terminates at an `Overloaded` entry in a DIFFERENT module, mirror the
    /// local rehydration (`form.rs`) AND record the base's HOME in `overload_homes`
    /// so the drain keys the dispatch carrier by the base's storage identity
    /// (P24), not the caller's module. Idempotent (guards on `contains_key`).
    ///
    /// A base referenced BOTH bare (`h`, after import) and qualified (`mlib/h`)
    /// double-keys `overload_homes` under both names — harmless: each key maps to
    /// the same home, and Fix A mangles the concrete identity from the BARE base
    /// name, so both references dispatch to the same `mlib`-keyed `h$Int`.
    fn maybe_rehydrate_imported_overload_base(&self, state: &mut CheckState, name: &Symbol) {
        if state.overloads.contains_key(name) {
            return;
        }
        let Some(resolved) = self.resolve_terminal_fq_scoped(state, name.as_ref()) else {
            return;
        };
        let (entry, home) = (resolved.entry, resolved.canonical);
        // A terminal in the current module — bare, or an own-module spelling
        // the qualified chain resolved to the local home — is the ordinary
        // registration path's. An own-module spelling with no local home
        // reaches only an export, whose foreign home is rehydrated like `m/f`.
        // Under a resolution-scope switch the key is canonical already
        // (`scoped_overload_key`), so this path never sees it.
        if home.module == state.current_module {
            return;
        }
        if let Decl::Overloaded(declaration) = &entry.declaration {
            self.rehydrate_overload_group(state, name, &home, declaration);
        }
    }

    /// The overload queue key a free callee spelling selects, as the call gate
    /// reads it: under a resolution-scope switch its canonical key
    /// ([`Self::scoped_overload_key`]), else its bare spelling; an imported
    /// family not yet in `state.overloads` is rehydrated under that key.
    fn overload_key(
        &self,
        state: &mut CheckState,
        spelling: crate::checker::ValueSpelling<'_>,
    ) -> Option<Symbol> {
        let local = spelling.is_local(state);
        let key = if let Some(referring) = spelling.referring_module() {
            self.canonical_overload_key(state, referring, spelling.name())
        } else if state.current_module != *state.write_module() && !local {
            self.scoped_overload_key(state, spelling.name())
        } else {
            Some(Symbol::from(spelling.name()))
        };
        if let Some(name) = key.as_ref()
            && !state.overloads.contains_key(name)
            && !local
        {
            self.maybe_rehydrate_imported_overload_base(state, name);
        }
        key
    }

    /// Whether a callee spelling enters the overload call gate: its key names
    /// a family and the spelling reaches the family's carrier.
    fn is_overload_family(
        &self,
        state: &mut CheckState,
        spelling: crate::checker::ValueSpelling<'_>,
    ) -> bool {
        self.overload_key(state, spelling)
            .is_some_and(|key| state.overloads.contains_key(&key))
            && spelling.resolves_to_carrier_identity(state)
    }

    /// Classify a free (not lexically bound) value spelling: the one decision
    /// `infer_var` acts on and the S127-Q6 declaration check reads
    /// (`design/typecheck/traits.md` §4.1). In order: a dotted member through
    /// its parent (spec §8.5.2); a contested spelling, whose value terminals
    /// await selection; the declared scheme of an uncontested one; an overload
    /// family the call gate takes; otherwise a load gap, or undefined. A
    /// resolution refusal is located at `span`.
    pub(crate) fn classify_free_value(
        &self,
        state: &mut CheckState,
        spelling: crate::checker::ValueSpelling<'_>,
        span: Span,
    ) -> FreeValue<C> {
        use crate::checker::FreeValueTerminals;
        match self.free_value_terminals(state, spelling, span) {
            Err(error) => FreeValue::Refused(CranelispError::from(error)),
            Ok(FreeValueTerminals::Dotted(Some(member))) => {
                let (identity, entry) = *member;
                FreeValue::Member(identity, Box::new(entry))
            }
            Ok(FreeValueTerminals::Dotted(None)) => FreeValue::Undefined,
            Ok(FreeValueTerminals::Candidates(candidates)) if candidates.len() > 1 => {
                FreeValue::Contested(
                    candidates
                        .into_iter()
                        .filter(|candidate| {
                            crate::candidate_selection::is_value_candidate(&candidate.entry)
                        })
                        .map(|candidate| candidate.canonical)
                        .collect(),
                )
            }
            Ok(FreeValueTerminals::Candidates(candidates))
                if spelling.referring_module().is_some() =>
            {
                self.classify_scoped_value(state, spelling, candidates)
            }
            Ok(FreeValueTerminals::Candidates(_)) => {
                match self.lookup_declared(state, spelling.name()) {
                    Err(error) => FreeValue::Refused(located(error, span)),
                    Ok((Some(scheme), _)) => FreeValue::Declared(scheme),
                    Ok((None, _)) if self.is_overload_family(state, spelling) => FreeValue::Family,
                    Ok((None, Some(gap))) => FreeValue::Gap(gap),
                    Ok((None, None)) => FreeValue::Undefined,
                }
            }
        }
    }

    /// A `Scoped` spelling's one answer at its module, or none (typecheck
    /// §3.10): its declared scheme, an overload family the call gate takes,
    /// otherwise, for a qualified spelling, the qualified walk's gap taken from
    /// the referring module (§7.3), or undefined. The current module is never
    /// tried.
    fn classify_scoped_value(
        &self,
        state: &mut CheckState,
        spelling: crate::checker::ValueSpelling<'_>,
        candidates: Vec<cranelisp_types::Resolved<C>>,
    ) -> FreeValue<C> {
        if let [resolved] = candidates.as_slice() {
            if let Some(scheme) = crate::candidate_selection::single_value_scheme(&resolved.entry) {
                return FreeValue::Declared(scheme.clone());
            }
            if self.is_overload_family(state, spelling) {
                return FreeValue::Family;
            }
            return FreeValue::Undefined;
        }
        let referring = spelling.referring_module().expect("a scoped spelling");
        let gap = self
            .resolve_qualified_walk(
                state,
                &cranelisp_types::ReferenceScope::Module(referring.clone()),
                spelling.name(),
                |_| None::<()>,
            )
            .ok()
            .flatten()
            .and_then(|(_, gap)| gap);
        match gap {
            Some(gap) => FreeValue::Gap(gap),
            None => FreeValue::Undefined,
        }
    }

    /// The terminal entry a value spelling names, read where the spelling is
    /// read: a `Scoped` spelling at its module.
    fn entry_for_spelling(
        &self,
        state: &CheckState,
        spelling: crate::checker::ValueSpelling<'_>,
        span: Span,
    ) -> Option<Binding<C>> {
        match spelling.referring_module() {
            Some(_) => self
                .resolve_spelling(state, spelling, span)
                .ok()
                .map(|resolved| resolved.entry),
            None => self.resolve_entry_scoped(state, spelling.name()),
        }
    }

    /// The overload queue key of the group `spelling` names when read at
    /// `referring`: the writer's own group bare, any other under its canonical
    /// `home/symbol`, rehydrated.
    fn canonical_overload_key(
        &self,
        state: &mut CheckState,
        referring: &cranelisp_types::ModuleFullPath,
        spelling: &str,
    ) -> Option<Symbol> {
        let resolved = self
            .scope_resolve_candidates_from(state, referring, spelling, Span::SYNTHETIC)
            .ok()?
            .into_iter()
            .find(|resolved| matches!(resolved.entry.declaration, Decl::Overloaded(_)))?;
        let Decl::Overloaded(declaration) = &resolved.entry.declaration else {
            return None;
        };
        let canonical = resolved.canonical;
        if canonical.module == *state.write_module() {
            return Some(canonical.symbol);
        }
        let key = Symbol::from(canonical.to_string());
        if !state.overloads.contains_key(&key) {
            self.rehydrate_overload_group(state, &key, &canonical, declaration);
        }
        Some(key)
    }

    /// The overload queue key for `spelling` under a resolution-scope switch:
    /// the writer's own group keeps its bare name; a group of any other module
    /// is rehydrated under its canonical `home/symbol`. `None` when the
    /// spelling does not select an overload group in the body's scope, so no
    /// same-named group can capture the call.
    fn scoped_overload_key(&self, state: &mut CheckState, spelling: &str) -> Option<Symbol> {
        let resolved = self.resolve_terminal_fq_scoped(state, spelling)?;
        let Decl::Overloaded(declaration) = &resolved.entry.declaration else {
            return None;
        };
        let canonical = resolved.canonical;
        if canonical.module == *state.write_module() {
            return Some(canonical.symbol);
        }
        let key = Symbol::from(canonical.to_string());
        if !state.overloads.contains_key(&key) {
            self.rehydrate_overload_group(state, &key, &canonical, declaration);
        }
        Some(key)
    }

    fn rehydrate_overload_group(
        &self,
        state: &mut CheckState,
        name: &Symbol,
        home: &FQSymbol,
        declaration: &cranelisp_types::OverloadedCallable<C>,
    ) {
        if declaration.arms.is_empty() {
            return;
        }
        let (keys, resolved) = overload_group(name, declaration);
        state.overloads.insert(name.clone(), keys);
        state.resolved_overloads.insert(name.clone(), resolved);
        state.overload_homes.insert(name.clone(), home.clone());
    }

    /// Give `state` the families its module holds as its cluster reads them,
    /// staging over live, except those it has already: a live family the
    /// staging table replaces is not loaded (`monomorphisation.md` §3.8.7).
    pub(crate) fn rehydrate_live_overloads(&self, state: &mut CheckState) {
        let module = state.current_module.clone();
        self.for_each_in_module(&module, |name, entry| {
            if let Decl::Overloaded(declaration) = &entry.declaration
                && !declaration.arms.is_empty()
            {
                let (keys, resolved) = overload_group(name, declaration);
                state.overloads.entry(name.clone()).or_insert(keys);
                state
                    .resolved_overloads
                    .entry(name.clone())
                    .or_insert(resolved);
            }
        });
    }

    /// Feed an already-selected overload declaration and its application into
    /// the existing overload queue without re-resolving the contested source
    /// spelling. Imported groups use their canonical qualified identity as the
    /// private queue key, so two selected same-named groups cannot overwrite
    /// one another's variant/home facts.
    pub(crate) fn enqueue_selected_overload_application(
        &self,
        state: &mut CheckState,
        selected: &cranelisp_types::FQSymbol,
        binding: &Binding<C>,
        application: &crate::candidate_selection::PendingApplication,
        callee_span: Span,
    ) {
        let queue_key = if selected.module == state.current_module {
            selected.symbol.clone()
        } else {
            Symbol::from(selected.to_string())
        };
        if let Decl::Overloaded(declaration) = &binding.declaration {
            self.rehydrate_overload_group(state, &queue_key, selected, declaration);
        }
        let is_self_call = selected.module == state.current_module
            && state
                .body_frame
                .recursion
                .as_ref()
                .is_some_and(|recursion| {
                    recursion.name == selected.symbol
                        || recursion
                            .name
                            .as_ref()
                            .starts_with(&format!("{}__v", selected.symbol))
                });
        state
            .pending_overload_resolutions
            .push(crate::checker::PendingOverload {
                span: application.call_span,
                base_name: queue_key,
                arg_types: application.argument_types.clone(),
                result: application.result_type.clone(),
                is_self_call,
                callee_span,
                typed: false,
            });
    }

    /// Call-position trait dispatch for `callee` (typecheck §3.10): from the
    /// callee's recorded `VarRef::Global` carrier, as the deferred pass does,
    /// so the spelling is not read again after `infer_var` resolved it. A
    /// callee with no recorded carrier is resolved from its spelling, unless
    /// the spelling was read at another module.
    fn try_resolve_callee_trait_method(
        &self,
        state: &mut CheckState,
        callee: &Expr,
        name: &Symbol,
        callee_type: &Type,
        span: Span,
    ) -> Result<Option<crate::program::PendingDispatch>, CranelispError> {
        match state
            .method_resolutions
            .var_refs
            .get(&callee.span())
            .cloned()
        {
            Some(VarRef::Global(selected)) => {
                self.try_resolve_selected_trait_method(state, &selected, callee_type, span)
            }
            Some(VarRef::Local { .. }) => Ok(None),
            None if is_scoped_var(callee) => Ok(None),
            None => self.try_resolve_trait_method(state, name, callee_type, span),
        }
    }

    /// The constructor a callee names, for the auto-curry refusal: read from
    /// its recorded carrier, else from its spelling (a probe: a gap or a
    /// refused parent is dropped).
    pub(crate) fn callee_constructor_probe(
        &self,
        state: &CheckState,
        callee: &Expr,
        name: &Symbol,
        span: Span,
    ) -> Option<Binding<C>> {
        match state.method_resolutions.var_refs.get(&callee.span()) {
            Some(VarRef::Global(selected)) => {
                self.probe_module_entry_owned(&selected.module, selected.symbol.as_ref())
            }
            Some(VarRef::Local { .. }) => None,
            None if is_scoped_var(callee) => None,
            None => match self.resolve_constructor_entry(state, name.as_ref(), span) {
                Ok((entry, _)) => entry,
                Err(_) => None,
            },
        }
    }

    fn infer_apply(
        &self,
        state: &mut CheckState,
        callee: &Expr,
        args: &[Expr],
        span: Span,
    ) -> Result<Type, CranelispError> {
        // An authored overload family has no stand-alone callable value in the
        // symbol table while its clauses are being checked. Recognize that
        // transient typecheck state before ordinary Var inference, otherwise
        // the removed `Group` placeholder turns every same-cluster call into an
        // `undefined variable` before the overload drain can select an arm.
        // The callee spelling is decided by the same rule as `infer_var`
        // (`TypeCheckEnv::normalize_self_qualified`): a same-unit family's
        // own-module spelling is its bare queue key, read without the
        // environment; any other own-module spelling stays qualified.
        //
        // A value annotation on the callee (`(:(Fn [T] R) m x)`) checks its
        // type and leaves the named callee's dispatch as it is unannotated,
        // so dispatch reads the name under the annotations. An overload family
        // is entered only through its bare spelling.
        let named_callee = under_value_annotations(callee);
        let callee_spelling = match named_callee {
            Expr::Var { name, scope, .. } => {
                Some(self.normalize_self_qualified(state, name.as_ref(), scope))
            }
            _ => None,
        };
        let normalized_callee: Option<Symbol> =
            callee_spelling.map(|spelling| Symbol::from(spelling.name()));
        // Under a resolution-scope switch (an inherited default checked in its
        // trait's home) the overload tables belong to the writer's cluster, so
        // a bare key there names the writer's group. The spelling is resolved
        // once in the body's scope and the queue key is its canonical identity:
        // a foreign group under its qualified name, which no bare call of the
        // writer's module can reach, and only the writer's own group bare
        // (spec §8.6; Principle 24). The key serves the overload gate only;
        // trait and builtin resolution below read `normalized_callee`.
        let overload_key: Option<Symbol> = callee_spelling
            .filter(|_| matches!(callee, Expr::Var { .. }))
            .and_then(|spelling| self.overload_key(state, spelling));
        let callee_is_carrier = |state: &CheckState| {
            callee_spelling.is_some_and(|s| s.resolves_to_carrier_identity(state))
        };
        let overload_callee = overload_key
            .as_ref()
            .is_some_and(|name| state.overloads.contains_key(name) && callee_is_carrier(state));

        // Mark callee as in call position so constrained fn references are allowed.
        // Save/restore is stack-based: each nesting level preserves the outer value.
        let prev_call_position = state.in_call_position;
        state.in_call_position = true;
        let callee_ty = if overload_callee {
            let ty = Type::Fn(
                (0..args.len()).map(|_| self.fresh_var()).collect(),
                Box::new(self.fresh_var()),
            );
            let Some(written) = overload_key.as_ref() else {
                unreachable!("invariant: overload callee is a normalized Var")
            };
            // The family's resolved identity, recorded where it was brought
            // in; the writer's own group is the write module's (FD1).
            let family = state
                .overload_homes
                .get(written)
                .cloned()
                .unwrap_or_else(|| FQSymbol {
                    module: state.write_module().clone(),
                    symbol: written.clone(),
                });
            self.record_global_reference(state, callee.span(), family);
            self.record_expr_type(state, callee.span(), ty.clone());
            Ok(ty)
        } else {
            self.infer_expr(state, callee)
        };
        state.in_call_position = prev_call_position;
        let callee_ty = callee_ty?;

        // Arguments are NOT in call position — a constrained fn passed as an
        // argument (e.g., `(f add)`) must be rejected. Explicitly clear the flag
        // to handle nested applications like `((f x) add)` where the outer
        // save/restore leaves `in_call_position` true during inner arg inference.
        let prev_for_args = state.in_call_position;
        state.in_call_position = false;
        let mut arg_types = Vec::new();
        for arg in args {
            arg_types.push(self.infer_expr(state, arg)?);
        }
        state.in_call_position = prev_for_args;

        let ret_ty = self.fresh_var();

        if self.attach_pending_application(
            state,
            &callee_ty,
            callee.span(),
            span,
            arg_types.clone(),
            ret_ty.clone(),
        ) {
            self.settle_pending_name_uses(
                state,
                crate::candidate_selection::CandidateRound::Provisional,
            )?;
            let still_pending = state.body_frame.pending_name_uses.iter().any(|site| {
                site.applications
                    .iter()
                    .any(|application| application.call_span == span)
            });
            let handed_to_overload = state
                .pending_overload_resolutions
                .iter()
                .any(|pending| pending.span == span);
            if still_pending || handed_to_overload {
                for (arg, arg_ty) in args.iter().zip(arg_types.iter()) {
                    self.record_expr_type(state, arg.span(), self.apply_subst(state, arg_ty));
                }
                self.record_expr_type(state, span, self.apply_subst(state, &ret_ty));
                return Ok(ret_ty);
            }
        }

        // MC-X5 — SPELLING NORMALIZATION at the overload gate. The gate below keys
        // dispatch on the callee's RAW AST name, but a current-module-qualified
        // self-call (`(user/msig …)` inside module `user`) IS the bare local
        // (§8.6.6 / 0655 — the same normalization `infer_var` applies at its Var
        // entry). Without it, `state.overloads.contains_key("user/msig")` misses
        // (the table is keyed bare) so the qualified multi-sig self-call skips the
        // dispatch path and wrong-rejects. Normalize ONCE here so every downstream
        // read in the overload block (the `overloads`/`resolved_overloads` lookups,
        // the rehydration gate, the recursion-self discriminator, the deferred
        // pending's base key, the dispatch mangle) observes the bare identity. A
        // non-self qualifier (`mlib/h`) and a bare name are returned unchanged, so
        // the imported-base (MC-X2) and ordinary paths are untouched.
        // Multi-sig overload dispatch: if the callee is a Var whose name is
        // in the overloads table, defer resolution to the overload pass.
        // We don't unify here because the base name's scheme may not match
        // the actual call site arity/types.
        //
        // MC-X2 (W2-close) — an IMPORTED multi-sig base is NOT in `state.overloads`
        // (that table holds LOCALLY-defined bases). Lazily rehydrate it from its
        // chain-followed `Overloaded` home entry so the SAME overload machinery
        // (gate → drain → carrier) dispatches it, keyed by its HOME module (P24).
        // Only for a not-locally-shadowed Var callee that is not already an overload.
        // §11.8.7 ruling 5 — LOCAL-SCOPE-FIRST guard. A `let`/`fn`/param binding
        // that lexically shadows a multi-sig base (`(defn t1 [x] (let [m1 (fn [y]
        // y)] (m1 x)))`, `m1` a base) MUST resolve to the LOCAL binding (spec §4.6
        // / §5.1.2), never the global overload table. Enter the overload path
        // ONLY when `name` is NOT locally bound at all, OR it is the genuine
        // recursion self-reference (the §5.1.2 back-flow self-call, whose
        // recursion binding IS a local at `current_defn_frame`). During a
        // mono recheck the self-call's base is not locally bound
        // (`recheck_body_for_mono` binds only the instance mangle), so the guard
        // never fires on a genuine self-call's inputs. A shadowed call falls through to ordinary
        // local inference (indirect call, no carrier — no schema bump).
        if let Some(name) = overload_key.as_ref()
            && state.overloads.contains_key(name)
            && callee_is_carrier(state)
        {
            // I1 fix (§11.3.1 caveat (b)): during a multi-sig template clause's
            // mono recheck, an inner self-call to the overloaded base (`(g x)`
            // inside `g`'s genuinely-poly clause) is monomorphic recursion to THIS
            // instance. The textual `current_defn` tag classifies it as *external*
            // (current_defn is the template mangle `g$Var`, not `g`/`g__vN`), so
            // absent this it would join the recheck's own drain as a call to
            // another instance, which is this one. When the
            // recheck ctx names this base and the call's args EQUAL the instance's
            // concrete params (same arity + same instantiation), resolve inline:
            // unify + dispatch to the instance mangle, exactly as the standalone
            // twin's self-call resolves. A call at DIFFERENT args (a distinct
            // instance / sibling clause) is deferred, and the recheck's drain
            // resolves it.
            if state.mono_recheck_self.as_ref().is_some_and(|recursion| {
                recursion.base == *name && recursion.params.len() == arg_types.len()
            }) {
                let (instance, inst_params, inst_ret) = {
                    let recursion = state.mono_recheck_self.as_ref().unwrap();
                    (
                        recursion.instance.clone(),
                        recursion.params.clone(),
                        recursion.ret.clone(),
                    )
                };
                let resolved_args: Vec<Type> = arg_types
                    .iter()
                    .map(|a| self.apply_subst(state, a))
                    .collect();
                if inst_params
                    .iter()
                    .zip(resolved_args.iter())
                    .all(|(p, a)| p == a)
                {
                    for (p, a) in inst_params.iter().zip(arg_types.iter()) {
                        self.unify(
                            state,
                            crate::checker::Expected(p),
                            crate::checker::Actual(a),
                            span,
                        )?;
                    }
                    self.unify(
                        state,
                        crate::checker::Expected(&inst_ret),
                        crate::checker::Actual(&ret_ty),
                        span,
                    )?;
                    // The instance is stored where it is installed — the
                    // write module, the caller's under an imported recheck
                    // (`monomorphisation.md` §3.7 fact 1; Principle 24).
                    let resolution = ResolvedCall::SigDispatch {
                        target: cranelisp_types::CallableTarget::Binding(FQSymbol {
                            module: state.write_module().clone(),
                            symbol: Symbol::from(instance.as_ref()),
                        }),
                    };
                    self.record_dispatch_target(state, span, &resolution);
                    state
                        .method_resolutions
                        .resolved_calls
                        .insert(span, resolution);
                    for (arg, arg_ty) in args.iter().zip(arg_types.iter()) {
                        self.record_expr_type(state, arg.span(), self.apply_subst(state, arg_ty));
                    }
                    // The callee (the overloaded base `Var`) is typed to the
                    // instance's concrete signature — the mono codegen view
                    // (`from_expr`, hard-error) requires every node concrete, and an
                    // overloaded base otherwise carries the polymorphic union type.
                    self.record_expr_type(
                        state,
                        callee.span(),
                        Type::Fn(inst_params.clone(), Box::new(inst_ret.clone())),
                    );
                    self.record_expr_type(state, span, self.apply_subst(state, &ret_ty));
                    return Ok(ret_ty);
                }
            }

            // §5.1.2 self-call tag: a call to overloaded base `name` from inside
            // one of `name`'s OWN clause bodies (the current defn is `name` or a
            // `name__vN` clause) is a monomorphic-recursion sibling self-call — the
            // drain unifies it (back-flow), not monomorphises it.
            let is_self_call = state
                .body_frame
                .recursion
                .as_ref()
                .map(|d| {
                    let d = d.name.as_ref();
                    d == name.as_ref() || d.starts_with(&format!("{}__v", name))
                })
                .unwrap_or(false);
            // Under a resolution-scope switch (a default body inferred in its
            // trait's home) the overload is owned by that home, while the
            // cluster's drain runs later in the writer's module (defect 1074).
            // Record the owner now; outside a switch the drain's module is it.
            if state.current_module != *state.write_module() {
                let owner = FQSymbol {
                    module: state.current_module.clone(),
                    symbol: Symbol::from(name.as_ref().rsplit('/').next().unwrap_or(name.as_ref())),
                };
                state.overload_homes.entry(name.clone()).or_insert(owner);
            }
            state
                .pending_overload_resolutions
                .push(crate::checker::PendingOverload {
                    span,
                    base_name: name.clone(),
                    arg_types: arg_types.clone(),
                    result: ret_ty.clone(),
                    is_self_call,
                    callee_span: callee.span(),
                    typed: false,
                });
            // Record arg types in expr_types for each arg
            for (arg, arg_ty) in args.iter().zip(arg_types.iter()) {
                self.record_expr_type(state, arg.span(), self.apply_subst(state, arg_ty));
            }
            self.record_expr_type(state, span, ret_ty.clone());
            return Ok(ret_ty);
        }

        // In a default's reading each argument meets its parameter alone, so a
        // held type drops only what that parameter requires (traits §2).
        let applied_fn = Type::Fn(arg_types.clone(), Box::new(ret_ty.clone()));
        let read_callee = match &callee_ty {
            Type::Fn(..) => callee_ty.clone(),
            _ => self.apply_subst(state, &callee_ty),
        };
        let read_alone = state.reading.is_some()
            && matches!(&read_callee, Type::Fn(params, _) if params.len() == arg_types.len());
        let unify_result = if read_alone {
            let Type::Fn(params, result) = &read_callee else {
                unreachable!("invariant: checked above")
            };
            for (param, arg) in params.iter().zip(&arg_types) {
                self.unify_required(state, param, arg, span, crate::traits::Unknown::Required)?;
            }
            self.unify(
                state,
                crate::checker::Expected(result),
                crate::checker::Actual(&ret_ty),
                span,
            )
        } else {
            // Unify callee with Fn(arg_types, ret_ty).
            // On failure, try auto-curry: callee may have more params than provided args.
            self.unify(
                state,
                crate::checker::Expected(&callee_ty),
                crate::checker::Actual(&applied_fn),
                span,
            )
        };

        if let Err(ref _e) = unify_result {
            if let Some(ty) = self.try_auto_curry(state, callee, &callee_ty, &arg_types, span)? {
                // Auto-curry succeeded. If the callee is a trait method or builtin,
                // resolve it now so the wrapper function can call the concrete
                // implementation (e.g., "+" → "add-i64" for Int).
                // §11.8.8 (Important-1) — the auto-curry filler is the untested
                // SIBLING of the post-unify resolver below: it too keyed the raw
                // AST name, so a shadowing local passed as a curried HOF value
                // (`(let [+ (fn [a b] 0)] (map + xs))`) would fill in the
                // trait/primitive carrier over the local closure. Gate on the same
                // Ruling-5 carrier discriminator + `normalized_callee` (Minor-1).
                if let Some(name) = normalized_callee.as_ref()
                    && callee_is_carrier(state)
                {
                    let resolution = match self.try_resolve_callee_trait_method(
                        state,
                        named_callee,
                        name,
                        &callee_ty,
                        span,
                    )? {
                        Some(dispatch) => Some(dispatch),
                        None => self
                            .resolve_builtin(state, name.as_ref(), span)
                            .map(crate::program::PendingDispatch::builtin),
                    };
                    if let Some(dispatch) = resolution {
                        let settled = self.settle_dispatch(
                            state,
                            crate::program::DispatchUse {
                                site: span,
                                reference: callee.span(),
                                callee_type: &callee_ty,
                            },
                            dispatch,
                        )?;
                        // Attach to the last pending_auto_curry entry (the one
                        // just pushed by try_auto_curry).
                        if let Some(entry) = state.pending_auto_curry.last_mut() {
                            entry.5 = Some(settled);
                        }
                    }
                }
                return Ok(ty);
            }
            // Not auto-curryable — propagate original error.
            unify_result?;
        }

        // Resolve the call: trait method, builtin primitive, or user function.
        // §11.8.8 (W3-review Important-1) — key on the CARRIER identity, NOT the
        // raw AST name: a `let`/`fn`/param binding that SHADOWS a trait method or
        // primitive (`(let [+ (fn [a b] 0)] (+ 1 2))`) MUST call the local closure
        // (returns 0), never the global `Num.+` dispatch (mis-dispatch → 3, spec
        // §4.6 violation). `resolves_to_carrier_identity` is the shared Ruling-5
        // discriminator (checker.rs, the same gate the value-position + overload
        // paths consult); a shadowed name skips resolution and rides its own local
        // scheme (indirect call, no dispatch carrier). Minor-1: read
        // `normalized_callee` so a self-qualified spelling (`(user/+ …)` inside
        // module `user`) folds to the bare carrier identity like `infer_var`.
        if let Some(name) = normalized_callee.as_ref()
            && callee_is_carrier(state)
        {
            // Trait method resolution (Ring 2): operators like +, -, =, <;
            // else a named primitive (Ring 0-3): add-i64, str-concat,
            // macros/sconcat, quote-sexp, etc.
            let dispatch = match self.try_resolve_callee_trait_method(
                state,
                named_callee,
                name,
                &callee_ty,
                span,
            )? {
                Some(dispatch) => Some(dispatch),
                None => self
                    .resolve_builtin(state, name.as_ref(), span)
                    .map(crate::program::PendingDispatch::builtin),
            };
            if let Some(dispatch) = dispatch {
                let resolution = self.settle_dispatch(
                    state,
                    crate::program::DispatchUse {
                        site: span,
                        reference: callee.span(),
                        callee_type: &callee_ty,
                    },
                    dispatch,
                )?;
                state
                    .method_resolutions
                    .resolved_calls
                    .insert(span, resolution);
            }
        }

        let resolved = self.apply_subst(state, &ret_ty);
        self.record_expr_type(state, span, resolved.clone());
        Ok(resolved)
    }

    /// Try auto-curry: if the callee has more params than supplied args,
    /// unify applied args with the first N params and return the curried
    /// return type `(Fn [remaining_params...] ret)`.
    ///
    /// Returns `Some(curry_type)` on success, `None` if not applicable.
    /// The caller should propagate the original unification error when None.
    fn try_auto_curry(
        &self,
        state: &mut CheckState,
        callee: &Expr,
        callee_ty: &Type,
        arg_types: &[Type],
        span: Span,
    ) -> Result<Option<Type>, CranelispError> {
        // Auto-curry requires at least one applied arg (zero args = bare ref, not curry).
        if arg_types.is_empty() {
            return Ok(None);
        }

        // Resolve the callee type through substitution to get concrete Fn type.
        // A default's reading keeps the callee's own variables: what a
        // dropped pair makes unknown is one of them, and it stays unknown in
        // the partial application's type (traits §2, "One reading").
        let resolved_callee = match callee_ty {
            Type::Fn(..) if state.reading.is_some() => callee_ty.clone(),
            _ => self.apply_subst(state, callee_ty),
        };
        let (params, ret) = match &resolved_callee {
            Type::Fn(params, ret) if arg_types.len() < params.len() => (params, ret),
            _ => return Ok(None),
        };

        // Auto-curry requires a named callee (Expr::Var) so the backend can
        // emit the AutoCurry resolution. Non-Var callees (lambdas, complex
        // expressions) would silently produce no resolution, causing miscompilation.
        // Reject them with a clear error — the user can bind to a variable first.
        let callee_name = match callee {
            Expr::Var { name, .. } => {
                // ADT constructors do NOT auto-curry: an under-applied
                // constructor is an arity error (spec §5.2.7). With the S79
                // product-ctor dual facet a single-ctor product is an ordinary
                // got-slotted ctor `Def` whose function-type scheme is curry-
                // shaped, so it would otherwise fall through to the generic
                // curry path here; reject it with a clear arity diagnostic.
                // A probe: its gap and a rejected dotted parent are dropped;
                // value position reports the callee itself.
                if let Some(entry) = self.callee_constructor_probe(state, callee, name, span)
                    && let Some(callable) = entry.callable()
                    && let CallableOrigin::Ctor { field_count, .. } = &callable.origin
                {
                    return Err(CranelispError::TypeError {
                        message: format!(
                            "constructor {name} expects {field_count} argument{} but got {}",
                            if *field_count == 1 { "" } else { "s" },
                            arg_types.len(),
                        ),
                        location: ErrorLocation::from_span(span),
                    });
                }
                name.clone()
            }
            _ => {
                return Err(CranelispError::TypeError {
                    message: "auto-curry requires a named function; bind this expression to a variable first".to_string(),
                    location: ErrorLocation::from_span(span),
                });
            }
        };

        // Each applied argument is a requirement on a value, as in a call
        // with every argument.
        for (arg_ty, param_ty) in arg_types.iter().zip(params.iter()) {
            self.unify_required(
                state,
                param_ty,
                arg_ty,
                span,
                crate::traits::Unknown::Required,
            )?;
        }

        // Build curry return type from remaining params.
        let remaining: Vec<Type> = params[arg_types.len()..].to_vec();
        let curry_ret = Type::Fn(remaining, ret.clone());

        // Record auto-curry resolution for the backend.
        // The trait_resolution (6th element) starts as None; it is filled in
        // by infer_apply after try_auto_curry returns (if types are concrete),
        // or by resolve_auto_curry when draining (if types get pinned later).
        // Capture the callee `Var` span so the drain (`resolve_auto_curry`) can
        // transport its already-recorded storage carrier for a plain-fn curry
        // (S110 W0.1b, §1.1.1). `callee` is a `Var` here (the `callee_name`
        // match above errors on any non-`Var` callee).
        let callee_var_span = match callee {
            Expr::Var { span, .. } => Some(*span),
            _ => None,
        };
        state.pending_auto_curry.push((
            span,
            callee_name,
            arg_types.len(),
            params.len(),
            callee_ty.clone(),
            None,
            callee_var_span,
        ));

        let ty = self.apply_subst(state, &curry_ret);
        self.record_expr_type(state, span, ty.clone());
        if state.reading.is_some() {
            return Ok(Some(curry_ret));
        }
        Ok(Some(ty))
    }

    /// Resolve a name to its JIT-level primitive name, if it is a primitive.
    ///
    /// Handles both unqualified names (looked up in current module) and
    /// qualified names like `macros/sconcat` (split on `/`, looked up in
    /// the target module directly). Returns the bare JIT name (not qualified)
    /// for `ResolvedCall::BuiltinFn`.
    ///
    /// This is needed because the quasiquote expander emits `macros/sconcat`
    /// calls with the module prefix.
    pub(crate) fn resolve_builtin(
        &self,
        state: &CheckState,
        name: &str,
        span: Span,
    ) -> Option<crate::checker::ResolvedBuiltin> {
        let resolved = self.scope_resolve(state, name, span).ok()?;
        resolved
            .entry
            .callable()
            .is_some_and(|callable| matches!(callable.origin, CallableOrigin::RustPrimitive))
            .then(|| {
                let storage_fq = resolved.canonical;
                crate::checker::ResolvedBuiltin {
                    jit_name: storage_fq.symbol.clone(),
                    storage_fq,
                }
            })
    }

    /// The trait-method uses in `body` that have no resolution: each saturated
    /// call whose callee reference names a trait's method, and each such
    /// reference used as a value (spec §7.6). A partial call is queued as a
    /// pending curry, not here.
    ///
    /// A reference is judged by the verdict inference recorded for it, so a
    /// local that shadows a method is no use of the trait (spec §4.6; the
    /// carrier is the identity, Principle 24).
    pub(crate) fn unresolved_trait_uses(
        &self,
        state: &CheckState,
        body: &Expr,
    ) -> Vec<crate::checker::WaitingTraitUse> {
        let found = references_with_sites(body);
        let partial: std::collections::HashSet<Span> = state
            .pending_auto_curry
            .iter()
            .chain(&state.deferred_auto_curry)
            .map(|curry| curry.0)
            .collect();
        found
            .into_iter()
            .filter(|(name, site, reference)| {
                !state.method_resolutions.resolved_calls.contains_key(site)
                    && !partial.contains(site)
                    && match state.method_resolutions.var_refs.get(reference) {
                        Some(VarRef::Global(named)) => self.fq_is_trait_method_decl(named),
                        Some(VarRef::Local { .. }) => false,
                        None => self.is_trait_method_with_state(state, name),
                    }
            })
            .map(|(name, site, reference)| crate::checker::WaitingTraitUse {
                name,
                site,
                reference,
            })
            .collect()
    }

    /// Retry each waiting trait-method use once at its reference's current
    /// type, and settle those whose implementation is now known. Returns the
    /// uses that still wait. A type with no implementation is a located
    /// error.
    pub(crate) fn retry_trait_uses(
        &self,
        state: &mut CheckState,
        uses: Vec<crate::checker::WaitingTraitUse>,
    ) -> Result<Vec<crate::checker::WaitingTraitUse>, CranelispError> {
        let mut waiting = Vec::new();
        for use_ in uses {
            let used = self.reference_type(state, use_.reference)?;
            let used = self.apply_subst(state, &used);
            let dispatch = self.try_resolve_trait_method_from_carrier(
                state,
                &use_.name,
                use_.reference,
                &used,
                use_.site,
            )?;
            let Some(dispatch) = dispatch else {
                waiting.push(use_);
                continue;
            };
            let resolution = state.rigid_where_written(use_.reference, |state| {
                self.settle_dispatch(
                    state,
                    crate::program::DispatchUse {
                        site: use_.site,
                        reference: use_.reference,
                        callee_type: &used,
                    },
                    dispatch,
                )
            })?;
            state
                .method_resolutions
                .resolved_calls
                .insert(use_.site, resolution);
        }
        Ok(waiting)
    }

    /// The type recorded for the reference at `span`: inference records one
    /// for every reference it checks.
    fn reference_type(&self, state: &CheckState, span: Span) -> Result<Type, CranelispError> {
        state
            .expr_types
            .get(&span)
            .cloned()
            .ok_or_else(|| CranelispError::TypeError {
                message: "internal: a dispatched reference has no recorded type".to_string(),
                location: ErrorLocation::from_span(span),
            })
    }

    /// Resolve a trait method from the already-recorded Var carrier.
    ///
    /// Candidate selection may have replaced a contested written spelling with
    /// one canonical declaration after the expression was first inferred.  The
    /// post-inference settlement passes must therefore consume that canonical
    /// identity, rather than repeat lookup by the raw AST name and potentially
    /// select a different declaration.  Absence is retained only for legacy
    /// unit seams that invoke these passes without first inferring the Var.
    pub(crate) fn try_resolve_trait_method_from_carrier(
        &self,
        state: &mut CheckState,
        written_name: &Symbol,
        var_span: Span,
        callee_type: &Type,
        call_span: Span,
    ) -> Result<Option<crate::program::PendingDispatch>, CranelispError> {
        match state.method_resolutions.var_refs.get(&var_span).cloned() {
            Some(VarRef::Global(selected)) => {
                let is_trait_method = self
                    .probe_module_entry_owned(&selected.module, selected.symbol.as_ref())
                    .is_some_and(|binding| matches!(binding.declaration, Decl::TraitMethod(_)));
                if is_trait_method {
                    self.try_resolve_selected_trait_method(state, &selected, callee_type, call_span)
                } else {
                    Ok(None)
                }
            }
            Some(VarRef::Local { .. }) => Ok(None),
            None if self.is_trait_method_with_state(state, written_name) => {
                self.try_resolve_trait_method(state, written_name, callee_type, call_span)
            }
            None => Ok(None),
        }
    }

    fn infer_match(
        &self,
        state: &mut CheckState,
        scrutinee: &Expr,
        arms: &[MatchArm],
        span: Span,
    ) -> Result<Type, CranelispError> {
        if arms.is_empty() {
            return Err(CranelispError::TypeError {
                message: "match expression must have at least one arm".into(),
                location: ErrorLocation::from_span(span),
            });
        }

        let scrutinee_ty = self.infer_expr(state, scrutinee)?;
        let result_ty = self.fresh_var();

        let mut covered_ctor_spans: Vec<Span> = Vec::new();
        let mut has_wildcard = false;

        for arm in arms {
            // Binder provenance: the match-arm node span every var-pattern
            // binder in this arm shares (S114 `VarRef::Local`).
            self.push_scope(state, arm.span);

            match &arm.pattern {
                Pattern::Constructor {
                    name,
                    bindings,
                    span: pat_span,
                } => {
                    // SymbolRef carries as-written qualification; for now
                    // pass the inner Symbol (qualified module prefix folds
                    // into the name string for string-based lookups below).
                    let ctor_sym = if let Some(module) = &name.module {
                        Symbol::from(format!("{}/{}", module, name.name).as_str())
                    } else {
                        name.name.clone()
                    };
                    self.check_constructor_pattern(
                        state,
                        &ctor_sym,
                        &name.scope,
                        bindings,
                        &scrutinee_ty,
                        *pat_span,
                    )?;
                    covered_ctor_spans.push(*pat_span);
                }
                Pattern::Wildcard { .. } => {
                    has_wildcard = true;
                }
                Pattern::Var { name, .. } => {
                    has_wildcard = true;
                    self.bind_local(
                        state,
                        name.clone(),
                        mono(self.apply_subst(state, &scrutinee_ty)),
                    );
                }
            }

            let arm_ty = self.infer_expr(state, &arm.body)?;
            self.unify(
                state,
                crate::checker::Expected(&result_ty),
                crate::checker::Actual(&arm_ty),
                arm.span,
            )?;

            self.pop_scope(state);
        }

        // Arm bodies have now constrained the provisional scrutinee/binder
        // anchors. Select and replay contested constructors before
        // exhaustiveness consumes their canonical identities.
        self.settle_pending_candidates(
            state,
            crate::candidate_selection::CandidateRound::Provisional,
            true,
        )?;

        // Check exhaustiveness for concrete ADT scrutinees.
        let resolved_scrutinee = self.apply_subst(state, &scrutinee_ty);
        if let Type::ADT(fqtn, _) = &resolved_scrutinee {
            let covered_ctors = covered_ctor_spans
                .iter()
                .filter_map(|pattern_span| {
                    let selected = state.method_resolutions.pattern_ctors.get(pattern_span)?;
                    let binding =
                        self.probe_module_entry_owned(&selected.module, selected.symbol.as_ref())?;
                    let callable = binding.callable()?;
                    let CallableOrigin::Ctor { type_name, tag, .. } = &callable.origin else {
                        return None;
                    };
                    if type_name != fqtn {
                        return None;
                    }
                    self.type_def_by_identity(fqtn)
                        .and_then(|info| info.constructors.get(*tag).cloned())
                })
                .collect::<Vec<_>>();
            self.check_exhaustiveness_in_module(fqtn, &covered_ctors, has_wildcard, span)?;
        }

        let resolved = self.apply_subst(state, &result_ty);
        self.record_expr_type(state, span, resolved.clone());
        Ok(resolved)
    }

    /// Check a constructor pattern against the scrutinee type.
    ///
    /// For nullary constructors, validates no bindings and unifies with ADT type.
    /// For data constructors, instantiates the polymorphic constructor scheme,
    /// unifies the result type with the scrutinee, and binds pattern variables
    /// to the instantiated field types.
    fn check_constructor_pattern(
        &self,
        state: &mut CheckState,
        name: &Symbol,
        scope: &cranelisp_types::ReferenceScope,
        bindings: &[Symbol],
        scrutinee_ty: &Type,
        span: Span,
    ) -> Result<(), CranelispError> {
        // Trigger 3 (S70): populate `MethodResolutions.pattern_ctors` keyed
        // by `pat_span` (FQ-typed sidecar; the bare `Symbol` must not slip into
        // backend codegen). The pattern ctor name may be **dotted** (`Maybe.Some`,
        // S109), **bare** (`SCons`, current-module + prelude fallback), or
        // **module-qualified** (`macros/SCons`, FQ, load-bearing for every
        // quasiquote macro). `resolve_constructor_entry` dispatches all three.
        //
        // A refusal is located at the pattern, as value position locates one
        // at its `Var` (typecheck §3.9). A pattern a macro template wrote is
        // read at its module (§3.10).
        let (entry, qualified_gap) = self
            .pattern_constructor_entry(state, scope, name.as_ref(), span)
            .map_err(|error| located(error, span))?;
        if let Some(entry) = entry
            && let Some(callable) = entry.callable()
            && let CallableOrigin::Ctor { type_name, tag, .. } = &callable.origin
        {
            let (fq_sym, instantiated) = self.instantiate_ctor(state, type_name, *tag, span)?;
            state.method_resolutions.pattern_ctors.insert(span, fq_sym);
            return self.unify_pattern_with_scrutinee(
                state,
                name,
                bindings,
                &instantiated,
                scrutinee_ty,
                span,
            );
        }

        // **Scrutinee-directed disambiguation (spec §6.2.1; arch
        // `dotted-ctor-canonical-keys.md` §7).** A BARE ctor name that did NOT
        // resolve to a single constructor above either has several candidates or
        // is absent from local scope (an imported type whose ctors were not
        // brought in). Resolve it against the
        // scrutinee's type when that type is a DETERMINED ADT: probe the canonical
        // `member_key(scrutinee_type, bare)` in the scrutinee type's home module
        // and accept iff the terminal is a ctor of that exact type. The
        // determination depends only on the scrutinee's type at this point
        // (front-to-back, no arm-order sensitivity).
        if !name.as_ref().contains('.') && !name.as_ref().contains('/') {
            let scrut = self.apply_subst(state, scrutinee_ty);
            if let Type::ADT(fqtn, _) = &scrut
                && let Some(entry) =
                    self.scrutinee_constructor(state, scope, fqtn, name.as_ref(), span)
                && let Some(callable) = entry.callable()
                && let CallableOrigin::Ctor { type_name, tag, .. } = &callable.origin
            {
                let (fq_sym, instantiated) = self.instantiate_ctor(state, type_name, *tag, span)?;
                state.method_resolutions.pattern_ctors.insert(span, fq_sym);
                return self.unify_pattern_with_scrutinee(
                    state,
                    name,
                    bindings,
                    &instantiated,
                    scrutinee_ty,
                    span,
                );
            }

            let constructor_candidates = self
                .scope_resolve_candidates_at(state, scope, name.as_ref(), span)
                .unwrap_or_default()
                .into_iter()
                .filter(|candidate| {
                    candidate.entry.callable().is_some_and(|callable| {
                        matches!(callable.origin, CallableOrigin::Ctor { .. })
                    })
                })
                .map(|candidate| candidate.canonical)
                .collect::<Vec<_>>();
            if !constructor_candidates.is_empty() {
                self.collect_pending_pattern_use(
                    state,
                    name.clone(),
                    span,
                    scrutinee_ty.clone(),
                    bindings,
                    constructor_candidates,
                );
                self.settle_pending_pattern_uses(state, false)?;
                return Ok(());
            }

            // The scrutinee did not disambiguate. A bare name that still has
            // several candidates is then a compile-time error listing the
            // canonical alternatives (spec §6.2.1). The approved target derives
            // this list from the surviving candidates
            // (`design/typecheck/use-site-candidate-selection.md` §9); this
            // branch still reconstructs it from the table
            // (`design/typecheck/dotted-ctor-registration.md` §8).
            if self
                .scope_resolve_candidates_at(state, scope, name.as_ref(), span)
                .is_ok_and(|candidates| candidates.len() > 1)
            {
                let owners = self.reconstruct_accessor_alternatives(state, name.as_ref());
                let hint = if owners.is_empty() {
                    String::new()
                } else {
                    let alts: Vec<String> = owners
                        .iter()
                        .map(|t| {
                            cranelisp_types::member_key(&t.name, name.as_ref())
                                .as_ref()
                                .to_string()
                        })
                        .collect();
                    format!(" — use a qualified constructor ({})", alts.join(" or "))
                };
                return Err(CranelispError::TypeError {
                    message: format!("ambiguous constructor '{name}' in pattern{hint}"),
                    location: ErrorLocation::from_span(span),
                });
            }
        }

        // In a default's reading a bare constructor reached only through the
        // type of a held scrutinee settles to none: the implementing type
        // would choose it, so its fields are unknown (traits §2, "A
        // constructor reached only through the type of `self`").
        if !name.as_ref().contains('/')
            && let Type::Var(scrutinee) = self.apply_subst(state, scrutinee_ty)
            && state
                .reading
                .as_ref()
                .is_some_and(|reading| reading.holds(scrutinee))
        {
            for binding in bindings {
                let (unknown, id) = self.fresh_var_id();
                state.abstract_vars.insert(id);
                if let Some(reading) = state.reading.as_mut() {
                    reading
                        .unknown
                        .insert(id, crate::traits::Unknown::PartOfImplementingType);
                }
                self.bind_local(state, binding.clone(), mono(unknown));
            }
            return Ok(());
        }

        // The name does not resolve to a constructor `Def`. A qualified miss
        // has no scrutinee-directed fallback, so it is the form's failure and
        // its walk's gap is recorded here, as `infer_var` records the value
        // twin's (`design/typecheck/typecheck.md` §3.5, §7.3.1).
        if name.as_ref().contains('/') {
            state.pending_gap = qualified_gap;
        }
        Err(CranelispError::TypeError {
            message: format!("unknown constructor in pattern: {name}"),
            location: ErrorLocation::from_span(span),
        })
    }

    /// The constructor `bare` of the ADT `fqtn`, found through the scrutinee's
    /// type (spec §6.2.1): only when that type is itself in scope by its own
    /// name, so a constructor of a type that is not in scope stays unresolved
    /// (e.g. `Trace`'s `TraceCall` is not auto-imported, spec §11.2; the
    /// "resolvable ADT head" gate of design §7).
    fn scrutinee_constructor(
        &self,
        state: &CheckState,
        scope: &cranelisp_types::ReferenceScope,
        fqtn: &cranelisp_types::FQTypeName,
        bare: &str,
        span: Span,
    ) -> Option<Binding<C>> {
        let in_scope = self
            .scope_resolve_at(state, scope, fqtn.name.as_ref(), span)
            .ok()
            .and_then(|r| crate::checker::type_def_view_of(&r.entry).map(|td| &td.name == fqtn))
            .unwrap_or(false);
        if !in_scope {
            return None;
        }
        let key = cranelisp_types::member_key(&fqtn.name, bare);
        let entry = self.probe_module_entry_owned(&fqtn.module, key.as_ref())?;
        let is_its_constructor = entry.callable().is_some_and(|callable| {
            matches!(&callable.origin, CallableOrigin::Ctor { type_name, .. } if type_name == fqtn)
        });
        is_its_constructor.then_some(entry)
    }

    /// The entry a pattern's constructor reference resolves to alone, read
    /// at its scope, and the load gap of a qualified miss (typecheck §3.10).
    fn pattern_constructor_entry(
        &self,
        state: &CheckState,
        scope: &cranelisp_types::ReferenceScope,
        name: &str,
        span: Span,
    ) -> Result<
        (Option<Binding<C>>, Option<cranelisp_types::ResolutionGap>),
        cranelisp_types::ResolveError,
    > {
        let cranelisp_types::ReferenceScope::Module(referring) = scope else {
            return self.resolve_constructor_entry(state, name, span);
        };
        let entry = self.scoped_constructor(state, referring, name, span)?;
        let gap = match entry {
            Some(_) => None,
            None => self
                .resolve_qualified_walk(state, scope, name, |_| None::<()>)
                .ok()
                .flatten()
                .and_then(|(_, gap)| gap),
        };
        Ok((entry, gap))
    }

    /// The one constructor `name` names when read at `referring`'s top level,
    /// each answer admitted from the module being checked (typecheck §3.10).
    /// A dotted name goes through its parent, read at `referring`.
    fn scoped_constructor(
        &self,
        state: &CheckState,
        referring: &cranelisp_types::ModuleFullPath,
        name: &str,
        span: Span,
    ) -> Result<Option<Binding<C>>, cranelisp_types::ResolveError> {
        if let Some(dotted) = crate::checker::DottedMember::parse(name) {
            let scope = cranelisp_types::ReferenceScope::Module(referring.clone());
            return Ok(self
                .dotted_member_identity(state, &scope, dotted, span)?
                .map(|(_, entry)| entry));
        }
        let mut constructors =
            match self.scope_resolve_candidates_from(state, referring, name, span) {
                Ok(candidates) => candidates,
                Err(
                    error @ (cranelisp_types::ResolveError::PrivateInaccessible { .. }
                    | cranelisp_types::ResolveError::PrivateSubmodule { .. }
                    | cranelisp_types::ResolveError::NoParentModule { .. }
                    | cranelisp_types::ResolveError::Ambiguous { .. }),
                ) => return Err(error),
                Err(_) => Vec::new(),
            }
            .into_iter()
            .filter(|resolved| {
                resolved
                    .entry
                    .callable()
                    .is_some_and(|callable| matches!(callable.origin, CallableOrigin::Ctor { .. }))
            })
            .collect::<Vec<_>>();
        Ok((constructors.len() == 1).then(|| constructors.remove(0).entry))
    }

    /// Classify a pattern's constructor reference before its scrutinee is
    /// typed, by `check_constructor_pattern`'s rules (spec §6.2.1), read at
    /// its scope: a dotted or qualified name resolves alone, and a qualified
    /// miss may be a load gap; a bare name is defined when it resolves to a
    /// constructor, has constructor candidates, or names a constructor of
    /// some type in scope, which a scrutinee of that type would select. A
    /// refusal is not undefined: inference reports it where it meets it.
    pub(crate) fn classify_pattern_constructor(
        &self,
        state: &CheckState,
        scope: &cranelisp_types::ReferenceScope,
        name: &str,
        span: Span,
    ) -> PatternConstructor {
        let is_constructor = |entry: &Binding<C>| {
            entry
                .callable()
                .is_some_and(|callable| matches!(callable.origin, CallableOrigin::Ctor { .. }))
        };
        let gap = match self.pattern_constructor_entry(state, scope, name, span) {
            Err(_) => return PatternConstructor::Defined,
            Ok((Some(entry), _)) if is_constructor(&entry) => return PatternConstructor::Defined,
            Ok((_, gap)) => gap,
        };
        if name.contains('/') || name.contains('.') {
            return match gap {
                Some(gap) if name.contains('/') => PatternConstructor::Gap(gap),
                _ => PatternConstructor::Undefined,
            };
        }
        let has_candidates = self
            .scope_resolve_candidates_at(state, scope, name, span)
            .unwrap_or_default()
            .iter()
            .any(|candidate| is_constructor(&candidate.entry));
        let reading_module = match scope {
            cranelisp_types::ReferenceScope::Module(referring) => referring,
            cranelisp_types::ReferenceScope::Enclosing => &state.current_module,
        };
        let mut spellings = self.spellings_in_module(reading_module);
        if let Some(prelude) = self.prelude_fallback_target(reading_module) {
            spellings.extend(self.spellings_in_module(&prelude));
        }
        let through_a_type_in_scope = || {
            spellings.iter().any(|spelling| {
                self.scope_resolve_at(state, scope, spelling.as_ref(), span)
                    .ok()
                    .and_then(|r| {
                        crate::checker::type_def_view_of(&r.entry).map(|td| td.name.clone())
                    })
                    .is_some_and(|fqtn| {
                        self.scrutinee_constructor(state, scope, &fqtn, name, span)
                            .is_some()
                    })
            })
        };
        if has_candidates || through_a_type_in_scope() {
            PatternConstructor::Defined
        } else {
            PatternConstructor::Undefined
        }
    }

    /// Unify an instantiated constructor type with the scrutinee and bind variables.
    fn unify_pattern_with_scrutinee(
        &self,
        state: &mut CheckState,
        name: &Symbol,
        bindings: &[Symbol],
        instantiated: &Type,
        scrutinee_ty: &Type,
        span: Span,
    ) -> Result<(), CranelispError> {
        match instantiated {
            // Nullary constructor: type is just the ADT type
            Type::ADT(..) => {
                if !bindings.is_empty() {
                    return Err(CranelispError::TypeError {
                        message: format!(
                            "constructor {name} takes no arguments, got {}",
                            bindings.len()
                        ),
                        location: ErrorLocation::from_span(span),
                    });
                }
                self.unify_owning(
                    state,
                    crate::checker::Expected(scrutinee_ty),
                    crate::checker::Actual(instantiated),
                    instantiated,
                    span,
                    crate::traits::Unknown::PartOfImplementingType,
                )
            }

            // Data constructor: type is Fn([field_types], adt_type)
            Type::Fn(field_types, ret_type) => self.bind_data_ctor_pattern(
                state,
                name,
                bindings,
                field_types,
                ret_type,
                scrutinee_ty,
                span,
            ),

            _ => Err(CranelispError::TypeError {
                message: format!(
                    "constructor {name} has unexpected type: {}",
                    crate::message_types::message_types([instantiated])[0]
                ),
                location: ErrorLocation::from_span(span),
            }),
        }
    }

    /// Bind pattern variables for a data constructor with fields.
    #[allow(clippy::too_many_arguments)]
    fn bind_data_ctor_pattern(
        &self,
        state: &mut CheckState,
        name: &Symbol,
        bindings: &[Symbol],
        field_types: &[Type],
        ret_type: &Type,
        scrutinee_ty: &Type,
        span: Span,
    ) -> Result<(), CranelispError> {
        if bindings.len() != field_types.len() {
            return Err(CranelispError::TypeError {
                message: format!(
                    "constructor {name} expects {} field(s), got {} binding(s)",
                    field_types.len(),
                    bindings.len()
                ),
                location: ErrorLocation::from_span(span),
            });
        }

        // Unify the constructor's result type with the scrutinee: the
        // scrutinee is the requirement every arm's pattern conforms to
        // (`inference.md` §2.1).
        self.unify_owning(
            state,
            crate::checker::Expected(scrutinee_ty),
            crate::checker::Actual(ret_type),
            ret_type,
            span,
            crate::traits::Unknown::PartOfImplementingType,
        )?;

        // Bind each pattern variable to the resolved field type
        for (binding_name, field_ty) in bindings.iter().zip(field_types.iter()) {
            let resolved = self.apply_subst(state, field_ty);
            self.bind_local(state, binding_name.clone(), mono(resolved));
        }

        Ok(())
    }

    fn infer_vec_lit(
        &self,
        state: &mut CheckState,
        elements: &[Expr],
        span: Span,
    ) -> Result<Type, CranelispError> {
        let elem_type = if elements.is_empty() {
            // Empty vec: polymorphic (Vec fresh_var)
            self.fresh_var()
        } else {
            // Non-empty vec: infer first element, unify all others with it
            let first_ty = self.infer_expr(state, &elements[0])?;
            for elem in &elements[1..] {
                let elem_ty = self.infer_expr(state, elem)?;
                self.unify(
                    state,
                    crate::checker::Expected(&first_ty),
                    crate::checker::Actual(&elem_ty),
                    elem.span(),
                )?;
            }
            self.apply_subst(state, &first_ty)
        };

        let vec_type = Type::ADT(
            cranelisp_types::FQTypeName::new(
                cranelisp_types::ModuleFullPath::from("primitives"),
                cranelisp_types::TypeName::from("Vec"),
            ),
            vec![elem_type],
        );
        self.record_expr_type(state, span, vec_type.clone());
        Ok(vec_type)
    }

    /// The body expression is inferred normally (for side effects on the type
    /// environment, e.g. unification constraints), but the result type is
    /// always `Trace` regardless of the body's type.
    ///
    /// See spec §3.2.4 (Trace typing rule) and §4.12.1.
    fn infer_trace(
        &self,
        state: &mut CheckState,
        body: &Expr,
        span: Span,
    ) -> Result<Type, CranelispError> {
        // Infer the body — we don't use its type, but inference must run
        // to propagate constraints and detect errors within the body.
        let _body_ty = self.infer_expr(state, body)?;

        let trace_type = Type::ADT(
            cranelisp_types::FQTypeName::new(
                cranelisp_types::ModuleFullPath::from("primitives"),
                cranelisp_types::TypeName::from("Trace"),
            ),
            vec![],
        );
        self.record_expr_type(state, span, trace_type.clone());
        Ok(trace_type)
    }

    /// Infer the type of an annotated expression `(:T e)` per spec §3.5.
    /// Resolves the type expression `T`, infers the body's type, unifies the two,
    /// and records the resolved type at `span`.
    fn infer_annotate(
        &self,
        state: &mut CheckState,
        annotation: &TypeExpr,
        expr: &Expr,
        span: Span,
    ) -> Result<Type, CranelispError> {
        // A value annotation `:T form` (body/"return"/value position, §3.9/§4.9)
        // resolves against the definition's SHARED written-var scope (spec §3.3
        // co-reference): a body `:a` CO-REFERS to the param's `a` (FV-6), never a
        // fresh per-`Annotate` shadow. Three W6.3 cases (spec §3.3.1/§3.3.3):
        let mut var_map = state
            .body_frame
            .written_var_scope
            .take()
            .unwrap_or_default();
        // A bound type variable inside the annotation is checked (traits
        // §3.3.4): it stands as its bare variable, and its bound is judged
        // after unification without joining `ActiveConstraints`.
        let written_bounds = std::cell::RefCell::new(Vec::new());
        let module = state.current_module.clone();
        match self.resolve_annotation_type_expr_with_bounds(
            annotation,
            &mut var_map,
            &module,
            crate::resolve::BoundPolicy::Admitted(&written_bounds),
            span,
        ) {
            // (1) The annotation is a bare type VARIABLE or a concrete TYPE. It
            // is a FLEXIBLE annotation — the annotated value's type unifies with
            // `ann_type` (W6.3 removes the W6.2 rigid marking: a bare `:a` in
            // value position pins FREELY to the expr's type, §3.3.1 MUST (a) rows
            // 4/11; a concrete `:Int`/`:Float` resolves an otherwise-ambiguous
            // type incl. return-type dispatch, §3.3.3 MUST (d) rows 13–15). A
            // legitimately-polymorphic residual (`:(Vec a) []`) still flows into
            // the §3.11 ambiguity machinery.
            Ok(ann_type) => {
                let checked = written_bounds
                    .into_inner()
                    .into_iter()
                    .map(|written| {
                        let bound =
                            self.resolve_bound(state, &written.bound, &mut var_map, &module, span)?;
                        let subject = var_map
                            .iter()
                            .find(|(_, id)| **id == written.subject_var)
                            .map(|(name, _)| name.clone());
                        Ok((written.subject_var, subject, bound))
                    })
                    .collect::<Result<Vec<_>, CranelispError>>();
                state.body_frame.written_var_scope = Some(var_map);
                let checked = checked?;
                let expr_ty = self.infer_expr(state, expr)?;
                self.unify_required(
                    state,
                    &ann_type,
                    &expr_ty,
                    span,
                    crate::traits::Unknown::Required,
                )?;
                for (subject_var, subject, bound) in &checked {
                    self.judge_value_bound(
                        state,
                        bound,
                        &Type::Var(*subject_var),
                        subject.as_ref(),
                        span,
                    )?;
                }
                let resolved = self.apply_subst(state, &ann_type);
                self.record_expr_type(state, span, resolved.clone());
                Ok(resolved)
            }
            // (2)/(3) No such TYPE. If the annotation is a single name that
            // resolves as a TRAIT, this is a value-position CONSTRAINT — a pure
            // SATISFACTION CHECK (spec §3.3.3 MUST (c)/(e)): it verifies the
            // expr's already-known type implements the trait and changes NOTHING
            // (no unification, no held-abstract). It does NOT disambiguate a
            // return-type-polymorphic form — only a concrete type does (row 17),
            // so a residual var is left for the §3.11 gate. Otherwise the type
            // failure is the form's failure (typecheck.md §7.3.2 step F).
            Err(type_err) => {
                // The parameter route reads the trait through the same step
                // and the same bound resolver, so the two entrances to this
                // constraint shape resolve and judge a bound's arguments
                // identically (traits §3.3.4).
                let bound = self
                    .resolve_annotation_trait(state, annotation, span)
                    .map(|written| {
                        self.resolve_bound(state, &written, &mut var_map, &module, span)
                    });
                state.body_frame.written_var_scope = Some(var_map);
                if let Some(bound) = bound {
                    let bound = bound?;
                    let expr_ty = self.infer_expr(state, expr)?;
                    self.judge_value_bound(state, &bound, &expr_ty, None, span)?;
                    // The type is UNCHANGED (satisfaction check only).
                    let resolved = self.apply_subst(state, &expr_ty);
                    self.record_expr_type(state, span, resolved.clone());
                    return Ok(resolved);
                }
                Err(type_err.into_form_error(state))
            }
        }
    }
}

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// A value-position bound judged on `ty` (inference §4.5; spec §3.3.3
    /// MUST (c)), changing no type. The type must satisfy the trait, and an
    /// impl-fixed bound's binding meets the impl's as in normalisation step 2.
    /// What is not decided here, the type or an implementation of this cluster,
    /// is recorded and judged again at the end (traits §3.11); a type never
    /// decided is left for the ambiguity backstop. `subject` names a bound type
    /// variable.
    pub(crate) fn judge_value_bound(
        &self,
        state: &mut CheckState,
        bound: &TraitBound,
        ty: &Type,
        subject: Option<&Symbol>,
        span: Span,
    ) -> Result<(), CranelispError> {
        use crate::traits::TraitSatisfaction;
        let resolved = self.apply_subst(state, ty);
        let trait_name = &bound.trait_name;
        let record = crate::program::RecordedBound::Value {
            bound: bound.clone(),
            ty: resolved.clone(),
            subject: subject.cloned(),
            span,
        };
        if matches!(resolved, Type::Fn(..)) && !resolved.is_concrete() {
            state.recorded_bounds.push(record);
            return Ok(());
        }
        let verdict = self.bound_satisfaction(state, trait_name, None, &resolved);
        if let TraitSatisfaction::Unsatisfied(unsatisfied) = verdict {
            let on_subject = subject
                .map(|name| format!(" (the bound on type variable `{name}`)"))
                .unwrap_or_default();
            let reason = unsatisfied.text(|| {
                let (ty, of_functions) = match crate::traits::receiver_identity(&resolved) {
                    Some(receiver) => (receiver.name.to_string(), ""),
                    None => {
                        let [function] = crate::message_types::message_types([&resolved]);
                        (function, "; a function type implements no trait")
                    }
                };
                format!(
                    "type {ty} does not implement trait {} \
                     — a value-position constraint is a \
                     satisfaction check (spec §3.3.3){of_functions}",
                    trait_name.name
                )
            });
            return Err(CranelispError::TypeError {
                message: format!("{reason}{on_subject}"),
                location: ErrorLocation::from_span(span),
            });
        }
        if let Some(binding) = &bound.binding
            && let Some(fixed) = self.impl_binding_at(state, trait_name, &resolved, span)
        {
            self.unify_bindings(state, trait_name, &resolved, &fixed, binding, span)?;
        }
        if verdict == TraitSatisfaction::Undetermined || !state.cluster_targets.is_empty() {
            state.recorded_bounds.push(record);
        }
        Ok(())
    }
}

/// Whether `expr` is a reference a macro template wrote, read at its module.
/// The expression a callee names under any value annotations around it.
fn under_value_annotations(callee: &Expr) -> &Expr {
    match callee {
        Expr::Annotate { expr, .. } => under_value_annotations(expr),
        other => other,
    }
}

fn is_scoped_var(expr: &Expr) -> bool {
    matches!(
        expr,
        Expr::Var {
            scope: cranelisp_types::ReferenceScope::Module(_),
            ..
        }
    )
}

/// Every value reference in `body`, with the site its resolution is recorded
/// at: the `Apply` of a saturated call, or the reference itself.
pub(crate) fn references_with_sites(body: &Expr) -> Vec<(Symbol, Span, Span)> {
    fn walk(expr: &Expr, found: &mut Vec<(Symbol, Span, Span)>) {
        match expr {
            Expr::Var { name, span, .. } => found.push((name.clone(), *span, *span)),
            Expr::Apply {
                callee, args, span, ..
            } => {
                match callee.as_ref() {
                    Expr::Var {
                        name,
                        span: reference,
                        ..
                    } => found.push((name.clone(), *span, *reference)),
                    other => walk(other, found),
                }
                for arg in args {
                    walk(arg, found);
                }
            }
            other => crate::program::for_each_child_expr(other, |child| walk(child, found)),
        }
    }
    let mut found = Vec::new();
    walk(body, &mut found);
    found
}

#[cfg(test)]
mod tests;
