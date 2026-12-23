use cranelisp_types::TraitHead;
use std::collections::{HashMap, HashSet};

use cranelisp_types::{
    CallableOrigin, CranelispError, Decl, Defn, DefnVariant, ErrorLocation, FQSymbol, FQTraitName,
    FQTypeName, ImplMethod, ImplMethodSource, ModuleFullPath, MonoDefnVariant, ResolvedCall,
    Scheme, Span, Symbol, TemplateKind, TraitDeclInfo, TraitImpl, TraitMethodSig, TraitName,
    TraitRecord, Type, TypeId, Visibility, WrittenTraitImpl, apply, trait_impl_key,
};

use super::target::OtherTarget;
use super::*;
use crate::checker::{BodyFrame, CheckState, TypeCheckEnv};
use crate::scheme;

/// Canonical identity and declaration produced by the one impl-head resolve.
///
/// Keeping these fields together prevents impl registration from pairing a
/// declaration found through one spelling with a home re-resolved through
/// another spelling (Principle 24 — resolve once).
#[derive(Clone)]
struct ResolvedImplTrait {
    fq: FQTraitName,
    decl: TraitDeclInfo,
}

/// Arity-aware fix suggestion for a Case-1 kind diagnostic (`hkt.md` §5.4 M2):
/// one fresh type-var per declared parameter, drawn from the constructor's
/// arity. `(Option a)` for arity 1, `(Pair a b)` for arity 2, `(Tri a b c)`
/// for arity 3 — NOT a hard-coded single-var template (which under-applies a
/// multi-param constructor). The vars are the single lowercase letters
/// `a, b, c, …` in order.
fn arity_var_suggestion(head: &str, arity: usize) -> String {
    let vars: Vec<String> = (0..arity)
        .map(|i| ((b'a' + i as u8) as char).to_string())
        .collect();
    format!("({head} {})", vars.join(" "))
}

/// Add the declaration context that a raw body-check error cannot carry.
///
/// The body checker is also used by monomorphisation, so impl-specific names
/// belong at this caller boundary rather than in the shared inference helper.
/// A refusal the cluster's drain raised: when its span lies in the body of a
/// held implementation method, it is that method's nonconformance (spec
/// §7.1.5), reported as the body check would have reported it.
pub(crate) fn held_method_conformance_error(
    held: &HashMap<Symbol, crate::checker::PendingImplView>,
    error: CranelispError,
) -> CranelispError {
    let span = error.span();
    let owner = held.values().find(|pending| {
        let mut body_spans = HashSet::new();
        crate::program::collect_expr_spans(&pending.ast.body, &mut body_spans);
        body_spans.contains(&span)
    });
    match owner {
        Some(pending) => {
            let identity = &pending.conformance;
            impl_conformance_error(
                error,
                &identity.trait_name,
                &identity.method,
                &identity.impl_type,
            )
        }
        None => error,
    }
}

/// The trait's signature of a synthesised default, whose name is the mangled
/// key `mangle_trait_method` mints.
fn default_method_sig<'d>(
    decl: &'d TraitDeclInfo,
    fq_trait_name: &FQTraitName,
    fq_impl_type: &FQTypeName,
    default_defn: &Defn,
) -> Result<&'d TraitMethodSig, CranelispError> {
    decl.methods
        .iter()
        .find(|method| {
            mangle_trait_method(fq_trait_name, method.name.as_ref(), fq_impl_type).as_str()
                == default_defn.name.as_ref()
        })
        .ok_or_else(|| CranelispError::TypeError {
            message: format!(
                "internal: default method {} is no method of trait {}",
                default_defn.name, decl.name
            ),
            location: ErrorLocation::from_span(default_defn.span),
        })
}

/// The refusal of an impl whose target does not determine its trait's
/// impl-fixed variable (traits §3.3.2), located at the `impl` form.
fn undetermined_binding(
    fq_trait_name: &FQTraitName,
    self_type: &Type,
    binder: &Symbol,
    state: &CheckState,
    span: Span,
) -> CranelispError {
    // The target is its type's name alone: the trait's own variable is the
    // letter the text names (traits §3.3.10).
    let target = match apply(&state.subst, self_type) {
        Type::ADT(name, _) => name.to_string(),
        other => crate::message_types::message_types([&other])[0].clone(),
    };
    CranelispError::TypeError {
        message: format!(
            "impl of trait `{fq_trait_name}` for `{target}` does not determine the trait's \
             variable `{binder}`: its methods must fix `{binder}` from the target's type"
        ),
        location: ErrorLocation::from_span(span),
    }
}

pub(crate) fn impl_conformance_error(
    error: CranelispError,
    trait_name: &TraitName,
    method_name: &Symbol,
    impl_type: &FQTypeName,
) -> CranelispError {
    match error {
        CranelispError::TypeError { message, location } => CranelispError::TypeError {
            message: format!(
                "impl of trait `{trait_name}` for `{impl_type}`: method `{method_name}` does not conform: {message}"
            ),
            location,
        },
        other => other,
    }
}

// ---------------------------------------------------------------------------
// Impl Registration and Checking
// ---------------------------------------------------------------------------

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    fn resolve_impl_trait_ref(
        &self,
        state: &CheckState,
        written: &cranelisp_types::TraitRef,
        span: Span,
    ) -> Result<ResolvedImplTrait, CranelispError> {
        let written_name = written.to_string();
        let resolved = self
            .scope_resolve_at(state, &written.scope, &written_name, span)
            .map_err(|error| match error {
                cranelisp_types::ResolveError::PrivateInaccessible { .. }
                | cranelisp_types::ResolveError::PrivateSubmodule { .. }
                | cranelisp_types::ResolveError::NoParentModule { .. }
                | cranelisp_types::ResolveError::Ambiguous { .. } => CranelispError::from(error),
                _ => CranelispError::TypeError {
                    message: format!("unknown trait: {written_name}"),
                    location: ErrorLocation::from_span(span),
                },
            })?;
        let Decl::Trait(TraitRecord { info: decl, .. }) = resolved.entry.declaration else {
            return Err(CranelispError::TypeError {
                message: format!("unknown trait: {written_name}"),
                location: ErrorLocation::from_span(span),
            });
        };
        Ok(ResolvedImplTrait {
            fq: FQTraitName::new(resolved.canonical.module, decl.name.clone()),
            decl,
        })
    }

    /// Register and check one trait implementation on its own: Pass 1's
    /// steps and the impl-body sweep's step for a cluster of one
    /// (`design/typecheck/traits.md` §3). On success its shell is held by
    /// `frame`, uncommitted.
    pub(crate) fn register_trait_impl(
        &self,
        state: &mut CheckState,
        impl_: &TraitImpl,
        frame: &mut ImplShellFrame<C>,
    ) -> Result<Vec<Defn>, CranelispError> {
        let prepared = self.prepare_trait_impl(state, impl_)?;
        let mut group = PendingTraitImpls {
            staged: vec![self.stage_trait_impl(state, prepared, 0)?],
        };
        group.open_staged_bindings(state);
        let opened = self
            .resolve_cluster_bounds(state, &mut group)
            .and_then(|()| self.open_impl_methods(state, &group));
        if let Err(error) = opened {
            self.abandon_pending_trait_impls(group, frame);
            return Err(error);
        }
        let mut defns = Vec::new();
        for staged in group.staged {
            state.checking = vec![staged.prepared.impl_.span];
            let checked = self.check_staged_trait_impl(state, staged, frame);
            state.checking.clear();
            defns.extend(checked?);
        }
        // A cluster of one has no finalize: its bodies' state is settled here.
        self.publish_pending_impls(state)?;
        Ok(defns)
    }

    /// Registration steps 1–6: resolve, kind-check, completeness, target
    /// identity and default synthesis. Writes nothing.
    fn prepare_trait_impl(
        &self,
        state: &mut CheckState,
        impl_: &TraitImpl,
    ) -> Result<PreparedTraitImpl, CranelispError> {
        // A trial of a live inheritor reads its implementation where it is
        // (traits §3.10).
        if let Some(trial) = state.inheritance_trial.clone() {
            return self.prepare_trial_impl(state, impl_, &trial);
        }
        // Look up the trait declaration via SymbolTables. The `impl` form's
        // `trait_name` is a REFERENCE to resolve, so it routes through the ONE
        // scope resolve (`resolve_trait_decl` → `resolve_terminal_entry_scoped`),
        // with the prelude fallback intrinsic (S108 Wave-G). A PRELUDE-GLOBBED
        // trait (reachable at `user` only via the implicit prelude glob, no
        // `Import` edge) therefore resolves here, exactly as a bare `Display`
        // resolves in a lookup position.
        let resolved_trait = self.resolve_impl_trait_ref(state, &impl_.trait_name, impl_.span)?;
        let decl = resolved_trait.decl.clone();
        let fq_trait_name = resolved_trait.fq.clone();

        // §7.3.5 Case-3 kind-check seam — ONE deterministic path
        // (`design/typecheck/hkt.md` §5.4). The trait's DECLARATION is
        // authoritative on its kind: a `Constructor` head ⟺ higher-kinded
        // (§5.1; Principle 24 — the sole kind source, no method-body usage
        // re-scan). Slot 1 MUST echo that declared head shape; slot 2 is then
        // interpreted STRICTLY per the known kind — no second "is slot-2 a trait or a
        // type-constructor?" classifier. For an HK impl the pairing's constructor arg is extracted and becomes
        // the effective impl target, so every downstream method-check (which
        // assumes the target head is the impl type) is unchanged.
        let declared_con = match &decl.head {
            TraitHead::Constructor(con) => Some(con.clone()),
            TraitHead::Plain | TraitHead::ImplFixed(_) => None,
        };

        // Step 3: slot 1 has the declared head's shape.
        match (&declared_con, &impl_.head_con_var) {
            (Some(declared), None) => {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "trait {} is higher-kinded; its impl head must echo the \
                         declared form `({} {})`",
                        impl_.trait_name, decl.name, declared
                    ),
                    location: ErrorLocation::from_span(impl_.span),
                });
            }
            (None, Some(_)) => {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "trait {} is a conventional (kind-`*`) trait; its impl \
                         head is the bare name `{}`",
                        impl_.trait_name, decl.name
                    ),
                    location: ErrorLocation::from_span(impl_.span),
                });
            }
            // One variable in each head, and the trait resolved by identity:
            // equal shape is equality up to its name (hkt.md §5.4.1).
            (Some(_), Some(_)) | (None, None) => {}
        }

        // Read from the form as received, before the HK rewrite below, so the
        // writer record's label does not depend on that normalisation.
        let authored_label = impl_.authored_label();

        // Step 4: slot-2 interpretation per the known kind, plus effective-target
        // normalization for HK.
        let rewritten_impl;
        let impl_: &TraitImpl = if let Some(con_name) = &declared_con {
            // Higher-kinded (§7.3.5 Case 2): slot 2 is the pairing
            // `(Trait Constructor)`, parsed as `Applied(Trait, [Constructor])`
            // (`hkt.md` §5.4). The kind-check lands on `Constructor`, which MUST
            // be a bare constructor whose arity matches the con_var's
            // usage-derived kind (§7.2.1). §9.2: exactly one con_var.
            let expected_arity = con_var_arity(&decl, con_name).expect(
                "invariant: a registered HK trait has an applied con_var \
                 (declaration-time reject guarantees it)",
            );
            let con_ref: cranelisp_types::TypeRef = match &impl_.target {
                cranelisp_types::TypeExpr::Applied(pairing_head, args) if args.len() == 1 => {
                    // B1 (§7.3.5 Case-2, the 4th rejection) — validate the
                    // pairing head FIRST, before the constructor kind-check. The
                    // pairing head MUST name the same trait slot 1 resolves to
                    // (spec §7.3 EBNF `hkt_target = '(' trait_name con_target ')'`).
                    // Resolve it as a `trait_name` reference the SAME way slot 1
                    // was (`resolve_trait` / `scope_resolve`, prelude-fallback
                    // aware) and compare RESOLVED FQ-identity — never written
                    // spelling — against slot-1's hoisted `fq_trait_name`. The
                    // WRITTEN QUALIFIER PARTICIPATES: the head is a §8.5
                    // `trait_name` reference, so its `pairing_head.module`
                    // (`Some` for `fmt/Functor`, `None` for a bare `Functor`) is
                    // threaded into the resolve, NOT dropped (S112 R-1). The
                    // canonical written spelling is rendered by `TypeRef`'s own
                    // Display (`module/name` when qualified) and handed to the ONE
                    // resolution mechanism (`scope_resolve` splits on `/`) — no
                    // second qualified-resolution path (Principle 7). Thus a
                    // qualified spelling resolving to slot-1's trait (`fmt/Functor`
                    // ≡ imported bare `Functor`) ACCEPTS by resolved identity
                    // (§7.3.5 *Pairing-head identity*, TB-25); a head resolving to
                    // a DIFFERENT trait (`other/Functor`), or to NO trait — a bad
                    // qualifier (`nosuchmod/Functor`) or a nonexistent bare name —
                    // both collapse to "FQ ≠ slot-1's FQ / no FQ" and reject.
                    // Closes the `:98` head-discard the /review B1 probe exercised
                    // (`(impl (Functor f) (NotFunctor Option) …)` silently
                    // accepted + dispatched).
                    let pairing_written = pairing_head.to_string();
                    let pairing_ref = cranelisp_types::TraitRef::new(
                        pairing_head.module.clone(),
                        TraitName::from(pairing_head.name.as_ref()),
                        pairing_head.scope.clone(),
                    );
                    let pairing_fq = self
                        .resolve_impl_trait_ref(state, &pairing_ref, impl_.span)
                        .ok()
                        .map(|resolved| resolved.fq);
                    if pairing_fq.as_ref() != Some(&fq_trait_name) {
                        let con_disp = args[0]
                            .head_ref()
                            .map(|r| r.name.to_string())
                            .unwrap_or_else(|| "_".to_string());
                        return Err(CranelispError::TypeError {
                            message: format!(
                                "impl of trait `{}` (slot 1) pairs slot 2 with head \
                                 `{}`: a trait-constructor pairing's head must name \
                                 the trait being implemented — write `({} {})`, not \
                                 `({} {})`.",
                                decl.name,
                                pairing_written,
                                decl.name,
                                con_disp,
                                pairing_written,
                                con_disp
                            ),
                            location: ErrorLocation::from_span(impl_.span),
                        });
                    }
                    match &args[0] {
                        cranelisp_types::TypeExpr::Named(cref) => cref.clone(),
                        cranelisp_types::TypeExpr::Applied(cref, _) => {
                            // fully-applied type, e.g. `(Functor (Option Int))`
                            return Err(CranelispError::TypeError {
                                message: format!(
                                    "kind-mismatch: slot 2 names the bare \
                                     constructor `{}`, not an applied type",
                                    cref.name
                                ),
                                location: ErrorLocation::from_span(impl_.span),
                            });
                        }
                        _ => {
                            return Err(CranelispError::TypeError {
                                message: format!(
                                    "trait {} is higher-kinded; slot 2 must be a \
                                     trait-constructor pairing `({} <Constructor>)`",
                                    impl_.trait_name, decl.name
                                ),
                                location: ErrorLocation::from_span(impl_.span),
                            });
                        }
                    }
                }
                _ => {
                    return Err(CranelispError::TypeError {
                        message: format!(
                            "trait {} is higher-kinded; slot 2 must be a \
                             trait-constructor pairing `({} <Constructor>)`",
                            impl_.trait_name, decl.name
                        ),
                        location: ErrorLocation::from_span(impl_.span),
                    });
                }
            };

            // The head resolves once, as written, and is classified by its
            // declaration (T-0985): an intrinsic type is "not a type
            // constructor" (§7.2.3), a DISTINCT reason from the §7.1.1
            // no-occurrence rule; a defined type compares its declared arity.
            let con_head = self.resolve_type_head(state, &con_ref, impl_.span).ok();
            if let Some(cranelisp_types::Binding {
                declaration:
                    cranelisp_types::Decl::Type(cranelisp_types::TypeRecord::Intrinsic { .. }),
                ..
            }) = con_head.as_ref().map(|r| &r.entry)
            {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "{} is not a type constructor (trait {} expects arity {})",
                        con_ref.name, impl_.trait_name, expected_arity
                    ),
                    location: ErrorLocation::from_span(impl_.span),
                });
            }
            if let Some(td) = con_head
                .as_ref()
                .and_then(|r| crate::checker::type_def_view_of(&r.entry))
                && td.type_params.len() != expected_arity
            {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "{} has {} type parameters; trait {} expects a \
                         constructor of arity {}",
                        con_ref.name,
                        td.type_params.len(),
                        impl_.trait_name,
                        expected_arity
                    ),
                    location: ErrorLocation::from_span(impl_.span),
                });
            }

            // Normalize: the effective impl target is the bare constructor, so
            // every downstream method-check/mangle site sees the impl type in
            // slot 2 exactly as it did for the pre-S112 `(impl Functor Option)`
            // form.
            rewritten_impl = TraitImpl {
                target: cranelisp_types::TypeExpr::Named(con_ref),
                ..impl_.clone()
            };
            &rewritten_impl
        } else {
            // Conventional (§7.3.5 Case 1): slot 2 MUST be kind `*` (a type).
            // When the target head is a known type constructor it MUST be applied
            // to EXACTLY its declared arity — the well-kinded set is
            // `provided == arity`. The former `>` (under-application only) guard
            // GENERALISES to `!=` (I1): an over-applied target `(Option Int Int)`
            // is now rejected too. Both flanking rejections carry a distinct
            // §7.3.5 diagnostic with an ARITY-AWARE fix suggestion (M2 — one fresh
            // type-var per declared parameter, never a hard-coded single var).
            let head = impl_target_name_or_panic(&impl_.target);
            let provided = match &impl_.target {
                cranelisp_types::TypeExpr::Applied(_, args) => args.len(),
                _ => 0,
            };
            if let Some(td) = self
                .resolve_type_head(state, impl_target_ref(&impl_.target), impl_.span)
                .ok()
                .as_ref()
                .and_then(|r| crate::checker::type_def_view_of(&r.entry))
            {
                let arity = td.type_params.len();
                if arity != provided {
                    let suggestion = arity_var_suggestion(head.as_ref(), arity);
                    let message = if provided < arity {
                        // Under-applied / bare (pre-existing) — `Option` is a
                        // constructor, not a type.
                        format!("{head} is a constructor, not a type; apply it: `{suggestion}`")
                    } else {
                        // Over-applied (I1, NEW) — an arity surplus.
                        format!(
                            "{head} takes {arity} type parameter{plural} but is \
                             applied to {provided} here; apply it to exactly its \
                             arity: `{suggestion}`",
                            plural = if arity == 1 { "" } else { "s" }
                        )
                    };
                    return Err(CranelispError::TypeError {
                        message,
                        location: ErrorLocation::from_span(impl_.span),
                    });
                }
            }
            impl_
        };

        // Check all required methods are present (that don't have defaults)
        self.check_impl_methods_present(state, &decl, impl_)?;

        // Resolve the impl target's FQ type identity ONCE (Principle 7).
        // `fq_impl_type` is the home-qualified type head (`module/Type`) that
        // every impl-method symbol minted below — default, explicit, and HKT —
        // carries in its `$Type` suffix, kept in lock-step with the dispatch
        // site (S102 4th lossy-head cure). It reads the EFFECTIVE (post-rewrite)
        // `impl_.target`, so for an HK impl it resolves the bare constructor
        // (`Option`), not the pairing. `fq_trait_name` is resolved
        // ONCE at the top of this function (Principle 24 — the sole minting site,
        // reused by the B1 pairing-head compare and the registry key below).
        let fq_impl_type = self
            .type_head_identity(state, impl_target_ref(&impl_.target), impl_.span)
            .map_err(|failure| failure.into_form_error(state))?;

        let target = match &decl.head {
            TraitHead::Constructor(_) => PreparedTarget::Constructor,
            TraitHead::Plain | TraitHead::ImplFixed(_) => PreparedTarget::Conventional(
                self.instantiate_impl_target(state, &decl.head, impl_, &fq_impl_type)?,
            ),
        };

        let default_defns =
            self.generate_default_methods(state, &decl, impl_, &fq_trait_name, &fq_impl_type)?;

        // The settled implementation surface includes generated defaults as
        // well as explicitly written bodies. This one list feeds both the
        // staged shell and its writer-side cache record.
        // Each method says whether this form wrote it or inherited the trait's
        // default (traits.md §3.10).
        let methods: Vec<ImplMethod> = decl
            .methods
            .iter()
            .map(|sig| ImplMethod {
                name: sig.name.clone(),
                source: if impl_.methods.iter().any(|m| m.name == sig.name) {
                    ImplMethodSource::Written
                } else {
                    ImplMethodSource::Inherited
                },
            })
            .collect();
        let written_impl = WrittenTraitImpl::new(
            fq_trait_name.clone(),
            fq_impl_type.clone(),
            state.current_module.clone(),
            methods,
            Visibility::Public,
            authored_label,
        );

        Ok(PreparedTraitImpl {
            impl_: impl_.clone(),
            decl,
            fq_trait_name,
            fq_impl_type,
            default_defns,
            written_impl,
            target,
        })
    }

    /// A live implementation prepared for the trial of one inherited default
    /// (traits §3.10, steps 1 and 2): the target read from its methods'
    /// schemes, its variables held with their bounds, the binding from its
    /// record, and the copy of that one default made again from the trait as
    /// the cluster declares it. Every other method is the live one.
    fn prepare_trial_impl(
        &self,
        state: &mut CheckState,
        impl_: &TraitImpl,
        trial: &super::InheritanceTrial,
    ) -> Result<PreparedTraitImpl, CranelispError> {
        let fq_trait_name = trial.record.trait_name.clone();
        let fq_impl_type = trial.record.impl_type.clone();
        let decl = match self
            .probe_module_entry_owned(&fq_trait_name.module, fq_trait_name.name.as_ref())
            .map(|binding| binding.declaration)
        {
            Some(cranelisp_types::Decl::Trait(record)) => record.info,
            _ => {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "internal: the trait `{fq_trait_name}` of a trial is not declared"
                    ),
                    location: ErrorLocation::from_span(impl_.span),
                });
            }
        };
        let mut order = Vec::new();
        cranelisp_types::collect_var_ids_ordered(&trial.target, &mut order);
        let var_map: HashMap<Symbol, TypeId> = order
            .iter()
            .enumerate()
            .map(|(index, var)| (Symbol::from(format!("t{index}").as_str()), *var))
            .collect();
        let args = match &trial.target {
            Type::ADT(_, args) => args.clone(),
            _ => Vec::new(),
        };
        let binding = match &decl.head {
            TraitHead::ImplFixed(binder) => {
                let (beta_type, beta) = self.fresh_var_id();
                if let Some(fixed) = &trial.binding {
                    self.unify(
                        state,
                        crate::checker::Expected(fixed),
                        crate::checker::Actual(&beta_type),
                        impl_.span,
                    )?;
                }
                Some((binder.clone(), beta))
            }
            TraitHead::Plain | TraitHead::Constructor(_) => None,
        };
        let bounds = trial
            .bounds
            .iter()
            .filter_map(|(subject, bound)| match subject {
                Type::Var(subject) => Some(TargetBound {
                    subject: *subject,
                    bound: bound.clone(),
                }),
                _ => None,
            })
            .collect();
        let target = ImplTarget {
            var_map,
            args,
            self_type: trial.target.clone(),
            binding,
            bounds,
        };
        let copied = mangle_trait_method(&fq_trait_name, trial.method.as_ref(), &fq_impl_type);
        let default_defns = self
            .generate_default_methods(state, &decl, impl_, &fq_trait_name, &fq_impl_type)?
            .into_iter()
            .filter(|defn| defn.name.as_ref() == copied.as_str())
            .collect();
        let written_impl = WrittenTraitImpl::new(
            fq_trait_name.clone(),
            fq_impl_type.clone(),
            state.current_module.clone(),
            trial.record.methods.clone(),
            Visibility::Public,
            trial.record.authored_label.clone(),
        );
        Ok(PreparedTraitImpl {
            impl_: impl_.clone(),
            decl,
            fq_trait_name,
            fq_impl_type,
            default_defns,
            written_impl,
            target: PreparedTarget::Conventional(target),
        })
    }

    /// The impl's one instantiation of its conventional target (traits
    /// §3.3.2, "One instantiation of the target per impl"): the target's
    /// arguments resolved once through the shared annotation resolver into
    /// the impl variable map, the implementing type the signatures' `self`
    /// becomes, and, for an `ImplFixed` trait, the binding variable `β`.
    fn instantiate_impl_target(
        &self,
        state: &mut CheckState,
        head: &TraitHead,
        impl_: &TraitImpl,
        fq_impl_type: &FQTypeName,
    ) -> Result<ImplTarget, CranelispError> {
        let module = state.current_module.clone();
        let mut var_map: HashMap<Symbol, TypeId> = HashMap::new();
        let written_args: &[cranelisp_types::TypeExpr] = match &impl_.target {
            cranelisp_types::TypeExpr::Applied(_, args) => args,
            _ => &[],
        };
        let args: Vec<Type> = written_args
            .iter()
            .map(|arg| {
                self.resolve_annotation_type_expr_in_module(arg, &mut var_map, &module, impl_.span)
                    .map_err(|failure| failure.into_form_error(state))
            })
            .collect::<Result<_, _>>()?;
        let self_type = self
            .concrete_type_for_impl_target(state, fq_impl_type, args.clone(), impl_.span)
            .map_err(|failure| failure.into_form_error(state))?;
        let binding = match head {
            TraitHead::ImplFixed(binder) => Some((binder.clone(), self.fresh_var_id().1)),
            TraitHead::Plain | TraitHead::Constructor(_) => None,
        };
        Ok(ImplTarget {
            var_map,
            args,
            self_type,
            binding,
            bounds: Vec::new(),
        })
    }

    /// Registration step 7: stage the shell in the trait's home (Decision 45),
    /// retaining its prior value. The shell is what makes the implementation
    /// visible to every body's dispatch, so it is staged before any body of
    /// the cluster is checked (`traits.md` §3).
    fn stage_trait_impl(
        &self,
        state: &mut CheckState,
        prepared: PreparedTraitImpl,
        ordinal: usize,
    ) -> Result<StagedTraitImpl<C>, CranelispError> {
        // Before the shell is staged: types' coherence test and replacement
        // know the constructor alone (traits §3.7).
        if let Some(target) = prepared.self_type()
            && let Some((prior, writer)) =
                self.prior_target(&prepared.fq_trait_name, &prepared.fq_impl_type)
        {
            let elsewhere = (writer != prepared.written_impl.impl_module).then_some(&writer);
            super::target::require_one_target(
                &prepared.fq_trait_name,
                &prepared.fq_impl_type,
                (&prior, OtherTarget::Live(elsewhere)),
                target,
                prepared.impl_.span,
            )?;
        }
        // The types refusal (coherence, spec §7.3) carries no location; it is
        // reported at the `impl` form, its variant and message kept
        // (`traits.md`, "Typecheck adds only the location").
        // A trial stages no shell: the live one answers a dispatch to the
        // pair, its writer's methods included (traits §3.10).
        let shell = if state.inheritance_trial.is_some() {
            None
        } else {
            Some(
                self.symbol_table_mut_in(&prepared.fq_trait_name.module)
                    .stage_trait_impl_shell(&prepared.written_impl)
                    .map_err(|refusal| match refusal {
                        CranelispError::ModuleError { message, location }
                            if location.span == Span::SYNTHETIC =>
                        {
                            CranelispError::ModuleError {
                                message,
                                location: ErrorLocation::from_span(prepared.impl_.span),
                            }
                        }
                        other => other,
                    })?,
            )
        };
        if let PreparedTarget::Conventional(target) = &prepared.target {
            state.cluster_targets.retain(|held| {
                held.trait_name != prepared.fq_trait_name
                    || held.constructor != prepared.fq_impl_type
            });
            state.cluster_targets.push(super::ClusterTarget {
                trait_name: prepared.fq_trait_name.clone(),
                constructor: prepared.fq_impl_type.clone(),
                target: target.self_type.clone(),
                bounds: Vec::new(),
                ordinal,
                before_the_group: false,
                written_back: false,
            });
        }
        Ok(StagedTraitImpl {
            prepared,
            shell,
            ordinal,
        })
    }

    /// Restore the shell a staged implementation displaced, without checking
    /// its bodies.
    fn abandon_staged_trait_impl(&self, staged: StagedTraitImpl<C>, frame: &mut ImplShellFrame<C>) {
        let home = staged.prepared.fq_trait_name.module;
        frame.roll_back(self, &home, staged.shell);
    }

    /// Registration steps 8–9: check the default and written method bodies,
    /// then settle the method entries and the writer-side record in staging
    /// and hand the shell to the cluster frame, uncommitted (row SH-1). A body
    /// error restores the shell and every method entry and writes no record.
    fn check_staged_trait_impl(
        &self,
        state: &mut CheckState,
        staged: StagedTraitImpl<C>,
        frame: &mut ImplShellFrame<C>,
    ) -> Result<Vec<Defn>, CranelispError> {
        let StagedTraitImpl {
            prepared,
            shell,
            ordinal,
        } = staged;
        let PreparedTraitImpl {
            impl_,
            decl,
            fq_trait_name,
            fq_impl_type,
            default_defns,
            written_impl,
            target,
        } = prepared;
        let trait_home = fq_trait_name.module.clone();
        debug_assert_eq!(state.current_module, written_impl.impl_module);

        // Method checking writes each settled mangled `Def` at its normal
        // seam. Retain the complete method grain so a failure can restore the
        // prior enrollment (or remove first-impl writes), for first impl and
        // re-impl alike (§7.1.5, §5.4.5).
        let method_symbols: Vec<Symbol> = decl
            .methods
            .iter()
            .map(|method| {
                Symbol::from(
                    mangle_trait_method(&fq_trait_name, method.name.as_ref(), &fq_impl_type)
                        .as_str(),
                )
            })
            .collect();
        // Read before any body is checked: with no staging table a method is
        // written over the one it replaces.
        let replaced = match &state.inheritance_trial {
            // A trial compares its one copy with the live method, read from
            // the implementation's writer (traits §3.10, step 3).
            Some(trial) => self
                .written_methods_in(&trial.record.impl_module, &decl, &method_symbols)
                .into_iter()
                .filter(|replaced| replaced.method == trial.method)
                .collect(),
            None => self.settled_methods(state, &decl, &method_symbols),
        };
        let retained_methods = match self
            .current_symbol_table_mut(state)
            .retain_callables(&method_symbols)
        {
            Ok(retained) => retained,
            Err(error) => {
                frame.roll_back(self, &trait_home, shell);
                return Err(crate::result::lifecycle_error(error));
            }
        };

        // Type-check each impl method body and generate mangled-name Defns.
        // check_impl_method returns the annotated defn (already written to
        // ModuleEntry::Def.ast under the mangled name).
        let checked = (|| -> Result<Vec<Defn>, CranelispError> {
            // Default methods: each defn's name is already mangled (e.g.,
            // "Countable.count-plus$Int"). Type-check with the corresponding
            // trait method sig so the body is inferred with concrete Self, and
            // the result is written to ModuleEntry::Def.ast. This prevents
            // Pass 2's check_form_body_single_defn from re-inferring with fresh
            // vars and spuriously marking the method as a constrained_fn
            // (→ null GOT slot → SIGSEGV on dispatch).
            //
            // Defaults precede written methods; the bodies are checked callee
            // first, so a method's scheme is settled before a sibling uses it.
            let default_sigs = default_defns
                .iter()
                .map(|defn| default_method_sig(&decl, &fq_trait_name, &fq_impl_type, defn))
                .collect::<Result<Vec<_>, _>>()?;
            let bodies: Vec<(&Symbol, Option<&ModuleFullPath>, &Defn)> = default_sigs
                .iter()
                .zip(&default_defns)
                .map(|(sig, defn)| (&sig.name, Some(&trait_home), defn))
                .chain(impl_.methods.iter().map(|defn| (&defn.name, None, defn)))
                .collect();
            let mut checked: Vec<Option<Defn>> = vec![None; bodies.len()];
            for index in self.method_check_order(state, &fq_trait_name, &bodies) {
                let method_defn = bodies[index].2;
                checked[index] = Some(if let Some(method_sig) = default_sigs.get(index) {
                    self.check_impl_method_with_sig(
                        state,
                        &decl,
                        &impl_,
                        method_defn,
                        method_sig,
                        true,
                        // D1 (S86): a synthesized default-method body resolves its free
                        // names in the trait's DEFINING module, not the impl writer's.
                        Some(&trait_home),
                        &fq_trait_name,
                        &fq_impl_type,
                        &target,
                    )?
                } else {
                    self.check_impl_method(
                        state,
                        &decl,
                        &impl_,
                        method_defn,
                        &fq_trait_name,
                        &fq_impl_type,
                        &target,
                    )?
                });
            }
            let all_defns: Vec<Defn> = checked.into_iter().flatten().collect();

            if let PreparedTarget::Conventional(target) = &target {
                self.close_binding(state, target, &fq_trait_name, impl_.span, ordinal)?;
                let judged =
                    self.check_binding_determined(state, target, impl_.span, &fq_trait_name);
                // With a helper in its group still to be checked, it waits.
                match (judged, state.helped_in_group.contains(&ordinal)) {
                    (Err(_), true) => {
                        state
                            .open_bindings
                            .extend(target.binding.as_ref().map(|(_, beta)| *beta));
                        state.waiting_impls.push(WaitingImpl {
                            target: target.clone(),
                            trait_name: fq_trait_name.clone(),
                            form: impl_.span,
                            ordinal,
                        });
                    }
                    (judged, _) => judged?,
                }
            }
            Ok(all_defns)
        })();

        debug_assert_eq!(state.current_module, written_impl.impl_module);
        let all_defns = match checked {
            Ok(defns) => defns,
            Err(err) => {
                // Every restoration is attempted; a refusal is kept by the
                // frame, never dropped.
                if let Err(refusal) = self
                    .current_symbol_table_mut(state)
                    .rollback_callables(retained_methods)
                {
                    frame.refuse(crate::result::lifecycle_error(refusal));
                }
                frame.roll_back(self, &trait_home, shell);
                return Err(err);
            }
        };

        retained_methods.commit();
        frame.held.extend(shell);
        for held in &mut state.cluster_targets {
            held.written_back |= held.trait_name == written_impl.trait_name
                && held.constructor == written_impl.impl_type;
        }
        // The record waits for the settlement point, where its binding is
        // read from settled state and it is upserted once (traits §3.3.3).
        let (target_args, binding, held) = match target {
            PreparedTarget::Conventional(target) => {
                let held = target.held_vars(state);
                (target.args, target.binding, held)
            }
            PreparedTarget::Constructor => (Vec::new(), None, HashMap::new()),
        };
        state.pending_impls.push(PendingImpl {
            record: written_impl,
            target_args,
            binding,
            held,
            written: impl_
                .methods
                .iter()
                .map(|method| (method.name.clone(), method.span))
                .collect(),
            replaced,
            span: impl_.span,
        });

        Ok(all_defns)
    }

    /// The order an implementation's bodies are checked in
    /// (`design/typecheck/traits.md` §7.0.2): callees first, over the edges
    /// from each body to the methods of its own trait that it names, resolved
    /// where the body is spelled. `bodies` gives each method's name, the
    /// module its body is spelled in when that is not the writer's, and its
    /// definition; what no edge orders keeps the order given.
    fn method_check_order(
        &self,
        state: &mut CheckState,
        trait_name: &FQTraitName,
        bodies: &[(&Symbol, Option<&ModuleFullPath>, &Defn)],
    ) -> Vec<usize> {
        let keys: Vec<FQSymbol> = bodies
            .iter()
            .map(|(method, ..)| FQSymbol {
                module: trait_name.module.clone(),
                symbol: cranelisp_types::member_key(trait_name.name.as_ref(), method.as_ref()),
            })
            .collect();
        let mut successors = Vec::with_capacity(bodies.len());
        for (_, home, defn) in bodies {
            let saved = self.enter_resolution_scope(state, *home);
            let mut callees: Vec<usize> = Vec::new();
            for variant in &defn.variants {
                let params: Vec<Symbol> = variant
                    .params
                    .iter()
                    .map(|(name, _)| name.clone())
                    .collect();
                for reference in crate::program::free_references(&params, &variant.body) {
                    let crate::program::Reference::Value(spelling, scope, _) = reference else {
                        continue;
                    };
                    let named = self.trait_methods_named(state, &spelling, &scope);
                    callees.extend((0..keys.len()).filter(|index| named.contains(&keys[*index])));
                }
            }
            self.leave_resolution_scope(state, saved);
            callees.sort_unstable();
            callees.dedup();
            successors.push(callees);
        }
        crate::program::callees_first(&successors)
    }

    /// The writer's record of the pair, as the writer's tables hold it before
    /// this cluster's upsert: its staging table, then its live table.
    fn written_trait_impl_in_writer(
        &self,
        state: &CheckState,
        impl_type: &FQTypeName,
        trait_name: &FQTraitName,
    ) -> Option<WrittenTraitImpl> {
        match self.current_symbol_table(state) {
            crate::cluster::SymbolTableRead::Live(live) => {
                live.written_trait_impl(impl_type, trait_name).cloned()
            }
            crate::cluster::SymbolTableRead::Cluster { staging, live } => staging
                .written_trait_impl(impl_type, trait_name)
                .or_else(|| live.written_trait_impl(impl_type, trait_name))
                .cloned(),
        }
    }

    /// The settlement point's publication of every pending implementation
    /// (traits §3.3.3, "The upsert moves to the settlement point"), in
    /// staging order: its binding built from settled state through
    /// [`cranelisp_types::ImplBinding::new`], the agreement check against the
    /// record of the pair it replaces, and the one upsert. The last fallible
    /// act before the cluster's tokens commit. Returns each implementation
    /// published.
    pub(crate) fn publish_pending_impls(
        &self,
        state: &mut CheckState,
    ) -> Result<Vec<SettledImpl>, CranelispError> {
        let mut settled = Vec::new();
        state.staged_bindings.clear();
        state.impl_helpers.clear();
        state.waiting_impls.clear();
        for pending in std::mem::take(&mut state.pending_impls) {
            let PendingImpl {
                mut record,
                target_args,
                binding,
                written,
                replaced,
                span,
                ..
            } = pending;
            if let Some((binder, beta)) = binding {
                let args: Vec<Type> = target_args
                    .iter()
                    .map(|arg| apply(&state.subst, arg))
                    .collect();
                let settled = apply(&state.subst, &Type::Var(beta));
                let target = Type::ADT(record.impl_type.clone(), args.clone());
                let Some(binding) = cranelisp_types::ImplBinding::new(args, settled) else {
                    return Err(undetermined_binding(
                        &record.trait_name,
                        &target,
                        &binder,
                        state,
                        span,
                    ));
                };
                let prior = self
                    .written_trait_impl_in_writer(state, &record.impl_type, &record.trait_name)
                    .and_then(|prior| prior.binding);
                if let Some(prior) = prior
                    && !crate::overlap::impl_bindings_agree(&prior, &binding)
                {
                    // Each implementation's target and binding in one map
                    // (traits §3.3.10).
                    let rendered = |fixed: &cranelisp_types::ImplBinding| {
                        let target =
                            Type::ADT(record.impl_type.clone(), fixed.target_args().to_vec());
                        crate::message_types::message_types([&target, fixed.binding()])
                    };
                    let [target, fixed] = rendered(&binding);
                    let [prior_target, prior_fixed] = rendered(&prior);
                    return Err(CranelispError::TypeError {
                        message: format!(
                            "impl of trait `{}` for `{target}` fixes the trait's variable to \
                             {fixed}, which disagrees with the implementation it replaces, \
                             which fixes it to {prior_fixed} for `{prior_target}` (spec §7.3.6)",
                            record.trait_name,
                        ),
                        location: ErrorLocation::from_span(span),
                    });
                }
                record.binding = Some(binding);
            }
            settled.push(SettledImpl {
                trait_name: record.trait_name.clone(),
                impl_type: record.impl_type.clone(),
                written,
                replaced,
                span,
            });
            self.current_symbol_table_mut(state)
                .upsert_written_trait_impl(record)?;
        }
        Ok(settled)
    }

    /// Step 8's resolution of the target's bounds (TB24b; traits §3.4): each
    /// `type_constraints` entry goes through the one bound resolver, so an
    /// unknown trait (`(Box :NoSuchTrait a)`) is refused and an argument is
    /// resolved and judged as a parameter's is (traits §3.3.4). A
    /// conventional impl resolves it once in its variable map, so its subject
    /// is the variable every method of the impl sees, and keeps it; a
    /// higher-kinded impl's is checked for existence.
    fn resolve_target_bounds(
        &self,
        state: &mut CheckState,
        impl_: &TraitImpl,
        target: &mut PreparedTarget,
    ) -> Result<(), CranelispError> {
        let module = state.current_module.clone();
        match target {
            PreparedTarget::Conventional(target) => {
                let mut scope = target.var_map.clone();
                for (name, written) in &impl_.type_constraints {
                    let bound =
                        self.resolve_bound(state, written, &mut scope, &module, impl_.span)?;
                    if let Some(subject) = target.var_map.get(name) {
                        target.bounds.push(TargetBound {
                            subject: *subject,
                            bound,
                        });
                    }
                }
            }
            PreparedTarget::Constructor => {
                let mut scope = HashMap::new();
                for (_, written) in &impl_.type_constraints {
                    self.resolve_bound(state, written, &mut scope, &module, impl_.span)?;
                }
            }
        }
        Ok(())
    }

    /// Resolve the bounds every implementation of the cluster writes on its
    /// target, before the first body is checked: a body may be the first to
    /// judge a bound by any of them (traits §3.11).
    pub(crate) fn resolve_cluster_bounds(
        &self,
        state: &mut CheckState,
        pending: &mut PendingTraitImpls<C>,
    ) -> Result<(), CranelispError> {
        for staged in &mut pending.staged {
            let prepared = &mut staged.prepared;
            self.resolve_target_bounds(state, &prepared.impl_, &mut prepared.target)?;
            if let PreparedTarget::Conventional(target) = &prepared.target
                && let Some(held) = state.cluster_targets.iter_mut().find(|held| {
                    held.trait_name == prepared.fq_trait_name
                        && held.constructor == prepared.fq_impl_type
                })
            {
                held.bounds.clone_from(&target.bounds);
            }
        }
        Ok(())
    }

    /// Every method of the impl is written back: its binding leaves the
    /// withheld set (traits §7.0.11). A use its own bodies made of its own
    /// target, owed since `owed_before`, is a use of the same binding, so its
    /// copy unifies with `β` first and can fix it. A receiver that only the
    /// drain decides is not known to be the target, and is left to the drain.
    fn close_binding(
        &self,
        state: &mut CheckState,
        target: &ImplTarget,
        trait_name: &FQTraitName,
        form: Span,
        ordinal: usize,
    ) -> Result<(), CranelispError> {
        let Some((_, beta)) = &target.binding else {
            return Ok(());
        };
        // What its own bodies and its helpers owe (traits §7.0.11 rule 8,
        // points 3 and 5), its helpers those its bodies were resolved to call
        // (R1): the order's edges only order.
        let _ = ordinal;
        let owners = resolved_helpers(state, form);
        let owes = |obligation: &crate::checker::UseObligation| {
            owners.iter().any(|owner| obligation.by.contains(owner))
        };
        let images = state.subst.chain(*beta);
        let target_vars: Vec<TypeId> = target
            .args
            .iter()
            .flat_map(|arg| cranelisp_types::free_vars(&apply(&state.subst, arg)))
            .collect();
        for (owned, copy, span) in take_same_uses(state, owes, &images, &target_vars) {
            let fixed = apply(&state.subst, &Type::Var(owned));
            let used = apply(&state.subst, &Type::Var(copy));
            state.rigid_where_written(span, |state| {
                self.unify_requirement(state, trait_name, &target.self_type, &fixed, &used, span)
            })?;
        }
        state.open_bindings.remove(beta);
        Ok(())
    }

    /// A use of an open method at the method's own instance is a use of the
    /// same result (traits §7.0.11 rule 6): its copy unifies with the result,
    /// so each can decide the other while the body that uses it settles. At
    /// any other instance, or at one only the drain decides, the copy stays
    /// the use's own and the drain discharges it.
    pub(crate) fn rejoin_own_results(&self, state: &mut CheckState) -> Result<(), CranelispError> {
        if state.use_obligations.is_empty() {
            return Ok(());
        }
        let mut open: Vec<(TypeId, HashSet<TypeId>, Vec<TypeId>)> = state
            .declared_impl_methods
            .values()
            .filter_map(|declared| {
                let result = declared.signature.undecided_result?;
                Some((
                    result,
                    state.subst.chain(result),
                    declared.scheme(&state.subst).type_vars,
                ))
            })
            .collect();
        // One order, so a mismatch between two uses always reads the same.
        open.sort_unstable_by_key(|(result, ..)| *result);
        for (_, images, own_vars) in open {
            for (owned, copy, span) in take_same_uses(state, |_| true, &images, &own_vars) {
                let result = apply(&state.subst, &Type::Var(owned));
                state.rigid_where_written(span, |state| {
                    self.unify(
                        state,
                        crate::checker::Expected(&Type::Var(copy)),
                        crate::checker::Actual(&result),
                        span,
                    )
                })?;
            }
        }
        Ok(())
    }

    /// The impl's binding is determined by its target (traits §3.3.2,
    /// "Undetermined, at the impl"): once its bodies are checked,
    /// `fv(apply(subst, β)) ⊆ fv(apply(subst, target)) ∪ W`, with `W` the
    /// cluster's withheld set and what the open group shares. Otherwise the
    /// impl is refused at its form, before any body that names the trait's
    /// methods.
    fn check_binding_determined(
        &self,
        state: &CheckState,
        target: &ImplTarget,
        form: Span,
        fq_trait_name: &FQTraitName,
    ) -> Result<(), CranelispError> {
        let Some((binder, beta)) = &target.binding else {
            return Ok(());
        };
        // Variables the cluster's drain still decides, the held methods' own
        // and those inherited through a callee (inference §3), and those the
        // group's definitions do, are judged at settlement
        // (`publish_pending_impls`).
        let mut allowed = self.drain_withheld_vars(state);
        allowed.extend(self.group_shared_vars(state));
        for arg in &target.args {
            allowed.extend(cranelisp_types::free_vars(&apply(&state.subst, arg)));
        }
        let binding = apply(&state.subst, &Type::Var(*beta));
        if cranelisp_types::free_vars(&binding).is_subset(&allowed) {
            return Ok(());
        }
        Err(undetermined_binding(
            fq_trait_name,
            &target.self_type,
            binder,
            state,
            form,
        ))
    }

    /// Judge the implementations that waited for their group (traits
    /// §7.0.11 rule 8, point 6): every one discharges, then each is judged,
    /// in form order.
    pub(crate) fn judge_waiting_impls(&self, state: &mut CheckState) -> Result<(), CranelispError> {
        let mut waiting = std::mem::take(&mut state.waiting_impls);
        waiting.sort_by_key(|waiting| waiting.ordinal);
        for waiting in &waiting {
            let WaitingImpl {
                target,
                trait_name,
                form,
                ordinal,
            } = waiting;
            self.close_binding(state, target, trait_name, *form, *ordinal)?;
        }
        for WaitingImpl {
            target,
            trait_name,
            form,
            ..
        } in &waiting
        {
            self.check_binding_determined(state, target, *form, trait_name)?;
        }
        Ok(())
    }

    /// Pass 1 for an `impl` form: steps 1–7, deferring the bodies to the
    /// impl-body sweep ([`Self::check_pending_trait_impls`]).
    ///
    /// Two forms of one `(trait, type)` pair refuse the cluster (spec §5.4.5;
    /// `traits.md` §3 step 7, ACT-0985 item 1): the later form is a located
    /// duplicate, or another target on the constructor (§3.7), and nothing of
    /// either is checked or committed. The pending set's key is the one test
    /// that the two meet. Replacement is a later turn's.
    pub(crate) fn stage_pending_trait_impl(
        &self,
        state: &mut CheckState,
        impl_: &TraitImpl,
        pending: &mut PendingTraitImpls<C>,
    ) -> Result<(), CranelispError> {
        let prepared = self.prepare_trait_impl(state, impl_)?;
        if let Some(earlier) = pending.staged.iter().find(|staged| {
            staged.prepared.fq_trait_name == prepared.fq_trait_name
                && staged.prepared.fq_impl_type == prepared.fq_impl_type
        }) {
            let at = earlier.prepared.impl_.span;
            if let (Some(prior), Some(target)) =
                (earlier.prepared.self_type(), prepared.self_type())
            {
                super::target::require_one_target(
                    &prepared.fq_trait_name,
                    &prepared.fq_impl_type,
                    (prior, OtherTarget::Pending(at)),
                    target,
                    impl_.span,
                )?;
            }
            return Err(CranelispError::TypeError {
                message: format!(
                    "duplicate implementation of trait `{}` for type `{}`: this cluster \
                     already implements the pair at {}..{}; a cluster may implement a \
                     trait for a type once (spec §5.4.5)",
                    prepared.fq_trait_name, prepared.fq_impl_type, at.start, at.end
                ),
                location: ErrorLocation::from_span(impl_.span),
            });
        }
        let staged = self.stage_trait_impl(state, prepared, pending.staged.len())?;
        pending.staged.push(staged);
        Ok(())
    }

    /// Open the methods of a binding group's implementations
    /// (`design/typecheck/traits.md` §7.0.2): resolve each method's signature
    /// once, and record the signature as the
    /// method's declared type until its scheme is written back. An unwritten
    /// result is one variable, which the body decides and each use copies; it
    /// joins the cluster's withheld set, so nothing quantifies it while it is
    /// undecided. So does an impl-fixed binding,
    /// which every method of its implementation can decide (§7.0.11).
    fn open_impl_methods(
        &self,
        state: &mut CheckState,
        pending: &PendingTraitImpls<C>,
    ) -> Result<(), CranelispError> {
        state.declared_impl_methods.clear();
        for staged in &pending.staged {
            let PreparedTraitImpl {
                impl_,
                decl,
                fq_trait_name,
                fq_impl_type,
                written_impl,
                target,
                ..
            } = &staged.prepared;
            for method_sig in &decl.methods {
                // A trial opens its one copy; every other method is read
                // from the table (traits §3.10).
                if state
                    .inheritance_trial
                    .as_ref()
                    .is_some_and(|trial| trial.method != method_sig.name)
                {
                    continue;
                }
                let signature = match target {
                    PreparedTarget::Constructor => self.hkt_impl_method_signature(
                        state,
                        decl,
                        method_sig,
                        fq_trait_name,
                        fq_impl_type,
                        impl_.span,
                    )?,
                    PreparedTarget::Conventional(target) => {
                        // The signature is the trait's: its names are spelled,
                        // and resolve, in the trait's home, not the
                        // implementing module (defect 1097).
                        let scope = self.enter_resolution_scope(state, Some(&fq_trait_name.module));
                        let signature =
                            self.impl_method_signature(state, method_sig, target, impl_.span);
                        self.leave_resolution_scope(state, scope);
                        signature?
                    }
                };
                state.drain_withheld.extend(signature.undecided_result);
                let renamed = signature
                    .scope
                    .values()
                    .copied()
                    .chain(signature.bounds.iter().map(|(subject, _)| *subject))
                    .chain(match target {
                        PreparedTarget::Conventional(target) => {
                            target.var_map.values().copied().collect::<Vec<_>>()
                        }
                        PreparedTarget::Constructor => Vec::new(),
                    })
                    .filter(|var| !target.is_binding(*var))
                    .collect::<Vec<TypeId>>();
                state.abstract_vars.extend(renamed.iter().copied());
                let mut bounds = signature.bounds.clone();
                if let PreparedTarget::Conventional(target) = target {
                    bounds.extend(
                        target
                            .bounds
                            .iter()
                            .map(|target| (target.subject, target.bound.clone())),
                    );
                }
                state.declared_impl_methods.insert(
                    FQSymbol {
                        module: written_impl.impl_module.clone(),
                        symbol: Symbol::from(
                            mangle_trait_method(
                                fq_trait_name,
                                method_sig.name.as_ref(),
                                fq_impl_type,
                            )
                            .as_str(),
                        ),
                    },
                    DeclaredImplMethod {
                        signature,
                        renamed,
                        bounds,
                    },
                );
            }
        }
        Ok(())
    }

    /// Close a method's declared type as its scheme is written back: later
    /// uses read the table. What its body left undecided is its own to
    /// quantify, unless a method still open shares it.
    fn close_impl_method(&self, state: &mut CheckState, method: &Symbol) {
        let method = FQSymbol {
            module: state.current_module.clone(),
            symbol: method.clone(),
        };
        if let Some(declared) = state.declared_impl_methods.remove(&method)
            && let Some(result) = declared.signature.undecided_result
        {
            state.drain_withheld.remove(&result);
        }
    }

    /// The signature recorded for `method` as its group opened.
    fn opened_signature(
        &self,
        state: &CheckState,
        method: &Symbol,
        span: Span,
    ) -> Result<ImplMethodSignature, CranelispError> {
        state
            .declared_impl_methods
            .get(&FQSymbol {
                module: state.current_module.clone(),
                symbol: method.clone(),
            })
            .map(|declared| declared.signature.clone())
            .ok_or_else(|| CranelispError::TypeError {
                message: format!("internal: `{method}` is checked before its group opens"),
                location: ErrorLocation::from_span(span),
            })
    }

    /// The impl-body sweep (`traits.md` §3 steps 8–9): check every staged
    /// implementation's bodies in form order, each from `constraints`, the
    /// post-Pass-1 constraint snapshot. On the first failure the failing
    /// implementation is restored and every later one is abandoned.
    pub(crate) fn check_pending_trait_impls(
        &self,
        state: &mut CheckState,
        pending: PendingTraitImpls<C>,
        constraints: &ActiveConstraints,
        checked: &mut Vec<Defn>,
        frame: &mut ImplShellFrame<C>,
    ) -> Result<(), CranelispError> {
        if let Err(error) = self.open_impl_methods(state, &pending) {
            self.abandon_pending_trait_impls(pending, frame);
            return Err(error);
        }
        let mut staged = pending.staged.into_iter();
        while let Some(next) = staged.next() {
            state.active_constraints = constraints.clone();
            state.checking = vec![next.prepared.impl_.span];
            let outcome = self.check_staged_trait_impl(state, next, frame);
            state.checking.clear();
            match outcome {
                Ok(defns) => checked.extend(defns),
                Err(error) => {
                    self.abandon_pending_trait_impls(
                        PendingTraitImpls {
                            staged: staged.collect(),
                        },
                        frame,
                    );
                    return Err(error);
                }
            }
        }
        state.active_constraints = constraints.clone();
        Ok(())
    }

    /// Restore every staged shell, latest first. Used when the cluster fails
    /// before its bodies are checked. Every rollback is attempted; a refusal
    /// is kept by `frame` for the entry's exit to report.
    pub(crate) fn abandon_pending_trait_impls(
        &self,
        pending: PendingTraitImpls<C>,
        frame: &mut ImplShellFrame<C>,
    ) {
        for staged in pending.staged.into_iter().rev() {
            self.abandon_staged_trait_impl(staged, frame);
        }
    }
}

/// The cluster frame's impl shells (row SH-1; `traits.md` §3 step 8): the
/// token of every shell whose implementation checked, in staging order,
/// uncommitted, and the first rollback refusal met by any cleanup of the
/// cluster. Typecheck commits none. The frame is closed exactly once, by
/// [`TypeCheckEnv::close_impl_shell_frame`], on the entry's one exit.
pub(crate) struct ImplShellFrame<C: cranelisp_types::CodeStore> {
    held: Vec<cranelisp_types::StagedImplShell<C>>,
    refused: Option<CranelispError>,
}

impl<C: cranelisp_types::CodeStore> Default for ImplShellFrame<C> {
    fn default() -> Self {
        ImplShellFrame {
            held: Vec::new(),
            refused: None,
        }
    }
}

impl<C: cranelisp_types::CodeStore> ImplShellFrame<C> {
    /// Keep `refusal` unless an earlier one is kept: the first is reported.
    fn refuse(&mut self, refusal: CranelispError) {
        self.refused.get_or_insert(refusal);
    }

    /// Roll `shell` back in `home`'s table, keeping a refusal.
    fn roll_back<L: cranelisp_types::LinkerStore>(
        &mut self,
        env: &TypeCheckEnv<'_, C, L>,
        home: &ModuleFullPath,
        shell: Option<cranelisp_types::StagedImplShell<C>>,
    ) {
        let Some(shell) = shell else {
            return;
        };
        if let Err(refusal) = env
            .symbol_table_mut_in(home)
            .rollback_trait_impl_shell(shell)
        {
            self.refuse(refusal);
        }
    }
}

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Close the cluster frame on the entry's exit (row SH-1).
    ///
    /// - `succeeded`: deposit every held token, in staging order, in the
    ///   table the cluster checked into, for the caller to commit with the
    ///   cluster's publication or roll back on a discard.
    /// - otherwise: roll back every held shell, latest first, in its trait
    ///   home's table, and deposit none. Every rollback is attempted.
    ///
    /// The first rollback refusal of the cluster, from an earlier cleanup of
    /// a pending or failed implementation or from this one, is returned in
    /// place of the cluster's own error: it is reported, never dropped.
    pub(crate) fn close_impl_shell_frame(
        &self,
        state: &mut CheckState,
        mut frame: ImplShellFrame<C>,
        succeeded: bool,
    ) -> Result<(), CranelispError> {
        let held = std::mem::take(&mut frame.held);
        if !succeeded {
            // A failed cluster publishes no record (traits §3.3.3).
            state.pending_impls.clear();
            state.declared_impl_methods.clear();
            state.staged_bindings.clear();
            state.impl_helpers.clear();
            state.waiting_impls.clear();
        }
        if succeeded {
            let mut table = self.current_symbol_table_mut(state);
            for shell in held {
                table.hold_staged_impl_shell(shell);
            }
        } else {
            for shell in held.into_iter().rev() {
                let home = shell.trait_home().clone();
                frame.roll_back(self, &home, Some(shell));
            }
        }
        frame.refused.map_or(Ok(()), Err)
    }

    /// Close `frame` on the exit of `outcome`, as
    /// [`Self::close_impl_shell_frame`] does, and return `outcome`, or the
    /// frame's earliest rollback refusal in its place.
    pub(crate) fn close_impl_shell_frame_with<T>(
        &self,
        state: &mut CheckState,
        frame: ImplShellFrame<C>,
        outcome: Result<T, CranelispError>,
    ) -> Result<T, CranelispError> {
        self.close_impl_shell_frame(state, frame, outcome.is_ok())?;
        outcome
    }
}

/// An `impl` form after registration steps 1–6: resolved, validated and with
/// its defaults synthesised; nothing written.
struct PreparedTraitImpl {
    /// The effective form: for a higher-kinded impl, slot 2 is the bare
    /// constructor (step 2's normalisation).
    impl_: TraitImpl,
    decl: TraitDeclInfo,
    fq_trait_name: FQTraitName,
    fq_impl_type: FQTypeName,
    default_defns: Vec<Defn>,
    written_impl: WrittenTraitImpl,
    target: PreparedTarget,
}

impl PreparedTraitImpl {
    /// The implementing type, its arguments included. `None` for a
    /// higher-kinded trait, whose target is a bare constructor.
    fn self_type(&self) -> Option<&Type> {
        match &self.target {
            PreparedTarget::Conventional(target) => Some(&target.self_type),
            PreparedTarget::Constructor => None,
        }
    }
}

/// How an impl's methods see its target, read from the trait's head once at
/// preparation.
enum PreparedTarget {
    /// A `Plain` or `ImplFixed` trait: every method is checked against the
    /// one instantiation of the target.
    Conventional(ImplTarget),
    /// A higher-kinded trait: the target is a bare constructor, which each
    /// method's signature applies.
    Constructor,
}

impl PreparedTarget {
    /// Whether `var` is the impl's `β`.
    fn is_binding(&self, var: TypeId) -> bool {
        matches!(self, PreparedTarget::Conventional(target)
            if target.binding.as_ref().is_some_and(|(_, beta)| *beta == var))
    }
}

/// An impl's one instantiation of its target (traits §3.3.2). The target's
/// variables and `β` stay flexible in every body: a body may determine `β`,
/// and the undetermined check reads the target from here.
#[derive(Clone, Debug)]
pub(crate) struct ImplTarget {
    /// The target's written variables: a written method's scope starts here.
    var_map: HashMap<Symbol, TypeId>,
    /// The target's resolved type arguments.
    args: Vec<Type>,
    /// The implementing type every signature's `self` resolves to.
    self_type: Type,
    /// For an `ImplFixed` trait, its binder and the impl's binding variable.
    binding: Option<(Symbol, TypeId)>,
    /// The target's bounds, resolved once in `var_map` at step 8 (traits
    /// §3.4): each joins its variable's bounds in every method body.
    bounds: Vec<TargetBound>,
}

impl ImplTarget {
    /// The target a default is read at: an implementing type and a binding
    /// that are both variables.
    pub(super) fn of_default(self_type: Type, binding: Option<(Symbol, TypeId)>) -> Self {
        Self {
            var_map: HashMap::new(),
            args: Vec::new(),
            self_type,
            binding,
            bounds: Vec::new(),
        }
    }

    /// The target's variables under the current substitution, by written
    /// name. A target variable is held, so it is never bound and resolves to
    /// itself.
    fn held_vars(&self, state: &CheckState) -> HashMap<TypeId, Symbol> {
        self.var_map
            .iter()
            .filter_map(|(name, var)| match apply(&state.subst, &Type::Var(*var)) {
                Type::Var(resolved) => Some((resolved, name.clone())),
                _ => None,
            })
            .collect()
    }
}

/// One bound written on an impl target's variable (`(Opt :Show a)`),
/// resolved in the impl's variable map (traits §3.4).
#[derive(Clone, Debug)]
pub(crate) struct TargetBound {
    /// The impl map's variable every method of the impl sees.
    pub(super) subject: TypeId,
    pub(super) bound: cranelisp_types::TraitBound,
}

/// An implementation between its body check and the settlement point
/// ([`CheckState::pending_impls`]; traits §3.3.3): the record preparation
/// built and, for an `ImplFixed` trait, its target arguments and `β`.
#[derive(Debug)]
pub(crate) struct PendingImpl {
    record: WrittenTraitImpl,
    target_args: Vec<Type>,
    binding: Option<(Symbol, TypeId)>,
    /// The target's variables, by written name: held abstract in the drain
    /// and in the discharge of obligations until the impl settles (traits
    /// §3.3.2, "Target variables are held abstract").
    held: HashMap<TypeId, Symbol>,
    /// Each method the form writes, with its definition's span.
    written: Vec<(Symbol, Span)>,
    /// The methods of the implementation this one replaces.
    replaced: Vec<ReplacedMethod>,
    /// The `impl` form, where a refusal at settlement is located.
    span: Span,
}

/// A settled method of an implementation that a later one replaces.
#[derive(Debug)]
pub(crate) struct ReplacedMethod {
    pub(super) method: Symbol,
    /// Its key in the writer's table, which its replacement takes.
    pub(super) key: Symbol,
    pub(super) scheme: Scheme,
}

/// An implementation whose record the settlement point has published: what
/// the checks of its methods' settled types read.
#[derive(Debug)]
pub(crate) struct SettledImpl {
    pub(super) trait_name: FQTraitName,
    pub(super) impl_type: FQTypeName,
    /// Each method the form writes, with its definition's span.
    pub(super) written: Vec<(Symbol, Span)>,
    /// The methods of the implementation this one replaces, in the trait's
    /// order.
    pub(super) replaced: Vec<ReplacedMethod>,
    /// The `impl` form.
    pub(super) span: Span,
}

impl PendingImpl {
    /// The impl's target variables, held abstract until it settles: part
    /// of the one rigid set (`crate::checker::Rigidity`).
    pub(crate) fn held(&self) -> &HashMap<TypeId, Symbol> {
        &self.held
    }

    /// This cluster's pending implementation of `trait_name` for
    /// `impl_type`, when its trait is impl-fixed: its target arguments and
    /// its binding under the substitution so far (traits §3.3.4).
    pub(crate) fn binding_in(
        state: &CheckState,
        trait_name: &FQTraitName,
        impl_type: &FQTypeName,
    ) -> Option<(Vec<Type>, Type)> {
        // A checked implementation's pending entry, else its staged one.
        let (args, beta) = match state.pending_impls.iter().find(|pending| {
            pending.record.trait_name == *trait_name && pending.record.impl_type == *impl_type
        }) {
            Some(pending) => (&pending.target_args, pending.binding.as_ref()?.1),
            // Read only from its own form and its helpers' forms.
            None => state
                .staged_bindings
                .iter()
                .find(|staged| {
                    staged.trait_name == *trait_name
                        && staged.impl_type == *impl_type
                        && owed_by(state, staged.form, staged.ordinal, &state.checking)
                })
                .map(|staged| (&staged.target_args, staged.beta))?,
        };
        Some((
            args.iter().map(|arg| apply(&state.subst, arg)).collect(),
            apply(&state.subst, &Type::Var(beta)),
        ))
    }
}

/// Whether one of `forms` is the implementation's own, `form`, or one of its
/// helpers' (traits §7.0.11 rule 8, points 1 and 5).
fn owed_by(state: &CheckState, form: Span, ordinal: usize, forms: &[Span]) -> bool {
    let helpers = state.impl_helpers.get(&ordinal).into_iter().flatten();
    let mut owner = std::iter::once(form).chain(helpers.map(|(_, helper)| *helper));
    owner.any(|owner| forms.contains(&owner))
}

/// The implementation's form and the forms of the cluster definitions its
/// bodies reach by resolved references, through definitions only (traits
/// §7.0.11 rule 8, R1).
fn resolved_helpers(state: &CheckState, form: Span) -> Vec<Span> {
    let mut reached = vec![form];
    let mut next = 0;
    while let Some(&from) = reached.get(next) {
        next += 1;
        let references = state
            .body_references
            .iter()
            .filter(|(by, _)| by.contains(&from))
            .flat_map(|(_, references)| references);
        for reference in references {
            if reference.module == state.current_module
                && let Some(&definition) = state.cluster_definitions.get(&reference.symbol)
                && !reached.contains(&definition)
            {
                reached.push(definition);
            }
        }
    }
    reached
}

/// An implementation whose verdict waits for its group to close (traits
/// §7.0.11 rule 8, point 6).
#[derive(Clone, Debug)]
pub(crate) struct WaitingImpl {
    target: ImplTarget,
    trait_name: FQTraitName,
    form: Span,
    ordinal: usize,
}

/// A staged implementation's target and binding, open from staging.
#[derive(Clone, Debug)]
pub(crate) struct StagedBinding {
    ordinal: usize,
    form: Span,
    trait_name: FQTraitName,
    impl_type: FQTypeName,
    target_args: Vec<Type>,
    beta: TypeId,
}

/// An implementation method's signature as its body is checked against it.
#[derive(Clone, Debug)]
pub(crate) struct ImplMethodSignature {
    pub(super) param_types: Vec<Type>,
    pub(super) ret_ty: Type,
    pub(super) bounds: Vec<(TypeId, cranelisp_types::TraitBound)>,
    /// The signature's written variables, the binder as the impl's `β`.
    pub(super) scope: HashMap<Symbol, TypeId>,
    /// The variable standing for an unwritten result.
    undecided_result: Option<TypeId>,
}

/// Take, from the obligations `owes` selects, each copy of one of
/// `images` that a use at the owner's own instance made: one whose renaming
/// leaves every one of `own_vars` as it is. What else such a use copied stays
/// owed.
fn take_same_uses(
    state: &mut CheckState,
    owes: impl Fn(&crate::checker::UseObligation) -> bool,
    images: &HashSet<TypeId>,
    own_vars: &[TypeId],
) -> Vec<(TypeId, TypeId, Span)> {
    let mut same = Vec::new();
    for mut obligation in std::mem::take(&mut state.use_obligations) {
        if !owes(&obligation) {
            state.use_obligations.push(obligation);
            continue;
        }
        let own_instance = own_vars.iter().all(|var| {
            obligation
                .renaming
                .get(var)
                .is_some_and(|used| apply(&state.subst, used) == Type::Var(*var))
        });
        if own_instance {
            obligation.copies.retain(|(owned, copy)| {
                let taken = images.contains(owned);
                if taken {
                    same.push((*owned, *copy, obligation.span));
                }
                !taken
            });
        }
        if !obligation.copies.is_empty() {
            state.use_obligations.push(obligation);
        }
    }
    for (_, copy, _) in &same {
        state.drain_withheld.remove(copy);
    }
    same
}

/// A method of the binding group being checked, between the group's opening
/// and the writeback of its scheme ([`CheckState::declared_impl_methods`]).
#[derive(Clone, Debug)]
pub(crate) struct DeclaredImplMethod {
    signature: ImplMethodSignature,
    /// The receiver's variables and the method's own, renamed at each use.
    /// Every other variable is undecided: a use copies it.
    renamed: Vec<TypeId>,
    /// The signature's bounds and the target's.
    bounds: Vec<(TypeId, cranelisp_types::TraitBound)>,
}

impl DeclaredImplMethod {
    /// The declared type under `subst`, as the scheme a use instantiates.
    pub(crate) fn scheme(&self, subst: &cranelisp_types::Subst) -> Scheme {
        let mut type_vars: Vec<TypeId> = self
            .renamed
            .iter()
            .flat_map(|var| cranelisp_types::free_vars(&apply(subst, &Type::Var(*var))))
            .collect();
        type_vars.sort_unstable();
        type_vars.dedup();
        let mut constraints: HashMap<TypeId, Vec<cranelisp_types::TraitBound>> = HashMap::new();
        for (subject, bound) in &self.bounds {
            if let Type::Var(subject) = apply(subst, &Type::Var(*subject)) {
                constraints
                    .entry(subject)
                    .or_default()
                    .push(scheme::instantiate_bound(subst, bound));
            }
        }
        Scheme {
            type_vars,
            constraints,
            ty: apply(
                subst,
                &Type::Fn(
                    self.signature.param_types.clone(),
                    Box::new(self.signature.ret_ty.clone()),
                ),
            ),
        }
    }
}

/// The frame [`TypeCheckEnv::check_defn_body_with_types`] installs, stated by
/// its caller (inference §4.3).
pub(crate) enum ExplicitTypesFrame {
    /// A monomorphisation recheck: concrete parameter types, the template's
    /// written scope at the instance (monomorphisation §3.7.1), nothing
    /// rigid.
    MonoRecheck {
        written_var_scope: HashMap<Symbol, TypeId>,
    },
    /// An implementation method body, written or an inherited copy.
    ImplementationMethod {
        /// The target's variable map for a written method; the trait
        /// signature's scope, with the binder as `β`, for an inherited copy.
        written_var_scope: HashMap<Symbol, TypeId>,
        /// The signature's method-local variables and the target's.
        rigid_vars: HashSet<TypeId>,
        /// The target's variables, by written name.
        held_vars: HashMap<TypeId, Symbol>,
        /// The method a refusal at settlement names; none for a default's
        /// reading.
        conformance: Option<crate::checker::ImplMethodIdentity>,
    },
}

/// A prepared implementation whose shell is staged and whose bodies wait for
/// the impl-body sweep.
struct StagedTraitImpl<C: cranelisp_types::CodeStore> {
    prepared: PreparedTraitImpl,
    /// `None` in a trial, which stages no shell (traits §3.10).
    shell: Option<cranelisp_types::StagedImplShell<C>>,
    /// Its position among the cluster's `impl` forms, in form order: the
    /// occurrence's identity in the dependency order, independent of where
    /// its source sits.
    ordinal: usize,
}

/// The cluster's staged implementations, in form order, between Pass 1 and
/// the impl-body sweep. Consumed by the sweep or by abandonment.
pub(crate) struct PendingTraitImpls<C: cranelisp_types::CodeStore> {
    staged: Vec<StagedTraitImpl<C>>,
}

impl<C: cranelisp_types::CodeStore> Default for PendingTraitImpls<C> {
    fn default() -> Self {
        PendingTraitImpls { staged: Vec::new() }
    }
}

impl<C: cranelisp_types::CodeStore> PendingTraitImpls<C> {
    /// One order node per staged implementation (`typecheck.md` §5.4,
    /// "Implementations are nodes of the order"), identified by its ordinal
    /// among the cluster's `impl` forms: its trait's methods by canonical
    /// identity, and the default bodies it inherits with the trait's home,
    /// the scope they are spelled in.
    pub(crate) fn order_nodes(&self) -> Vec<crate::program::ImplOrderNode> {
        self.staged
            .iter()
            .map(|staged| {
                let prepared = &staged.prepared;
                let home = prepared.fq_trait_name.module.clone();
                crate::program::ImplOrderNode {
                    ordinal: staged.ordinal,
                    trait_name: prepared.fq_trait_name.clone(),
                    target_bounds: match &prepared.target {
                        PreparedTarget::Conventional(target) => target
                            .bounds
                            .iter()
                            .map(|target| target.bound.trait_name.clone())
                            .collect(),
                        PreparedTarget::Constructor => Vec::new(),
                    },
                    trait_methods: prepared
                        .decl
                        .methods
                        .iter()
                        .map(|method| FQSymbol {
                            module: home.clone(),
                            symbol: cranelisp_types::member_key(
                                prepared.decl.name.as_ref(),
                                method.name.as_ref(),
                            ),
                        })
                        .collect(),
                    inherited: prepared
                        .default_defns
                        .iter()
                        .flat_map(|defn| &defn.variants)
                        .map(|variant| {
                            (
                                variant
                                    .params
                                    .iter()
                                    .map(|(name, _)| name.clone())
                                    .collect(),
                                variant.body.clone(),
                            )
                        })
                        .collect(),
                    home,
                }
            })
            .collect()
    }

    /// Take the staged implementations whose ordinals are in `ordinals`,
    /// leaving the rest pending, both in form order.
    pub(crate) fn take(&mut self, ordinals: &[usize]) -> PendingTraitImpls<C> {
        let (taken, kept) = std::mem::take(&mut self.staged)
            .into_iter()
            .partition(|staged| ordinals.contains(&staged.ordinal));
        self.staged = kept;
        PendingTraitImpls { staged: taken }
    }

    /// Open every staged implementation's binding for the whole cluster,
    /// before any body (traits §7.0.11 rule 8, point 1): each body that reads
    /// it gets an undecided copy and owes it.
    pub(crate) fn open_staged_bindings(&self, state: &mut CheckState) {
        state.open_bindings.clear();
        state.staged_bindings.clear();
        for staged in &self.staged {
            if let PreparedTarget::Conventional(target) = &staged.prepared.target
                && let Some((_, beta)) = &target.binding
            {
                state.open_bindings.insert(*beta);
                state.staged_bindings.push(StagedBinding {
                    ordinal: staged.ordinal,
                    form: staged.prepared.impl_.span,
                    trait_name: staged.prepared.fq_trait_name.clone(),
                    impl_type: staged.prepared.fq_impl_type.clone(),
                    target_args: target.args.clone(),
                    beta: *beta,
                });
            }
        }
    }

    /// Whether every staged implementation has been taken.
    pub(crate) fn is_empty(&self) -> bool {
        self.staged.is_empty()
    }
}

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Check that all required methods are provided in the impl.
    fn check_impl_methods_present(
        &self,
        _state: &CheckState,
        decl: &TraitDeclInfo,
        impl_: &TraitImpl,
    ) -> Result<(), CranelispError> {
        let provided: std::collections::HashSet<&str> =
            impl_.methods.iter().map(|m| m.name.as_ref()).collect();

        for method_sig in &decl.methods {
            // Skip methods with defaults
            if method_default_body(method_sig).is_some() {
                continue;
            }
            if !provided.contains(method_sig.name.as_ref()) {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "impl {} for {}: missing required method {}",
                        decl.name,
                        impl_target_name_or_panic(&impl_.target),
                        method_sig.name
                    ),
                    location: ErrorLocation::from_span(impl_.span),
                });
            }
        }

        Ok(())
    }

    /// Type-check a single impl method.
    ///
    /// Clones the method defn, type-checks the body, annotates the clone
    /// with resolved calls and inferred types from side maps, applies final
    /// substitution, and writes the annotated defn to `ModuleEntry::Def.ast`
    /// under the mangled name.
    #[allow(clippy::too_many_arguments)]
    fn check_impl_method(
        &self,
        state: &mut CheckState,
        decl: &TraitDeclInfo,
        impl_: &TraitImpl,
        method_defn: &Defn,
        fq_trait_name: &FQTraitName,
        fq_impl_type: &FQTypeName,
        target: &PreparedTarget,
    ) -> Result<Defn, CranelispError> {
        // Look up the method signature from the trait by the defn's (unmangled) name.
        let method_sig = decl
            .methods
            .iter()
            .find(|m| m.name == method_defn.name)
            .ok_or_else(|| CranelispError::TypeError {
                message: format!(
                    "method {} not found in trait {}",
                    method_defn.name, decl.name
                ),
                location: ErrorLocation::from_span(method_defn.span),
            })?;
        // `home: None` — an explicit impl-provided method body is correct in the
        // writer's (current) module scope; no defining-module switch (D1, S86).
        self.check_impl_method_with_sig(
            state,
            decl,
            impl_,
            method_defn,
            method_sig,
            false,
            None,
            fq_trait_name,
            fq_impl_type,
            target,
        )
    }

    /// Type-check an impl method (or default method) given an explicit trait method sig.
    ///
    /// `is_default_mangled` = true indicates the `method_defn.name` is already mangled
    /// (`Trait.method$Type`) as generated by `generate_default_methods`. In that case
    /// the existing name is used as the symbol-table key; otherwise the mangled name is
    /// built from canonical `fq_trait_name.name + method_defn.name + fq_impl_type`;
    /// the as-written `impl_.trait_name` is never a mangle input.
    ///
    /// `home` is `Some(trait_defining_module)` for a SYNTHESIZED default-method body
    /// (D1, S86): the body's free names (a bare primitive like `add-i64`, another
    /// trait method) live in the trait's DEFINING module, not the impl-writer's
    /// (caller's) module. `state.current_module` is saved and switched to `home`
    /// around the body check, then restored — mirroring `recheck_body_for_mono`'s
    /// FIXME-0355 switch. `None` (an explicit impl-provided method) leaves the
    /// current module unchanged: the writer's lexical scope is correct for it.
    #[allow(clippy::too_many_arguments)]
    fn check_impl_method_with_sig(
        &self,
        state: &mut CheckState,
        decl: &TraitDeclInfo,
        impl_: &TraitImpl,
        method_defn: &Defn,
        method_sig: &TraitMethodSig,
        is_default_mangled: bool,
        home: Option<&ModuleFullPath>,
        fq_trait_name: &FQTraitName,
        fq_impl_type: &FQTypeName,
        target: &PreparedTarget,
    ) -> Result<Defn, CranelispError> {
        for variant in &method_defn.variants {
            if variant.params.len() != method_sig.params.len() {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "impl method `{}` has {} parameter{}, but trait `{}` declares {}",
                        method_defn.name,
                        variant.params.len(),
                        if variant.params.len() == 1 { "" } else { "s" },
                        decl.name,
                        method_sig.params.len(),
                    ),
                    location: ErrorLocation::from_span(variant.span),
                });
            }
        }

        // The table key. A default's name is already mangled by
        // `generate_default_methods`; a written method's is mangled here, in
        // lock-step with the dispatch site (`mangle_trait_method`).
        let mangled_sym = if is_default_mangled {
            method_defn.name.clone()
        } else {
            Symbol::from(
                mangle_trait_method(fq_trait_name, method_defn.name.as_ref(), fq_impl_type)
                    .as_str(),
            )
        };
        let signature = self.opened_signature(state, &mangled_sym, method_defn.span)?;

        // The kind was read from the declaration at preparation (§5.1;
        // Principle 24): a `Constructor` head is higher-kinded.
        let target = match target {
            PreparedTarget::Constructor => {
                return self.check_hkt_impl_method(
                    state,
                    decl,
                    method_defn,
                    method_sig,
                    signature,
                    mangled_sym,
                    fq_trait_name,
                    fq_impl_type,
                );
            }
            PreparedTarget::Conventional(target) => target,
        };

        // `self` is the impl's one target and the binder is the impl's `β`;
        // every other variable the signature writes is the method's own
        // (traits §3.3.2). The trait's variables and the impl's are separate
        // binders (spec §7.3.6).
        let ImplMethodSignature {
            param_types,
            ret_ty,
            bounds: sig_bounds,
            scope: sig_map,
            undecided_result: _,
        } = signature;

        // The implementation-method frame (inference §4.3): every
        // method-local variable of the signature is rigid, bare or bounded,
        // and a bounded one carries its bound into the body. The target's
        // variables are held abstract and distinct (ruling Q-0059). `β`
        // stays flexible.
        let binding_var = target.binding.as_ref().map(|(_, beta)| *beta);
        let held_vars = target.held_vars(state);
        let rigid_vars: HashSet<TypeId> = sig_map
            .values()
            .copied()
            .filter(|var| Some(*var) != binding_var)
            .chain(sig_bounds.iter().map(|(subject, _)| *subject))
            .filter_map(|var| match apply(&state.subst, &Type::Var(var)) {
                Type::Var(resolved) => Some(resolved),
                _ => None,
            })
            .chain(held_vars.keys().copied())
            .collect();
        for (subject, bound) in sig_bounds {
            state
                .active_constraints
                .add(subject, bound, method_defn.span);
        }
        // The target's bounds join their variables' bounds in every body, so
        // generalisation lifts them into each method's scheme, and they are
        // kept for a held method's settlement (traits §3.4).
        for target_bound in &target.bounds {
            state.active_constraints.add(
                target_bound.subject,
                target_bound.bound.clone(),
                impl_.span,
            );
            state.body_constraints.add(
                target_bound.subject,
                target_bound.bound.clone(),
                impl_.span,
            );
        }
        // A written method's scope is the target's variable map; an inherited
        // copy's body is written in the trait's scope, where the binder is `β`.
        let written_var_scope = if is_default_mangled {
            sig_map
        } else {
            target.var_map.clone()
        };

        // Clone the method defn and check the body with the mutable copy.
        //
        // D1 (S86): for a SYNTHESIZED default-method body (`home: Some(trait_home)`),
        // switch `state.current_module` into the trait's defining module around the
        // body check so the body's free names (a bare primitive, another trait
        // method) resolve in the defining module's import context — not the
        // impl-writer's, where they may be out of scope (`undefined variable:
        // add-i64`). Mirrors `recheck_body_for_mono`'s FIXME-0355 switch. The
        // module is restored before the mangled-name writeback so the annotated
        // defn lands in the writer's table as before. `None` leaves the module
        // unchanged (an explicit impl-provided method is correct in the writer's
        // scope).
        let saved_scope = self.enter_resolution_scope(state, home);
        let body_module = state.current_module.clone();
        // An impl/default body settles in the cluster's deferring scope: its
        // overload work joins the cluster's finalize drain, after every
        // multi-signature family has settled (defect 1074).
        let mut method_clone = method_defn.clone();
        let body_result = self.check_defn_body_with_types(
            state,
            &mut method_clone,
            &param_types,
            &ret_ty,
            crate::candidate_selection::BodySettlementScope::TopLevel,
            ExplicitTypesFrame::ImplementationMethod {
                written_var_scope,
                rigid_vars,
                held_vars,
                conformance: Some(crate::checker::ImplMethodIdentity {
                    trait_name: decl.name.clone(),
                    method: method_sig.name.clone(),
                    impl_type: fq_impl_type.clone(),
                }),
            },
        );

        // Restore the writer's module before the writeback (unconditional, mirrors
        // `recheck_body_for_mono`'s save/restore discipline).
        self.leave_resolution_scope(state, saved_scope);

        let user_fn_refs = body_result.map_err(|error| {
            impl_conformance_error(error, &decl.name, &method_sig.name, fq_impl_type)
        })?;

        self.finalize_impl_method_writeback(
            state,
            method_defn,
            &method_clone,
            mangled_sym,
            &param_types,
            &ret_ty,
            &user_fn_refs,
            &body_module,
            fq_trait_name,
            fq_impl_type,
            crate::checker::ImplMethodIdentity {
                trait_name: decl.name.clone(),
                method: method_sig.name.clone(),
                impl_type: fq_impl_type.clone(),
            },
        )
    }

    /// Shared tail of `check_impl_method_with_sig` / `check_hkt_impl_method`.
    ///
    /// Both methods, after checking the method body with concrete param/return
    /// types, select facts for that exact body's spans, annotate a fresh `Defn`
    /// clone with those types + resolved calls, apply the final substitution,
    /// and write the annotated `DefnVariant` into the symbol table (inserting a
    /// concrete-scheme `Def` entry if one doesn't already exist). Exact body
    /// spans, rather than a before-key snapshot, remain correct when separately
    /// parsed forms reuse source offsets; user references come directly from its
    /// completed `BodyFrame`.
    ///
    /// **Callee edges (FIXME 0472).** These Pass-1 bodies settle at this local
    /// seam rather than entering the module body ledger. Their exact canonical
    /// callees are harvested here and passed through the same checked-settlement
    /// call as the AST/view; there is no post-publication callee write.
    ///
    /// The symbol table entry may not yet exist because `register_trait_impl`
    /// runs during Pass 1's TraitImpl processing, BEFORE the mangled-name Defns
    /// are iterated through `check_form_register` (which calls
    /// `register_defn_signature` to create the Def entry). We insert a fresh Def
    /// entry here so that:
    ///   1. `ast: Some(annotated)` persists through later `register_defn_signature`
    ///      (which now preserves existing ast).
    ///   2. `check_form_body_single_defn` short-circuits on `ast: Some(_)`,
    ///      avoiding spurious re-inference that would acquire trait constraints
    ///      on fresh type vars and mark the method as a constrained_fn — which
    ///      would cause codegen to skip it, leaving a null GOT slot → SIGSEGV.
    #[allow(clippy::too_many_arguments)]
    fn finalize_impl_method_writeback(
        &self,
        state: &mut CheckState,
        method_defn: &Defn,
        method_clone: &Defn,
        mangled_sym: Symbol,
        param_types: &[Type],
        ret_ty: &Type,
        user_fn_refs: &HashMap<Span, FQSymbol>,
        body_module: &ModuleFullPath,
        fq_trait_name: &FQTraitName,
        fq_impl_type: &FQTypeName,
        conformance: crate::checker::ImplMethodIdentity,
    ) -> Result<Defn, CranelispError> {
        let mut body_spans = HashSet::new();
        crate::program::collect_expr_spans(method_clone.body(), &mut body_spans);
        // The just-completed body overwrote every fact at its own source spans.
        // Selecting by exact membership avoids both cross-body leakage and the
        // repeated-offset hole of before-key delta extraction.
        let method_mr: HashMap<Span, ResolvedCall> = state
            .method_resolutions
            .resolved_calls
            .iter()
            .filter(|(span, _)| body_spans.contains(span))
            .map(|(span, res)| (*span, res.clone()))
            .collect();
        let method_et: HashMap<Span, Type> = state
            .expr_types
            .iter()
            .filter(|(span, _)| body_spans.contains(span))
            .map(|(span, ty)| (*span, apply(&state.subst, ty)))
            .collect();

        // Annotate the clone with types and resolved calls from delta,
        // then apply final substitution to resolve Var(N) type variables
        let mut annotated = Defn {
            name: mangled_sym.clone(),
            docstring: method_clone.docstring.clone(),
            variants: vec![DefnVariant {
                params: method_clone.params().to_vec(),
                body: method_clone.body().clone(),
                span: method_clone.span,
            }],
            visibility: Visibility::Public,
            span: method_clone.span,
        };
        crate::program::annotate_defn_from_maps(&mut annotated, &method_et, &method_mr);
        crate::program::apply_subst_to_defn(&state.subst, &mut annotated);

        // Write the fully annotated defn to ModuleEntry::Def.ast.
        let fn_type = apply(
            &state.subst,
            &Type::Fn(param_types.to_vec(), Box::new(ret_ty.clone())),
        );
        // A method whose body has overload or auto-curry work queued for the
        // cluster's drain is settled once, from the drained substitution,
        // before monomorphisation (design/typecheck/traits.md §3 step 8;
        // defect 1074; Principle 26). A pending item is closed when its types
        // share no variable with the parameters, and the drain decides it;
        // otherwise it is open and each instance's recheck decides it. The
        // declared scheme generalises over every free variable except those
        // the closed items reach, so a receiver variable (F2) stays
        // quantified and a variable the drain will bind is shared by every
        // use until it does. Such a method is held, never settled here.
        self.close_impl_method(state, &mangled_sym);
        let crate::checker::QueuedDrainWork {
            withheld,
            any: has_drain_work,
        } = self.queued_drain_work(state, &body_spans, &fn_type);
        state.drain_withheld.extend(withheld);
        let method_scheme = self.generalize(state, &fn_type);
        // A method with a value whose type reaches a variable the drain or
        // the open group decides, through its own items or a callee's, is held
        // as one with drain work is.
        let has_drain_work = has_drain_work
            || std::iter::once(&method_scheme.ty)
                .chain(method_et.values())
                .any(|ty| self.reaches_drain_withheld(state, ty));
        let ast_variant: Option<DefnVariant> = annotated.variants.first().cloned();
        if let Some(variant) = ast_variant.as_ref().filter(|_| !has_drain_work) {
            self.refuse_ambiguous_impl_method(state, &method_scheme, &variant.body, &conformance)?;
        }
        // A concrete method with no drain work builds its concrete-boundary
        // view now, from the annotated, subst-resolved body (FIXME 0392).
        let codegen_view: Option<MonoDefnVariant> = match ast_variant
            .as_ref()
            .filter(|_| method_scheme.ty.is_concrete() && !has_drain_work)
        {
            Some(v) => crate::program::build_concrete_codegen_view(
                &mangled_sym,
                v,
                &method_scheme,
                &state.method_resolutions.pattern_ctors,
                &state.method_resolutions.var_refs,
                &state.method_resolutions.apply_refs,
            )?,
            None => None,
        };
        // Harvest before taking the table guard. `body_module` is the module in
        // which inference ran, so a default body's local SigDispatch keeps the
        // trait-home identity even after `state.current_module` is restored to
        // the impl writer.
        let callees = self.harvest_callees_in_module(&method_mr, user_fn_refs, body_module);
        // FD1's invariant 2, where an implementation method's callees are
        // finished; a later dispatch edge only adds to them.
        #[cfg(test)]
        self.assert_markers_have_edges(
            &FQSymbol {
                module: body_module.clone(),
                symbol: mangled_sym.clone(),
            },
            None,
            &body_spans,
            &[&state.method_resolutions.var_refs],
            &callees,
        );
        let Some(ast) = ast_variant else {
            return Ok(annotated);
        };
        let shell = FQSymbol {
            module: fq_trait_name.module.clone(),
            symbol: trait_impl_key(fq_impl_type, fq_trait_name),
        };
        let mut st = self.current_symbol_table_mut(state);
        st.declare(
            mangled_sym.clone(),
            method_scheme.clone(),
            method_defn
                .params()
                .iter()
                .map(|(n, _)| n.clone())
                .collect(),
            method_defn.docstring.clone(),
            0,
            CallableOrigin::TraitMethod {
                shell,
                trait_name: fq_trait_name.clone(),
                impl_type: fq_impl_type.clone(),
            },
            Visibility::Public,
        )
        .map_err(crate::result::lifecycle_error)?;
        if has_drain_work {
            drop(st);
            state.pending_impl_views.insert(
                mangled_sym.clone(),
                crate::checker::PendingImplView {
                    scheme: method_scheme,
                    ast,
                    callees,
                    conformance,
                },
            );
        } else if method_scheme.ty.is_concrete() {
            let Some(view) = codegen_view else {
                return Ok(annotated);
            };
            st.settle_checked_concrete(&mangled_sym, method_scheme, ast, view, callees)
                .map_err(crate::result::lifecycle_error)?;
        } else {
            let kind = if method_scheme.constraints.is_empty() {
                TemplateKind::Parametric
            } else {
                TemplateKind::Constrained
            };
            st.settle_checked_template(&mangled_sym, method_scheme, ast, kind, callees)
                .map_err(crate::result::lifecycle_error)?;
        }

        Ok(annotated)
    }

    /// Type-check an HKT impl method.
    ///
    /// For `(impl Functor Option (defn fmap [func opt] ...))`:
    /// - The constructor variable `f` maps to the impl target `Option`
    /// - `(f a)` in the signature resolves to `(Option a)` via ADT application
    ///
    /// Same clone-annotate-write pattern as `check_impl_method`.
    #[allow(clippy::too_many_arguments)]
    fn check_hkt_impl_method(
        &self,
        state: &mut CheckState,
        decl: &TraitDeclInfo,
        method_defn: &Defn,
        method_sig: &TraitMethodSig,
        signature: ImplMethodSignature,
        mangled_sym: Symbol,
        fq_trait_name: &FQTraitName,
        fq_impl_type: &FQTypeName,
    ) -> Result<Defn, CranelispError> {
        let ImplMethodSignature {
            param_types,
            ret_ty,
            scope: type_var_map,
            ..
        } = signature;

        // Clone the method defn and check the body with the mutable copy. Its
        // overload work joins the cluster's drain (defect 1074).
        // The implementation-method frame (inference §4.3): the signature's
        // method-local variables are rigid; an HKT trait has no binder.
        let rigid_vars: HashSet<TypeId> = type_var_map
            .values()
            .filter_map(|var| match apply(&state.subst, &Type::Var(*var)) {
                Type::Var(resolved) => Some(resolved),
                _ => None,
            })
            .collect();
        let mut method_clone = method_defn.clone();
        let body_result = self.check_defn_body_with_types(
            state,
            &mut method_clone,
            &param_types,
            &ret_ty,
            crate::candidate_selection::BodySettlementScope::TopLevel,
            ExplicitTypesFrame::ImplementationMethod {
                written_var_scope: HashMap::new(),
                rigid_vars,
                held_vars: HashMap::new(),
                conformance: Some(crate::checker::ImplMethodIdentity {
                    trait_name: decl.name.clone(),
                    method: method_sig.name.clone(),
                    impl_type: fq_impl_type.clone(),
                }),
            },
        );
        let user_fn_refs = body_result.map_err(|error| {
            impl_conformance_error(error, &decl.name, &method_sig.name, fq_impl_type)
        })?;

        let body_module = state.current_module.clone();

        self.finalize_impl_method_writeback(
            state,
            method_defn,
            &method_clone,
            mangled_sym,
            &param_types,
            &ret_ty,
            &user_fn_refs,
            &body_module,
            fq_trait_name,
            fq_impl_type,
            crate::checker::ImplMethodIdentity {
                trait_name: decl.name.clone(),
                method: method_sig.name.clone(),
                impl_type: fq_impl_type.clone(),
            },
        )
    }

    /// A higher-kinded implementation method's signature: each application
    /// of the constructor variable is the target's application, and the
    /// dispatch parameter is the implementing type.
    fn hkt_impl_method_signature(
        &self,
        state: &mut CheckState,
        decl: &TraitDeclInfo,
        method_sig: &TraitMethodSig,
        fq_trait_name: &FQTraitName,
        fq_impl_type: &FQTypeName,
        span: Span,
    ) -> Result<ImplMethodSignature, CranelispError> {
        // Build con_var_map: constructor variable name -> resolve to ADT name
        // For HKT impls, we substitute constructor vars with the target ADT via
        // the HKT-impl sig wrapper, which produces concrete ADT types.
        let mut type_var_map: HashMap<Symbol, TypeId> = HashMap::new();
        let con_params = constructor_params(&decl.head);

        // Determine the arity of the constructor from the trait signature
        let arity = con_params
            .iter()
            .find_map(|p| con_var_arity(decl, p))
            .expect("invariant: HKT trait must use constructor param in Applied position");

        // Build the concrete self type: ADT(target, [fresh_vars...])
        let type_arg_vars: Vec<Type> = (0..arity).map(|_| self.fresh_var_id().0).collect();
        // Phase B Part 1.4(3): HKT impls may target ADT-shaped types only
        // (intrinsics have no type parameters and don't carry HKT shape).
        // Still use the centralised resolver to get a typed error if the
        // target is unknown.
        // The identity preparation selected, carried in (Principle 24).
        let target_fqtn = fq_impl_type.clone();
        let concrete_self = Type::ADT(target_fqtn.clone(), type_arg_vars);
        // The signature is the trait's: it resolves in the trait's home.
        let sig_module = fq_trait_name.module.clone();

        // Build param types using HKT-aware resolution that substitutes
        // constructor variable applications with concrete ADT applications
        // (FIXME 0590 — the ONE resolver via the HKT-impl sig wrapper).
        let param_types: Vec<Type> = method_sig
            .params
            .iter()
            .map(|(_, p)| {
                self.resolve_hkt_impl_type_expr(
                    p,
                    &mut type_var_map,
                    &sig_module,
                    &con_params,
                    &target_fqtn,
                    span,
                )
                .map_err(|failure| failure.into_form_error(state))
            })
            .collect::<Result<Vec<_>, _>>()?;

        let ret_ty = self
            .resolve_hkt_impl_type_expr(
                method_result_constraint(method_sig).expect("HKT methods are required"),
                &mut type_var_map,
                &sig_module,
                &con_params,
                &target_fqtn,
                span,
            )
            .map_err(|failure| failure.into_form_error(state))?;

        // Pre-unify the dispatch parameter with the concrete self type
        if let Some(param_idx) = method_sig.hkt_param_index
            && let Some(param_ty) = param_types.get(param_idx)
        {
            self.unify(
                state,
                crate::checker::Expected(param_ty),
                crate::checker::Actual(&concrete_self),
                span,
            )?;
        }

        Ok(ImplMethodSignature {
            param_types,
            ret_ty,
            bounds: Vec::new(),
            scope: type_var_map,
            undecided_result: None,
        })
    }

    /// A conventional implementation method's signature: the trait's
    /// signature with `self` as the impl's target, its binder as the impl's
    /// `β` (traits §3.3.2), each parameter through the one parameter-annotation
    /// path. Returns the bounds the signature writes, each on its subject,
    /// for the body to hold.
    pub(super) fn impl_method_signature(
        &self,
        state: &mut CheckState,
        method_sig: &TraitMethodSig,
        target: &ImplTarget,
        span: Span,
    ) -> Result<ImplMethodSignature, CranelispError> {
        let mut scope: HashMap<Symbol, TypeId> = target.binding.iter().cloned().collect();
        let sig_map = &mut scope;
        let mut undecided_result = None;
        let mut bounds = Vec::new();
        let mut param_types = Vec::with_capacity(method_sig.params.len());
        for (_, written) in &method_sig.params {
            let annotation = self.resolve_param_annotation(
                state,
                written,
                sig_map,
                Some(&target.self_type),
                span,
            )?;
            bounds.extend(annotation.bounds);
            param_types.push(annotation.ty);
        }
        let module = state.current_module.clone();
        let tail_bounds = std::cell::RefCell::new(Vec::new());
        let ret_ty = match method_result_constraint(method_sig) {
            Some(ret) => self
                .resolve_trait_sig_type_expr(
                    ret,
                    sig_map,
                    &module,
                    &target.self_type,
                    &[],
                    &tail_bounds,
                    span,
                )
                .map_err(|failure| failure.into_form_error(state))?,
            None => {
                let (result, var) = self.fresh_var_id();
                undecided_result = Some(var);
                result
            }
        };
        for written in tail_bounds.into_inner() {
            let bound = self.resolve_bound(state, &written.bound, sig_map, &module, span)?;
            bounds.push((written.subject_var, bound));
        }
        Ok(ImplMethodSignature {
            param_types,
            ret_ty,
            bounds,
            scope,
            undecided_result,
        })
    }

    /// An implementation method's written parameter annotations conform to
    /// its signature (spec §5.4.5; traits §3.3.2). Each resolves through the
    /// one parameter-annotation path in the body's written scope and unifies
    /// with the signature's parameter, the signature expected. A bound it
    /// writes is judged, never added: its subject is a nominal type with the
    /// trait's impl, or a variable that already carries the bound.
    fn check_impl_param_annotations(
        &self,
        state: &mut CheckState,
        defn: &Defn,
        param_types: &[Type],
    ) -> Result<(), CranelispError> {
        let span = defn.span;
        for ((param, written), expected) in defn.params().iter().zip(param_types) {
            let Some(written) = written else { continue };
            let mut scope = state
                .body_frame
                .written_var_scope
                .take()
                .unwrap_or_default();
            let annotation = self.resolve_param_annotation(state, written, &mut scope, None, span);
            state.body_frame.written_var_scope = Some(scope);
            let annotation = annotation?;
            self.unify(
                state,
                crate::checker::Expected(expected),
                crate::checker::Actual(&annotation.ty),
                span,
            )?;
            for (subject, bound) in &annotation.bounds {
                self.judge_impl_param_bound(state, param, *subject, bound, span)?;
            }
        }
        Ok(())
    }

    /// A written bound on an implementation parameter, judged without adding
    /// to it (traits §3.3.4, "checked"; §3.3.2). A nominal type must satisfy the
    /// trait, and a written binding meets its impl's binding at the type, as in
    /// normalisation step 2; what this cluster still decides of that is
    /// recorded and judged again at the end (traits §3.11), where the bounds its
    /// variables hold now must guarantee it. A variable must already hold a bound
    /// by the trait, and a written binding meets the held one: the frame holds
    /// the signature's variables rigid, so a binding the signature does not
    /// fix is nonconformance.
    pub(crate) fn judge_impl_param_bound(
        &self,
        state: &mut CheckState,
        param: &Symbol,
        subject: TypeId,
        bound: &cranelisp_types::TraitBound,
        span: Span,
    ) -> Result<(), CranelispError> {
        let subject_ty = apply(&state.subst, &Type::Var(subject));
        let held = match &subject_ty {
            Type::Var(var) => state.active_constraints.get(*var).and_then(|held| {
                held.iter()
                    .find(|held| held.trait_name == bound.trait_name)
                    .map(|held| held.binding.clone())
            }),
            resolved => match self.bound_satisfaction(state, &bound.trait_name, None, resolved) {
                super::TraitSatisfaction::Unsatisfied(super::Unsatisfied::NoImplementation) => None,
                super::TraitSatisfaction::Unsatisfied(unsatisfied) => {
                    let reason = unsatisfied.text(String::new);
                    return Err(CranelispError::TypeError {
                        message: format!("{reason} (the bound on parameter `{param}`)"),
                        location: ErrorLocation::from_span(span),
                    });
                }
                _ => {
                    let held = cranelisp_types::free_vars(resolved)
                        .into_iter()
                        .flat_map(|var| {
                            let bounds = state.active_constraints.get(var);
                            bounds
                                .into_iter()
                                .flatten()
                                .map(move |held| (var, held.clone()))
                        })
                        .collect();
                    state
                        .recorded_bounds
                        .push(crate::program::RecordedBound::MethodParameter {
                            parameter: param.clone(),
                            subject,
                            bound: bound.clone(),
                            held,
                            span,
                            conformance: state.body_frame.conformance.clone(),
                        });
                    Some(self.impl_binding_at(state, &bound.trait_name, resolved, span))
                }
            },
        };
        let Some(held) = held else {
            return Err(parameter_bound_not_known(param, bound, &subject_ty, span));
        };
        let (Some(held), Some(written)) = (held, &bound.binding) else {
            return Ok(());
        };
        crate::unify::unify_in(
            &mut state.subst,
            &crate::checker::rigidity(
                &state.body_frame,
                &state.pending_impls,
                &state.abstract_vars,
            ),
            &held,
            written,
        )
        .map_err(|refused| match refused {
            refused if crate::unify::is_settled_refusal(&refused) => {
                crate::unify::located(refused, span)
            }
            _ => {
                let written = apply(&state.subst, written);
                let held = apply(&state.subst, &held);
                let rigid = crate::checker::rigidity(
                    &state.body_frame,
                    &state.pending_impls,
                    &state.abstract_vars,
                );
                let sides = [&written, &held];
                let (binder, [written, held]) = match &subject_ty {
                    Type::Var(_) => {
                        let ([], sides) = crate::message_types::opposed_types(&rigid, [], sides);
                        ("the signature".to_string(), sides)
                    }
                    nominal => {
                        let ([its_type], sides) =
                            crate::message_types::opposed_types(&rigid, [nominal], sides);
                        (format!("its type {its_type}"), sides)
                    }
                };
                CranelispError::TypeError {
                    message: format!(
                        "parameter `{param}` is annotated with trait `{}` bound to {written}, \
                         but {binder} binds it to {held} here (spec §7.8)",
                        bound.trait_name,
                    ),
                    location: ErrorLocation::from_span(span),
                }
            }
        })
    }

    /// Check a function body with explicit parameter types.
    /// Shared helper for impl method checking and monomorphisation re-check.
    ///
    /// Takes `&mut Defn` so callers can annotate the AST after inference
    /// (via `annotate_defn_from_maps` + `apply_subst_to_defn`).
    ///
    /// `scope` is the caller's (`traits.md` §3 step 8, defect 1074): an
    /// implementation body settles in the cluster's deferring scope, so its
    /// overload work joins the cluster's finalize drain; a monomorphisation
    /// recheck drains at once (`Isolated`).
    pub(crate) fn check_defn_body_with_types(
        &self,
        state: &mut CheckState,
        defn: &mut Defn,
        param_types: &[Type],
        ret_ty: &Type,
        scope: crate::candidate_selection::BodySettlementScope,
        frame: ExplicitTypesFrame,
    ) -> Result<HashMap<Span, FQSymbol>, CranelispError> {
        // Binder provenance: the defn form span every param shares (S114
        // `VarRef::Local` — the impl-method / mono-recheck body frame).
        self.push_scope(state, defn.span);

        // The caller states the frame (inference §4.3). Each is installed for
        // this body only and the previous one restored on every exit.
        let checks_annotations = matches!(frame, ExplicitTypesFrame::ImplementationMethod { .. });
        let body_frame = match frame {
            ExplicitTypesFrame::MonoRecheck { written_var_scope } => BodyFrame {
                written_var_scope: Some(written_var_scope),
                ..BodyFrame::explicit_types()
            },
            ExplicitTypesFrame::ImplementationMethod {
                written_var_scope,
                rigid_vars,
                held_vars,
                conformance,
            } => BodyFrame {
                rigid_vars,
                held_vars,
                conformance,
                written_var_scope: Some(written_var_scope),
                ..BodyFrame::default()
            },
        };
        let previous_frame = std::mem::replace(&mut state.body_frame, body_frame);

        let annotations = if checks_annotations {
            self.check_impl_param_annotations(state, defn, param_types)
        } else {
            Ok(())
        };

        for ((param_name, _), param_ty) in defn.params().iter().zip(param_types.iter()) {
            self.bind_local(state, param_name.clone(), scheme::mono(param_ty.clone()));
        }

        let result = annotations.and_then(|()| {
            let body_ty = self.infer_expr(state, defn.body())?;
            // The signature is the expectation; the inferred body is the
            // supplied value. Keep that direction in the diagnostic too.
            self.unify(
                state,
                crate::checker::Expected(ret_ty),
                crate::checker::Actual(&body_ty),
                defn.span,
            )?;
            self.settle_body_work(state, defn.body(), scope)?;
            // An implementation's method normalises its bounds at its end, as
            // a definition does (traits §7.0.11 rule 8, point 2).
            if state.body_frame.conformance.is_some() {
                self.normalise_bounds(state, defn.span)?;
            }
            Ok(())
        });

        let completed_frame = std::mem::replace(&mut state.body_frame, previous_frame);
        self.pop_scope(state);
        state.body_references.push((
            state.checking.clone(),
            completed_frame.user_fn_refs.values().cloned().collect(),
        ));
        result.map(|()| completed_frame.user_fn_refs)
    }

    /// Generate default method implementations for methods not provided in the impl.
    pub(crate) fn generate_default_methods(
        &self,
        state: &mut CheckState,
        decl: &TraitDeclInfo,
        impl_: &TraitImpl,
        fq_trait_name: &FQTraitName,
        fq_impl_type: &FQTypeName,
    ) -> Result<Vec<Defn>, CranelispError> {
        let provided: std::collections::HashSet<&str> =
            impl_.methods.iter().map(|m| m.name.as_ref()).collect();

        let mut defaults = Vec::new();

        for method_sig in &decl.methods {
            if provided.contains(method_sig.name.as_ref())
                || method_default_body(method_sig).is_none()
            {
                continue;
            }

            let mangled =
                mangle_trait_method(fq_trait_name, method_sig.name.as_ref(), fq_impl_type);

            let span = impl_.span;
            let body = if let Some(expr_body) = method_default_body(method_sig) {
                // User-defined default body: pre-parsed AST (S69 Submission 26).
                // Each inheriting implementation's copy has its own node
                // identity (traits.md §4.2): every span is fresh, recorded
                // against the template span it replaced.
                // A trait of another text places the copy's diagnostics at the
                // `impl` form, the test §7.0.10's (traits §4.2).
                let mut copy = expr_body.clone();
                let mut spans = HashMap::new();
                crate::traits::default_copy::respan_copy(&mut copy, &mut spans);
                let module = &fq_trait_name.module;
                let own = *module == *state.write_module()
                    && self.written_table_declares_in(module, fq_trait_name.name.as_ref());
                state.default_copy_spans.extend(
                    spans
                        .into_iter()
                        .map(|(fresh, template)| (fresh, if own { template } else { impl_.span })),
                );
                copy
            } else {
                // Hard-coded builtin defaults (Eq.!=, Ord.>, etc.)
                build_default_body(
                    decl.name.as_ref(),
                    method_sig.name.as_ref(),
                    &method_sig
                        .params
                        .iter()
                        .map(|(n, _)| n.clone())
                        .collect::<Vec<_>>(),
                    span,
                )?
            };

            defaults.push(Defn {
                name: Symbol::from(mangled.as_str()),
                docstring: None,
                variants: vec![DefnVariant {
                    params: method_sig
                        .params
                        .iter()
                        .map(|(n, _)| (n.clone(), None))
                        .collect::<Vec<_>>(),
                    body,
                    span,
                }],
                visibility: Visibility::Public,
                span,
            });
        }

        Ok(defaults)
    }
}

/// A written method's parameter claims a bound that its type, as the signature
/// gives it, is not known to satisfy.
pub(crate) fn parameter_bound_not_known(
    param: &Symbol,
    bound: &cranelisp_types::TraitBound,
    ty: &Type,
    span: Span,
) -> CranelispError {
    let [its_type] = crate::message_types::message_types([ty]);
    CranelispError::TypeError {
        message: format!(
            "parameter `{param}` is annotated with trait `{}`, which its \
             type {its_type} is not known to implement here",
            bound.trait_name,
        ),
        location: ErrorLocation::from_span(span),
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod binding_tests;

#[cfg(test)]
mod constructor_variable_tests;

#[cfg(test)]
mod applicability_tests;

#[cfg(test)]
mod held_target_tests;

#[cfg(test)]
mod second_target_tests;

#[cfg(test)]
mod text_place_tests;
