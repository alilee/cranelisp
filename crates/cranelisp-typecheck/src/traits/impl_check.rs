use std::collections::{HashMap, HashSet};

use cranelisp_types::{
    CallableOrigin, ConstrainedMeta, CranelispError, Decl, Defn, DefnVariant, ErrorLocation,
    FQSymbol, FQTraitName, FQTypeName, ModuleFullPath, MonoDefnVariant, ResolvedCall, Span, Symbol,
    TemplateKind, TraitDeclInfo, TraitImpl, TraitMethodSig, TraitName, TraitRecord, Type, TypeId,
    Visibility, WrittenTraitImpl, apply, trait_impl_key,
};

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

fn impl_conformance_error(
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
        let resolved =
            self.scope_resolve(state, &written_name, span)
                .map_err(|error| match error {
                    cranelisp_types::ResolveError::PrivateInaccessible { .. }
                    | cranelisp_types::ResolveError::PrivateSubmodule { .. }
                    | cranelisp_types::ResolveError::Ambiguous { .. } => {
                        CranelispError::from(error)
                    }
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
        let staged = self.stage_trait_impl(prepared)?;
        self.check_staged_trait_impl(state, staged, frame)
    }

    /// Registration steps 1–6: resolve, kind-check, completeness, target
    /// identity and default synthesis. Writes nothing.
    fn prepare_trait_impl(
        &self,
        state: &mut CheckState,
        impl_: &TraitImpl,
    ) -> Result<PreparedTraitImpl, CranelispError> {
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
        // authoritative on its kind: `type_params` non-empty ⟺ higher-kinded
        // (§5.1; Principle 24 — the sole kind source, no method-body usage
        // re-scan). Slot 1 MUST echo that declared head shape (and, for HK, the
        // con_var spelling); slot 2 is then interpreted STRICTLY per the known
        // kind — no second "is slot-2 a trait or a type-constructor?" classifier.
        // For an HK impl the pairing's constructor arg is extracted and becomes
        // the effective impl target, so every downstream method-check (which
        // assumes the target head is the impl type) is unchanged.
        let is_hk = !decl.type_params.is_empty();

        // Step 3: slot-1 echo validation — shape AND con_var spelling, BOTH
        // checked here against the declaration (a parenthesized head with the
        // WRONG con_var spelling still carries `Some(_)`, so the shape bit alone
        // is a fidelity gap).
        match (is_hk, &impl_.head_con_var) {
            (true, None) => {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "trait {} is higher-kinded; its impl head must echo the \
                         declared form `({} {})`",
                        impl_.trait_name, decl.name, decl.type_params[0]
                    ),
                    location: ErrorLocation::from_span(impl_.span),
                });
            }
            (false, Some(_)) => {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "trait {} is a conventional (kind-`*`) trait; its impl \
                         head is the bare name `{}`",
                        impl_.trait_name, decl.name
                    ),
                    location: ErrorLocation::from_span(impl_.span),
                });
            }
            (true, Some(written)) => {
                // §9.2: a single con_var. Shape OK — the spelling MUST match.
                let declared = &decl.type_params[0];
                if written != declared {
                    return Err(CranelispError::TypeError {
                        message: format!(
                            "impl head `({} {written})` does not echo trait {}'s \
                             declared head `({} {declared})`: the constructor \
                             variable is spelled `{written}` but was declared \
                             `{declared}`; reproduce the declared head verbatim \
                             as `({} {declared})`.",
                            decl.name, impl_.trait_name, decl.name, decl.name,
                        ),
                        location: ErrorLocation::from_span(impl_.span),
                    });
                }
            }
            (false, None) => { /* conventional shape OK — no spelling bit */ }
        }

        // Read from the form as received, before the HK rewrite below, so the
        // writer record's label does not depend on that normalisation.
        let authored_label = impl_.authored_label();

        // Step 4: slot-2 interpretation per the known kind, plus effective-target
        // normalization for HK.
        let rewritten_impl;
        let impl_: &TraitImpl = if is_hk {
            // Higher-kinded (§7.3.5 Case 2): slot 2 is the pairing
            // `(Trait Constructor)`, parsed as `Applied(Trait, [Constructor])`
            // (`hkt.md` §5.4). The kind-check lands on `Constructor`, which MUST
            // be a bare constructor whose arity matches the con_var's
            // usage-derived kind (§7.2.1). §9.2: exactly one con_var.
            let con_name = &decl.type_params[0];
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
            let con_target = cranelisp_types::TypeExpr::Named(con_ref.clone());
            let con_spelling = impl_target_head_spelling(&con_target, &state.current_module);
            let con_head = self
                .resolve_impl_target_head(state, con_spelling.as_ref(), impl_.span)
                .ok();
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
            let head_spelling = impl_target_head_spelling(&impl_.target, &state.current_module);
            if let Some(td) = self
                .resolve_impl_target_head(state, head_spelling.as_ref(), impl_.span)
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
        let head_spelling = impl_target_head_spelling(&impl_.target, &state.current_module);
        let fq_impl_type = self
            .impl_target_identity(state, &head_spelling, impl_.span)
            .map_err(|failure| failure.into_form_error(state))?;

        let default_defns =
            self.generate_default_methods(state, &decl, impl_, &fq_trait_name, &fq_impl_type)?;

        // The settled implementation surface includes generated defaults as
        // well as explicitly written bodies. This one list feeds both the
        // staged shell and its writer-side cache record.
        let method_names: Vec<Symbol> = decl.methods.iter().map(|m| m.name.clone()).collect();
        let written_impl = WrittenTraitImpl::new(
            fq_trait_name.clone(),
            fq_impl_type.clone(),
            state.current_module.clone(),
            method_names,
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
        })
    }

    /// Registration step 7: stage the shell in the trait's home (Decision 45),
    /// retaining its prior value. The shell is what makes the implementation
    /// visible to every body's dispatch, so it is staged before any body of
    /// the cluster is checked (`traits.md` §3).
    fn stage_trait_impl(
        &self,
        prepared: PreparedTraitImpl,
    ) -> Result<StagedTraitImpl<C>, CranelispError> {
        // The types refusal (coherence, spec §7.3) carries no location; it is
        // reported at the `impl` form, its variant and message kept
        // (`traits.md`, "Typecheck adds only the location").
        let shell = self
            .symbol_table_mut_in(&prepared.fq_trait_name.module)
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
            })?;
        Ok(StagedTraitImpl {
            prepared,
            shell,
            ordinal: 0,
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
            prepared, shell, ..
        } = staged;
        let PreparedTraitImpl {
            impl_,
            decl,
            fq_trait_name,
            fq_impl_type,
            default_defns,
            written_impl,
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
                    mangle_trait_method(
                        fq_trait_name.name.as_ref(),
                        method.name.as_ref(),
                        &fq_impl_type,
                    )
                    .as_str(),
                )
            })
            .collect();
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
            let mut all_defns = Vec::with_capacity(default_defns.len() + impl_.methods.len());

            // Default methods: each defn's name is already mangled (e.g.,
            // "Countable.count-plus$Int"). Type-check with the corresponding
            // trait method sig so the body is inferred with concrete Self, and
            // the result is written to ModuleEntry::Def.ast. This prevents
            // Pass 2's check_form_body_single_defn from re-inferring with fresh
            // vars and spuriously marking the method as a constrained_fn
            // (→ null GOT slot → SIGSEGV on dispatch).
            for default_defn in &default_defns {
                // Recover the unmangled method name from the mangled form.
                // Expected format: "{trait_name}.{method_name}${home}/{target_type}"
                // (the `$Type` suffix is FQ per `mangle_trait_method`, so the strip
                // suffix is `${fq_impl_type}`, not the bare target head).
                let mangled = default_defn.name.as_ref();
                let prefix = format!("{}.", decl.name);
                let suffix = format!("${}", fq_impl_type);
                let method_name = mangled
                .strip_prefix(&prefix)
                .and_then(|s| s.strip_suffix(&suffix))
                .ok_or_else(|| CranelispError::TypeError {
                    message: format!(
                        "internal: default method defn name {} does not match expected mangled form",
                        mangled
                    ),
                    location: ErrorLocation::from_span(default_defn.span),
                })?;
                let method_sig = decl
                    .methods
                    .iter()
                    .find(|m| m.name.as_ref() == method_name)
                    .ok_or_else(|| CranelispError::TypeError {
                        message: format!(
                            "internal: trait {} has no method named {}",
                            decl.name, method_name
                        ),
                        location: ErrorLocation::from_span(default_defn.span),
                    })?;
                let annotated = self.check_impl_method_with_sig(
                    state,
                    &decl,
                    &impl_,
                    default_defn,
                    method_sig,
                    true,
                    // D1 (S86): a synthesized default-method body resolves its free
                    // names in the trait's DEFINING module, not the impl writer's.
                    Some(&trait_home),
                    &fq_trait_name,
                    &fq_impl_type,
                )?;
                all_defns.push(annotated);
            }

            for method_defn in &impl_.methods {
                let annotated = self.check_impl_method(
                    state,
                    &decl,
                    &impl_,
                    method_defn,
                    &fq_trait_name,
                    &fq_impl_type,
                )?;
                all_defns.push(annotated);
            }

            Ok(all_defns)
        })();

        debug_assert_eq!(state.current_module, written_impl.impl_module);
        let settled = checked.and_then(|defns| {
            self.current_symbol_table_mut(state)
                .upsert_written_trait_impl(written_impl)?;
            Ok(defns)
        });
        let all_defns = match settled {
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
        frame.held.push(shell);

        Ok(all_defns)
    }

    /// Pass 1 for an `impl` form: steps 1–7, deferring the bodies to the
    /// impl-body sweep ([`Self::check_pending_trait_impls`]).
    ///
    /// Two forms of one `(trait, type)` pair refuse the cluster (spec §5.4.5;
    /// `traits.md` §3 step 7, ACT-0985 item 1): the later form is a located
    /// duplicate, and nothing of either is checked or committed. The pending
    /// set's key is the one duplicate test. Replacement is a later turn's.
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
            let earlier = earlier.prepared.impl_.span;
            return Err(CranelispError::TypeError {
                message: format!(
                    "duplicate implementation of trait `{}` for type `{}`: this cluster \
                     already implements the pair at {}..{}; a cluster may implement a \
                     trait for a type once (spec §5.4.5)",
                    prepared.fq_trait_name, prepared.fq_impl_type, earlier.start, earlier.end
                ),
                location: ErrorLocation::from_span(impl_.span),
            });
        }
        let mut staged = self.stage_trait_impl(prepared)?;
        staged.ordinal = pending.staged.len();
        pending.staged.push(staged);
        Ok(())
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
        let mut staged = pending.staged.into_iter();
        while let Some(next) = staged.next() {
            state.active_constraints = constraints.clone();
            match self.check_staged_trait_impl(state, next, frame) {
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
        shell: cranelisp_types::StagedImplShell<C>,
    ) {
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
        state: &CheckState,
        mut frame: ImplShellFrame<C>,
        succeeded: bool,
    ) -> Result<(), CranelispError> {
        let held = std::mem::take(&mut frame.held);
        if succeeded {
            let mut table = self.current_symbol_table_mut(state);
            for shell in held {
                table.hold_staged_impl_shell(shell);
            }
        } else {
            for shell in held.into_iter().rev() {
                let home = shell.trait_home().clone();
                frame.roll_back(self, &home, shell);
            }
        }
        frame.refused.map_or(Ok(()), Err)
    }

    /// Close `frame` on the exit of `outcome`, as
    /// [`Self::close_impl_shell_frame`] does, and return `outcome`, or the
    /// frame's earliest rollback refusal in its place.
    pub(crate) fn close_impl_shell_frame_with<T>(
        &self,
        state: &CheckState,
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
}

/// A prepared implementation whose shell is staged and whose bodies wait for
/// the impl-body sweep.
struct StagedTraitImpl<C: cranelisp_types::CodeStore> {
    prepared: PreparedTraitImpl,
    shell: cranelisp_types::StagedImplShell<C>,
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
    fn check_impl_method(
        &self,
        state: &mut CheckState,
        decl: &TraitDeclInfo,
        impl_: &TraitImpl,
        method_defn: &Defn,
        fq_trait_name: &FQTraitName,
        fq_impl_type: &FQTypeName,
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

        // TB24b (§7.3.3 + §8.5) — the impl-target constraint slot's trait
        // references (`(Box :Disp a)` → `type_constraints = [(a, Disp)]`) MUST
        // resolve, exactly as a param-position bound (`:C x`) does — an unknown
        // trait there is an error, NOT a silent accept (`(Box :NoSuchTrait a)`).
        // The constraint rides `impl_.type_constraints`, typecheck-reachable but
        // previously never routed through trait resolution. Resolve each ref
        // honouring qualification, mirroring `resolve_bound_param`; a bare unknown
        // trait fails `resolve_trait` (TraitNotFound). Run before the HK branch so
        // it covers every impl kind.
        for (_var, tref) in &impl_.type_constraints {
            // Compose the as-written reference (qualified `fmt/Disp` or bare
            // `Disp`) and resolve it through the ONE trait resolver — `resolve_trait`
            // routes qualified names through `scope_resolve`'s `/`-split and errors
            // (`TraitNotFound`) on an unknown trait or a non-`TraitDecl` terminal.
            let name: String = match &tref.module {
                Some(m) => format!("{m}/{}", tref.name),
                None => tref.name.to_string(),
            };
            self.resolve_trait(state, &name, impl_.span)
                .map_err(CranelispError::from)?;
        }

        // Kind is read from the DECLARATION alone: `type_params` non-empty ⟺
        // higher-kinded (§5.1; Principle 24 — the same single declaration fact
        // the §7.3.5 Case-3 seam reads, no method-body usage re-scan). A
        // successfully-registered non-empty-`type_params` trait is genuinely HK
        // (the declaration-time never-applied reject guarantees it).
        let is_hkt = !decl.type_params.is_empty();

        if is_hkt {
            return self.check_hkt_impl_method(
                state,
                decl,
                impl_,
                method_defn,
                method_sig,
                fq_trait_name,
                fq_impl_type,
            );
        }

        // Resolve the concrete type for Self.
        // For parameterized impls like `(impl Showable (MyOpt Int) ...)`,
        // type_args contains the concrete type arguments (e.g., ["Int"]).
        // Phase B Part 1.4(3): when the target resolves to an intrinsic
        // scalar (Int/Bool/Float/String), `concrete_self` becomes the
        // intrinsic's bare `Type::Int` (etc.); ADT-shaped targets become
        // `Type::ADT(target_fqtn, type_args)`. The dispatch is centralised
        // in `concrete_type_for_impl_target`. C-4: `type_args` child
        // structure lives inside `impl_.target` (TypeExpr).
        // TB-24 (§3.2): resolve the conventional impl target's ARGS through the
        // ONE shared type-expr resolver (P7), mirroring the HKT pairing path
        // (`resolve_hkt_impl_type_expr`). A poly-applied target `(Option a)` then
        // binds its lowercase con-var `a` as a fresh `Type::Var` (mint-on-miss)
        // for co-reference — instead of the hand-rolled bare-head NAMED lookup
        // (`concrete_type_for_impl_target(TypeName("a"), …)`), which reduced each
        // arg to its head string and rejected `a` as `unknown type a` before the
        // §7.3.5 arity gate (the 0590-tightening blast-radius on a position that
        // legitimately holds a var). A concrete arg (`Int` in `(Option Int)`)
        // resolves byte-identically — both route the head through the symbol table.
        // The `var_map` is the SAME map the method sigs mint into below, so a
        // target var co-refers with a like-named sig var (spec §3.3.1).
        let module = state.current_module.clone();
        let mut var_map: HashMap<Symbol, TypeId> = HashMap::new();
        let target_args: Vec<cranelisp_types::TypeExpr> = match &impl_.target {
            cranelisp_types::TypeExpr::Applied(_, args) => args.clone(),
            _ => Vec::new(),
        };
        let resolved_type_args: Vec<Type> = target_args
            .iter()
            .map(|arg| {
                self.resolve_annotation_type_expr_in_module(arg, &mut var_map, &module, impl_.span)
                    .map_err(|failure| failure.into_form_error(state))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let concrete_self = self
            .concrete_type_for_impl_target(state, fq_impl_type, resolved_type_args, impl_.span)
            .map_err(|failure| failure.into_form_error(state))?;

        // FIXME 0590: route method sigs through the ONE resolver via the trait-sig
        // wrapper. `Self` and every trait type-parameter name (`decl.type_params`)
        // substitute `concrete_self` (here a concrete ADT, possibly poly-applied).
        // Free lowercase names mint into the same `var_map` for co-reference; a
        // qualified type ref resolves canonically (FIXME 0436 / spec §8.5).

        // The signature is the trait's: its names are spelled, and resolve, in
        // the trait's home, not the implementing module (defect 1097 removed
        // the spelling fast path that hid an unimported scalar here).
        let sig_module = fq_trait_name.module.clone();

        // Build concrete param types
        let param_types: Vec<Type> = method_sig
            .params
            .iter()
            .map(|(_, p)| {
                self.resolve_trait_sig_type_expr(
                    p,
                    &mut var_map,
                    &sig_module,
                    &concrete_self,
                    &decl.type_params,
                    method_defn.span,
                )
                .map_err(|failure| failure.into_form_error(state))
            })
            .collect::<Result<Vec<_>, _>>()?;

        let ret_ty = if let Some(ret) = method_result_constraint(method_sig) {
            self.resolve_trait_sig_type_expr(
                ret,
                &mut var_map,
                &sig_module,
                &concrete_self,
                &decl.type_params,
                method_defn.span,
            )
            .map_err(|failure| failure.into_form_error(state))?
        } else {
            self.fresh_var()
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
        );

        // Restore the writer's module before the writeback (unconditional, mirrors
        // `recheck_body_for_mono`'s save/restore discipline).
        self.leave_resolution_scope(state, saved_scope);

        let user_fn_refs = body_result.map_err(|error| {
            impl_conformance_error(error, &decl.name, &method_sig.name, fq_impl_type)
        })?;

        // Build the mangled name and create annotated defn for symbol table.
        // For default methods, `method_defn.name` is already mangled by
        // generate_default_methods (e.g., "Countable.count-plus$Int"), so we
        // use the name as-is to avoid double-mangling.
        let mangled_sym = if is_default_mangled {
            method_defn.name.clone()
        } else {
            // FQ `$Type` suffix, lock-step with the dispatch site
            // (`mangle_trait_method`) — S102 4th lossy-head cure.
            let mangled = mangle_trait_method(
                fq_trait_name.name.as_ref(),
                method_defn.name.as_ref(),
                fq_impl_type,
            );
            Symbol::from(mangled.as_str())
        };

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
        let param_vars: HashSet<cranelisp_types::TypeId> = match &fn_type {
            Type::Fn(params, _) => params.iter().flat_map(cranelisp_types::free_vars).collect(),
            _ => HashSet::new(),
        };
        let mut withheld: HashSet<cranelisp_types::TypeId> = HashSet::new();
        let mut has_drain_work = false;
        let mut admit = |item_vars: HashSet<cranelisp_types::TypeId>| {
            has_drain_work = true;
            if item_vars.is_disjoint(&param_vars) {
                withheld.extend(item_vars);
            }
        };
        for (span, _, args, result, ..) in &state.pending_overload_resolutions {
            if body_spans.contains(span) {
                admit(
                    args.iter()
                        .chain(std::iter::once(result))
                        .flat_map(|ty| cranelisp_types::free_vars(&apply(&state.subst, ty)))
                        .collect(),
                );
            }
        }
        for (span, _, _, _, ty, ..) in state
            .pending_auto_curry
            .iter()
            .chain(&state.deferred_auto_curry)
        {
            if body_spans.contains(span) {
                admit(cranelisp_types::free_vars(&apply(&state.subst, ty)));
            }
        }
        let method_scheme = self.generalize_withholding(state, &fn_type, &withheld);
        let ast_variant: Option<DefnVariant> = annotated.variants.first().cloned();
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
                TemplateKind::Constrained(Box::new(ConstrainedMeta::new(
                    method_scheme.constraints.clone(),
                )))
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
    fn check_hkt_impl_method(
        &self,
        state: &mut CheckState,
        decl: &TraitDeclInfo,
        impl_: &TraitImpl,
        method_defn: &Defn,
        method_sig: &TraitMethodSig,
        fq_trait_name: &FQTraitName,
        fq_impl_type: &FQTypeName,
    ) -> Result<Defn, CranelispError> {
        // Build con_var_map: constructor variable name -> resolve to ADT name
        // For HKT impls, we substitute constructor vars with the target ADT via
        // the HKT-impl sig wrapper, which produces concrete ADT types.
        let mut type_var_map: HashMap<Symbol, TypeId> = HashMap::new();

        // Determine the arity of the constructor from the trait signature
        let arity = decl
            .type_params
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
                    &decl.type_params,
                    &target_fqtn,
                    impl_.span,
                )
                .map_err(|failure| failure.into_form_error(state))
            })
            .collect::<Result<Vec<_>, _>>()?;

        let ret_ty = self
            .resolve_hkt_impl_type_expr(
                method_result_constraint(method_sig).expect("HKT methods are required"),
                &mut type_var_map,
                &sig_module,
                &decl.type_params,
                &target_fqtn,
                impl_.span,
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
                method_defn.span,
            )?;
        }

        // Clone the method defn and check the body with the mutable copy. Its
        // overload work joins the cluster's drain (defect 1074).
        let mut method_clone = method_defn.clone();
        let body_result = self.check_defn_body_with_types(
            state,
            &mut method_clone,
            &param_types,
            &ret_ty,
            crate::candidate_selection::BodySettlementScope::TopLevel,
        );
        let user_fn_refs = body_result.map_err(|error| {
            impl_conformance_error(error, &decl.name, &method_sig.name, fq_impl_type)
        })?;

        // Build the mangled name and create annotated defn for symbol table.
        // FQ `$Type` suffix, lock-step with the dispatch site
        // (`mangle_trait_method`) — S102 4th lossy-head cure.
        let mangled = mangle_trait_method(
            fq_trait_name.name.as_ref(),
            method_defn.name.as_ref(),
            fq_impl_type,
        );
        let mangled_sym = Symbol::from(mangled.as_str());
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
    ) -> Result<HashMap<Span, FQSymbol>, CranelispError> {
        // Binder provenance: the defn form span every param shares (S114
        // `VarRef::Local` — the impl-method / mono-recheck body frame).
        self.push_scope(state, defn.span);

        // This body is re-checked against ALREADY-CONCRETE param/ret types (a
        // monomorphisation instance or a trait-impl method): the caller has
        // chosen the types. Under W6.3 (spec §3.3.1–§3.3.2) rigidity lives only
        // on the constraint path and is seeded from constraint-carrying param
        // VARS — here the params are already concrete, so no rigid var arises.
        // Save/clear/restore the per-body inference sets so nothing leaks past
        // this body.
        let previous_frame = std::mem::replace(&mut state.body_frame, BodyFrame::explicit_types());

        for ((param_name, _), param_ty) in defn.params().iter().zip(param_types.iter()) {
            self.bind_local(state, param_name.clone(), scheme::mono(param_ty.clone()));
        }

        let result = (|| {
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
            Ok(())
        })();

        let completed_frame = std::mem::replace(&mut state.body_frame, previous_frame);
        self.pop_scope(state);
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

            // Create a mangled name for this default method. FQ `$Type` suffix
            // (via `mangle_trait_method`) — the trait part is `decl.name`
            // (bare), matching the `{decl.name}.` / `${fq_impl_type}` demangle
            // in `register_trait_impl`. S102 4th lossy-head cure.
            let mangled = mangle_trait_method(
                fq_trait_name.name.as_ref(),
                method_sig.name.as_ref(),
                fq_impl_type,
            );

            let span = impl_.span;
            let body = if let Some(expr_body) = method_default_body(method_sig) {
                // User-defined default body: pre-parsed AST (S69 Submission 26).
                // Each inheriting implementation's copy has its own node
                // identity (traits.md §4.2): every span is fresh, recorded
                // against the template span it replaced.
                let mut copy = expr_body.clone();
                crate::traits::default_copy::respan_copy(&mut copy, &mut state.default_copy_spans);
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

#[cfg(test)]
mod tests;
