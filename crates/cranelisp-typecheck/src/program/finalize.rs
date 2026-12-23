use super::*;
use cranelisp_types::{EXPRESSION_WRAPPER, Scheme};
mod ambiguity;
#[cfg(test)]
pub(super) use ambiguity::AmbiguousForm;

pub(crate) fn collect_expr_spans(expr: &Expr, spans: &mut HashSet<Span>) {
    spans.insert(expr.span());
    for_each_child_expr(expr, |child| collect_expr_spans(child, spans));
}

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Merge a `FormCheckResult` into the module's accumulator.
    ///
    /// Called after each per-form pass to accumulate the remaining per-form
    /// products. Resolution, expression and callee facts have longer-lived
    /// owners and do not travel through this carrier.
    #[cfg(test)]
    pub(crate) fn merge_form_result(
        &self,
        _module: &ModuleFullPath,
        state: &mut CheckState,
        accumulator: &mut ModuleCheckAccumulator,
        result: FormCheckResult,
    ) {
        self.merge_form_result_inner(state, accumulator, result);
    }

    pub(super) fn merge_form_result_inner(
        &self,
        _state: &mut CheckState,
        accumulator: &mut ModuleCheckAccumulator,
        result: FormCheckResult,
    ) {
        if let Some(name) = result.constrained_fn {
            accumulator.constrained_fn_names.insert(name);
        }
        accumulator.mono_defns.extend(result.mono_defns);
        accumulator
            .default_method_defns
            .extend(result.default_method_defns);
        accumulator.multi_sig_defns.extend(result.multi_sig_defns);
        accumulator.warnings.extend(result.warnings);
    }

    /// Finalize typecheck for a module: run post-passes and drain accumulator into `CheckResult`.
    ///
    /// Runs:
    /// 1. Phase 2 generalization (apply final substitution, clear false-positive constrained markers)
    /// 2. Phase 3 re-resolve deferred trait calls
    /// 3. Multi-sig overload resolution (pass 2.5)
    /// 4. Constrained-fn detection and monomorphisation (passes 3-4)
    /// 5. Pending overload + auto-curry resolution (pass 5)
    /// 6. Build `CheckResult` from accumulated state
    ///
    /// Note: `type_defs` and `constructor_to_type` are read from the TypeChecker's
    /// module tables, not from the accumulator — TypeDef registration writes
    /// directly into the module's type_defs registry during Pass 1.
    /// Finalize: run post-passes and drain the accumulator into `CheckResult`.
    pub(crate) fn finalize_check_result(
        &self,
        _module: &ModuleFullPath,
        state: &mut CheckState,
        accumulator: &mut ModuleCheckAccumulator,
        working_program: &[TopLevel],
        strategy: ModuleStrategy,
    ) -> Result<CheckResult, CranelispError> {
        self.finalize_check_result_inner(state, accumulator, working_program, strategy)
    }

    /// Re-generalize every checked body's scheme from its registered source vars
    /// resolved through the current global substitution, and clear any
    /// false-positive constrained-fn markers whose schemes ended up
    /// constraint-free.
    ///
    /// Run once after body-checking (the original Phase-2 generalization) and
    /// AGAIN after monomorphisation (FIXME 0349): pass4's call-site result
    /// propagation can pin a caller's previously-loose result var (a
    /// forward-referenced callee left it polymorphic), and re-running this makes
    /// the caller's stored scheme reflect that pinning — turning a spuriously
    /// polymorphic caller (`main : (Fn [] (IO t))`) into its true monomorphic
    /// form (`main : (Fn [] (IO Int))`). Idempotent for defns whose source vars
    /// did not move between calls.
    pub(super) fn regeneralize_defn_schemes(
        &self,
        state: &mut CheckState,
        accumulator: &ModuleCheckAccumulator,
    ) -> Result<(), CranelispError> {
        for body in accumulator.bodies.checked_bodies() {
            let registration = &body.registration;
            let scheme = self.generalize(
                state,
                &Type::Fn(
                    registration
                        .param_types
                        .iter()
                        .map(|t| self.apply_subst(state, t))
                        .collect(),
                    Box::new(self.apply_subst(state, &registration.ret_ty)),
                ),
            );
            self.current_symbol_table_mut(state)
                .update_declared_scheme(&registration.publication_name, scheme)
                .map_err(crate::result::lifecycle_error)?;
        }

        Ok(())
    }

    /// Re-generalize checked source bodies after the overload drain, which may
    /// have supplied their last return-type constraint. Every body remains
    /// `Life::Declared` at this point, so the exact ledger population is the
    /// scope. Test-root specialization runs afterward and therefore cannot be
    /// overwritten by this source-monotype refresh.
    pub(super) fn regeneralize_only_polymorphic(
        &self,
        state: &mut CheckState,
        accumulator: &ModuleCheckAccumulator,
    ) -> Result<(), CranelispError> {
        for body in accumulator.bodies.checked_bodies() {
            let registration = &body.registration;
            let scheme = self.generalize(
                state,
                &Type::Fn(
                    registration
                        .param_types
                        .iter()
                        .map(|t| self.apply_subst(state, t))
                        .collect(),
                    Box::new(self.apply_subst(state, &registration.ret_ty)),
                ),
            );
            self.current_symbol_table_mut(state)
                .update_declared_scheme(&registration.publication_name, scheme)
                .map_err(crate::result::lifecycle_error)?;
        }

        Ok(())
    }

    /// Discharge every declared parameter bound in the cluster's body ledger
    /// against the parameter's settled type (`design/typecheck/typecheck.md`
    /// §9.2.1). Bodies are checked callees first, so an ordinary caller sees a
    /// generalised scheme and cannot pin a constrained definition's parameter.
    /// Two routes still pin it through the shared substitution before
    /// generalisation: a call between members of one recursive group, which are
    /// generalised together after the last is checked; and a sibling self-call
    /// from one clause of a multi-signature definition to another. Either way
    /// generalisation then drops the bound and no instance is minted, so no
    /// other step checks it. A still-variable parameter is left to
    /// generalisation and the mint. Visits the ledger in source order, so the
    /// reported failure is deterministic; records nothing.
    pub(super) fn check_declared_bounds(
        &self,
        state: &mut CheckState,
        accumulator: &ModuleCheckAccumulator,
    ) -> Result<(), CranelispError> {
        for body in accumulator.bodies.checked_bodies() {
            let registration = body.registration;
            for declared in &registration.declared_bounds {
                let definition = match &registration.target {
                    BodyTarget::Direct(name) => name.to_string(),
                    BodyTarget::MultiSignatureClause { group, .. } => group.to_string(),
                };
                self.judge_declared_bound(
                    state,
                    declared,
                    &format!("`{definition}`"),
                    registration.span,
                )?;
            }
        }
        let recorded = std::mem::take(&mut state.recorded_bounds);
        self.judge_recorded_bounds(state, recorded)
    }

    /// Judge each written bound recorded while its body was checked, now that
    /// the types there are settled (traits §3.11, "A value's bound that is
    /// undetermined where it stands"). A type still a variable is left to the
    /// ambiguity verdict or to an instance. Each is refused in the words of its
    /// own site, and decides nothing.
    pub(crate) fn judge_recorded_bounds(
        &self,
        state: &mut CheckState,
        recorded: Vec<RecordedBound>,
    ) -> Result<(), CranelispError> {
        for recorded in recorded {
            match recorded {
                RecordedBound::Lambda(declared, span) => {
                    self.judge_declared_bound(state, &declared, "a `fn`", span)?;
                }
                RecordedBound::Value {
                    bound,
                    ty,
                    subject,
                    span,
                } => self.judge_again(state, &bound, &ty, span, |checker, state| {
                    checker.judge_value_bound(state, &bound, &ty, subject.as_ref(), span)
                })?,
                RecordedBound::MethodParameter {
                    parameter,
                    subject,
                    bound,
                    held,
                    span,
                    conformance,
                } => {
                    // Reported as the form reports it: the method's
                    // nonconformance (traits §3.11).
                    let conform = |error| match &conformance {
                        Some(method) => crate::traits::impl_conformance_error(
                            error,
                            &method.trait_name,
                            &method.method,
                            &method.impl_type,
                        ),
                        None => error,
                    };
                    let ty = Type::Var(subject);
                    self.judge_again(state, &bound, &ty, span, |checker, state| {
                        checker.judge_impl_param_bound(state, &parameter, subject, &bound, span)
                    })
                    .map_err(conform)?;
                    // The signature guarantees the bound, or the method claims
                    // more than its trait gives it (traits §3.3.4).
                    let settled = self.apply_subst(state, &ty);
                    if !self.bound_is_guaranteed(state, &bound, &settled, &held) {
                        return Err(conform(crate::traits::parameter_bound_not_known(
                            &parameter, &bound, &settled, span,
                        )));
                    }
                }
            }
        }
        Ok(())
    }

    /// Judge `bound` at `ty` once more. `refusal` is its site's own judgement,
    /// asked for the words of a refusal alone: what it decides or records is
    /// dropped.
    fn judge_again(
        &self,
        state: &mut CheckState,
        bound: &cranelisp_types::TraitBound,
        ty: &Type,
        span: Span,
        refusal: impl FnOnce(&Self, &mut CheckState) -> Result<(), CranelispError>,
    ) -> Result<(), CranelispError> {
        let settled = self.apply_subst(state, ty);
        if matches!(
            self.bound_satisfaction(state, &bound.trait_name, bound.binding.as_ref(), &settled),
            crate::traits::TraitSatisfaction::Satisfied
                | crate::traits::TraitSatisfaction::Undetermined
        ) {
            return Ok(());
        }
        let subst = state.subst.clone();
        let recorded = state.recorded_bounds.len();
        let refused = refusal(self, state);
        state.subst = subst;
        state.recorded_bounds.truncate(recorded);
        refused.and_then(|()| {
            debug_assert!(false, "a site judges a bound otherwise than settlement");
            Err(CranelispError::TypeError {
                message: format!("internal: the bound `{}` is judged twice", bound.trait_name),
                location: ErrorLocation::from_span(span),
            })
        })
    }

    /// One declared bound against its subject's settled type, through the
    /// shared satisfaction step; a still-variable subject is skipped.
    fn judge_declared_bound(
        &self,
        state: &CheckState,
        declared: &crate::program::DeclaredBound,
        definition: &str,
        span: cranelisp_types::Span,
    ) -> Result<(), CranelispError> {
        let settled = self.apply_subst(state, &Type::Var(declared.subject));
        let trait_name = &declared.bound.trait_name;
        let binding = declared.bound.binding.as_ref();
        let verdict = self.bound_satisfaction(state, trait_name, binding, &settled);
        let reason = match verdict {
            crate::traits::TraitSatisfaction::Unsatisfied(unsatisfied) => unsatisfied.text(|| {
                let [settled] = crate::message_types::message_types([&settled]);
                format!("no impl of trait {trait_name} for type {settled}")
            }),
            crate::traits::TraitSatisfaction::BindingDiffers => crate::traits::binding_differs(
                trait_name,
                &settled,
                &self.apply_subst(state, binding.expect("a judged binding")),
                span,
            )
            .message()
            .to_string(),
            crate::traits::TraitSatisfaction::Satisfied
            | crate::traits::TraitSatisfaction::Undetermined => return Ok(()),
        };
        Err(CranelispError::TypeError {
            message: format!(
                "{reason} (declared bound of {} of {definition})",
                declared.subject_name
            ),
            location: ErrorLocation::from_span(span),
        })
    }

    /// Pass 3 (finalize): the complete set of constrained/parametric fn names to
    /// monomorphise (`design/typecheck/traits.md` §6 "Detection") — the per-cluster
    /// `detect_constrained_fns` result, the accumulator carry (prior REPL evals),
    /// plus (Additive strategy only) a live-table scan for cross-call
    /// constrained / polymorphic-with-ast fns.
    pub(super) fn collect_all_constrained_names(
        &self,
        state: &mut CheckState,
        single_sig_defns: &[&Defn],
        accumulator: &mut ModuleCheckAccumulator,
        strategy: ModuleStrategy,
    ) -> HashSet<Symbol> {
        let mut constrained_fn_names = self.detect_constrained_fns(state, single_sig_defns);

        // Add previously-accumulated constrained fns and those from prior REPL evals
        constrained_fn_names.extend(accumulator.constrained_fn_names.drain());

        if strategy == ModuleStrategy::Additive {
            let r = self.current_symbol_table(state);
            for (name, entry) in r.view().iter() {
                if entry.callable().is_some_and(|callable| {
                    matches!(
                        callable.arm.life,
                        Life::Template {
                            body: TemplateBody::Ast(_),
                            ..
                        }
                    )
                }) {
                    constrained_fn_names.insert(name.clone());
                }
            }
        }

        constrained_fn_names
    }

    /// Sweep post-pass outputs from `state` into the accumulator. Post-passes
    /// (the drain's rounds, pass4_monomorphise) write new method resolutions into
    /// `state.method_resolutions`; merge these into the accumulator so it becomes
    /// the single authoritative source.
    pub(super) fn sweep_post_pass_outputs(
        &self,
        state: &mut CheckState,
        accumulator: &mut ModuleCheckAccumulator,
    ) {
        accumulator.resolutions = std::mem::take(&mut state.method_resolutions);
        accumulator
            .expr_types
            .extend(std::mem::take(&mut state.expr_types));
        accumulator
            .warnings
            .extend(std::mem::take(&mut state.warnings));
    }

    pub(super) fn finalize_check_result_inner(
        &self,
        state: &mut CheckState,
        accumulator: &mut ModuleCheckAccumulator,
        working_program: &[TopLevel],
        strategy: ModuleStrategy,
    ) -> Result<CheckResult, CranelispError> {
        // Phase 2: generalize all functions (matching pass2_check_bodies Phase 2).
        // Clear false-positive constrained markers.
        self.regeneralize_defn_schemes(state, accumulator)?;

        // Pass 2.5: resolve multi-sig overloads.
        // Side effect: registers mangled variants on the symbol table.
        // The returned Vec<Defn> was carried on CheckResult.default_method_defns
        // pre-slim; no longer needed — mangled entries live on SymbolTable.
        // `multi_sig_mangled_names` (base → [mangled]) IS needed below: the
        // re-annotation block re-keys multi-sig variant entries by their mangled
        // names (the internal `{name}__v{i}` keys are gone post-registration).
        let mut multi_sig_mangled_names = MangledNamesByBase::new();
        let _multi_sig_defns = self.resolve_multi_sig_overloads(
            state,
            working_program,
            accumulator,
            &mut multi_sig_mangled_names,
        )?;

        // Pass 3: detect constrained polymorphic functions (cluster result +
        // accumulator carry + Additive live-table scan).
        let single_sig_defns = Self::collect_single_sig_defns(working_program);
        let constrained_fn_names =
            self.collect_all_constrained_names(state, &single_sig_defns, accumulator, strategy);

        // Instance demands are derived after overload back-flow and scheme
        // settlement below; nested rechecks must see that same settled scheme.

        // S84 Wave 1b (FIXME 0374/0378 issue 3): register discovered `test-*`
        // entry points as monomorphisation ROOTS — mint a concrete
        // `(Fn [] (Option String))` instance under the bare name for any
        // slot-less `Polymorphic` degenerate test fn (`(defn test-x [] None)`).
        // Run AFTER both `regeneralize_defn_schemes` passes so the regeneralize's
        // unconditional scheme-writeback cannot demote the minted concrete
        // scheme back to `(Option a)`. The discovery readers
        // (`discover_test_names` / `discover_eligible_tests`) read the concrete
        // instance's slot under the same name.
        // Pass 5: drain the deferred multi-sig/overload resolutions and
        // auto-curry. This is the TOP-LEVEL drain of `state.pending_overload_
        // resolutions`, which `infer.rs` fills whenever a call targets an
        // overloaded base (it mints a fresh return var and defers, NOT resolving
        // per-defn). It unifies each deferred call's return var with the selected
        // variant's concrete return and records the `SigDispatch` resolution at
        // the call span. (Corrects the former "already resolved per-defn" comment
        // — I1: nothing drains per-defn; this ordering is load-bearing for the
        // LEG-2 value scan below.) NOTE (§11.8.3 Important 1): `recheck_body_for_
        // mono` runs a SECOND, SCOPED invocation over the isolated pendings a mono
        // body defers, so its inner multi-sig dispatch carriers land in the mono
        // view — the outer pendings here are unaffected by that scoped drain.
        // A refusal inside a held implementation method's body is that
        // method's nonconformance (spec §7.1.5), named as at its body check.
        // The pending impls' target variables stay held through the drain
        // and the discharge: they are part of the one rigid set.
        self.drain_and_discharge(state, accumulator)?;
        // The settlement point of every held implementation method
        // (design/typecheck/traits.md §3 step 8): after the final drain, so
        // each scheme is read from the drained substitution, and before both
        // harvest windows, so a template's demands are minted.
        self.settle_held_impl_methods(state, accumulator)?;
        // After the held methods settle, every implementation's record is
        // published from settled state (traits §3.3.3).
        let settled_impls = self.publish_pending_impls(state)?;

        // S110 C-4 — re-settle any caller whose stored scheme was left spuriously
        // `Polymorphic` because the call in its body was an overloaded/multi-arity
        // dispatch DEFERRED past the FIXME-0349 re-generalize above. `(defn main []
        // (pure (h 7)))` calling `(defn h ([:Int x] x) …)` defers `(h 7)` at
        // `infer.rs` (the `state.overloads` guard mints a fresh return var and
        // pushes a `pending_overload_resolution`); only `resolve_pending_overloads`
        // (just above) unifies that var with the selected variant's concrete `Int`
        // return. That runs AFTER the re-generalize that fixed `main`'s scheme, so
        // `main` was generalized while its return var was still free → quantified →
        // slot-less `Polymorphic`, which the backend correctly declines to codegen
        // (the "entry module has no `main` function" `--run`/`--link` misdirect; the
        // REPL face is the §3.11 ambiguity on `main$`).
        //
        // This SCOPED pass re-runs the idempotent generalize+reslot ONLY for entries
        // currently in the `Polymorphic` state (its `regeneralize_only_polymorphic`
        // gate SKIPS `Concrete` entries), so it collapses such a `main` to its true
        // `(Fn [] (IO Int))` `Concrete{slot}` WITHOUT touching the concrete schemes
        // minted by `register_test_fn_mono_roots` above — a BLANKET third
        // `regeneralize_defn_schemes` would overwrite a mono-root's minted concrete
        // scheme back to its polymorphic registered signature (the finalize ordering
        // hazard the mono-root comment guards; `test_fn_registered_as_mono_root_
        // gets_concrete_instance`). Genuinely polymorphic defns (`(defn empty []
        // [])`, scheme stays `(Fn [] (Vec a))`) are non-concrete after
        // re-generalize and stay `Polymorphic`.
        self.regeneralize_only_polymorphic(state, accumulator)?;

        // Overlap at registration (spec §8.6.4; typecheck §5.3): no later step
        // changes a cluster declaration's scheme, and every later error
        // follows the overlap.
        self.check_cluster_overlaps(state, working_program)?;

        // Every scheme an implementation is compared by is final here (traits
        // §3.6).
        self.check_default_conformance(
            state,
            &accumulator.bodies,
            working_program,
            &settled_impls,
        )?;
        // After it, so that a type the trait forbids is reported against the
        // trait.
        self.check_replaced_method_types(state, &settled_impls)?;

        // Test entry roots are the final scheme refinement for their checked
        // ledger records. Run after every source-monotype re-generalization so
        // the concrete `(Option String)` root cannot be overwritten before the
        // one publication window.
        self.register_test_fn_mono_roots(state, &mut accumulator.bodies)?;

        // §3.11.1 value-position scan for ALL top-level forms — single-clause
        // defns, the expression wrapper, AND multi-arity clauses (S112 leg a: the former
        // pre-drain `ClauseIndependence` leg is collapsed into this ONE post-drain
        // pass). It runs AFTER `resolve_pending_overloads` (so a clause pinned by a
        // sibling self-call — `rp4`'s `p`/`rot` — has acquired the concrete param
        // types the back-flow gives it: §5.1.2; and a deferred-overload return var
        // in a value position — `(let [r (h 7)] r)` — is unified to the variant's
        // concrete return: B1) AND AFTER `regeneralize_only_polymorphic` (so a
        // caller left spuriously `Polymorphic` at drain time is collapsed to
        // `Concrete`, its unpinned-`[]` body then SCANNED rather than poly-skipped:
        // B2). It stays BEFORE `sweep_post_pass_outputs` (below), which drains
        // `state.expr_types` that both this scan and `collect_unresolved_dispatch`
        // read by span.
        if let Some(amb) = self.find_ambiguous_top_level_form(state, accumulator, working_program) {
            return Err(amb.into_error());
        }

        // The unresolved-return-poly-dispatch signal (carrier (A), FIXME 0611
        // ratified; `design/typecheck/return-poly-dispatch-signal.md` §3.1). int
        // applies this at the entry/eval-result boundary it owns (Principle 19).
        // Computed HERE — POST-drain alongside the LEG-2 value scan, BEFORE
        // `sweep_post_pass_outputs` drains `state.expr_types` — so the
        // dispatch-outcome read (`method_return_dispatch_type`, which reads the
        // per-span recorded type) sees the settled types, NOT an emptied map, and
        // every dispatch the drain could select is selected. It is co-located
        // with LEG 2 to keep the two span-map readers
        // adjacent within the same pre-sweep window. EMPTY for every valid program.
        let unresolved_dispatch = self.collect_unresolved_dispatch(state, working_program);
        // Read in the same window (traits §7.0.9, row UV-1).
        let undecided_value = self.find_undecided_value(state, working_program);

        // Post-drain multi-sig variant finalisation (S112 leg a §11.3(B), extends
        // the S91 Wave-7 / FIXME 0432 Face A return-type refresh). Runs AFTER the
        // drain so the §5.1.2 back-flow has settled every clause's params: Phase A
        // promotes a back-flow-pinned clause (registered as a `$Var` `Polymorphic`
        // template pre-drain) to its `Concrete{slot}` sibling under the concrete
        // mangle — the exact name the drain's concrete branch recorded in each
        // caller's `SigDispatch`; Phase B refreshes persisted return types so a
        // later REPL cluster sees the concrete return (not a stale `:a`). It
        // mutates `multi_sig_mangled_names` to re-point at the concrete siblings so
        // the `finalize_annotations_and_publish` re-annotation below targets them.
        self.finalize_multi_sig_variant_types(
            state,
            working_program,
            accumulator,
            &mut multi_sig_mangled_names,
        )?;

        self.check_declared_bounds(state, accumulator)?;

        // §11.8.3 leg D3 — the SECOND mono-harvest settlement point. Now that
        // `finalize_multi_sig_variant_types` (Phase A) has settled every multi-sig
        // clause concrete, scan the MULTI-SIG clause bodies for inner mono call
        // sites (a poly hop like `(idpoly n)` inside `build`'s clause body). The
        // single-sig pass-4 above (line ~1015) filtered every multi-sig defn out
        // (`Defn::body()` panics on them), so a poly callee reached only from a
        // multi-sig clause body was never enqueued → codegen `undefined function`.
        // This is the SAME `pass4_monomorphise` harvest (arch W2a pin — one
        // parameterized fn at two settlement points, not a forked sibling),
        // invoked with the complementary `MultiSig` family. Runs BEFORE the sweep
        // below so the minted SigDispatch carriers reach the accumulator that
        // `finalize_annotations_and_publish` rebuilds each mangled variant's
        // `codegen_view` from. Legs R2 (inner multi-sig-dispatch) and R1 (inline
        // gate) ride the shared `monomorphise_call`/`infer_apply` seams, firing for
        // any minted body regardless of which settlement point drove it.
        let multi_sig_defns =
            Self::collect_defns_for_mono(working_program, MonoDefnFamily::MultiSig);
        debug_assert_eq!(
            single_sig_defns.len() + multi_sig_defns.len(),
            working_program
                .iter()
                .filter(|t| matches!(t, TopLevel::Defn(_)))
                .count(),
            "the SingleSig + MultiSig mono-harvest families MUST partition every \
             top-level Defn exactly once (arch W2a pin — complementary AND total); \
             a later-added defn family that reaches neither is this assert's job to \
             catch loudly"
        );
        self.pass4_monomorphise(
            state,
            &multi_sig_defns,
            &constrained_fn_names,
            &mut accumulator.bodies,
        )?;

        // MC-X4 / MC-X4b — the SINGLE-SIG consumer RE-HARVEST at the settlement
        // point (P26 — record from settled state). A poly callee consuming a
        // MULTI-SIG fn's bare return (`(mycount (build 3))` in a single-sig body,
        // or `(unwrap (build 3))` over an explicit generic ADT field) had its arg type — the
        // multi-sig call's RESULT — as a residual `Var` at the PRE-drain single-sig
        // pass-4 (line ~1023), because a multi-sig call's return settles only in the
        // drain (`resolve_pending_overloads`) + Phase A. So `collect_mono_call_sites`'
        // concreteness gate SKIPPED the consumer's call and no ground `mycount$Vec$Int`
        // / `unwrap$Box` instance minted → codegen `undefined function`.
        //
        // Now that the drain + `finalize_multi_sig_variant_types` have settled every
        // multi-sig return, RE-RUN the single-sig harvest: `resolve_expr_types`
        // re-derives each consumer's arg type through the now-settled `state.subst`
        // (→ concrete), so the instance mints and its call-site carrier lands — both
        // reach the `finalize_annotations_and_publish` codegen-view rebuild below
        // (Phase 5). Idempotent for the instances the pre-drain pass already minted:
        // `register_mono_entry` preserves the existing `got_slot`, and the
        // concreteness gate re-admits the same concrete args. Runs in the SAME
        // post-settlement / pre-sweep window as the D3 MultiSig harvest above (the
        // §11.8.3 "one parameterized fn at two settlement points" precedent, extended
        // to the single-sig consumer face). `class=carrier-loss`.
        // Implementation-method bodies (written and inherited) are cluster
        // defns too, held in `default_method_defns` rather than the source
        // program. Their calls demand instances like any body's: an inherited
        // default calling a generic definition of the trait's home mints that
        // instance in the writer's module (spec §7.1.5, §8.6). Constrained-name
        // detection above stays over the source program.
        let impl_method_defns = &accumulator.default_method_defns;
        let harvested: Vec<&Defn> = single_sig_defns
            .iter()
            .copied()
            .chain(impl_method_defns.iter().filter(|defn| !defn.is_multi_sig()))
            .collect();
        self.pass4_monomorphise(
            state,
            &harvested,
            &constrained_fn_names,
            &mut accumulator.bodies,
        )?;

        // Sweep post-pass outputs from self.state into the accumulator (the
        // single authoritative source for the final CheckResult).
        self.sweep_post_pass_outputs(state, accumulator);

        // Phase 5: final callee write + re-annotate every defn/impl AST from the
        // settled side maps + subst, rebuilding each `Concrete{slot}`
        // codegen_view post-mono.
        self.finalize_annotations_and_publish(
            state,
            accumulator,
            working_program,
            &multi_sig_mangled_names,
        )?;

        // Pass 5: interprocedural ownership inference (S102 CS-1..4;
        // `design/typecheck/ownership-inference.md`). A post-pass over the
        // now-settled cluster — mono done, callees written, `codegen_view`
        // rebuilt post-mono. Read-path increment: summaries are emitted but
        // UNconsumed by codegen (backend mechanisms are Wave 11), so the pass
        // is behaviour-neutral. Toggle-gated at its entry (`CRANELISP_NO_OWNERSHIP`
        // set ⇒ emits nothing, §13.5).
        crate::ownership::run_pass5(self, state);

        // Build CheckResult from the accumulator (authoritative source).
        // Sprint 57 Wave 2 step 4: CheckResult slimmed to `{ warnings, display }`.
        // The legacy `method_resolutions` / `expr_types` / `mono_defns` /
        // `constrained_fn_names` / `default_method_defns` fields were retired —
        // their data lives on annotated AST nodes and `ModuleEntry::Def` entries
        // (symbol-table registrations above are the durable carriers).
        let result = CheckResult {
            warnings: std::mem::take(&mut accumulator.warnings),
            display: None,
            // Computed above (before the `expr_types` sweep) — the 0611 carrier.
            unresolved_dispatch,
            undecided_value,
        };

        Ok(result)
    }

    /// Settle every implementation method held at writeback because its body
    /// has drain work (design/typecheck/traits.md §3 step 8; defect 1074;
    /// Principle 26). Each scheme becomes `generalize(apply(subst, declared))`:
    /// a concrete one builds its strict view and settles concrete, anything
    /// still open settles as a template. Publication then refreshes it like
    /// any settled method and never sees the writeback scheme.
    fn settle_held_impl_methods(
        &self,
        state: &mut CheckState,
        accumulator: &ModuleCheckAccumulator,
    ) -> Result<(), CranelispError> {
        let mut held: Vec<(Symbol, crate::checker::PendingImplView)> =
            std::mem::take(&mut state.pending_impl_views)
                .into_iter()
                .collect();
        held.sort_by(|(a, _), (b, _)| a.cmp(b));
        for (name, pending) in held {
            let scheme = self.generalize(state, &apply(&state.subst, &pending.scheme.ty));
            let mut ast = pending.ast;
            let mut body_spans = HashSet::new();
            collect_expr_spans(&ast.body, &mut body_spans);
            let expr_types: HashMap<Span, Type> = accumulator
                .expr_types
                .iter()
                .chain(&state.expr_types)
                .filter(|(span, _)| body_spans.contains(span))
                .map(|(span, ty)| (*span, apply(&state.subst, ty)))
                .collect();
            let late: HashMap<Span, ResolvedCall> = state
                .method_resolutions
                .resolved_calls
                .iter()
                .filter(|(span, _)| body_spans.contains(span))
                .map(|(span, resolution)| (*span, resolution.clone()))
                .collect();
            annotate_variant_from_maps(&mut ast, &expr_types, &late);
            apply_subst_to_variant(&state.subst, &mut ast);
            self.refuse_ambiguous_impl_method(state, &scheme, &ast.body, &pending.conformance)?;
            let mut callees = pending.callees;
            callees.extend(self.harvest_callees(state, &late, &HashMap::new()));
            callees.sort_by(|a, b| {
                a.module
                    .as_ref()
                    .cmp(b.module.as_ref())
                    .then(a.symbol.as_ref().cmp(b.symbol.as_ref()))
            });
            callees.dedup();
            if scheme.ty.is_concrete() {
                let Some(view) = build_concrete_codegen_view(
                    &name,
                    &ast,
                    &scheme,
                    &state.method_resolutions.pattern_ctors,
                    &state.method_resolutions.var_refs,
                    &state.method_resolutions.apply_refs,
                )?
                else {
                    continue;
                };
                self.current_symbol_table_mut(state)
                    .settle_checked_concrete(&name, scheme, ast, view, callees)
                    .map_err(crate::result::lifecycle_error)?;
            } else {
                let kind = if scheme.constraints.is_empty() {
                    TemplateKind::Parametric
                } else {
                    TemplateKind::Constrained
                };
                self.current_symbol_table_mut(state)
                    .settle_checked_template(&name, scheme, ast, kind, callees)
                    .map_err(crate::result::lifecycle_error)?;
            }
        }
        Ok(())
    }

    /// Phase 5 (finalize) tail — the AST re-annotation / re-key / publish pass
    /// extracted from `finalize_check_result_inner` (`design/typecheck/monomorphisation.md`
    /// §3.3 step 9). Reads the now-settled side maps + subst; the callee writeback
    /// is the 0472 seam and the per-`Concrete{slot}` `codegen_view` rebuild is
    /// the post-mono view (§10.2 pattern-ctor sidecar threaded through).
    pub(super) fn finalize_annotations_and_publish(
        &self,
        state: &mut CheckState,
        accumulator: &mut ModuleCheckAccumulator,
        working_program: &[TopLevel],
        _multi_sig_mangled_names: &MangledNamesByBase,
    ) -> Result<(), CranelispError> {
        // Resolve all accumulated expr_types through the final substitution.
        let resolved_expr_types: HashMap<Span, Type> = accumulator
            .expr_types
            .iter()
            .map(|(span, ty)| (*span, apply(&state.subst, ty)))
            .collect();

        // Step 1b: AST annotation is primarily per-defn (check_form_body_single_defn,
        // check_form_body_multi_sig, check_impl_method, check_hkt_impl_method,
        // monomorphise_call). However, cross-defn substitution refinement (e.g.,
        // constrained fns pinned by call sites) and batch post-passes (Phase 3
        // re-resolve, Pass 5 overloads/auto-curry) may add new resolutions after
        // per-defn annotation. Re-annotate ASTs that have new information.
        //
        // S84 ConcreteType arc (FIXME 0394/0395): final publication consumes the
        // checked-body ledger only after mono/dispatch settlement, annotates from
        // `accumulator.resolutions`, and builds each `Concrete` codegen view in
        // that same atomic settlement. No body/view was published earlier.
        //
        // Scope: only a `UserFn { Concrete{slot} }` entry is a body-AST-node-typed
        // codegen target (§3.1.1) — its view is the one the backend backstop
        // guards. Mono-instance entries already populated their post-mono view at
        // the `register_mono_entry` seam (their bodies are built post-subst with
        // the dispatch already resolved); they are not re-walked here.
        {
            // Snapshot the pattern-ctor sidecar BEFORE the mutable symbol-table
            // borrow — `current_symbol_table_mut(state)` borrows `state` mutably,
            // so the codegen-view rebuild inside the closure cannot also read
            // `state.method_resolutions` (§10.2 requires the sidecar to reach
            // `from_expr`). The map is per-cluster (spans → FQSymbols), cheap.
            // An implementation method's body settles in the cluster's drain
            // (defect 1074), so its callees take the late resolutions as a
            // checked body's do. Harvested before the table's write guard.
            let mut late_impl_callees: HashMap<Symbol, Vec<FQSymbol>> = HashMap::new();
            // Held methods settled before the harvest windows
            // (`settle_held_impl_methods`); nothing is pending here.
            debug_assert!(state.pending_impl_views.is_empty());
            for defn in &accumulator.default_method_defns {
                let ast = {
                    self.current_symbol_table(state)
                        .view()
                        .lookup(&defn.name)
                        .and_then(Binding::callable)
                        .and_then(|callable| match &callable.arm.life {
                            Life::Concrete { ast: Some(ast), .. } => Some(ast.clone()),
                            Life::Template {
                                body: TemplateBody::Ast(ast),
                                ..
                            } => Some(ast.clone()),
                            _ => None,
                        })
                };
                let Some(ast) = ast else { continue };
                let mut body_spans = HashSet::new();
                collect_expr_spans(&ast.body, &mut body_spans);
                let late: HashMap<Span, ResolvedCall> = accumulator
                    .resolutions
                    .resolved_calls
                    .iter()
                    .filter(|(span, _)| body_spans.contains(span))
                    .map(|(span, resolution)| (*span, resolution.clone()))
                    .collect();
                late_impl_callees.insert(
                    defn.name.clone(),
                    self.harvest_callees(state, &late, &HashMap::new()),
                );
            }
            let pattern_ctors_for_views = accumulator.resolutions.pattern_ctors.clone();
            let var_refs_for_views = accumulator.resolutions.var_refs.clone();
            let apply_refs_for_views = accumulator.resolutions.apply_refs.clone();
            let sym_table = &mut self.current_symbol_table_mut(state);
            // Reannotate `existing` from the final side maps + subst, then, for a
            // `Concrete{slot}` codegen target, rebuild `codegen_view` from the
            // refreshed (post-mono) variant. Returns `Result` (S114 carrier
            // flip): `build_concrete_codegen_view` propagates the located
            // `ViewBuildError::Unresolved` gate error rather than swallowing a
            // real-span resolution miss into the lenient fallback.
            let reannotate_and_refresh_view = |name: &Symbol,
                                               sym_table: &mut SymbolTable<C, L>,
                                               resolved_expr_types: &HashMap<Span, Type>,
                                               method_resolutions: &HashMap<Span, ResolvedCall>,
                                               subst: &Subst|
             -> Result<(), CranelispError> {
                let Some(callable) = sym_table
                    .get(name.as_ref())
                    .and_then(Binding::callable)
                    .cloned()
                else {
                    return Ok(());
                };
                let scheme = callable.arm.scheme.clone();
                let (mut existing, kind, mut callees) = match callable.arm.life {
                    Life::Concrete {
                        ast: Some(ast),
                        callees,
                        ..
                    } => (ast, None, callees),
                    Life::Template {
                        body: TemplateBody::Ast(ast),
                        kind,
                        callees,
                    } => (ast, Some(kind), callees),
                    _ => return Ok(()),
                };
                annotate_variant_from_maps(&mut existing, resolved_expr_types, method_resolutions);
                apply_subst_to_variant(subst, &mut existing);
                if let Some(late) = late_impl_callees.get(name) {
                    callees.extend(late.iter().cloned());
                    callees.sort_by(|a, b| {
                        a.module
                            .as_ref()
                            .cmp(b.module.as_ref())
                            .then(a.symbol.as_ref().cmp(b.symbol.as_ref()))
                    });
                    callees.dedup();
                }
                if let Some(kind) = kind {
                    sym_table
                        .settle_checked_template(name, scheme, existing, kind, callees)
                        .map_err(crate::result::lifecycle_error)?;
                } else if let Some(view) = build_concrete_codegen_view(
                    name,
                    &existing,
                    &scheme,
                    &pattern_ctors_for_views,
                    &var_refs_for_views,
                    &apply_refs_for_views,
                )? {
                    sym_table
                        .settle_checked_concrete(name, scheme, existing, view, callees)
                        .map_err(crate::result::lifecycle_error)?;
                }
                Ok(())
            };
            // Impl registration has already resolved the trait and target and
            // minted the exact method symbols. Re-annotation consumes those
            // settled names directly; reconstructing them from `TraitImpl`
            // syntax would discard canonical identity (Principles 24 and 26).
            for defn in &accumulator.default_method_defns {
                reannotate_and_refresh_view(
                    &defn.name,
                    sym_table,
                    &resolved_expr_types,
                    &accumulator.resolutions.resolved_calls,
                    &state.subst,
                )?;
            }
        }

        let checked_bodies = std::mem::take(&mut accumulator.bodies).into_checked()?;
        let mut overload_drafts: HashMap<Symbol, Vec<(usize, Symbol, CallableArmDraft)>> =
            HashMap::new();
        for mut checked in checked_bodies {
            let name = checked.registration.publication_name.clone();
            annotate_variant_from_maps(
                &mut checked.ast,
                &resolved_expr_types,
                &accumulator.resolutions.resolved_calls,
            );
            apply_subst_to_variant(&state.subst, &mut checked.ast);

            let mut body_spans = HashSet::new();
            collect_expr_spans(&checked.ast.body, &mut body_spans);
            let late_resolutions: HashMap<Span, ResolvedCall> = accumulator
                .resolutions
                .resolved_calls
                .iter()
                .filter(|(span, _)| body_spans.contains(span))
                .map(|(span, resolution)| (*span, resolution.clone()))
                .collect();
            checked
                .callees
                .extend(self.harvest_callees(state, &late_resolutions, &HashMap::new()));
            // A clause calling its own family is a self-edge: the skip
            // compares the family, not the clause (FD1).
            if let BodyTarget::MultiSignatureClause { group, .. } = &checked.registration.target {
                checked.callees.retain(|callee| {
                    callee.module != state.current_module || callee.symbol != *group
                });
            }
            // FD1's invariant 2, where the body's callees are finished.
            #[cfg(test)]
            {
                let owner = FQSymbol {
                    module: state.current_module.clone(),
                    symbol: name.clone(),
                };
                let family = match &checked.registration.target {
                    BodyTarget::MultiSignatureClause { group, .. } => Some(FQSymbol {
                        module: state.current_module.clone(),
                        symbol: group.clone(),
                    }),
                    BodyTarget::Direct(_) => None,
                };
                self.assert_markers_have_edges(
                    &owner,
                    family.as_ref(),
                    &body_spans,
                    &[
                        &accumulator.resolutions.var_refs,
                        &state.method_resolutions.var_refs,
                    ],
                    &checked.callees,
                );
            }
            checked.callees.sort_by(|a, b| {
                a.module
                    .as_ref()
                    .cmp(b.module.as_ref())
                    .then(a.symbol.as_ref().cmp(b.symbol.as_ref()))
            });
            checked.callees.dedup();

            let scheme = self
                .current_symbol_table(state)
                .view()
                .lookup(&name)
                .and_then(Binding::callable)
                .map(|callable| callable.arm.scheme.clone())
                .ok_or_else(|| CranelispError::TypeError {
                    message: format!("internal: missing declaration for checked body `{name}`"),
                    location: ErrorLocation::from_span(checked.registration.span),
                })?;
            // The expression wrapper is an execution boundary, not a reusable polymorphic
            // definition. A result-only residual below a preserved constructor
            // therefore takes the already-approved bounded-defaulting path and
            // receives a concrete execution scheme/view. Keep the checked AST
            // unchanged: int reads its original inferred type for REPL display
            // while the producer/release boundary reads the concrete view.
            //
            // The two §3.11.2 display-only shapes stay templates: a bare name
            // or literal empty vector is rendered without execution, so minting
            // a runtime capability for it would be the wrong lifecycle.
            let display_only_expr = name.as_ref() == EXPRESSION_WRAPPER
                && match &checked.ast.body {
                    Expr::Var { .. } => true,
                    Expr::VecLit { elements, .. } => elements.is_empty(),
                    _ => false,
                };
            let defaulted_expr =
                if name.as_ref() == EXPRESSION_WRAPPER
                    && !display_only_expr
                    && !scheme.ty.is_concrete()
                    && scheme.constraints.is_empty()
                {
                    let ast = default_residual_parameters(&checked.ast, &scheme)?;
                    let result = ast.body.inferred_type().cloned().ok_or_else(|| {
                        CranelispError::TypeError {
                            message: "internal: defaulted expression body has no inferred type"
                                .into(),
                            location: ErrorLocation::from_span(ast.span),
                        }
                    })?;
                    let execution_scheme = Scheme {
                        type_vars: Vec::new(),
                        constraints: HashMap::new(),
                        ty: Type::Fn(Vec::new(), Box::new(result)),
                    };
                    Some((ast, execution_scheme))
                } else {
                    None
                };
            let draft = if scheme.ty.is_concrete() && scheme.constraints.is_empty() {
                let view = build_concrete_codegen_view(
                    &name,
                    &checked.ast,
                    &scheme,
                    &accumulator.resolutions.pattern_ctors,
                    &accumulator.resolutions.var_refs,
                    &accumulator.resolutions.apply_refs,
                )?
                .ok_or_else(|| CranelispError::TypeError {
                    message: format!("could not build concrete view for `{name}`"),
                    location: ErrorLocation::from_span(checked.registration.span),
                })?;
                CallableArmDraft::concrete_body(
                    scheme.clone(),
                    checked
                        .ast
                        .params
                        .iter()
                        .map(|(param, _)| param.clone())
                        .collect(),
                    checked.ast.clone(),
                    view,
                    checked.callees.clone(),
                )
            } else if let Some((defaulted_ast, execution_scheme)) = defaulted_expr {
                let view = build_concrete_codegen_view(
                    &name,
                    &defaulted_ast,
                    &execution_scheme,
                    &accumulator.resolutions.pattern_ctors,
                    &accumulator.resolutions.var_refs,
                    &accumulator.resolutions.apply_refs,
                )?
                .ok_or_else(|| CranelispError::TypeError {
                    message: "could not build concrete view for the expression".into(),
                    location: ErrorLocation::from_span(checked.registration.span),
                })?;
                CallableArmDraft::concrete_body(
                    execution_scheme,
                    Vec::new(),
                    checked.ast.clone(),
                    view,
                    checked.callees.clone(),
                )
            } else {
                let kind = if scheme.constraints.is_empty() {
                    TemplateKind::Parametric
                } else {
                    TemplateKind::Constrained
                };
                CallableArmDraft::template(
                    scheme.clone(),
                    checked
                        .ast
                        .params
                        .iter()
                        .map(|(param, _)| param.clone())
                        .collect(),
                    TemplateBody::Ast(checked.ast.clone()),
                    kind,
                    checked.callees.clone(),
                )
            };

            match checked.registration.target {
                BodyTarget::Direct(_) => {
                    let settled_scheme = draft.scheme.clone();
                    match draft.settlement {
                        cranelisp_types::CallableArmSettlement::ConcreteBody {
                            ast,
                            view,
                            callees,
                        } => {
                            self.current_symbol_table_mut(state)
                                .settle_checked_concrete(&name, settled_scheme, ast, view, callees)
                                .map_err(crate::result::lifecycle_error)?;
                        }
                        cranelisp_types::CallableArmSettlement::Template {
                            body: TemplateBody::Ast(ast),
                            kind,
                            callees,
                        } => self
                            .current_symbol_table_mut(state)
                            .settle_checked_template(&name, settled_scheme, ast, kind, callees)
                            .map_err(crate::result::lifecycle_error)?,
                        cranelisp_types::CallableArmSettlement::Template { .. } => {
                            unreachable!("invariant: checked source body draft is AST-backed")
                        }
                        _ => unreachable!("invariant: callable-arm settlement is closed here"),
                    }
                }
                BodyTarget::MultiSignatureClause { group, clause } => {
                    overload_drafts
                        .entry(group)
                        .or_default()
                        .push((clause, name, draft));
                }
            }
        }

        for (group, mut entries) in overload_drafts {
            entries.sort_by_key(|(clause, _, _)| *clause);
            for (expected, (actual, _, _)) in entries.iter().enumerate() {
                if *actual != expected {
                    return Err(CranelispError::TypeError {
                        message: format!(
                            "internal: overload `{group}` has non-contiguous clause roster"
                        ),
                        location: ErrorLocation::from_span(Span::SYNTHETIC),
                    });
                }
            }
            let source = working_program.iter().find_map(|form| match form {
                TopLevel::Defn(defn) if defn.name == group && defn.is_multi_sig() => Some(defn),
                _ => None,
            });
            let Some(source) = source else {
                return Err(CranelispError::TypeError {
                    message: format!("internal: missing source declaration for overload `{group}`"),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                });
            };
            let mut table = self.current_symbol_table_mut(state);
            for (_, temporary_name, _) in &entries {
                table
                    .discard_declared(temporary_name)
                    .map_err(crate::result::lifecycle_error)?;
            }
            table
                .install_overloaded(
                    group,
                    source.docstring.clone(),
                    0,
                    entries.into_iter().map(|(_, _, draft)| draft).collect(),
                    source.visibility,
                )
                .map_err(crate::result::lifecycle_error)?;
        }
        Ok(())
    }

    // =================================================================
    // Unified multi-form check driver — drives `check_forms`'s internal
    // pipeline (Pass 1 register, Pass 2 check bodies, finalize) over a
    // `&[TopLevel]` slice and returns the `CheckResult` (including display
    // info). The production entry surface is `check_forms` in `form.rs`,
    // which discards the display-bearing `CheckResult`; this driver retains
    // it so in-crate tests can assert on inferred types / schemes.
    // =================================================================

    /// Collect the program's `Defn`s belonging to ONE monomorphisation family
    /// (§11.8.3). The SINGLE parameterized harvest-input selector (arch W2a pin
    /// — NEVER a forked sibling of `collect_single_sig_defns`): invoked at the
    /// two mono settlement points with complementary families, so every `Defn`
    /// reaches EXACTLY one harvest invocation:
    ///
    /// - `SingleSig` — the pass-4 single-sig mono (`finalize.rs:1015`), untouched.
    /// - `MultiSig` — the post-`finalize_multi_sig_variant_types` clause-body
    ///   harvest (§11.8.3 leg D3), where multi-sig clauses are settled concrete.
    ///
    /// The `is_multi_sig()` partition is complementary AND total by construction:
    /// a `Defn` is multi-sig or it is not. The `debug_assert_eq!` inline in
    /// `finalize_check_result_inner` (at the second, `MultiSig` harvest call)
    /// makes "a later-added defn family silently skipped" a loud failure, not a
    /// silent hole (arch pin: filter must be total).
    pub(super) fn collect_defns_for_mono(
        program: &[TopLevel],
        family: MonoDefnFamily,
    ) -> Vec<&Defn> {
        program
            .iter()
            .filter_map(|top| {
                let TopLevel::Defn(defn) = top else {
                    return None;
                };
                let matches = match family {
                    MonoDefnFamily::SingleSig => !defn.is_multi_sig(),
                    MonoDefnFamily::MultiSig => defn.is_multi_sig(),
                };
                matches.then_some(defn)
            })
            .collect()
    }

    /// Collect only single-sig Defn entries (skip multi-sig) — the `SingleSig`
    /// family of [`Self::collect_defns_for_mono`].
    pub(super) fn collect_single_sig_defns(program: &[TopLevel]) -> Vec<&Defn> {
        Self::collect_defns_for_mono(program, MonoDefnFamily::SingleSig)
    }
}

/// The two complementary monomorphisation-harvest families (§11.8.3, arch W2a
/// pin). Every top-level `Defn` belongs to exactly one; the two harvest
/// invocations (pass-4 single-sig, post-Phase-A multi-sig) partition the set.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum MonoDefnFamily {
    /// Single-signature defns — the pass-4 mono (`finalize.rs:1015`).
    SingleSig,
    /// Multi-signature defns — the post-`finalize_multi_sig_variant_types`
    /// clause-body harvest (leg D3).
    MultiSig,
}

#[cfg(test)]
mod drain_order_tests;
#[cfg(test)]
mod drain_rounds_tests;
#[cfg(test)]
mod group_shared_tests;
#[cfg(test)]
mod tests;
