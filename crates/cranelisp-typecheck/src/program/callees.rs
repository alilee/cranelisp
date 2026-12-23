use super::*;

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    // =================================================================
    // Per-Form Typecheck API (v4 pipeline)
    // =================================================================

    /// The ONE shared callee-edge harvest, applied at EVERY body-check seam
    /// (FIXME 0472 — the `codegen_view` precedent: one helper, all seams).
    ///
    /// Combines the two edge channels for the body just checked, attributed
    /// to `caller`:
    /// - `ResolvedCall`-derived edges from the caller-supplied
    ///   method-resolutions delta (trait methods, sig-dispatch, auto-curry);
    /// - the completed `BodyFrame` user references (every
    ///   statically-resolved call-/value-position user-fn reference,
    ///   FIXME 0470).
    ///
    /// Top-level bodies retain [`Self::harvest_callees`] directly in the body
    /// ledger. This caller-attributed projection remains for
    /// `finalize_impl_method_writeback`, whose impl/default/HKT body settles at
    /// its local seam. Deliberately NOT wired:
    /// `recheck_body_for_mono` — a mono instance's body duplicates its
    /// constrained TEMPLATE's body, whose edges are already complete via the
    /// template's own defn-form check, and the call-site recorder gives the
    /// caller→template edge; the reverse closure reaches the minting caller
    /// through the template chain, and mono instances are re-minted whenever
    /// that caller re-typechecks.
    pub(crate) fn harvest_callees(
        &self,
        state: &CheckState,
        method_resolutions_delta: &HashMap<Span, ResolvedCall>,
        user_fn_refs: &HashMap<Span, FQSymbol>,
    ) -> Vec<FQSymbol> {
        self.harvest_callees_in_module(
            method_resolutions_delta,
            user_fn_refs,
            &state.current_module,
        )
    }

    pub(crate) fn harvest_callees_in_module(
        &self,
        method_resolutions_delta: &HashMap<Span, ResolvedCall>,
        user_fn_refs: &HashMap<Span, FQSymbol>,
        body_module: &ModuleFullPath,
    ) -> Vec<FQSymbol> {
        let mut callees: Vec<FQSymbol> = method_resolutions_delta
            .values()
            .filter_map(|resolved| self.resolved_call_to_fqsymbol(resolved, body_module))
            .chain(user_fn_refs.values().cloned())
            .collect();
        callees.sort_by(|a, b| {
            a.module
                .as_ref()
                .cmp(b.module.as_ref())
                .then(a.symbol.as_ref().cmp(b.symbol.as_ref()))
        });
        callees.dedup();
        callees
    }

    /// Derive the callee `FQSymbol` from a `ResolvedCall`, if it represents
    /// a user-defined dependency (not a builtin).
    pub(super) fn resolved_call_to_fqsymbol(
        &self,
        resolved: &ResolvedCall,
        current_module: &ModuleFullPath,
    ) -> Option<FQSymbol> {
        match resolved {
            ResolvedCall::TraitMethod {
                mangled_name,
                impl_module,
                ..
            } => {
                // S110 W0.1b (§1.1.1): the mangled method `Def` is STORED in the
                // impl-WRITER's module, carried on the resolution as
                // `impl_module` (read off the `TraitImpl` shell in
                // `try_resolve_trait_method`). This is the callees.rs "Step 5"
                // resolution — never `current_module`, which is wrong for a
                // cross-module trait call. Also repairs the S101 reverse index.
                Some(FQSymbol {
                    module: impl_module.clone(),
                    symbol: Symbol::from(mangled_name.as_ref()),
                })
            }
            ResolvedCall::SigDispatch { target } => match target {
                cranelisp_types::CallableTarget::Binding(owner)
                | cranelisp_types::CallableTarget::OverloadArm { owner, .. }
                | cranelisp_types::CallableTarget::MacroClause { owner, .. } => Some(owner.clone()),
                _ => None,
            },
            ResolvedCall::AutoCurry {
                trait_resolution, ..
            } => {
                // If there's an inner trait resolution, derive the edge from it.
                if let Some(inner) = trait_resolution {
                    self.resolved_call_to_fqsymbol(inner, current_module)
                } else {
                    // Plain-fn curry — NO edge from this path (FIXME 0619 leg 3).
                    // The old `{current_module, target}` derivation was WRONG for
                    // an imported curry target (target lives in its home module,
                    // not the caller's) and spurious for a local target. The
                    // correct edge lands via the OTHER channel: `infer_var`
                    // records the callee `Var` into `user_fn_refs` with the
                    // terminal storage home (the same source the carrier's
                    // callee-span transport reads — `mono_collect::resolve_auto_curry`),
                    // so the plain-fn curry callee is covered there, in agreement
                    // with the carrier. Recording a wrong-module duplicate here
                    // only starved/mis-named the S101 reverse index.
                    None
                }
            }
            ResolvedCall::BuiltinFn { .. } => {
                // Builtins are always available — no codegen dependency.
                None
            }
            // `ResolvedCall` is `#[non_exhaustive]` per Decision 47 / S69
            // Submission 32. Future variants land here; they default to "no
            // call graph edge" until the call-graph maintainers wire them.
            _ => None,
        }
    }

    /// Derive the STORAGE FQ the backend keys its ONE fetch on for a
    /// dispatch-leg selection (S110 0583, `design/arch/backend-keyed-consumer.md`
    /// §1.1) — the Apply-span `apply_refs` `ApplyRef::Dispatch` carrier (S114
    /// carrier flip — was the `resolved_targets` carrier the W0 writer never
    /// produced, FIXME 0616 leg 1). Called alongside every `resolved_calls`
    /// insert at a dispatch-selection seam ("recording happens where resolution
    /// happens", Principle 24).
    ///
    /// Unlike [`Self::resolved_call_to_fqsymbol`] (the `callees` projection,
    /// which drops builtins as non-dependencies) this INCLUDES the `BuiltinFn`
    /// arm: the primitive/operator leg is the named W1 failure scenario
    /// (`(+ 1 2)` — operators are trait methods, dispatched to their impl).
    /// The module derivation for TraitMethod / SigDispatch / AutoCurry is
    /// single-sourced on `resolved_call_to_fqsymbol` (Principle 7), so the
    /// carrier and the `callees` edge agree on the mangled entry's home.
    pub(crate) fn dispatch_target_fq(
        &self,
        state: &CheckState,
        resolved: &ResolvedCall,
    ) -> Option<FQSymbol> {
        match resolved {
            ResolvedCall::BuiltinFn { .. } => None,
            other => self.resolved_call_to_fqsymbol(other, &state.current_module),
        }
    }

    /// Record the dispatch-leg carrier for a just-inserted `ResolvedCall`
    /// (FIXME 0616 leg 1) — the ONE-line companion of a
    /// `state.method_resolutions.resolved_calls.insert(span, resolved)` at a
    /// seam that writes through `state`. Keyed at the same (Apply) span.
    ///
    /// **Carrier-identity precondition (§11.8.8, W3-review Important-1).** A
    /// dispatch is recorded ONLY where the callee resolves to its TABLE/carrier
    /// identity — trait method, overload, or primitive. A callee that is a §4.6
    /// LOCAL SHADOW (a `let`/`fn`/param binding masking a same-named
    /// trait/primitive, `(let [+ (fn [a b] 0)] (+ 1 2))`) is an INDIRECT call on
    /// the local closure's own scheme and records NO dispatch carrier here: its
    /// `infer_apply` resolution seams gate on
    /// [`CheckState::resolves_to_carrier_identity`] first, so a shadowed name
    /// never reaches this recorder (mis-dispatch → the trait method would be a
    /// spec §4.6 violation).
    pub(crate) fn record_dispatch_target(
        &self,
        state: &mut CheckState,
        span: Span,
        resolved: &ResolvedCall,
    ) {
        if let Some(fq) = self.dispatch_target_fq(state, resolved) {
            state
                .method_resolutions
                .apply_refs
                .insert(span, cranelisp_types::ApplyRef::Dispatch(fq));
        }
    }

    /// Settle the implementation `dispatch` selected for a use: the one step
    /// that yields a resolution (`design/typecheck/traits.md` §7.0.2). The
    /// selected method's whole type meets the trait method's type at the use,
    /// so a use never holds a resolution and an unrelated result type; then
    /// the use's dispatch carrier is recorded. A type that disagrees is an
    /// ordinary error at the use.
    pub(crate) fn settle_dispatch(
        &self,
        state: &mut CheckState,
        at: DispatchUse<'_>,
        dispatch: PendingDispatch,
    ) -> Result<ResolvedCall, CranelispError> {
        match dispatch.0 {
            Selected::Builtin(builtin) => {
                state.method_resolutions.apply_refs.insert(
                    at.site,
                    cranelisp_types::ApplyRef::Dispatch(builtin.storage_fq),
                );
                Ok(ResolvedCall::BuiltinFn {
                    name: builtin.jit_name,
                })
            }
            Selected::Method(method) => {
                self.refine_use(state, &at, &method)?;
                let resolution = ResolvedCall::TraitMethod {
                    trait_name: method.trait_name,
                    method_name: method.method_name,
                    impl_type: method.impl_type,
                    mangled_name: method.mangled_name,
                    impl_module: method.impl_module,
                };
                self.record_dispatch_target(state, at.site, &resolution);
                Ok(resolution)
            }
        }
    }

    /// Unify the trait method's type at a use with the selected method's. The
    /// implementation was found by the receiver's constructor alone, so a
    /// receiver its target does not cover is refused as having none (traits
    /// §3.7).
    fn refine_use(
        &self,
        state: &mut CheckState,
        at: &DispatchUse<'_>,
        method: &SelectedMethod,
    ) -> Result<(), CranelispError> {
        let selected = self.selected_method_type(state, at, method)?;
        let used = self.apply_subst(state, at.callee_type);
        self.unify_use(state, at, method, &selected, &used)
            .map_err(|disagreement| {
                self.uncovered_receiver(
                    &method.trait_name,
                    &method.method_name,
                    &selected,
                    &used,
                    at.site,
                )
                .unwrap_or(disagreement)
            })
    }

    /// Unify every parameter, then the result.
    fn unify_use(
        &self,
        state: &mut CheckState,
        at: &DispatchUse<'_>,
        method: &SelectedMethod,
        selected: &Type,
        used: &Type,
    ) -> Result<(), CranelispError> {
        let (Type::Fn(selected_params, selected_result), Type::Fn(used_params, used_result)) =
            (selected, used)
        else {
            return Err(internal_dispatch_error(at.site, {
                let [selected, used] = crate::message_types::message_types([selected, used]);
                format!(
                    "`{}` is dispatched with no function type ({selected} at {used})",
                    method.mangled_name
                )
            }));
        };
        // An implementation method with another parameter count is refused
        // before its body is checked, so no program reaches this.
        if selected_params.len() != used_params.len() {
            return Err(internal_dispatch_error(
                at.site,
                format!(
                    "`{}` takes {} parameters, and this use of its trait's method {}",
                    method.mangled_name,
                    selected_params.len(),
                    used_params.len()
                ),
            ));
        }
        for (param, used) in selected_params.iter().zip(used_params) {
            self.unify(
                state,
                crate::checker::Expected(param),
                crate::checker::Actual(used),
                at.site,
            )?;
        }
        self.unify(
            state,
            crate::checker::Expected(used_result),
            crate::checker::Actual(selected_result),
            at.site,
        )
    }

    /// The selected method's type at one use. A method of the binding group
    /// being checked is read from its declared type, before the table, which
    /// may hold the method it replaces; any other from its scheme. Either is
    /// instantiated, so a use never binds the method's own variables, and an
    /// undecided result is the use's own copy (traits §7.0.11 rule 6).
    fn selected_method_type(
        &self,
        state: &mut CheckState,
        at: &DispatchUse<'_>,
        method: &SelectedMethod,
    ) -> Result<Type, CranelispError> {
        let target = FQSymbol {
            module: method.impl_module.clone(),
            symbol: Symbol::from(method.mangled_name.as_ref()),
        };
        let scheme = if let Some(declared) = state.declared_impl_methods.get(&target) {
            declared.scheme(&state.subst)
        } else {
            self.probe_module_entry_owned(&target.module, target.symbol.as_ref())
                .and_then(|entry| entry.callable().map(|callable| callable.arm.scheme.clone()))
                .ok_or_else(|| {
                    internal_dispatch_error(
                        at.site,
                        format!("`{target}` is selected and has no type"),
                    )
                })?
        };
        Ok(self.instantiate_use(state, &scheme, at.reference))
    }
}

fn internal_dispatch_error(site: Span, what: String) -> CranelispError {
    CranelispError::TypeError {
        message: format!("internal: {what}"),
        location: ErrorLocation::from_span(site),
    }
}

/// A use being settled: where its resolution is recorded, the reference that
/// names the trait's method, and the method's type at the use.
pub(crate) struct DispatchUse<'t> {
    pub(crate) site: Span,
    pub(crate) reference: Span,
    pub(crate) callee_type: &'t Type,
}

/// The implementation method a use selected.
#[derive(Clone, Debug)]
pub(crate) struct SelectedMethod {
    pub(crate) trait_name: cranelisp_types::FQTraitName,
    pub(crate) method_name: Symbol,
    pub(crate) impl_type: cranelisp_types::FQTypeName,
    pub(crate) mangled_name: cranelisp_types::JitSymbol,
    /// The implementation writer's module, which stores the method.
    pub(crate) impl_module: ModuleFullPath,
}

/// A selection whose use has not met the selected type. Its contents are
/// private, so [`TypeCheckEnv::settle_dispatch`] is the only way to a
/// resolution, and no seam can record one without refining its use.
#[derive(Clone, Debug)]
pub(crate) struct PendingDispatch(Selected);

#[derive(Clone, Debug)]
enum Selected {
    Method(SelectedMethod),
    Builtin(crate::checker::ResolvedBuiltin),
}

impl PendingDispatch {
    pub(crate) fn method(method: SelectedMethod) -> Self {
        PendingDispatch(Selected::Method(method))
    }

    pub(crate) fn builtin(builtin: crate::checker::ResolvedBuiltin) -> Self {
        PendingDispatch(Selected::Builtin(builtin))
    }

    /// The implementation method selected, for tests of selection alone.
    #[cfg(test)]
    pub(crate) fn selected_method(self) -> Option<SelectedMethod> {
        match self.0 {
            Selected::Method(method) => Some(method),
            Selected::Builtin(_) => None,
        }
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod refinement_tests;
