//! Body-scoped selection of contested module names.

use std::collections::{HashMap, HashSet};

use cranelisp_types::{
    ApplyRef, Binding, CallableOrigin, CranelispError, Decl, ErrorLocation, Expr, FQSymbol, Scheme,
    Span, Subst, Symbol, Type, TypeId, apply, free_vars,
};

use crate::checker::{CheckState, TypeCheckEnv};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum BodySettlementScope {
    /// A source body may leave selected overload applications for the sole
    /// module-wide drain, while auto-curry remains deferrable.
    TopLevel,
    /// An isolated impl/default/HKT or mono body must settle all of its own
    /// deterministic overload and auto-curry work before publication.
    Isolated,
}

/// How far a settlement round may decide a contested name use.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CandidateRound {
    /// The body is still being inferred: a family whose call has not been
    /// attached yet stays a candidate.
    Provisional,
    /// The body is inferred, so every application is attached: a family with
    /// none is used as a value and is excluded. A replay this causes is
    /// followed by the deterministic stages of the settlement cycle.
    Closing,
    /// As `Closing`, and a site that still has several survivors is ambiguous.
    Final,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct PendingApplication {
    pub(crate) call_span: Span,
    pub(crate) argument_types: Vec<Type>,
    pub(crate) result_type: Type,
    /// The applied callee is the use itself, not a `let` alias of it.
    pub(crate) direct: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct PendingNameUse {
    pub(crate) written_name: Symbol,
    pub(crate) source_span: Span,
    pub(crate) anchor: Type,
    pub(crate) survivors: Vec<FQSymbol>,
    pub(crate) considered: Vec<FQSymbol>,
    pub(crate) applications: Vec<PendingApplication>,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct PendingPatternUse {
    pub(crate) written_name: Symbol,
    pub(crate) source_span: Span,
    pub(crate) scrutinee: Type,
    pub(crate) binder_anchors: Vec<Type>,
    pub(crate) survivors: Vec<FQSymbol>,
    pub(crate) considered: Vec<FQSymbol>,
}

/// A terminal declaration projected into the language's value namespace:
/// its constituent signatures. Use-site trials and the overlap comparison
/// read this one projection, so registration and selection agree on what a
/// family declares (use-site selection §5.5). Expansion-only macro parents
/// and their synthesized clauses remain visible to the compiler's structural
/// readers, but never enter HM inference.
pub(crate) enum ValueDeclaration<'a> {
    /// A callable or a trait method: one signature.
    Single(&'a Scheme),
    /// A multi-signature family: every clause, in declaration order.
    Family(Vec<&'a Scheme>),
}

impl<'a> ValueDeclaration<'a> {
    pub(crate) fn of<C: cranelisp_types::CodeStore>(binding: &'a Binding<C>) -> Option<Self> {
        match &binding.declaration {
            Decl::Callable(callable) => Some(Self::Single(&callable.arm.scheme)),
            Decl::TraitMethod(method) => Some(Self::Single(&method.scheme)),
            Decl::Overloaded(declaration) => Some(Self::Family(
                declaration
                    .arms
                    .iter()
                    .map(|arm| &arm.callable.scheme)
                    .collect(),
            )),
            _ => None,
        }
    }

    /// The constituent signatures.
    pub(crate) fn constituents(&self) -> &[&'a Scheme] {
        match self {
            Self::Single(scheme) => std::slice::from_ref(scheme),
            Self::Family(clauses) => clauses,
        }
    }

    /// The one signature of a declaration that is not a family. A family has
    /// none: a call to one is settled by the overload drain, and a family is
    /// never a value.
    pub(crate) fn single(&self) -> Option<&'a Scheme> {
        match self {
            Self::Single(scheme) => Some(scheme),
            Self::Family(_) => None,
        }
    }
}

/// The one signature of a non-family value declaration.
pub(crate) fn single_value_scheme<C: cranelisp_types::CodeStore>(
    binding: &Binding<C>,
) -> Option<&Scheme> {
    ValueDeclaration::of(binding)?.single()
}

pub(crate) fn is_value_candidate<C: cranelisp_types::CodeStore>(binding: &Binding<C>) -> bool {
    ValueDeclaration::of(binding).is_some()
}

/// Whether a reference to `binding` is a `callees` edge: a user function or
/// trait method, or a family at family grain, clause chosen or not
/// (`design/typecheck/typecheck.md` §12, FD1). Both recording places read it.
pub(crate) fn is_dependency<C: cranelisp_types::CodeStore>(binding: &Binding<C>) -> bool {
    matches!(binding.declaration, cranelisp_types::Decl::Overloaded(_))
        || binding.callable().is_some_and(|callable| {
            matches!(
                callable.origin,
                CallableOrigin::Plain | CallableOrigin::TraitMethod { .. }
            )
        })
}

fn instantiate_for_trial(scheme: &Scheme, base: &Subst) -> (Type, HashMap<TypeId, TypeId>) {
    if scheme.type_vars.is_empty() {
        return (scheme.ty.clone(), HashMap::new());
    }

    let mut forbidden: HashSet<TypeId> = base.keys().copied().collect();
    for ty in base.values() {
        forbidden.extend(free_vars(ty));
    }
    forbidden.extend(free_vars(&scheme.ty));
    forbidden.extend(scheme.type_vars.iter().copied());

    let mut next = TypeId::MAX;
    let mut instantiation = Subst::new();
    let mut ids = HashMap::new();
    for original in &scheme.type_vars {
        while forbidden.contains(&next) {
            next = next
                .checked_sub(1)
                .expect("finite inference state leaves a trial TypeId");
        }
        forbidden.insert(next);
        instantiation.insert(*original, Type::Var(next));
        ids.insert(*original, next);
        next = next
            .checked_sub(1)
            .expect("finite inference state leaves a trial TypeId");
    }
    (apply(&instantiation, &scheme.ty), ids)
}

fn apply_application_constraints(
    subst: &mut crate::unify::ClusterSubst,
    rigid: &crate::checker::Rigidity<'_>,
    candidate_type: &Type,
    application: &PendingApplication,
) -> Result<(), CranelispError> {
    let Type::Fn(parameters, result) = apply(subst, candidate_type) else {
        return Err(CranelispError::TypeError {
            message: "candidate is not callable".to_string(),
            location: ErrorLocation::from_span(application.call_span),
        });
    };
    if application.argument_types.len() > parameters.len() {
        return Err(CranelispError::TypeError {
            message: "candidate has insufficient arity".to_string(),
            location: ErrorLocation::from_span(application.call_span),
        });
    }
    for (parameter, argument) in parameters.iter().zip(application.argument_types.iter()) {
        crate::unify::unify_in(subst, rigid, parameter, argument)?;
    }
    let supplied = application.argument_types.len();
    let resulting_type = if supplied == parameters.len() {
        (*result).clone()
    } else {
        Type::Fn(parameters[supplied..].to_vec(), result)
    };
    crate::unify::unify_in(subst, rigid, &resulting_type, &application.result_type)
}

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Drive one inferred body to the fixed point available at its settlement
    /// seam. Candidate trials remain independent; only a unique survivor is
    /// replayed into real inference state. The deterministic stages may then
    /// strengthen the substitution and make another candidate pass productive.
    pub(crate) fn settle_body_work(
        &self,
        state: &mut CheckState,
        body: &Expr,
        scope: BodySettlementScope,
    ) -> Result<(), CranelispError> {
        loop {
            let subst_before = state.subst.clone();
            let measure_before = (
                state.body_frame.pending_name_uses.len(),
                state
                    .body_frame
                    .pending_name_uses
                    .iter()
                    .map(|site| site.survivors.len())
                    .sum::<usize>(),
                state.body_frame.pending_pattern_uses.len(),
                state
                    .body_frame
                    .pending_pattern_uses
                    .iter()
                    .map(|site| site.survivors.len())
                    .sum::<usize>(),
                state.method_resolutions.resolved_calls.len(),
                state.pending_overload_resolutions.len(),
                state.pending_auto_curry.len(),
                state.deferred_auto_curry.len(),
            );

            self.settle_pending_candidates(state, CandidateRound::Closing, false)?;
            let uses = self.unresolved_trait_uses(state, body);
            self.retry_trait_uses(state, uses)?;
            match scope {
                BodySettlementScope::TopLevel => {
                    self.resolve_auto_curry(state, crate::program::AutoCurryDrain::Deferrable)?;
                }
                BodySettlementScope::Isolated => {
                    self.resolve_pending_overloads(state, None)?;
                    self.settle_ready_auto_curries(state)?;
                }
            }

            self.rejoin_own_results(state)?;

            let measure_after = (
                state.body_frame.pending_name_uses.len(),
                state
                    .body_frame
                    .pending_name_uses
                    .iter()
                    .map(|site| site.survivors.len())
                    .sum::<usize>(),
                state.body_frame.pending_pattern_uses.len(),
                state
                    .body_frame
                    .pending_pattern_uses
                    .iter()
                    .map(|site| site.survivors.len())
                    .sum::<usize>(),
                state.method_resolutions.resolved_calls.len(),
                state.pending_overload_resolutions.len(),
                state.pending_auto_curry.len(),
                state.deferred_auto_curry.len(),
            );
            if state.subst == subst_before && measure_after == measure_before {
                break;
            }
        }

        self.settle_pending_candidates(state, CandidateRound::Final, true)?;
        let waiting = self.unresolved_trait_uses(state, body);
        state.waiting_trait_uses.extend(waiting);
        if scope != BodySettlementScope::Isolated {
            let uses = self.default_result_uses(state, body);
            state.default_result_uses.extend(uses);
        }
        if scope == BodySettlementScope::Isolated {
            // An instance's recheck drains its own calls (traits §7.0.7, steps
            // 1, 5 and 7); it owes no obligation.
            while self.drain_round(state, None)? {}
            self.close_drain(state)?;
            self.mint_overloads(state, None)?;
        }
        Ok(())
    }

    /// One round of the drain over every kind of waiting work
    /// (`design/typecheck/traits.md` §7.0.3, §7.0.7 step 1): overloaded calls,
    /// trait-method uses, partial calls and bounds. Returns whether it decided
    /// anything; each productive step takes an item off its queue, types one
    /// once or binds a variable, so rounds end. No instance is made.
    pub(crate) fn drain_round(
        &self,
        state: &mut CheckState,
        bodies: Option<&crate::program::BodyLedger>,
    ) -> Result<bool, CranelispError> {
        let mut progress = self.resolve_pending_overloads(state, bodies)?;
        let uses = std::mem::take(&mut state.waiting_trait_uses);
        let before = uses.len();
        state.waiting_trait_uses = self.retry_trait_uses(state, uses)?;
        progress |= state.waiting_trait_uses.len() < before;
        progress |= self.settle_ready_auto_curries(state)?;
        progress |= self.normalise_bounds(state, Span::SYNTHETIC)?;
        Ok(progress)
    }

    /// End a drain whose rounds decide nothing more. An overloaded call that
    /// several clauses can still take is ambiguous. A partial call is recorded
    /// without a target. A trait-method use belongs to a generic template, or to the ambiguity
    /// scan and the unresolved-dispatch signal, which run after the drain.
    pub(crate) fn close_drain(&self, state: &mut CheckState) -> Result<(), CranelispError> {
        self.refuse_ambiguous_overloads(state)?;
        let held = std::mem::take(&mut state.deferred_auto_curry);
        state.pending_auto_curry.splice(0..0, held);
        self.resolve_auto_curry(state, crate::program::AutoCurryDrain::Final)?;
        state.waiting_trait_uses.clear();
        state.default_result_uses.clear();
        Ok(())
    }

    pub(crate) fn collect_pending_pattern_use(
        &self,
        state: &mut CheckState,
        written_name: Symbol,
        source_span: Span,
        scrutinee: Type,
        binders: &[Symbol],
        mut survivors: Vec<FQSymbol>,
    ) {
        survivors.sort_by_key(ToString::to_string);
        survivors.dedup();
        let binder_anchors = binders.iter().map(|_| self.fresh_var()).collect::<Vec<_>>();
        for (name, anchor) in binders.iter().zip(&binder_anchors) {
            self.bind_local(state, name.clone(), crate::scheme::mono(anchor.clone()));
        }
        state
            .body_frame
            .pending_pattern_uses
            .push(PendingPatternUse {
                written_name,
                source_span,
                scrutinee,
                binder_anchors,
                considered: survivors.clone(),
                survivors,
            });
    }

    pub(crate) fn collect_pending_name_use(
        &self,
        state: &mut CheckState,
        written_name: Symbol,
        source_span: Span,
        mut survivors: Vec<FQSymbol>,
    ) -> Type {
        survivors.sort_by_key(ToString::to_string);
        survivors.dedup();
        let anchor = self.fresh_var();
        state.body_frame.pending_name_uses.push(PendingNameUse {
            written_name,
            source_span,
            anchor: anchor.clone(),
            considered: survivors.clone(),
            survivors,
            applications: Vec::new(),
        });
        self.record_expr_type(state, source_span, anchor.clone());
        anchor
    }

    /// Attach an application to the candidate source whose monotype flows into
    /// `callee_type`, including through a monomorphic local alias.
    pub(crate) fn attach_pending_application(
        &self,
        state: &mut CheckState,
        callee_type: &Type,
        callee_span: Span,
        call_span: Span,
        argument_types: Vec<Type>,
        result_type: Type,
    ) -> bool {
        let callee = self.apply_subst(state, callee_type);
        let Some(site) = state.body_frame.pending_name_uses.iter_mut().find(|site| {
            let anchor = apply(&state.subst, &site.anchor);
            anchor == callee || site.anchor == *callee_type
        }) else {
            return false;
        };
        let direct = site.source_span == callee_span;
        site.applications.push(PendingApplication {
            call_span,
            argument_types,
            result_type,
            direct,
        });
        true
    }

    /// Whether `fq` remains a candidate for `site`. A family is one when any
    /// clause passes, each tried on its own clone; it is never a value, so it
    /// needs a direct application, and with none recorded yet it waits for one
    /// in a provisional round (use-site selection §5.5).
    fn candidate_is_compatible(
        &self,
        state: &CheckState,
        site: &PendingNameUse,
        fq: &FQSymbol,
        round: CandidateRound,
    ) -> bool {
        let Some(binding) = self.probe_module_entry_owned(&fq.module, fq.symbol.as_ref()) else {
            return false;
        };
        match ValueDeclaration::of(&binding) {
            None => false,
            Some(ValueDeclaration::Single(scheme)) => {
                self.constituent_is_compatible(state, site, scheme)
            }
            Some(ValueDeclaration::Family(clauses)) => {
                if site
                    .applications
                    .iter()
                    .any(|application| !application.direct)
                {
                    false
                } else if site.applications.is_empty() {
                    round == CandidateRound::Provisional
                } else {
                    clauses
                        .iter()
                        .any(|clause| self.constituent_is_compatible(state, site, clause))
                }
            }
        }
    }

    /// The isolated trial of one constituent signature against every
    /// constraint recorded at `site` (use-site selection §5.3).
    fn constituent_is_compatible(
        &self,
        state: &CheckState,
        site: &PendingNameUse,
        scheme: &Scheme,
    ) -> bool {
        let mut trial_subst = state.subst.clone();
        let (candidate_type, trial_ids) = instantiate_for_trial(scheme, &trial_subst);
        if crate::unify::unify_in(
            &mut trial_subst,
            &state.rigidity(),
            &site.anchor,
            &candidate_type,
        )
        .is_err()
        {
            return false;
        }
        let applications_match = site.applications.iter().all(|application| {
            apply_application_constraints(
                &mut trial_subst,
                &state.rigidity(),
                &candidate_type,
                application,
            )
            .is_ok()
        });
        applications_match
            && self.trial_constraints_are_satisfied(state, scheme, &trial_ids, &trial_subst)
    }

    fn trial_constraints_are_satisfied(
        &self,
        state: &CheckState,
        scheme: &Scheme,
        trial_ids: &HashMap<TypeId, TypeId>,
        subst: &Subst,
    ) -> bool {
        // A candidate's own bound is over the trial's variables.
        let trial: Subst = trial_ids
            .iter()
            .map(|(original, trial)| (*original, Type::Var(*trial)))
            .collect();
        let of_candidate = scheme.constraints.iter().filter_map(|(original, bounds)| {
            let bounds = bounds
                .iter()
                .map(|bound| crate::scheme::instantiate_bound(&trial, bound))
                .collect::<Vec<_>>();
            trial_ids.get(original).map(|trial| (*trial, bounds))
        });
        let of_body = state
            .active_constraints
            .all()
            .map(|(id, bounds)| (*id, bounds.to_vec()));
        of_candidate.chain(of_body).all(|(id, bounds)| {
            let at = apply(subst, &Type::Var(id));
            // A function type is judged where the candidate is used.
            if crate::traits::receiver_identity(&at).is_none() {
                return true;
            }
            bounds.iter().all(|bound| {
                let bound = crate::scheme::instantiate_bound(subst, bound);
                !self.bound_removes_candidate(state, &bound, &at)
            })
        })
    }

    fn replay_selected_candidate(
        &self,
        state: &mut CheckState,
        site: &PendingNameUse,
        selected: &FQSymbol,
    ) -> Result<(), CranelispError> {
        let binding = self
            .probe_module_entry_owned(&selected.module, selected.symbol.as_ref())
            .ok_or_else(|| CranelispError::TypeError {
                message: format!("selected declaration `{selected}` disappeared"),
                location: ErrorLocation::from_span(site.source_span),
            })?;
        let declaration =
            ValueDeclaration::of(&binding).ok_or_else(|| CranelispError::TypeError {
                message: format!("selected declaration `{selected}` is not a value"),
                location: ErrorLocation::from_span(site.source_span),
            })?;
        let Some(scheme) = declaration.single() else {
            return self.replay_selected_family(state, site, selected, &binding);
        };
        let candidate_type = self.instantiate_use(state, scheme, site.source_span);
        self.unify(
            state,
            crate::checker::Expected(&site.anchor),
            crate::checker::Actual(&candidate_type),
            site.source_span,
        )?;
        for application in &site.applications {
            apply_application_constraints(
                &mut state.subst,
                &crate::checker::rigidity(
                    &state.body_frame,
                    &state.pending_impls,
                    &state.abstract_vars,
                ),
                &candidate_type,
                application,
            )
            .map_err(|error| CranelispError::TypeError {
                message: error.message().to_string(),
                location: ErrorLocation::from_span(application.call_span),
            })?;
            match &binding.declaration {
                Decl::TraitMethod(_) => {
                    if let Some(dispatch) = self.try_resolve_selected_trait_method(
                        state,
                        selected,
                        &candidate_type,
                        application.call_span,
                    )? {
                        let resolution = self.settle_dispatch(
                            state,
                            crate::program::DispatchUse {
                                site: application.call_span,
                                reference: site.source_span,
                                callee_type: &candidate_type,
                            },
                            dispatch,
                        )?;
                        state
                            .method_resolutions
                            .resolved_calls
                            .insert(application.call_span, resolution);
                    }
                }
                _ => {
                    state
                        .method_resolutions
                        .apply_refs
                        .insert(application.call_span, ApplyRef::ViaCallee);
                }
            }
            self.record_expr_type(
                state,
                application.call_span,
                self.apply_subst(state, &application.result_type),
            );
        }
        self.record_expr_type(
            state,
            site.source_span,
            self.apply_subst(state, &candidate_type),
        );
        self.record_global_reference(state, site.source_span, selected.clone());
        Ok(())
    }

    /// A lone family survivor whose use has no application yet: its call is
    /// still being inferred, and replay needs that call's shape.
    fn awaits_application(&self, site: &PendingNameUse) -> bool {
        site.applications.is_empty()
            && site.survivors.iter().all(|fq| {
                self.probe_module_entry_owned(&fq.module, fq.symbol.as_ref())
                    .is_some_and(|binding| matches!(binding.declaration, Decl::Overloaded(_)))
            })
    }

    /// Replay a selected family without committing a clause: its use takes
    /// the shape of its one direct application, as an uncontested family
    /// callee does in `infer_apply`, and the overload drain chooses the clause
    /// (use-site selection §5.5).
    fn replay_selected_family(
        &self,
        state: &mut CheckState,
        site: &PendingNameUse,
        selected: &FQSymbol,
        binding: &Binding<C>,
    ) -> Result<(), CranelispError> {
        for application in &site.applications {
            let call_shape = Type::Fn(
                application.argument_types.clone(),
                Box::new(application.result_type.clone()),
            );
            self.unify(
                state,
                crate::checker::Expected(&site.anchor),
                crate::checker::Actual(&call_shape),
                application.call_span,
            )?;
            self.enqueue_selected_overload_application(
                state,
                selected,
                binding,
                application,
                site.source_span,
            );
            self.record_expr_type(
                state,
                application.call_span,
                self.apply_subst(state, &application.result_type),
            );
        }
        self.record_expr_type(
            state,
            site.source_span,
            self.apply_subst(state, &site.anchor),
        );
        self.record_global_reference(state, site.source_span, selected.clone());
        Ok(())
    }

    /// Shrink every candidate set against committed HM information and replay
    /// sites that have become unique. `final_pass` turns a stable survivor set
    /// into the source-facing no-match/ambiguity verdict.
    pub(crate) fn settle_pending_name_uses(
        &self,
        state: &mut CheckState,
        round: CandidateRound,
    ) -> Result<(), CranelispError> {
        loop {
            let pending = std::mem::take(&mut state.body_frame.pending_name_uses);
            let mut remaining = Vec::new();
            let mut changed = false;
            for mut site in pending {
                let before = site.survivors.len();
                site.survivors = site
                    .survivors
                    .iter()
                    .filter(|candidate| {
                        self.candidate_is_compatible(state, &site, candidate, round)
                    })
                    .cloned()
                    .collect();
                site.survivors.sort_by_key(ToString::to_string);
                site.survivors.dedup();
                changed |= site.survivors.len() != before;
                if site.survivors.len() == 1 && !self.awaits_application(&site) {
                    self.replay_selected_candidate(state, &site, &site.survivors[0])?;
                    changed = true;
                } else {
                    remaining.push(site);
                }
            }
            state.body_frame.pending_name_uses = remaining;
            if !changed {
                break;
            }
        }

        state
            .body_frame
            .pending_name_uses
            .sort_by_key(|site| (site.source_span.start, site.source_span.end));
        if let Some(site) = state
            .body_frame
            .pending_name_uses
            .iter()
            .find(|site| site.survivors.is_empty())
        {
            let considered = site
                .considered
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            return Err(CranelispError::TypeError {
                message: format!(
                    "no matching declaration for '{}'; considered: {considered}",
                    site.written_name
                ),
                location: ErrorLocation::from_span(site.source_span),
            });
        }
        if round != CandidateRound::Final || state.body_frame.pending_name_uses.is_empty() {
            return Ok(());
        }
        let site = &state.body_frame.pending_name_uses[0];
        let considered = site
            .survivors
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        let message = format!(
            "ambiguous bare name '{}'; surviving declarations: {considered}; qualify the name or add an annotation",
            site.written_name
        );
        Err(CranelispError::TypeError {
            message,
            location: ErrorLocation::from_span(site.source_span),
        })
    }

    fn pattern_candidate_is_compatible(
        &self,
        state: &CheckState,
        site: &PendingPatternUse,
        fq: &FQSymbol,
    ) -> bool {
        let Some(binding) = self.probe_module_entry_owned(&fq.module, fq.symbol.as_ref()) else {
            return false;
        };
        let Some(scheme) = single_value_scheme(&binding) else {
            return false;
        };
        let mut subst = state.subst.clone();
        let (candidate, _) = instantiate_for_trial(scheme, &subst);
        let (fields, result) = match candidate {
            Type::ADT(..) if site.binder_anchors.is_empty() => (Vec::new(), candidate),
            Type::Fn(fields, result) if fields.len() == site.binder_anchors.len() => {
                (fields, *result)
            }
            _ => return false,
        };
        if crate::unify::unify_in(&mut subst, &state.rigidity(), &site.scrutinee, &result).is_err()
        {
            return false;
        }
        fields
            .iter()
            .zip(&site.binder_anchors)
            .all(|(field, anchor)| {
                crate::unify::unify_in(&mut subst, &state.rigidity(), field, anchor).is_ok()
            })
    }

    fn replay_selected_pattern(
        &self,
        state: &mut CheckState,
        site: &PendingPatternUse,
        selected: &FQSymbol,
    ) -> Result<(), CranelispError> {
        let binding = self
            .probe_module_entry_owned(&selected.module, selected.symbol.as_ref())
            .ok_or_else(|| CranelispError::TypeError {
                message: format!("selected constructor `{selected}` disappeared"),
                location: ErrorLocation::from_span(site.source_span),
            })?;
        let scheme = single_value_scheme(&binding).ok_or_else(|| CranelispError::TypeError {
            message: format!("selected declaration `{selected}` is not a constructor"),
            location: ErrorLocation::from_span(site.source_span),
        })?;
        let candidate = self.instantiate(state, scheme, site.source_span);
        let (fields, result) = match candidate {
            Type::ADT(..) if site.binder_anchors.is_empty() => (Vec::new(), candidate),
            Type::Fn(fields, result) if fields.len() == site.binder_anchors.len() => {
                (fields, *result)
            }
            _ => {
                return Err(CranelispError::TypeError {
                    message: format!("constructor '{}' has the wrong arity", site.written_name),
                    location: ErrorLocation::from_span(site.source_span),
                });
            }
        };
        self.unify(
            state,
            crate::checker::Expected(&site.scrutinee),
            crate::checker::Actual(&result),
            site.source_span,
        )?;
        for (field, anchor) in fields.iter().zip(&site.binder_anchors) {
            self.unify(
                state,
                crate::checker::Expected(field),
                crate::checker::Actual(anchor),
                site.source_span,
            )?;
        }
        state
            .method_resolutions
            .pattern_ctors
            .insert(site.source_span, selected.clone());
        Ok(())
    }

    pub(crate) fn settle_pending_pattern_uses(
        &self,
        state: &mut CheckState,
        final_pass: bool,
    ) -> Result<(), CranelispError> {
        loop {
            let pending = std::mem::take(&mut state.body_frame.pending_pattern_uses);
            let mut remaining = Vec::new();
            let mut changed = false;
            for mut site in pending {
                let before = site.survivors.len();
                site.survivors = site
                    .survivors
                    .iter()
                    .filter(|candidate| {
                        self.pattern_candidate_is_compatible(state, &site, candidate)
                    })
                    .cloned()
                    .collect();
                site.survivors.sort_by_key(ToString::to_string);
                site.survivors.dedup();
                changed |= site.survivors.len() != before;
                if site.survivors.len() == 1 {
                    self.replay_selected_pattern(state, &site, &site.survivors[0])?;
                    changed = true;
                } else {
                    remaining.push(site);
                }
            }
            state.body_frame.pending_pattern_uses = remaining;
            if !changed {
                break;
            }
        }
        if let Some(site) = state
            .body_frame
            .pending_pattern_uses
            .iter()
            .find(|site| site.survivors.is_empty())
        {
            let considered = site
                .considered
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            return Err(CranelispError::TypeError {
                message: format!(
                    "no matching constructor for '{}'; considered: {considered}",
                    site.written_name
                ),
                location: ErrorLocation::from_span(site.source_span),
            });
        }
        if final_pass && let Some(site) = state.body_frame.pending_pattern_uses.first() {
            let survivors = site
                .survivors
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            return Err(CranelispError::TypeError {
                message: format!(
                    "ambiguous constructor '{}'; surviving declarations: {survivors}; qualify the constructor or add an annotation",
                    site.written_name
                ),
                location: ErrorLocation::from_span(site.source_span),
            });
        }
        Ok(())
    }

    /// Interleave value and pattern settlement until neither survivor measure
    /// shrinks. Selection remains per-site: this loop never enumerates or
    /// commits cross-site candidate combinations.
    pub(crate) fn settle_pending_candidates(
        &self,
        state: &mut CheckState,
        names: CandidateRound,
        final_patterns: bool,
    ) -> Result<(), CranelispError> {
        let shrinking = match names {
            CandidateRound::Provisional => CandidateRound::Provisional,
            CandidateRound::Closing | CandidateRound::Final => CandidateRound::Closing,
        };
        loop {
            let before = (
                state.body_frame.pending_name_uses.len(),
                state
                    .body_frame
                    .pending_name_uses
                    .iter()
                    .map(|site| site.survivors.len())
                    .sum::<usize>(),
                state.body_frame.pending_pattern_uses.len(),
                state
                    .body_frame
                    .pending_pattern_uses
                    .iter()
                    .map(|site| site.survivors.len())
                    .sum::<usize>(),
            );
            self.settle_pending_name_uses(state, shrinking)?;
            self.settle_pending_pattern_uses(state, false)?;
            let after = (
                state.body_frame.pending_name_uses.len(),
                state
                    .body_frame
                    .pending_name_uses
                    .iter()
                    .map(|site| site.survivors.len())
                    .sum::<usize>(),
                state.body_frame.pending_pattern_uses.len(),
                state
                    .body_frame
                    .pending_pattern_uses
                    .iter()
                    .map(|site| site.survivors.len())
                    .sum::<usize>(),
            );
            if after == before {
                break;
            }
        }
        if names == CandidateRound::Final {
            self.settle_pending_name_uses(state, CandidateRound::Final)?;
        }
        if final_patterns {
            self.settle_pending_pattern_uses(state, true)?;
        }
        Ok(())
    }
}
