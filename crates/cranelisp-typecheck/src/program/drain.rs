//! What the cluster's drain has still to decide, and the order in which it
//! decides it (`design/typecheck/traits.md` §7.0.7).
//!
//! Every step takes a set of items chosen by a property, never the first of a
//! list, so no verdict depends on form order.

use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

use cranelisp_types::{Span, Subst, TraitBound, Type, TypeId, apply, free_vars};

use super::*;
use crate::checker::{CheckState, QueuedDrainWork, TypeCheckEnv, UseObligation};
use crate::unify::RigidVars;

/// Which obligations one discharge step takes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Discharge {
    /// The owner's image reaches no waiting item and no other undischarged
    /// copy.
    Settled,
    /// The owner's image reaches no other undischarged copy: only generic
    /// work can hold it, and no use whose result a default will fix.
    Generic,
}

/// The variables the drain can still decide, joined into classes: two are in
/// one class when a waiting item holds both, or an impl-fixed bound joins them
/// as receiver and binding.
struct Reach {
    parent: HashMap<TypeId, TypeId>,
    /// The classes a waiting item holds.
    waiting: HashSet<TypeId>,
    /// The classes a use queued for what its default fixes holds: they will
    /// be closed, never left generic (traits §3.8).
    fixed: HashSet<TypeId>,
}

impl Reach {
    fn root(&self, mut var: TypeId) -> TypeId {
        while let Some(parent) = self.parent.get(&var) {
            var = *parent;
        }
        var
    }

    fn join(&mut self, vars: &HashSet<TypeId>) {
        let mut vars = vars.iter();
        let Some(first) = vars.next() else { return };
        let first = self.root(*first);
        for var in vars {
            let root = self.root(*var);
            if root != first {
                self.parent.insert(root, first);
            }
        }
    }

    fn roots(&self, vars: &HashSet<TypeId>) -> HashSet<TypeId> {
        vars.iter().map(|var| self.root(*var)).collect()
    }

    /// `vars` with every variable of their classes.
    fn close(&self, mut vars: HashSet<TypeId>) -> HashSet<TypeId> {
        let roots = self.roots(&vars);
        vars.extend(
            self.parent
                .keys()
                .filter(|var| roots.contains(&self.root(**var)))
                .copied(),
        );
        vars.extend(roots);
        vars
    }

    fn waits(&self, var: TypeId) -> bool {
        self.waiting.contains(&self.root(var))
    }

    fn is_fixed(&self, var: TypeId) -> bool {
        self.fixed.contains(&self.root(var))
    }
}

/// One obligation's variables under the current substitution.
struct Owed {
    image: HashSet<TypeId>,
    copies: HashSet<TypeId>,
    /// What the use renames: its image, and the bindings of the bounds on it
    /// that nothing can fix unseen (traits §7.0.7, "A bound that arrives
    /// late").
    renamed: BTreeSet<TypeId>,
}

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// The variables of `ty` that a decision can still bind: free under the
    /// current substitution, neither settled nor rigid.
    fn open_vars(&self, state: &CheckState, ty: &Type) -> HashSet<TypeId> {
        let rigid = state.rigidity();
        free_vars(&apply(&state.subst, ty))
            .into_iter()
            .filter(|var| !state.subst.is_settled(*var) && !rigid.is_rigid(*var))
            .collect()
    }

    /// The variables of `ty` that work queued at `span` can still bind: not
    /// those rigid where it was written.
    fn open_vars_at(&self, state: &CheckState, span: Span, ty: &Type) -> HashSet<TypeId> {
        let mut open = self.open_vars(state, ty);
        if let Some(written) = state.rigid_at.get(&span) {
            open.retain(|var| !written.contains(var));
        }
        open
    }

    /// The open variables of the result of a use queued for what its
    /// default fixes (traits §3.8).
    fn default_use_result(
        &self,
        state: &CheckState,
        use_: &crate::checker::WaitingTraitUse,
    ) -> Option<HashSet<TypeId>> {
        match apply(&state.subst, state.expr_types.get(&use_.reference)?) {
            Type::Fn(_, result) => Some(self.open_vars_at(state, use_.reference, &result)),
            _ => None,
        }
    }

    fn open_images<'v>(
        &self,
        state: &CheckState,
        vars: impl IntoIterator<Item = &'v TypeId>,
    ) -> HashSet<TypeId> {
        vars.into_iter()
            .flat_map(|var| self.open_vars(state, &Type::Var(*var)))
            .collect()
    }

    /// The free variables of the cluster's withheld set under the current
    /// substitution, the open bindings included: those the drain, or a method
    /// of an open implementation, has still to decide.
    pub(crate) fn drain_withheld_vars(&self, state: &CheckState) -> HashSet<TypeId> {
        self.open_images(
            state,
            state.drain_withheld.iter().chain(&state.open_bindings),
        )
    }

    /// The open bindings' free variables under the current substitution.
    pub(crate) fn open_binding_vars(&self, state: &CheckState) -> HashSet<TypeId> {
        self.open_images(state, &state.open_bindings)
    }

    /// The free variables of what an open group shares, under the current
    /// substitution ([`CheckState::group_shared`]).
    pub(crate) fn group_shared_vars(&self, state: &CheckState) -> HashSet<TypeId> {
        self.open_images(state, &state.group_shared)
    }

    /// Whether `ty` holds a variable that the drain or the open group has
    /// still to decide.
    pub(crate) fn reaches_drain_withheld(&self, state: &CheckState, ty: &Type) -> bool {
        let open = self.open_vars(state, ty);
        !open.is_disjoint(&self.drain_withheld_vars(state))
            || !open.is_disjoint(&self.group_shared_vars(state))
    }

    /// The variables an overloaded call holds: its arguments', its result's,
    /// and for a self-call those of each clause it can still select, with
    /// which it unifies (spec §5.1.2).
    fn overload_vars(
        &self,
        state: &CheckState,
        pending: &crate::checker::PendingOverload,
    ) -> HashSet<TypeId> {
        let mut vars: HashSet<TypeId> = pending
            .arg_types
            .iter()
            .chain([&pending.result])
            .flat_map(|ty| self.open_vars_at(state, pending.span, ty))
            .collect();
        if pending.is_self_call {
            let args: Vec<Type> = pending
                .arg_types
                .iter()
                .map(|ty| apply(&state.subst, ty))
                .collect();
            for (params, result) in self.family_clause_types(state, &pending.base_name) {
                if crate::overlap::parameter_tuples_unify(&params, &args) {
                    vars.extend(
                        params
                            .iter()
                            .chain([&result])
                            .flat_map(|ty| self.open_vars_at(state, pending.span, ty)),
                    );
                }
            }
        }
        vars
    }

    /// Each clause of the cluster's own family `base` as it stands: from its
    /// registration while bodies are checked, then from the family's record.
    fn family_clause_types(&self, state: &CheckState, base: &Symbol) -> Vec<(Vec<Type>, Type)> {
        let settled = |ty: &Type| apply(&state.subst, ty);
        let registered: Vec<(Vec<Type>, Type)> = {
            let table = self.current_symbol_table(state);
            let table = table.view();
            (0..)
                .map_while(|clause| {
                    let name = Symbol::from(format!("{base}__v{clause}"));
                    let binding = table.lookup(&name)?;
                    match &binding.callable()?.arm.scheme.ty {
                        Type::Fn(params, result) => {
                            Some((params.iter().map(settled).collect(), settled(result)))
                        }
                        _ => None,
                    }
                })
                .collect()
        };
        if !registered.is_empty() {
            return registered;
        }
        state
            .resolved_overloads
            .get(base)
            .into_iter()
            .flatten()
            .map(|(params, result, _)| (params.iter().map(settled).collect(), settled(result)))
            .collect()
    }

    fn reach(&self, state: &CheckState) -> Reach {
        let mut reach = Reach {
            parent: HashMap::new(),
            waiting: HashSet::new(),
            fixed: HashSet::new(),
        };
        let fixed: Vec<HashSet<TypeId>> = state
            .default_result_uses
            .iter()
            .filter_map(|use_| self.default_use_result(state, use_))
            .collect();
        let items: Vec<HashSet<TypeId>> = state
            .pending_overload_resolutions
            .iter()
            .map(|pending| self.overload_vars(state, pending))
            .chain(
                state
                    .default_result_uses
                    .iter()
                    .filter_map(|use_| self.default_use_result(state, use_)),
            )
            .chain(
                state
                    .waiting_trait_uses
                    .iter()
                    .filter_map(|waiting| {
                        let at = waiting.reference;
                        Some((at, state.expr_types.get(&at)?))
                    })
                    .chain(
                        state
                            .pending_auto_curry
                            .iter()
                            .chain(&state.deferred_auto_curry)
                            .map(|curry| (curry.0, &curry.4)),
                    )
                    .map(|(at, ty)| self.open_vars_at(state, at, ty)),
            )
            .collect();
        for item in &items {
            reach.join(item);
        }
        for (subject, bound) in state
            .active_constraints
            .all()
            .chain(state.body_constraints.all())
            .flat_map(|(subject, bounds)| bounds.iter().map(move |bound| (*subject, bound)))
        {
            if let Some(binding) = &bound.binding {
                let mut vars = self.open_vars(state, &Type::Var(subject));
                vars.extend(self.open_vars(state, binding));
                reach.join(&vars);
            }
        }
        reach.waiting = items
            .iter()
            .filter_map(|item| item.iter().next())
            .map(|var| reach.root(*var))
            .collect();
        reach.fixed = fixed
            .iter()
            .filter_map(|item| item.iter().next())
            .map(|var| reach.root(*var))
            .collect();
        reach
    }

    /// The drain work a checked body, `body_spans`, queued, judged against
    /// `fn_type`'s parameters (inference §3; traits §7.0.7). One rule for
    /// every kind of body: whatever an overloaded call can still decide is
    /// withheld, the parameters included, and so is what a closed curry or a
    /// variable already withheld reaches. A bound or a trait-method use alone
    /// withholds nothing: what no drain work reaches is the caller's to
    /// choose.
    pub(crate) fn queued_drain_work(
        &self,
        state: &CheckState,
        body_spans: &HashSet<Span>,
        fn_type: &Type,
    ) -> QueuedDrainWork {
        let params: HashSet<TypeId> = match fn_type {
            Type::Fn(params, _) => params
                .iter()
                .flat_map(|ty| self.open_vars(state, ty))
                .collect(),
            _ => HashSet::new(),
        };
        let mut any = false;
        // An open binding stays withheld by its own entry, and leaves with its
        // implementation: it is returned only where other work holds it.
        let bindings = self.open_binding_vars(state);
        let mut withheld = self.open_images(state, &state.drain_withheld);
        for pending in &state.pending_overload_resolutions {
            if body_spans.contains(&pending.span) {
                any = true;
                withheld.extend(self.overload_vars(state, pending));
            }
        }
        // A use whose result its default fixes withholds that result, as an
        // overloaded call does (traits §3.8).
        for use_ in &state.default_result_uses {
            if body_spans.contains(&use_.site)
                && let Some(vars) = self.default_use_result(state, use_)
            {
                any = true;
                withheld.extend(vars);
            }
        }
        for curry in state
            .pending_auto_curry
            .iter()
            .chain(&state.deferred_auto_curry)
        {
            if body_spans.contains(&curry.0) {
                any = true;
                let vars = self.open_vars_at(state, curry.0, &curry.4);
                if vars.is_disjoint(&params) {
                    withheld.extend(vars);
                }
            }
        }
        let reach = self.reach(state);
        let held = reach.close(withheld);
        let withheld = reach.close(held.union(&bindings).copied().collect());
        any |= state
            .waiting_trait_uses
            .iter()
            .filter(|waiting| body_spans.contains(&waiting.site))
            .filter_map(|waiting| state.expr_types.get(&waiting.reference))
            .any(|ty| !self.open_vars(state, ty).is_disjoint(&withheld));
        let withheld = withheld
            .into_iter()
            .filter(|var| held.contains(var) || !bindings.contains(var))
            .collect();
        QueuedDrainWork { withheld, any }
    }

    /// The bounds held for `vars`, each with the variable it bounds, under
    /// the current substitution.
    fn bounds_on(
        &self,
        state: &CheckState,
        vars: impl Fn(TypeId) -> bool,
    ) -> Vec<(TypeId, TraitBound)> {
        let mut bounds = state
            .body_constraints
            .all()
            .chain(state.active_constraints.all())
            .filter_map(
                |(subject, bounds)| match apply(&state.subst, &Type::Var(*subject)) {
                    Type::Var(subject) if vars(subject) => Some((subject, bounds)),
                    _ => None,
                },
            )
            .flat_map(|(subject, bounds)| {
                bounds.iter().map(move |bound| {
                    (
                        subject,
                        crate::scheme::instantiate_bound(&state.subst, bound),
                    )
                })
            })
            .collect::<Vec<_>>();
        // One order, whatever the stores' (traits §7.0.11).
        bounds.sort_by_cached_key(|(subject, bound)| (*subject, bound.trait_name.to_string()));
        bounds
    }

    /// The one reader of a type the drain has still to decide: the copy map of
    /// one use (inference §3; traits §7.0.7). Every withheld variable that
    /// `reached` holds is renamed fresh, with the bounds its owner holds for
    /// it, and an obligation at `span` ties the copies to their owners. A
    /// variable already settled is renamed with no obligation. Returns
    /// `renaming`, the use's renaming of the owner's other variables,
    /// extended by the map. No instance is made while anything is undecided,
    /// so there is no case for a mint. A variable an open group shares is the
    /// use's as it stands.
    pub(crate) fn copy_undecided<'t>(
        &self,
        state: &mut CheckState,
        reached: impl IntoIterator<Item = &'t Type>,
        mut renaming: Subst,
        span: Span,
    ) -> Subst {
        let images: HashSet<TypeId> = renaming.values().flat_map(free_vars).collect();
        // In the order the type shows them, so the copies unify in one order
        // and a mismatch between two of them always reads the same.
        let mut shown = Vec::new();
        for ty in reached {
            cranelisp_types::collect_var_ids_ordered(&apply(&state.subst, ty), &mut shown);
        }
        let mut frontier: VecDeque<TypeId> = shown
            .into_iter()
            .filter(|var| !images.contains(var) && !renaming.contains_key(var))
            .collect();
        if frontier.is_empty() {
            return renaming;
        }
        let withheld = self.drain_withheld_vars(state);
        let group = self.group_shared_vars(state);
        let copied = |state: &CheckState, var: TypeId| {
            state.subst.is_settled(var) || (withheld.contains(&var) && !group.contains(&var))
        };
        frontier.retain(|var| copied(state, *var));
        if frontier.is_empty() {
            return renaming;
        }
        let bounds = self.bounds_on(state, |var| copied(state, var));
        let mut copies = Vec::new();
        let mut installed = Vec::new();
        while let Some(var) = frontier.pop_front() {
            if renaming.contains_key(&var) || images.contains(&var) || !copied(state, var) {
                continue;
            }
            let (fresh, id) = self.fresh_var_id();
            renaming.insert(var, fresh);
            if withheld.contains(&var) {
                state.drain_withheld.insert(id);
                copies.push((var, id));
            }
            for (_, bound) in bounds.iter().filter(|(subject, _)| *subject == var) {
                let mut reached = Vec::new();
                if let Some(ty) = &bound.binding {
                    cranelisp_types::collect_var_ids_ordered(ty, &mut reached);
                }
                frontier.extend(reached);
                installed.push((id, bound.clone()));
            }
        }
        for (id, bound) in installed {
            let bound = crate::scheme::instantiate_bound(&renaming, &bound);
            state.body_constraints.add(id, bound, span);
        }
        if !copies.is_empty() {
            state.use_obligations.push(UseObligation {
                span,
                by: state.checking.clone(),
                bound: None,
                copies,
                renaming: renaming.clone(),
            });
        }
        renaming
    }

    /// The cluster's drain: each step is taken only when no earlier one can
    /// progress (traits §7.0.7, "The order"). The pending implementations'
    /// target variables and their methods' own are held abstract. A refusal in
    /// the body of a held implementation method is that method's
    /// nonconformance.
    pub(super) fn drain_and_discharge(
        &self,
        state: &mut CheckState,
        accumulator: &ModuleCheckAccumulator,
    ) -> Result<(), CranelispError> {
        let drain = |state: &mut CheckState| -> Result<(), CranelispError> {
            let bodies = Some(&accumulator.bodies);
            self.settle_drain(state, bodies)?;
            self.close_drain(state)?;
            Self::release(state);
            self.mint_overloads(state, bodies)?;
            state.pending_overload_resolutions.clear();
            Ok(())
        };
        drain(state).map_err(|error| {
            crate::traits::held_method_conformance_error(&state.pending_impl_views, error)
        })
    }

    /// The drain's rounds and discharges, until neither decides anything more.
    /// Nothing is closed or made: what still waits is left in its queue.
    pub(crate) fn settle_drain(
        &self,
        state: &mut CheckState,
        bodies: Option<&BodyLedger>,
    ) -> Result<(), CranelispError> {
        loop {
            while self.drain_round(state, bodies)? {}
            // Between steps 1 and 2: what a default fixes (traits §3.8).
            if self.read_default_results(state, bodies)? {
                continue;
            }
            if !self.discharge(state, Discharge::Settled)?
                && !self.discharge(state, Discharge::Generic)?
                && !self.discharge_cycles(state)?
            {
                return Ok(());
            }
        }
    }

    fn owed(&self, state: &CheckState) -> Vec<Owed> {
        let bounds = self.bounds_on(state, |_| true);
        let written = self.open_images(state, state.rigid_at.values().flatten());
        let of = |vars: Vec<TypeId>| self.open_images(state, &vars);
        state
            .use_obligations
            .iter()
            .map(|obligation| {
                let (owned, copies): (Vec<_>, Vec<_>) = obligation.copies.iter().copied().unzip();
                let copies = of(copies);
                Owed {
                    renamed: self.renamed(state, &owned, &copies, &bounds, &written),
                    image: of(owned),
                    copies,
                }
            })
            .collect()
    }

    /// What a use of `owned` renames: the image, and through `bounds` each
    /// binding that is settled, or is open on an open receiver with no written
    /// bound, whose class reach has judged. Any other stays its owner's, since
    /// a waiting item can still fix it unseen. The use's own `copies` are never
    /// renamed.
    fn renamed(
        &self,
        state: &CheckState,
        owned: &[TypeId],
        copies: &HashSet<TypeId>,
        bounds: &[(TypeId, TraitBound)],
        written: &HashSet<TypeId>,
    ) -> BTreeSet<TypeId> {
        let open = |var| !self.open_vars(state, &Type::Var(var)).is_empty();
        let image = |var: &TypeId| free_vars(&apply(&state.subst, &Type::Var(*var)));
        let mut next: Vec<TypeId> = owned.iter().flat_map(image).collect();
        let mut renamed: BTreeSet<TypeId> = next.iter().copied().collect();
        while let Some(receiver) = next.pop() {
            let judged = open(receiver) && !written.contains(&receiver);
            let on = bounds.iter().filter(|(subject, _)| *subject == receiver);
            next.extend(
                on.flat_map(|(_, bound)| bound.binding.iter().flat_map(free_vars))
                    .filter(|var| state.subst.is_settled(*var) || judged && open(*var))
                    .filter(|var| !copies.contains(var) && renamed.insert(*var)),
            );
        }
        renamed
    }

    /// Which obligations' copies each obligation's image reaches.
    fn reached_copies(reach: &Reach, owed: &[Owed]) -> Vec<HashSet<usize>> {
        let copies: Vec<HashSet<TypeId>> =
            owed.iter().map(|owed| reach.roots(&owed.copies)).collect();
        owed.iter()
            .map(|owed| {
                let image = reach.roots(&owed.image);
                (0..copies.len())
                    .filter(|other| !copies[*other].is_disjoint(&image))
                    .collect()
            })
            .collect()
    }

    /// Discharge every obligation `rule` takes, judged before any is.
    fn discharge(&self, state: &mut CheckState, rule: Discharge) -> Result<bool, CranelispError> {
        if state.use_obligations.is_empty() {
            return Ok(false);
        }
        let reach = self.reach(state);
        let owed = self.owed(state);
        let reached = Self::reached_copies(&reach, &owed);
        let taken: HashSet<usize> = (0..owed.len())
            .filter(|index| reached[*index].iter().all(|other| other == index))
            .filter(|index| owed[*index].image.is_disjoint(&owed[*index].copies))
            .filter(|index| {
                let image = &owed[*index].image;
                // What a default will fix is not generic work: its use waits.
                match rule {
                    Discharge::Generic => image.iter().all(|var| !reach.is_fixed(*var)),
                    Discharge::Settled => image.iter().all(|var| !reach.waits(*var)),
                }
            })
            .collect();
        self.discharge_together(state, &owed, &taken, &HashSet::new())
    }

    /// Where every obligation reaches another's copy, discharge each strongly
    /// connected component that reaches no other. What its copies reach is
    /// shared: uses in a cycle are monomorphic, as in a recursive group (spec
    /// §3.10).
    fn discharge_cycles(&self, state: &mut CheckState) -> Result<bool, CranelispError> {
        if state.use_obligations.is_empty() {
            return Ok(false);
        }
        let reach = self.reach(state);
        let owed = self.owed(state);
        let edges = Self::reached_copies(&reach, &owed);
        let from = |start: usize| {
            let mut seen = HashSet::from([start]);
            let mut next = vec![start];
            while let Some(index) = next.pop() {
                next.extend(edges[index].iter().copied().filter(|to| seen.insert(*to)));
            }
            seen
        };
        let closures: Vec<HashSet<usize>> = (0..owed.len()).map(from).collect();
        // A component that reaches no other: everything it reaches reaches it.
        let taken: HashSet<usize> = (0..owed.len())
            .filter(|index| {
                closures[*index]
                    .iter()
                    .all(|to| closures[*to].contains(index))
            })
            .collect();
        let shared: HashSet<TypeId> = taken
            .iter()
            .flat_map(|index| reach.roots(&owed[*index].copies))
            .collect();
        let shared: HashSet<TypeId> = taken
            .iter()
            .flat_map(|index| &owed[*index].renamed)
            .filter(|var| shared.contains(&reach.root(**var)))
            .copied()
            .collect();
        self.discharge_together(state, &owed, &taken, &shared)
    }

    /// Discharge the obligations `taken` names: each copy unifies with its
    /// owner's image under one renaming per use, of every variable but the
    /// `shared`, and of what `owed` says it renames. A renamed variable is
    /// settled, and takes its owner's bounds to the use. A bound there names an
    /// owner's variable only where that one is shared, or can still be fixed
    /// by what the discharge does not see. A failure is a type error at the
    /// use.
    fn discharge_together(
        &self,
        state: &mut CheckState,
        owed: &[Owed],
        taken: &HashSet<usize>,
        shared: &HashSet<TypeId>,
    ) -> Result<bool, CranelispError> {
        let (taken, kept): (Vec<_>, Vec<_>) = std::mem::take(&mut state.use_obligations)
            .into_iter()
            .enumerate()
            .partition(|(index, _)| taken.contains(index));
        state.use_obligations = kept.into_iter().map(|(_, obligation)| obligation).collect();
        let progress = !taken.is_empty();
        for (index, obligation) in taken {
            let images: Vec<(TypeId, Type)> = obligation
                .copies
                .iter()
                .map(|(owned, copy)| (*copy, apply(&state.subst, &Type::Var(*owned))))
                .collect();
            let owned: BTreeSet<TypeId> = images
                .iter()
                .flat_map(|(_, image)| free_vars(image))
                .chain(owed[index].renamed.iter().copied())
                .filter(|var| !shared.contains(var))
                .collect();
            let bounds = self.bounds_on(state, |var| owned.contains(&var));
            let renaming = state
                .subst
                .rename_for_discharge(owned, &obligation.renaming, || self.fresh_var());
            for (subject, bound) in bounds {
                if let Some(Type::Var(subject)) = renaming.get(&subject) {
                    let bound = crate::scheme::instantiate_bound(&renaming, &bound);
                    state.body_constraints.add(*subject, bound, obligation.span);
                }
            }
            state.rigid_where_written(obligation.span, |state| {
                images.into_iter().try_for_each(|(copy, image)| {
                    let image = apply(&renaming, &image);
                    let before = state.subst.clone();
                    let met = self.unify(
                        state,
                        crate::checker::Expected(&Type::Var(copy)),
                        crate::checker::Actual(&image),
                        obligation.span,
                    );
                    match (met, &obligation.bound) {
                        // A bound's read of a binding refuses as the binding
                        // it meets (traits §7.0.11, R2).
                        (Err(refused), Some((var, trait_name)))
                            if !crate::unify::is_infinite_type(&refused) =>
                        {
                            state.subst = before;
                            let receiver = apply(&state.subst, &Type::Var(*var));
                            self.unify_requirement(
                                state,
                                trait_name,
                                &receiver,
                                &image,
                                &Type::Var(copy),
                                obligation.span,
                            )
                        }
                        (met, _) => met,
                    }
                })
            })?;
        }
        Ok(progress)
    }

    /// The drain has closed: nothing can decide a withheld variable, and the
    /// set is cleared. A stored scheme that names one is generalised again
    /// with every other by `regeneralize_only_polymorphic`; no held
    /// implementation method names one (traits §7.0.7, "What the release
    /// still reaches").
    fn release(state: &mut CheckState) {
        state.drain_withheld.clear();
    }
}
