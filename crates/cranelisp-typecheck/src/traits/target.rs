//! One target for a trait and type constructor, for now
//! (`design/typecheck/traits.md` §3.7). The compiler keys an implementation by
//! its trait and its target's constructor, so a second target on one
//! constructor, which the language permits beside the first, is refused, and
//! never replaces it.
//!
//! So the presence of an implementation for a constructor says nothing of a
//! type's arguments. Every bound is judged here against the whole target, its
//! bounds and its binding (§3.11), and the shell keyed by the constructor is
//! read nowhere else.

use std::collections::HashSet;

use cranelisp_types::{
    CranelispError, Decl, ErrorLocation, FQTraitName, FQTypeName, ImplShell, Life, ModuleFullPath,
    Span, Subst, Symbol, TraitBound, TraitMethodRecord, Type, TypeId, apply,
    collect_var_ids_ordered, free_vars, member_key, trait_impl_key,
};

use super::impl_check::TargetBound;
use super::receiver_identity;
use super::registry::Renaming;
use crate::checker::{CheckState, TypeCheckEnv};
use crate::message_types::message_types;
use crate::unify::{ClusterSubst, unify_in};

/// A target on one constructor, and where its implementation is.
pub(super) enum OtherTarget<'t> {
    /// This cluster's, whose `impl` form is at the span.
    Pending(Span),
    /// A live one, with the module that wrote it when it is not the writer.
    Live(Option<&'t ModuleFullPath>),
}

/// Refuse `target` when it is another than `prior`, the target of an
/// implementation of the same trait on the same constructor. The two are one
/// when their arguments are equal under a one-to-one renaming of variables; a
/// bound is a condition on a target and no part of it.
pub(super) fn require_one_target(
    trait_name: &FQTraitName,
    constructor: &FQTypeName,
    prior: (&Type, OtherTarget<'_>),
    target: &Type,
    span: Span,
) -> Result<(), CranelispError> {
    let (prior, held) = prior;
    if Renaming::default().types(prior, target) {
        return Ok(());
    }
    let [prior, target] = message_types([prior, target]);
    let (place, outcome) = match held {
        OtherTarget::Pending(at) => (
            String::new(),
            format!("The other is at {}..{}", at.start, at.end),
        ),
        OtherTarget::Live(writer) => (
            writer.map_or_else(String::new, |writer| format!(" in module `{writer}`")),
            format!("The implementation for `{prior}` is kept"),
        ),
    };
    Err(CranelispError::TypeError {
        message: format!(
            "only one implementation per trait and type constructor is supported for now: \
             trait `{trait_name}` is already implemented for `{prior}`{place}, and `{target}` \
             is another target on `{constructor}`. {outcome}"
        ),
        location: ErrorLocation::from_span(span),
    })
}

/// The target of an implementation of the cluster, from its staging to the
/// cluster's end: its methods have no settled scheme in any table while the
/// cluster's bodies are checked. A higher-kinded trait's has no entry, since
/// its constructor is the whole target.
#[derive(Clone, Debug)]
pub(crate) struct ClusterTarget {
    pub(super) trait_name: FQTraitName,
    pub(super) constructor: FQTypeName,
    pub(super) target: Type,
    /// The bounds the `impl` form writes, resolved before the first body.
    pub(super) bounds: Vec<TargetBound>,
    /// The implementation's position among the cluster's `impl` forms.
    pub(crate) ordinal: usize,
    /// The dependency order puts it before the group being checked because the
    /// group needs it ([`crate::program::BodyGroup`]).
    pub(crate) before_the_group: bool,
    /// Every method is written back, so the bounds its body adds are in its
    /// scheme.
    pub(super) written_back: bool,
}

/// What a judgement may read of an implementation of the cluster beyond its
/// target and its written bounds, which are known before the first body.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reading {
    /// Whatever is known now. An acceptance is judged again at the end.
    Known,
    /// Only what the dependency order guarantees: a choice between candidates
    /// is not judged again, and one verdict is given for every order of the
    /// forms (typecheck §5.4).
    Ordered,
}

/// The bounds that variables hold, as an implementation method's signature gives
/// them.
pub(crate) type HeldBounds = Vec<(TypeId, TraitBound)>;

/// One judgement of a bound, from the question its caller asks to the answer.
/// It keeps each part it has accepted, since the implementations of two traits
/// may each ask both of one part, and the work would double at every level of
/// the type. It lives no longer: all that could change a kept verdict is in the
/// `CheckState` that one judgement borrows unchanged, or is `reading`.
struct Judgement<'h> {
    reading: Reading,
    /// The bounds in force on variables. Elsewhere a variable is undetermined.
    held: &'h [(TypeId, TraitBound)],
    /// For each trait, the types with arguments that its implementation covers,
    /// each with the verdict. A refusal ends the judgement, so none is kept.
    covered: Vec<(FQTraitName, Vec<(Type, TraitSatisfaction)>)>,
}

impl<'h> Judgement<'h> {
    fn new(reading: Reading, held: &'h [(TypeId, TraitBound)]) -> Self {
        #[cfg(test)]
        tests::cost::began();
        Judgement {
            reading,
            held,
            covered: Vec::new(),
        }
    }

    /// The verdict kept for `trait_name` at `ty`. The binding asked beside it is
    /// no part of the key: what a target requires depends on `ty` alone.
    fn kept(&self, trait_name: &FQTraitName, ty: &Type) -> Option<TraitSatisfaction> {
        let (_, types) = self.covered.iter().find(|(of, _)| of == trait_name)?;
        let (_, verdict) = types.iter().find(|(covered, _)| covered == ty)?;
        Some(verdict.clone())
    }

    fn keep(&mut self, trait_name: &FQTraitName, ty: &Type, verdict: &TraitSatisfaction) {
        if !matches!(
            verdict,
            TraitSatisfaction::Satisfied | TraitSatisfaction::Undetermined
        ) {
            return;
        }
        let kept = (ty.clone(), verdict.clone());
        match self.covered.iter_mut().find(|(of, _)| of == trait_name) {
            Some((_, types)) => types.push(kept),
            None => self.covered.push((trait_name.clone(), vec![kept])),
        }
    }
}

/// A target with the bounds on its variables: those written, and those the
/// bodies of its methods add.
struct Target {
    ty: Type,
    bounds: Vec<(Type, TraitBound)>,
}

impl Target {
    fn mapped(&self, subst: &Subst) -> Target {
        Target {
            ty: apply(subst, &self.ty),
            bounds: self
                .bounds
                .iter()
                .map(|(subject, bound)| {
                    (
                        apply(subst, subject),
                        crate::scheme::instantiate_bound(subst, bound),
                    )
                })
                .collect(),
        }
    }
}

/// The cluster's own entry for the implementation `shell` holds.
fn cluster_target<'s>(state: &'s CheckState, shell: &ImplShell) -> Option<&'s ClusterTarget> {
    state
        .cluster_targets
        .iter()
        .find(|held| held.trait_name == shell.trait_name && held.constructor == shell.impl_type)
}

/// The text of a refusal at a type the implementation's target does not cover.
fn not_covered(trait_name: &FQTraitName, receiver: &str, target: &str) -> String {
    format!(
        "no impl of trait `{trait_name}` for type `{receiver}`: it is implemented for `{target}`"
    )
}

/// The verdict of [`TypeCheckEnv::bound_satisfaction`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum TraitSatisfaction {
    Satisfied,
    Unsatisfied(Unsatisfied),
    /// The type satisfies the bound only if one of its variables is decided so;
    /// an instantiation decides it later.
    Undetermined,
    /// The implementation fixes the trait's variable to another type than the
    /// bound's binding.
    BindingDiffers,
}

/// Why no implementation applies at a type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Unsatisfied {
    /// There is none for the type's constructor, or the type has none.
    NoImplementation,
    /// Its target does not cover the type; the refusal's text.
    OtherTarget(String),
    /// A bound of its target, or of one it requires, fails; the refusal's text.
    Requirement(String),
}

impl Unsatisfied {
    /// The refusal's text. Each site says "no implementation" its own way.
    pub(crate) fn text(&self, no_implementation: impl FnOnce() -> String) -> String {
        match self {
            Self::NoImplementation => no_implementation(),
            Self::OtherTarget(text) | Self::Requirement(text) => text.clone(),
        }
    }
}

impl<C: cranelisp_types::CodeStore, L: cranelisp_types::LinkerStore> TypeCheckEnv<'_, C, L> {
    /// The impl shell of `trait_name` for `constructor`: the binding at
    /// `trait_impl_key` in the trait's home, where every shell is written
    /// (Decision 45). One keyed, staging-aware read: no scan, no bare-name match
    /// (`design/typecheck/typecheck.md` §9.1.1). It does not say that the
    /// implementation applies at a type.
    fn impl_shell(&self, trait_name: &FQTraitName, constructor: &FQTypeName) -> Option<ImplShell> {
        let key = trait_impl_key(constructor, trait_name);
        self.read_module_entry(&trait_name.module, key.as_ref(), |binding| {
            match &binding.declaration {
                Decl::ImplShell(shell) => Some(shell.clone()),
                _ => None,
            }
        })?
    }

    /// The module that holds the methods of the implementation of `trait_name`
    /// on `constructor`. For a reader that goes on to the method or the record
    /// there, which refuses a type that does not fit; never a verdict.
    pub(super) fn implementation_writer(
        &self,
        trait_name: &FQTraitName,
        constructor: &FQTypeName,
    ) -> Option<ModuleFullPath> {
        Some(self.impl_shell(trait_name, constructor)?.impl_module)
    }

    /// The target of the live implementation of `trait_name` on `constructor`,
    /// and its writer. `None` when there is none or its target cannot be read.
    pub(super) fn prior_target(
        &self,
        trait_name: &FQTraitName,
        constructor: &FQTypeName,
    ) -> Option<(Type, ModuleFullPath)> {
        let shell = self.impl_shell(trait_name, constructor)?;
        let target = self.live_target(&shell)?;
        Some((target.ty, shell.impl_module))
    }

    /// The target of the live implementation of `trait_name` on
    /// `constructor`, with its bounds, as §3.7 reads it (traits §3.10, step
    /// 1). `None` when there is none or its target cannot be read.
    pub(super) fn live_target_and_bounds(
        &self,
        trait_name: &FQTraitName,
        constructor: &FQTypeName,
    ) -> Option<(Type, Vec<(Type, TraitBound)>)> {
        let shell = self.impl_shell(trait_name, constructor)?;
        let target = self.live_target(&shell)?;
        Some((target.ty, target.bounds))
    }

    /// Whether `ty` satisfies the bound `trait_name`, with `binding` beside it
    /// for an impl-fixed trait (traits §3.11): an implementation is there, its
    /// target covers `ty`, the target's bounds hold at what its variables
    /// become, and it fixes the binding. Every judgement of a bound is this
    /// one. It decides nothing.
    ///
    /// While an implementation of the cluster is not settled, only a refusal is
    /// final: bodies add bounds and fix its binding. The caller has an acceptance
    /// judged again.
    pub(crate) fn bound_satisfaction(
        &self,
        state: &CheckState,
        trait_name: &FQTraitName,
        binding: Option<&Type>,
        ty: &Type,
    ) -> TraitSatisfaction {
        let mut judgement = Judgement::new(Reading::Known, &[]);
        self.judge_bound(state, trait_name, binding, ty, &mut judgement)
    }

    /// Whether `ty` satisfies `bound` for every type its variables can become,
    /// given the bounds they hold: a variable satisfies a bound it holds.
    pub(crate) fn bound_is_guaranteed(
        &self,
        state: &CheckState,
        bound: &TraitBound,
        ty: &Type,
        held: &HeldBounds,
    ) -> bool {
        let mut judgement = Judgement::new(Reading::Known, held);
        let binding = bound.binding.as_ref();
        self.judge_bound(state, &bound.trait_name, binding, ty, &mut judgement)
            == TraitSatisfaction::Satisfied
    }

    /// Whether a candidate that needs `bound` at `ty` is out: the same
    /// judgement, over what the dependency order guarantees. A binding that is
    /// still a variable removes nothing.
    pub(crate) fn bound_removes_candidate(
        &self,
        state: &CheckState,
        bound: &TraitBound,
        ty: &Type,
    ) -> bool {
        let binding = bound
            .binding
            .as_ref()
            .filter(|binding| !matches!(binding, Type::Var(_)));
        let mut judgement = Judgement::new(Reading::Ordered, &[]);
        matches!(
            self.judge_bound(state, &bound.trait_name, binding, ty, &mut judgement),
            TraitSatisfaction::Unsatisfied(_) | TraitSatisfaction::BindingDiffers
        )
    }

    fn judge_bound(
        &self,
        state: &CheckState,
        trait_name: &FQTraitName,
        binding: Option<&Type>,
        ty: &Type,
        judgement: &mut Judgement<'_>,
    ) -> TraitSatisfaction {
        #[cfg(test)]
        tests::cost::asked();
        let none = TraitSatisfaction::Unsatisfied(Unsatisfied::NoImplementation);
        let Some(constructor) = receiver_identity(ty) else {
            // A function type implements no trait (spec §3.3.3).
            return match ty {
                Type::Fn(..) => none,
                Type::Var(var) if self.holds(state, *var, trait_name, binding, judgement.held) => {
                    TraitSatisfaction::Satisfied
                }
                _ => TraitSatisfaction::Undetermined,
            };
        };
        // A default's reading consults no implementation (traits §3.6).
        if state.reading.is_some() {
            return TraitSatisfaction::Undetermined;
        }
        let Some(shell) = self.impl_shell(trait_name, &constructor) else {
            return none;
        };
        // Otherwise the constructor is the whole target: a scalar, a type without
        // parameters, or the bare constructor a higher-kinded trait is bound at.
        let covered = match ty {
            Type::ADT(_, args) if !args.is_empty() => {
                if let Some(kept) = judgement.kept(trait_name, ty) {
                    kept
                } else if let Some(target) = self.read_target(state, &shell, judgement.reading) {
                    let verdict =
                        self.target_satisfaction(state, trait_name, &target, ty, judgement);
                    judgement.keep(trait_name, ty, &verdict);
                    verdict
                } else {
                    none
                }
            }
            _ => TraitSatisfaction::Satisfied,
        };
        // A binding is fixed by a body, so it is not always to be read.
        let binding = binding.filter(|_| {
            judgement.reading == Reading::Known
                || cluster_target(state, &shell).is_none_or(|held| held.before_the_group)
        });
        if matches!(
            covered,
            TraitSatisfaction::Satisfied | TraitSatisfaction::Undetermined
        ) && binding.is_some_and(|binding| !self.binding_agrees(state, trait_name, binding, ty))
        {
            return TraitSatisfaction::BindingDiffers;
        }
        covered
    }

    /// Whether `var` holds a bound by `trait_name`, and by the binding asked
    /// beside it: what the held bounds name is fixed, and a variable of the
    /// asking target, as `r` of `(Box :(K r) a)`, is not.
    fn holds(
        &self,
        state: &CheckState,
        var: TypeId,
        trait_name: &FQTraitName,
        binding: Option<&Type>,
        held: &[(TypeId, TraitBound)],
    ) -> bool {
        let settled = |ty: &Type| apply(&state.subst, ty);
        let fixed: HashSet<TypeId> = held
            .iter()
            .flat_map(|(subject, bound)| {
                let binding = bound.binding.as_ref().map(settled);
                let named = binding.iter().flat_map(free_vars).collect::<Vec<_>>();
                free_vars(&settled(&Type::Var(*subject)))
                    .into_iter()
                    .chain(named)
            })
            .collect();
        held.iter().any(|(subject, bound)| {
            bound.trait_name == *trait_name
                && settled(&Type::Var(*subject)) == Type::Var(var)
                && binding.is_none_or(|asked| {
                    bound.binding.as_ref().is_some_and(|held| {
                        let mut met = ClusterSubst::new();
                        unify_in(&mut met, &fixed, &settled(held), &settled(asked)).is_ok()
                    })
                })
        })
    }

    /// Whether `target`, of an implementation of `trait_name`, covers `ty` and
    /// its bounds hold there. Each bound is judged at a part of `ty`, so the
    /// recursion ends.
    fn target_satisfaction(
        &self,
        state: &CheckState,
        trait_name: &FQTraitName,
        target: &Target,
        ty: &Type,
        judgement: &mut Judgement<'_>,
    ) -> TraitSatisfaction {
        #[cfg(test)]
        tests::cost::matched();
        let receiver = apply(&state.subst, ty);
        let renamed = self.renamed_apart(target);
        let mut met = ClusterSubst::new();
        if unify_in(&mut met, &HashSet::new(), &renamed.ty, &receiver).is_err() {
            let [receiver, target] = message_types([&receiver, &target.ty]);
            return TraitSatisfaction::Unsatisfied(Unsatisfied::OtherTarget(not_covered(
                trait_name, &receiver, &target,
            )));
        }
        // `ty` fits as it stands when the target decided nothing of it: its
        // variables are still variables, and different ones.
        let mut images = HashSet::new();
        let fits = free_vars(&receiver)
            .into_iter()
            .all(|var| match apply(&met, &Type::Var(var)) {
                Type::Var(image) => images.insert(image),
                _ => false,
            });
        let mut verdict = if fits {
            TraitSatisfaction::Satisfied
        } else {
            TraitSatisfaction::Undetermined
        };
        for (subject, bound) in &renamed.bounds {
            let at = apply(&met, subject);
            let binding = bound.binding.as_ref().map(|binding| apply(&met, binding));
            let refused = match self.judge_bound(
                state,
                &bound.trait_name,
                binding.as_ref(),
                &at,
                judgement,
            ) {
                TraitSatisfaction::Satisfied => continue,
                TraitSatisfaction::Undetermined => {
                    verdict = TraitSatisfaction::Undetermined;
                    continue;
                }
                TraitSatisfaction::Unsatisfied(inner @ Unsatisfied::Requirement(_)) => {
                    return TraitSatisfaction::Unsatisfied(inner);
                }
                refused => refused,
            };
            let [ty, target] = message_types([&at, &target.ty]);
            let reason = match (refused, &binding) {
                (TraitSatisfaction::BindingDiffers, Some(binding)) => {
                    super::binding_differs(&bound.trait_name, &at, binding, Span::SYNTHETIC)
                        .message()
                        .to_string()
                }
                _ => format!("no impl of trait `{}` for type `{ty}`", bound.trait_name),
            };
            return TraitSatisfaction::Unsatisfied(Unsatisfied::Requirement(format!(
                "{reason}, which the implementation of `{trait_name}` for `{target}` requires"
            )));
        }
        verdict
    }

    /// `target` with every variable fresh, so that none meets one of the type
    /// it is compared with.
    fn renamed_apart(&self, target: &Target) -> Target {
        let mut vars = free_vars(&target.ty);
        for (_, bound) in &target.bounds {
            vars.extend(bound.binding.iter().flat_map(free_vars));
        }
        let vars: Vec<_> = vars.into_iter().collect();
        target.mapped(&self.fresh_instantiation_subst(&vars))
    }

    /// The target of the implementation `shell` holds, read where it is: the
    /// cluster's list for one of this cluster, else its settled methods.
    fn read_target(
        &self,
        state: &CheckState,
        shell: &ImplShell,
        reading: Reading,
    ) -> Option<Target> {
        let Some(held) = cluster_target(state, shell) else {
            return self.live_target(shell);
        };
        let written = Target {
            ty: held.target.clone(),
            bounds: held
                .bounds
                .iter()
                .map(|target| (Type::Var(target.subject), target.bound.clone()))
                .collect(),
        }
        .mapped(&state.subst);
        let bodies_are_read = match reading {
            Reading::Known => held.written_back,
            Reading::Ordered => held.before_the_group,
        };
        if !bodies_are_read {
            return Some(written);
        }
        self.with_methods(shell, Some(written), |_| true, &state.subst)
    }

    /// The target of the live implementation `shell` holds: every method
    /// mentions the implementing type (traits §7.1.1). `None` when no settled
    /// method can be read, as after a reload emptied the writer's table, and
    /// for a higher-kinded trait, whose targets have no arguments to tell
    /// apart.
    fn live_target(&self, shell: &ImplShell) -> Option<Target> {
        self.with_methods(
            shell,
            None,
            |life| !matches!(life, Life::Declared { .. }),
            &Subst::new(),
        )
    }

    /// `known`, or the target the first method names, with the bounds that each
    /// `readable` method's scheme puts on its variables. A bound that one body
    /// adds is in that method's scheme alone, and is the implementation's.
    fn with_methods(
        &self,
        shell: &ImplShell,
        mut known: Option<Target>,
        readable: impl Fn(&Life<C>) -> bool,
        subst: &Subst,
    ) -> Option<Target> {
        let mut same = ClusterSubst::new();
        for method in &shell.methods {
            let key =
                super::mangle_trait_method(&shell.trait_name, method.as_ref(), &shell.impl_type);
            let Some(scheme) = self
                .read_module_entry(&shell.impl_module, &key, |binding| {
                    let arm = &binding.callable()?.arm;
                    readable(&arm.life).then(|| arm.scheme.clone())
                })
                .flatten()
            else {
                continue;
            };
            let Some(ty) = self
                .declared_trait_method(&shell.trait_name, method)
                .and_then(|record| Self::self_binding(&record, &apply(subst, &scheme.ty)))
            else {
                continue;
            };
            let vars = free_vars(&ty);
            let bounds = scheme
                .constraints
                .iter()
                .map(|(var, bounds)| (apply(subst, &Type::Var(*var)), bounds))
                .filter(|(subject, _)| matches!(subject, Type::Var(var) if vars.contains(var)))
                .flat_map(|(subject, bounds)| {
                    bounds.iter().map(move |bound| {
                        let bound = crate::scheme::instantiate_bound(subst, bound);
                        (subject.clone(), bound)
                    })
                })
                .collect();
            let read = self.renamed_apart(&Target { ty, bounds });
            match &mut known {
                Some(known) => {
                    unify_in(&mut same, &HashSet::new(), &known.ty, &read.ty).ok()?;
                    known.bounds.extend(read.bounds);
                }
                None => known = Some(read),
            }
        }
        let mut target = known?.mapped(&same);
        // Constraints are a map: one order, so one refusal.
        let mut order = Vec::new();
        collect_var_ids_ordered(&target.ty, &mut order);
        target.bounds.sort_by_cached_key(|(subject, bound)| {
            let place = order.iter().position(|var| Type::Var(*var) == *subject);
            (place, bound.trait_name.to_string())
        });
        target.bounds.dedup();
        Some(target)
    }

    fn declared_trait_method(
        &self,
        trait_name: &FQTraitName,
        method: &Symbol,
    ) -> Option<TraitMethodRecord> {
        let key = member_key(trait_name.name.as_ref(), method.as_ref());
        self.probe_module_entry_owned(&trait_name.module, key.as_ref())?
            .trait_method()
            .cloned()
    }

    /// The refusal of a use whose receiver the selected implementation's target
    /// does not cover: `selected` is the method's type and `used` the trait
    /// method's at the use. `None` when the two receivers can be one type, so
    /// what disagrees is something else.
    pub(crate) fn uncovered_receiver(
        &self,
        trait_name: &FQTraitName,
        method: &Symbol,
        selected: &Type,
        used: &Type,
        site: Span,
    ) -> Option<CranelispError> {
        let record = self.declared_trait_method(trait_name, method)?;
        let target = Self::self_binding(&record, selected)?;
        let receiver = Self::self_binding(&record, used)?;
        let none = std::collections::HashSet::new();
        if unify_in(&mut ClusterSubst::new(), &none, &target, &receiver).is_ok() {
            return None;
        }
        let [receiver, target] = message_types([&receiver, &target]);
        Some(CranelispError::TypeError {
            message: not_covered(trait_name, &receiver, &target),
            location: ErrorLocation::from_span(site),
        })
    }
}

#[cfg(test)]
mod tests;
