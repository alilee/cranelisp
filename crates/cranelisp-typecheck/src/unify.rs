//! Unification engine for Hindley-Milner type inference.
//!
//! [`ClusterSubst`] holds a substitution and the variables it has settled.
//! Both fields are private to this module, so unification is the one way to
//! bind a variable, and no binding changes a settled type
//! (`design/typecheck/traits.md` §7.0.7, "Settled variables").

use std::collections::HashSet;

use cranelisp_types::Symbol;

use cranelisp_types::{CranelispError, ErrorLocation, Span, Subst, Type, TypeId, apply, free_vars};

use crate::message_types::message_types;

/// The refusal of a binding that would change a settled type. No valid
/// program reaches it: one that does has shown that a type was settled while
/// the drain could still decide it.
pub(crate) const SETTLED_TYPE_CHANGED: &str = "internal: a settled type would change";

/// Whether `error` is the settled rule's, which no caller may reword.
pub(crate) fn is_settled_refusal(error: &CranelispError) -> bool {
    error.message() == SETTLED_TYPE_CHANGED
}

/// Whether `error` is the occurs check's, which says more than a binding's
/// conflict does.
pub(crate) fn is_infinite_type(error: &CranelispError) -> bool {
    error.message().starts_with("infinite type: ")
}

/// `error` at `span`, unless it already has a place.
pub(crate) fn located(error: CranelispError, span: Span) -> CranelispError {
    if error.span() != Span::SYNTHETIC {
        return error;
    }
    CranelispError::TypeError {
        message: error.message().to_string(),
        location: ErrorLocation::from_span(span),
    }
}

/// A substitution with the variables it has settled: those a scheme
/// quantifies and those a discharge renamed. It is read as a [`Subst`]; only
/// unification binds, and nothing unsettles. A trial is a clone.
#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct ClusterSubst {
    bindings: Subst,
    settled: HashSet<TypeId>,
}

impl std::ops::Deref for ClusterSubst {
    type Target = Subst;

    fn deref(&self) -> &Subst {
        &self.bindings
    }
}

impl ClusterSubst {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    /// Bind `id` to `ty` whatever it is bound to now: a part a default's
    /// reading has found unknown (traits §2).
    pub(crate) fn rebind(&mut self, id: TypeId, ty: Type) {
        self.bindings.insert(id, ty);
    }

    pub(crate) fn is_settled(&self, id: TypeId) -> bool {
        self.settled.contains(&id)
    }

    /// `var` and every variable its image has held: those reached through the
    /// bindings from it.
    pub(crate) fn chain(&self, var: TypeId) -> HashSet<TypeId> {
        let mut chain = HashSet::from([var]);
        let mut next = vec![var];
        while let Some(var) = next.pop() {
            if let Some(ty) = self.bindings.get(&var) {
                next.extend(free_vars(ty).into_iter().filter(|var| chain.insert(*var)));
            }
        }
        chain
    }

    /// Generalise `ty` over its free variables that are not in `unquantified`,
    /// and settle those it quantifies. Constraints are the caller's to add.
    pub(crate) fn quantify(
        &mut self,
        ty: &Type,
        unquantified: &HashSet<TypeId>,
    ) -> cranelisp_types::Scheme {
        let ty = apply(&self.bindings, ty);
        let mut type_vars: Vec<TypeId> = free_vars(&ty)
            .into_iter()
            .filter(|var| !unquantified.contains(var))
            .collect();
        type_vars.sort_unstable();
        self.settled.extend(type_vars.iter().copied());
        cranelisp_types::Scheme {
            type_vars,
            constraints: std::collections::HashMap::new(),
            ty,
        }
    }

    /// Quantify the variables of a scheme's bindings with its type's (spec
    /// §3.5.1): extend `scheme` by `vars`, and settle them.
    pub(crate) fn quantify_bindings(
        &mut self,
        scheme: &mut cranelisp_types::Scheme,
        vars: impl IntoIterator<Item = TypeId>,
    ) {
        for var in vars {
            if !scheme.type_vars.contains(&var) {
                scheme.type_vars.push(var);
                self.settled.insert(var);
            }
        }
        scheme.type_vars.sort_unstable();
    }

    /// The renaming of an owner's variables `owned` for one discharged use,
    /// each settled: the use's own image of a variable, or one from `fresh`.
    pub(crate) fn rename_for_discharge(
        &mut self,
        owned: impl IntoIterator<Item = TypeId>,
        use_renaming: &Subst,
        mut fresh: impl FnMut() -> Type,
    ) -> Subst {
        let mut renaming = Subst::new();
        for var in owned {
            self.settled.insert(var);
            let image = use_renaming.get(&var).cloned().unwrap_or_else(&mut fresh);
            renaming.insert(var, image);
        }
        renaming
    }
}

/// Unify two types honouring the **constraint-abstract (rigid) type-variable**
/// asymmetry (spec §3.3.2; S109 W6.3).
///
/// `rigid` is the set of `TypeId`s held ABSTRACT for the definition body being
/// checked — under W6.3 these are ONLY the ASSERTED-constraint parameter vars
/// (`:C x`), NOT bare written vars (a bare `:a` is an ordinary flexible
/// inference var; W6.3 backs out the W6.2 rigid-bare model). See
/// `CheckState::rigid_vars`. The asymmetry, realized entirely in [`unify_var`]:
///
/// - a **flexible** inference variable (any `TypeId` NOT in `rigid`) MAY unify
///   with a rigid one — the flexible side binds to the rigid var (how a use
///   acquires the constraint-abstract type);
/// - a **rigid** variable MUST NOT unify with a **concrete type** — the body
///   narrowing a held-abstract constraint var is a **skolem escape** (row 6);
/// - two **rigid** variables MERGE (both stay abstract — `(defn assert-eq
///   [:Eq a :Eq b] (= a b))` is a constraint-polymorphic scheme, not an error).
///
/// The set is threaded through every recursive arm so the guard reaches into
/// `Fn`/`ADT` arguments (e.g. `(Box a)` with a constraint-abstract `a`).
/// A default's reading (traits §2, "One reading"): unify as [`unify_in`]
/// does, but a mismatch of a pair one of whose sides is a type `held` names,
/// the implementing type, the binder, a written variable or an unknown part,
/// binds nothing and is reported as dropped. A mismatch that involves none of
/// them is the body's own error.
pub(crate) fn unify_reading(
    subst: &mut ClusterSubst,
    rigid: &dyn RigidVars,
    held: &dyn Fn(TypeId) -> bool,
    t1: &Type,
    t2: &Type,
    dropped: &mut bool,
) -> Result<(), CranelispError> {
    let t1 = apply(subst, t1);
    let t2 = apply(subst, t2);
    let held_var = |ty: &Type| matches!(ty, Type::Var(id) if held(*id));
    match (&t1, &t2) {
        (Type::Var(a), Type::Var(b)) if a == b => Ok(()),
        (Type::Var(id), other) | (other, Type::Var(id))
            if held(*id) && !matches!(other, Type::Var(v) if !held(*v) && !rigid.is_rigid(*v)) =>
        {
            *dropped = true;
            Ok(())
        }
        _ if held_var(&t1) || held_var(&t2) => unify_in(subst, rigid, &t1, &t2),
        (Type::Fn(p1, r1), Type::Fn(p2, r2)) if p1.len() == p2.len() => {
            for (a, b) in p1.iter().zip(p2) {
                unify_reading(subst, rigid, held, a, b, dropped)?;
            }
            unify_reading(subst, rigid, held, r1, r2, dropped)
        }
        (Type::ADT(n1, a1), Type::ADT(n2, a2)) if n1 == n2 && a1.len() == a2.len() => {
            for (a, b) in a1.iter().zip(a2) {
                unify_reading(subst, rigid, held, a, b, dropped)?;
            }
            Ok(())
        }
        _ => unify_in(subst, rigid, &t1, &t2),
    }
}

pub(crate) fn unify_with_rigid(
    subst: &mut ClusterSubst,
    rigid: &HashSet<TypeId>,
    t1: &Type,
    t2: &Type,
) -> Result<(), CranelispError> {
    unify_in(subst, rigid, t1, t2)
}

/// The variables a unification holds abstract. A *held* variable, an impl's
/// target variable by name (spec §3.3, §7.3.5; ruling Q-0059), is rigid and
/// binds to nothing, neither a type nor another rigid variable; a flexible
/// variable still binds to it.
pub(crate) trait RigidVars {
    fn is_rigid(&self, id: TypeId) -> bool;
    fn held(&self, id: TypeId) -> Option<&Symbol>;
}

impl RigidVars for HashSet<TypeId> {
    fn is_rigid(&self, id: TypeId) -> bool {
        self.contains(&id)
    }

    fn held(&self, _: TypeId) -> Option<&Symbol> {
        None
    }
}

/// [`unify_with_rigid`] over any [`RigidVars`]; the checker passes its one
/// rigid set, `CheckState::rigidity`.
pub(crate) fn unify_in(
    subst: &mut ClusterSubst,
    rigid: &dyn RigidVars,
    t1: &Type,
    t2: &Type,
) -> Result<(), CranelispError> {
    let t1 = apply(subst, t1);
    let t2 = apply(subst, t2);

    match (&t1, &t2) {
        // Identical primitives
        (Type::Int, Type::Int)
        | (Type::Bool, Type::Bool)
        | (Type::Float, Type::Float)
        | (Type::String, Type::String) => Ok(()),

        // Var on left: bind (rigid-aware)
        (Type::Var(id), _) => unify_var(subst, rigid, *id, &t2),

        // Var on right: bind (rigid-aware)
        (_, Type::Var(id)) => unify_var(subst, rigid, *id, &t1),

        // Function types: check arity, unify pairwise
        (Type::Fn(params1, ret1), Type::Fn(params2, ret2)) => {
            if params1.len() != params2.len() {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "function arity mismatch: expected {} parameters, got {}",
                        params1.len(),
                        params2.len()
                    ),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                });
            }
            for (p1, p2) in params1.iter().zip(params2.iter()) {
                unify_in(subst, rigid, p1, p2)?;
            }
            unify_in(subst, rigid, ret1, ret2)
        }

        // ADT types: check name, unify args pairwise
        (Type::ADT(name1, args1), Type::ADT(name2, args2)) => {
            if name1 != name2 {
                return Err(CranelispError::TypeError {
                    message: format!("type mismatch: {name1} vs {name2}"),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                });
            }
            if args1.len() != args2.len() {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "type argument count mismatch for {name1}: expected {}, got {}",
                        args1.len(),
                        args2.len()
                    ),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                });
            }
            for (a1, a2) in args1.iter().zip(args2.iter()) {
                unify_in(subst, rigid, a1, a2)?;
            }
            Ok(())
        }

        // TyConApp(f, args) vs ADT(name, args2): bind f -> ADT(name, []), unify args
        (Type::TyConApp(f_id, args1), Type::ADT(name, args2))
        | (Type::ADT(name, args2), Type::TyConApp(f_id, args1)) => {
            let f_id = *f_id;
            if args1.len() != args2.len() {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "type constructor arity mismatch: expected {} args, got {}",
                        args1.len(),
                        args2.len()
                    ),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                });
            }
            // Bind the constructor variable to the bare ADT constructor. HKT
            // constructor variables are never written skolems, so `f_id` is never
            // in `rigid` on the live path — but route through `unify_var` (not a
            // raw `bind_var`) so the rigid guard is STRUCTURAL, not a convention
            // (Principle 18, FIXME 0595 item 1): `cranelisp_types::apply` rewrites
            // a head id along the substitution and `unify_var`'s rigid arm binds
            // flexible vars TO rigid ids, so a kind-confused sig could smuggle a
            // rigid id into head position; going through `unify_var` makes that a
            // skolem-escape error rather than a silent acquire. On the live
            // (flexible-`f_id`) path this is byte-identical to the former bind.
            unify_var(subst, rigid, f_id, &Type::ADT(name.clone(), vec![]))?;
            for (a1, a2) in args1.iter().zip(args2.iter()) {
                unify_in(subst, rigid, a1, a2)?;
            }
            Ok(())
        }

        // TyConApp(f1, args1) vs TyConApp(f2, args2): bind f1 -> Var(f2), unify args
        (Type::TyConApp(f1, args1), Type::TyConApp(f2, args2)) => {
            let f1 = *f1;
            let f2 = *f2;
            if args1.len() != args2.len() {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "type constructor arity mismatch: expected {} args, got {}",
                        args1.len(),
                        args2.len()
                    ),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                });
            }
            if f1 != f2 {
                // Route the head→head bind through `unify_var` for the same
                // structural rigid-guard reason as the TyConApp-vs-ADT arm above
                // (Principle 18, FIXME 0595 item 1). Byte-identical to the former
                // `bind_var(subst, f1, Var(f2))` on the live (flexible-`f1`) path.
                unify_var(subst, rigid, f1, &Type::Var(f2))?;
            }
            for (a1, a2) in args1.iter().zip(args2.iter()) {
                unify_in(subst, rigid, a1, a2)?;
            }
            Ok(())
        }

        // Everything else is a type mismatch.
        _ => {
            let [expected, got] = message_types([&t1, &t2]);
            Err(CranelispError::TypeError {
                message: format!("type mismatch: expected {expected}, got {got}"),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            })
        }
    }
}

/// Unify a type variable `id` (already substitution-resolved to an unbound
/// `Var`) with `other` (already substitution-resolved), honouring the
/// constraint-abstract asymmetry (spec §3.3.2; S109 W6.3).
///
/// - If `id` is FLEXIBLE (not in `rigid`): ordinary [`bind_var`] — binds `id` to
///   `other`. When `other` is itself a rigid var, this binds the flexible side to
///   the rigid one, exactly how a use *acquires* the constraint-abstract type.
/// - If `id` is RIGID (a constraint-abstract param var): unifying it with a
///   **concrete type** is a **skolem escape** (the body may not narrow a
///   held-abstract constraint to a concrete type, row 6). Another rigid var
///   MERGES (both stay abstract); a *flexible* var binds to this rigid var (the
///   acquisition direction — the rigid var itself is never bound to a concrete).
fn unify_var(
    subst: &mut ClusterSubst,
    rigid: &dyn RigidVars,
    id: TypeId,
    other: &Type,
) -> Result<(), CranelispError> {
    if let Some(name) = rigid.held(id) {
        return match other {
            Type::Var(other_id) if *other_id == id => Ok(()),
            Type::Var(other_id) if !rigid.is_rigid(*other_id) => {
                bind_var(subst, *other_id, &Type::Var(id))
            }
            other => Err(held_escape(name, rigid, other)),
        };
    }
    if let Type::Var(other_id) = other
        && let Some(name) = rigid.held(*other_id)
        && rigid.is_rigid(id)
    {
        return Err(held_escape(name, rigid, &Type::Var(id)));
    }
    if rigid.is_rigid(id) {
        match other {
            // Same rigid variable — trivially unifies.
            Type::Var(other_id) if *other_id == id => Ok(()),
            // Another rigid (constraint-abstract) variable — MERGE, not escape.
            // Two held-abstract constraint params unifying (`(defn assert-eq
            // [:Eq a :Eq b] (= a b))`) stay abstract: binding one to the other
            // keeps a constraint-polymorphic scheme. (W6.3 removes the W6.2
            // distinct-rigid-escape rule, which existed only to keep BARE
            // written vars distinct — bare vars are no longer rigid, and two
            // bare vars tied by the body now MERGE too, spec §3.3.1 C-1.)
            Type::Var(other_id) if rigid.is_rigid(*other_id) && !subst.is_settled(id) => {
                bind_var(subst, id, &Type::Var(*other_id))
            }
            // A FLEXIBLE variable — bind the flexible side to this rigid var (the
            // parameter-acquisition direction; the rigid var itself is never bound).
            Type::Var(other_id) => bind_var(subst, *other_id, &Type::Var(id)),
            // A concrete type — skolem-escape (spec §3.3.2 MUST (b), row 6): a
            // constraint at a parameter position is held abstract over its trait
            // for the body-check, so the body narrowing it to a concrete type
            // (by ascription OR by use) is rejected — the caller relies on the
            // CONSTRAINT, not a concrete choice made by the body.
            other => Err(skolem_escape_concrete(other)),
        }
    } else {
        match other {
            // A settled variable is bound to nothing; a flexible one binds to it.
            Type::Var(other_id) if subst.is_settled(id) && !rigid.is_rigid(*other_id) => {
                bind_var(subst, *other_id, &Type::Var(id))
            }
            other => bind_var(subst, id, other),
        }
    }
}

/// Skolem-escape error: a rigid written type variable was forced to a concrete
/// type. Deliberately worded to be a plain type error — never an "unknown type"
/// (§3.3 MUST-2). Span is `SYNTHETIC`; the checker re-wraps with the real span.
fn skolem_escape_concrete(other: &Type) -> CranelispError {
    let [forced] = message_types([other]);
    CranelispError::TypeError {
        message: format!(
            "type mismatch: a written type variable is rigid within its definition \
             and cannot be constrained to the concrete type {forced} — it is fixed-but-unknown, \
             chosen only by the caller at each use site (spec §3.3)",
        ),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    }
}

/// A held target variable forced to `other`: the rigid-variable escape of
/// spec §3.3 MUST (b), naming the variable and what it was forced to. The
/// checker locates it at the unification.
fn held_escape(name: &Symbol, rigid: &dyn RigidVars, other: &Type) -> CranelispError {
    let forced = match other {
        Type::Var(var) => rigid.held(*var).map_or_else(
            || "another rigid type variable".to_string(),
            |other_name| format!("the target variable `{other_name}`"),
        ),
        other => {
            let [other] = message_types([other]);
            other
        }
    };
    CranelispError::TypeError {
        message: format!(
            "type mismatch: the impl's target variable `{name}` is held abstract in its \
             methods and cannot be fixed to {forced} — the impl claims its trait for every \
             instance of its target (spec §3.3, §7.3.5)"
        ),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    }
}

/// Bind a type variable to a type, with occurs check: the one writer of a
/// binding. It binds no settled variable.
fn bind_var(subst: &mut ClusterSubst, id: TypeId, ty: &Type) -> Result<(), CranelispError> {
    // Var(id) unifying with itself is a no-op
    if let Type::Var(other_id) = ty
        && id == *other_id
    {
        return Ok(());
    }
    if subst.is_settled(id) {
        return Err(CranelispError::TypeError {
            message: SETTLED_TYPE_CHANGED.to_string(),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        });
    }

    // Occurs check: prevent infinite types
    if occurs_check(subst, id, ty) {
        // The variable may be visible only once the type is substituted.
        let [var, whole] = message_types([&Type::Var(id), &apply(subst, ty)]);
        return Err(CranelispError::TypeError {
            message: format!("infinite type: {var} occurs in {whole}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        });
    }

    subst.bindings.insert(id, ty.clone());
    Ok(())
}

/// Check if type variable `id` occurs free in `ty` (after applying subst).
pub fn occurs_check(subst: &Subst, id: TypeId, ty: &Type) -> bool {
    let resolved = apply(subst, ty);
    let fv = free_vars(&resolved);
    fv.contains(&id)
}

/// Generate a fresh type variable, incrementing the counter.
///
/// Test-only since FIXME 0590: the last production caller (the deleted
/// `resolve_trait_type_expr` mirror) routed through the atomic `&self`
/// allocator; the remaining users are unit tests + `scheme::instantiate`
/// (itself `#[cfg(test)]`).
#[cfg(test)]
pub fn fresh_var(next_id: &mut TypeId) -> Type {
    let id = *next_id;
    *next_id += 1;
    Type::Var(id)
}

/// Generate a fresh type variable and return both the type and the id.
/// Ring 0: not yet used in production (reserved for Ring 2 constrained polymorphism).
#[allow(dead_code)]
pub fn fresh_var_id(next_id: &mut TypeId) -> (Type, TypeId) {
    let id = *next_id;
    *next_id += 1;
    (Type::Var(id), id)
}

#[cfg(test)]
mod tests;
