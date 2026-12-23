//! Scheme operations: instantiation and the monomorphic scheme. Generalising
//! is [`crate::unify::ClusterSubst::quantify`].

use std::collections::HashMap;

use cranelisp_types::{Scheme, Subst, TraitBound, Type, apply};

#[cfg(test)]
use crate::unify::fresh_var;
#[cfg(test)]
use cranelisp_types::TypeId;

/// Create a monomorphic scheme (no quantified variables).
pub fn mono(ty: Type) -> Scheme {
    Scheme {
        type_vars: vec![],
        constraints: HashMap::new(),
        ty,
    }
}

/// A bound with `subst` applied to its binding: instantiation freshens a
/// binding with the type, and generalisation reads it through the
/// substitution (spec §3.5.1; traits §3.3.4).
pub fn instantiate_bound(subst: &Subst, bound: &TraitBound) -> TraitBound {
    TraitBound {
        trait_name: bound.trait_name.clone(),
        binding: bound.binding.as_ref().map(|binding| apply(subst, binding)),
    }
}

/// Instantiate a scheme by replacing each quantified variable with a fresh variable.
///
/// Takes `next_id` explicitly (borrow-splitting pattern).
#[cfg(test)]
pub fn instantiate(scheme: &Scheme, next_id: &mut TypeId) -> Type {
    if scheme.type_vars.is_empty() {
        return scheme.ty.clone();
    }

    let mut inst_subst = Subst::new();
    for &var_id in &scheme.type_vars {
        let fresh = fresh_var(next_id);
        inst_subst.insert(var_id, fresh);
    }

    apply(&inst_subst, &scheme.ty)
}

#[cfg(test)]
mod tests;
