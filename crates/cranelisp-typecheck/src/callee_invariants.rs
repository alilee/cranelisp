//! FD1's two measured invariants over a definition's stored callees
//! (`design/typecheck/typecheck.md` §12; S130 evidence delta §13.202 and
//! §13.203). Test builds only: every lib-tier fixture that checks a cluster
//! runs them, so a writer that goes round the edge rule is caught the first
//! time any fixture exercises it.

use std::collections::{HashMap, HashSet};

use cranelisp_types::{
    Binding, CodeStore, Decl, FQSymbol, Life, LinkerStore, ModuleFullPath, Span, VarRef,
};

use crate::checker::TypeCheckEnv;

/// Every callee a binding stores: a callable's, each clause's of a family,
/// each clause's of a macro (as `src/callee_edges.rs::binding_callees`).
fn stored_callees<C: CodeStore>(binding: &Binding<C>) -> Vec<FQSymbol> {
    let lives: Vec<&Life<C>> = match &binding.declaration {
        Decl::Callable(callable) => vec![&callable.arm.life],
        Decl::Overloaded(family) => family.arms.iter().map(|arm| &arm.callable.life).collect(),
        Decl::Macro(declaration) => declaration
            .clauses
            .iter()
            .map(|clause| &clause.callable.life)
            .collect(),
        _ => Vec::new(),
    };
    lives
        .into_iter()
        .flat_map(|life| match life {
            Life::Template { callees, .. } | Life::Concrete { callees, .. } => callees.to_vec(),
            _ => Vec::new(),
        })
        .collect()
}

impl<C: CodeStore, L: LinkerStore> TypeCheckEnv<'_, C, L> {
    /// Invariant 1: every stored callee of `module`'s bindings names a
    /// binding that exists in the module it names.
    pub(crate) fn assert_stored_callees_exist(&self, module: &ModuleFullPath) {
        let mut stored = Vec::new();
        self.for_each_in_module(module, |name, binding| {
            stored.push((name.clone(), stored_callees(binding)));
        });
        self.assert_callees_exist(module, stored);
    }

    /// Invariant 1's check over a stored-callee list: each `(name, callees)`
    /// is a binding of `module` and the callees it stores.
    pub(crate) fn assert_callees_exist(
        &self,
        module: &ModuleFullPath,
        stored: Vec<(cranelisp_types::Symbol, Vec<FQSymbol>)>,
    ) {
        let missing: Vec<String> = stored
            .into_iter()
            .flat_map(|(name, callees)| {
                callees
                    .into_iter()
                    .filter(|callee| {
                        self.read_module_entry(&callee.module, callee.symbol.as_ref(), |_| ())
                            .is_none()
                    })
                    .map(move |callee| format!("{module}/{name} -> {callee}"))
            })
            .collect();
        assert!(
            missing.is_empty(),
            "FD1 invariant 1: a stored callee names no binding: {missing:?}"
        );
    }

    /// Invariant 2: every marker of a resolved global within `body` whose
    /// binding is a dependency, and is not `owner` or its `family`, has its
    /// edge in `callees`.
    pub(crate) fn assert_markers_have_edges(
        &self,
        owner: &FQSymbol,
        family: Option<&FQSymbol>,
        body: &HashSet<Span>,
        markers: &[&HashMap<Span, VarRef>],
        callees: &[FQSymbol],
    ) {
        let mut missing = Vec::new();
        for (span, marker) in markers.iter().flat_map(|map| map.iter()) {
            let VarRef::Global(target) = marker else {
                continue;
            };
            if !body.contains(span)
                || target == owner
                || Some(target) == family
                || callees.contains(target)
            {
                continue;
            }
            let dependency = self
                .read_module_entry(
                    &target.module,
                    target.symbol.as_ref(),
                    crate::candidate_selection::is_dependency,
                )
                .unwrap_or(false);
            if dependency {
                missing.push(format!("{owner} at {span:?} -> {target}"));
            }
        }
        missing.sort();
        missing.dedup();
        assert!(
            missing.is_empty(),
            "FD1 invariant 2: a dependency marker has no edge: {missing:?}"
        );
    }
}

#[cfg(test)]
mod tests {
    use cranelisp_types::{FQSymbol, ModuleFullPath, Symbol};

    use crate::program::test_support::*;

    fn stored(callees: &[(&str, &str)]) -> Vec<(Symbol, Vec<FQSymbol>)> {
        let callees = callees
            .iter()
            .map(|(module, symbol)| FQSymbol {
                module: ModuleFullPath::from(*module),
                symbol: Symbol::from(*symbol),
            })
            .collect();
        vec![(Symbol::from("wrap"), callees)]
    }

    // spec: design/typecheck/typecheck.md §12 (FD1) — invariant 1 fires on a
    // stored callee that names no binding (its detection proof).
    #[test]
    #[should_panic(
        expected = "FD1 invariant 1: a stored callee names no binding: [\"test/wrap -> test/pk\"]"
    )]
    fn invariant_1_fires_on_a_callee_naming_no_binding() {
        let mut tc = tc_with_prims();
        check_src(&mut tc, "(defn pick [x] x)");
        let list = stored(&[("test", "pick"), ("test", "pk")]);
        tc.env()
            .assert_callees_exist(&ModuleFullPath::from("test"), list);
    }

    // spec: design/typecheck/typecheck.md §12 (FD1) — invariant 1 stays silent
    // on the same list without the missing name (its negative leg).
    #[test]
    fn invariant_1_is_silent_when_every_callee_names_a_binding() {
        let mut tc = tc_with_prims();
        check_src(&mut tc, "(defn pick [x] x)");
        let list = stored(&[("test", "pick")]);
        tc.env()
            .assert_callees_exist(&ModuleFullPath::from("test"), list);
    }
}
