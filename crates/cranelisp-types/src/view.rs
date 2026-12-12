//! `View<'a, C, L>` — the cluster read surface (Decision 44).
//!
//! A thin newtype that wraps either two `&SymbolTable<C, L>` references (staging
//! + live) and routes lookups staging-first then live, or a single
//!   `&SymbolTable<C, L>` (committed mode). It is the read surface typecheck
//!   sees for the current module. A reader does not know whether a lookup hits
//!   staging or live; it calls `view.lookup(name)`.
//!
//! Typecheck builds a `View::union(staging, live)` for a cluster and a
//! `View::single(live)` for committed state; the binary builds
//! `View::single` for macro recognition.
//!
//! This rustdoc is the specification of the view surface
//! (cross-surface narrative: `design/arch/bounded-contexts.md` §7).
//!
//! ## Shape
//!
//! `View` is a `struct` with private fields, not a public enum, so a consumer
//! cannot match on staging against live (Decision 44's opacity; Principle
//! 18). Consumers read only through `lookup` and the iterators.
//!
//! Internal encoding: `staging: Option<&'a SymbolTable<C, L>>` — `Some` =
//! cluster mode (staging consulted before live); `None` = committed mode (live
//! only). `live: &'a SymbolTable<C, L>` is unconditional.

use crate::module::{CodeStore, LinkerStore, SymbolTable};
use crate::newtype::Symbol;
use crate::{Binding, NameCandidate};

/// A read-only view over a module's symbol-table, optionally unioned with a
/// staging table.
///
/// Two construction forms:
/// - `View::union(staging, live)` — staging shadows live; lookups dispatch
///   staging-first, then live.
/// - `View::single(live)` — a single-source view over `live` alone.
///
/// `View` exposes no write methods; staging is mutated only through the
/// orchestrator's `&mut SymbolTable` handle outside the typecheck call.
///
/// **Opacity is structural.** The fields below are private; consumers cannot
/// observe whether a given `View` was constructed via `union` or `single`. This
/// enforces Decision 44's opacity intent + Principle 18 (enforce invariants
/// structurally).
///
/// `#[non_exhaustive]` is intentionally NOT applied — private fields already
/// prevent external construction, so the structural non-exhaustivity is implicit.
#[derive(Debug)]
pub struct View<'a, C: CodeStore = (), L: LinkerStore = ()> {
    /// `Some(staging)` in cluster mode — staging is consulted before live.
    /// `None` in committed mode — live only.
    staging: Option<&'a SymbolTable<C, L>>,
    /// The live table; always present. Lookups fall through to live when
    /// staging (if present) does not contain the name.
    live: &'a SymbolTable<C, L>,
}

impl<'a, C: CodeStore, L: LinkerStore> View<'a, C, L> {
    /// Construct a composite read view. Lookups dispatch staging-first, then
    /// live. Both refs must outlive `'a`; the returned `View` borrows them.
    pub fn union(staging: &'a SymbolTable<C, L>, live: &'a SymbolTable<C, L>) -> Self {
        View {
            staging: Some(staging),
            live,
        }
    }

    /// Construct a single-source read view over `live` alone. Used by
    /// `ClusterContext::Live` (REPL introspection, fine-grained-test paths,
    /// any caller reading committed state directly).
    pub fn single(live: &'a SymbolTable<C, L>) -> Self {
        View {
            staging: None,
            live,
        }
    }

    /// Read-through lookup. In cluster mode (staging `Some`), staging entries
    /// shadow live entries; in committed mode (staging `None`), dispatches
    /// directly to live. Consumers cannot tell from the return value which
    /// side a hit came from — the staging-vs-live distinction is hidden by
    /// construction (per Decision 44 opacity intent + Principle 18).
    pub fn lookup(&self, name: &Symbol) -> Option<&'a Binding<C>> {
        self.staging
            .and_then(|s| s.get(name.as_ref()))
            .or_else(|| self.live.get(name.as_ref()))
    }

    /// Return the candidate union for one spelling to the types-owned resolver.
    ///
    /// Staging and live candidates are deduplicated by canonical source;
    /// staging owns the same-source exposure when both views contain it, and
    /// result order is deterministic for diagnostics.
    pub(crate) fn name_candidates(&self, name: &Symbol) -> Vec<NameCandidate> {
        let mut candidates = self.live.name_candidates(name);
        if let Some(staging) = self.staging {
            for candidate in staging.name_candidates(name) {
                if let Some(existing) = candidates
                    .iter_mut()
                    .find(|existing| existing.source == candidate.source)
                {
                    *existing = candidate;
                } else {
                    candidates.push(candidate);
                }
            }
        }
        candidates.sort_by(|left, right| {
            (&left.source.module, &left.source.symbol)
                .cmp(&(&right.source.module, &right.source.symbol))
        });
        candidates
    }

    /// Iterate the union, staging-first; live entries shadowed by staging keys
    /// are skipped (i.e., iteration produces each key exactly once). Order is
    /// iteration order of the underlying maps; not stable across runs.
    pub fn iter(&self) -> Box<dyn Iterator<Item = (&'a Symbol, &'a Binding<C>)> + 'a> {
        match self.staging {
            Some(staging) => {
                // Live entries not shadowed by staging follow staging entries.
                let staging_iter = staging.all_symbols();
                // Build a set of staging keys so we can filter live.
                let staging_keys: std::collections::HashSet<Symbol> =
                    staging.all_symbols().map(|(key, _)| key.clone()).collect();
                let live_iter = self
                    .live
                    .all_symbols()
                    .filter(move |(k, _)| !staging_keys.contains(*k));
                Box::new(staging_iter.chain(live_iter))
            }
            None => Box::new(self.live.all_symbols()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Visibility;
    use crate::newtype::{FQSymbol, ModuleFullPath};

    fn empty_table(name: &str) -> SymbolTable<(), ()> {
        SymbolTable::<(), ()>::new_with_params(ModuleFullPath::from(name))
    }

    #[test]
    fn view_single_dispatches_to_live() {
        let live = empty_table("m");
        let view: View<'_, (), ()> = View::single(&live);
        assert!(view.lookup(&Symbol::from("absent")).is_none());
        let count = view.iter().count();
        assert_eq!(count, 0);
    }

    #[test]
    fn view_union_staging_shadows_live() {
        let live = empty_table("m");
        let staging = empty_table("m");
        let view: View<'_, (), ()> = View::union(&staging, &live);
        assert!(view.lookup(&Symbol::from("absent")).is_none());
        assert_eq!(view.iter().count(), 0);
    }

    #[test]
    fn view_unions_name_candidates_without_source_duplicates() {
        let mut live = empty_table("consumer");
        let mut staging = empty_table("consumer");
        let name = Symbol::from("show");
        let shared = FQSymbol {
            module: ModuleFullPath::from("traits"),
            symbol: crate::member_key("Display", "show"),
        };
        live.expose_candidate(name.clone(), shared.clone(), Visibility::Private)
            .unwrap();
        staging
            .expose_candidate(name.clone(), shared.clone(), Visibility::Public)
            .unwrap();
        staging
            .expose_candidate(
                name.clone(),
                FQSymbol {
                    module: ModuleFullPath::from("render"),
                    symbol: crate::member_key("Render", "show"),
                },
                Visibility::Private,
            )
            .unwrap();

        let candidates = View::union(&staging, &live).name_candidates(&name);
        assert_eq!(candidates.len(), 2);
        assert_eq!(candidates[1].source, shared);
        assert_eq!(candidates[1].visibility, Visibility::Public);
    }
}
