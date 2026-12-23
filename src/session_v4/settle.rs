//! The settle after a load and the one unload operation
//! (`design/int/s127-module-load-drive.md` §2.3, §2.6).
//!
//! A load reaches an ancestor without a wait (row SM-1), so an ancestor's
//! failure is found by settling: waiting until no load is in flight and
//! reading which modules newly stand `Failed`. The route decides what follows.

use std::collections::{BTreeSet, HashSet};

use cranelisp_types::{CranelispError, ErrorLocation, ModuleFullPath};

use super::CompilerSession;
use crate::eval::FailedLoad;
use crate::scheduler::ResetModule;

/// Edge 5's chained diagnostic for a load refused by `failed`'s own failure:
/// names the failed module and carries its error, whose position is stated
/// once, by the location (spec §8.5.4; repl §5.5).
pub(crate) fn chained_failure(failed: &ModuleFullPath, error: &CranelispError) -> CranelispError {
    CranelispError::ModuleError {
        message: format!(
            "module '{failed}' failed: {}",
            crate::scheduler::wrapped_message(error)
        ),
        location: error.location().clone(),
    }
}

/// The failure that refused the settled load: the first reset module that no
/// dependency refused, which is where the failure began.
fn root_failure(reset: &[ResetModule]) -> Option<CranelispError> {
    let root = reset
        .iter()
        .find(|module| module.refusing_dependency.is_none() && module.error.is_some())
        .or_else(|| reset.iter().find(|module| module.error.is_some()))?;
    root.error
        .as_ref()
        .map(|error| chained_failure(&root.module, error))
}

/// The modules among `newly`, those a failed reload of `attempted` newly
/// left `Failed`, that `attempted` does not reach over the attempt's recorded
/// dependency edges: its ancestor failures (`design/int/s127-module-load-drive.md`
/// §2.3, *The save route*). A pure step over `edges`, so the split does not
/// depend on the order the loads finished in.
pub(crate) fn ancestor_failures(
    attempted: &ModuleFullPath,
    newly: &BTreeSet<ModuleFullPath>,
    edges: impl Fn(&ModuleFullPath) -> BTreeSet<ModuleFullPath>,
) -> BTreeSet<ModuleFullPath> {
    let mut reached = BTreeSet::from([attempted.clone()]);
    let mut walk = vec![attempted.clone()];
    while let Some(module) = walk.pop() {
        for edge in edges(&module) {
            if reached.insert(edge.clone()) {
                walk.push(edge);
            }
        }
    }
    newly.difference(&reached).cloned().collect()
}

/// The ancestor that refuses `module` at the drive's step 5, if one does
/// (`design/int/s127-module-load-drive.md` §2.1), as a pure step over each
/// prefix's source and table: the first prefix, shortest first, with no
/// source, or with a table that does not declare the next segment. A prefix
/// with a source and no table failed or is not loaded; its standing decides
/// nothing here, so the walk stops and the cause stays failed source.
pub(crate) fn undeclared_ancestor(
    module: &ModuleFullPath,
    source_of: impl Fn(&ModuleFullPath) -> Result<(), std::path::PathBuf>,
    declares: impl Fn(&ModuleFullPath, &str) -> Option<bool>,
) -> Option<super::types::UndeclaredAncestor> {
    use super::types::UndeclaredAncestor;
    for (ancestor, segment) in crate::process_form::ancestor_steps(module) {
        if let Err(expected) = source_of(&ancestor) {
            return Some(UndeclaredAncestor::NoSource {
                ancestor,
                segment: segment.to_string(),
                expected,
            });
        }
        match declares(&ancestor, segment) {
            Some(true) => {}
            Some(false) => {
                return Some(UndeclaredAncestor::NotDeclaring {
                    ancestor,
                    segment: segment.to_string(),
                });
            }
            None => return None,
        }
    }
    None
}

/// The modules `now` holds that `before` did not, deepest first, so no child
/// outlives its parent's table.
pub(crate) fn registered_since(
    before: &HashSet<ModuleFullPath>,
    now: impl IntoIterator<Item = ModuleFullPath>,
) -> Vec<ModuleFullPath> {
    let mut since: Vec<ModuleFullPath> = now
        .into_iter()
        .filter(|module| !before.contains(module))
        .collect();
    deepest_first(&mut since);
    since
}

/// The modules `shared` holds now: a table, or a watched file whose failed
/// load purged the table.
pub(crate) fn loaded_snapshot(shared: &super::SharedState) -> HashSet<ModuleFullPath> {
    let mut loaded: HashSet<ModuleFullPath> = shared
        .symbol_tables
        .iter()
        .map(|entry| entry.key().clone())
        .collect();
    loaded.extend(
        shared
            .file_to_module
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .values()
            .cloned(),
    );
    loaded
}

fn deepest_first(modules: &mut [ModuleFullPath]) {
    modules.sort_by(|left, right| {
        let depth = |m: &ModuleFullPath| m.as_ref().matches('.').count();
        depth(right)
            .cmp(&depth(left))
            .then_with(|| left.as_ref().cmp(right.as_ref()))
    });
}

impl CompilerSession {
    /// Unload each module registered since `loaded_before` that lies in the
    /// subtree of a module standing failed, so no child keeps a table under
    /// a parent whose table was purged.
    pub(crate) fn unload_failed_subtrees(
        &mut self,
        loaded_before: &std::collections::HashSet<ModuleFullPath>,
    ) -> Result<(), CranelispError> {
        let failed: Vec<ModuleFullPath> = self.failed_modules.keys().cloned().collect();
        let in_failed_subtree: Vec<ModuleFullPath> =
            registered_since(loaded_before, self.loaded_modules())
                .into_iter()
                .filter(|loaded| {
                    failed
                        .iter()
                        .any(|parent| loaded != parent && loaded.is_in_subtree_of(parent))
                })
                .collect();
        self.unload_modules(in_failed_subtree)
    }

    /// The modules the session holds now: a table, or a watched file whose
    /// failed load purged the table.
    pub(crate) fn loaded_modules(&self) -> HashSet<ModuleFullPath> {
        loaded_snapshot(&self.shared)
    }

    /// The settle (§2.3): wait until no load is in flight, then refuse when a
    /// module outside `held` newly stands `Failed`. The refusal resets those
    /// modules and purges each never-compiled table, as a failed load's
    /// record does; the caller records or discards them.
    pub(crate) fn settle_loads(&self, held: &BTreeSet<ModuleFullPath>) -> Result<(), FailedLoad> {
        self.shared.scheduler.wait_no_load_in_flight();
        // No compile is in flight and this thread holds no guard: the
        // deferred impl-shell rollbacks take their tables here (row SH-1).
        crate::worker::drain_pending_rollbacks(&self.shared);
        if self.shared.scheduler.failed_modules().is_subset(held) {
            return Ok(());
        }
        let (reset, dropped) = self.reset_failed(held, None);
        let error = root_failure(&reset).unwrap_or_else(|| CranelispError::ModuleError {
            message: "a module this input loaded failed".to_string(),
            location: ErrorLocation::from_span(cranelisp_types::Span::SYNTHETIC),
        });
        let error = dropped.err().unwrap_or(error);
        Err(FailedLoad { error, reset })
    }

    /// The one unload operation (§2.6): remove each of `modules` from the
    /// session, deepest first. Each is settled, its generation displaced so its
    /// compiled owners go to the retention pool and its names stop resolving,
    /// and then its table, scheduler entry, failed-set and held membership,
    /// failure dependencies, watcher mapping and recorded source state are
    /// removed.
    pub(crate) fn unload_modules(
        &mut self,
        modules: impl IntoIterator<Item = ModuleFullPath>,
    ) -> Result<(), CranelispError> {
        let mut modules: Vec<ModuleFullPath> = modules.into_iter().collect();
        deepest_first(&mut modules);
        for module in modules.iter().cloned() {
            self.shared.scheduler.wait_module_typecheck_settled(&module);
            self.drop_table(&module)?;
            self.shared.scheduler.forget_module(&module);
            self.shared.typecheck_products.remove(&module);
            self.failed_modules.remove(&module);
            self.ancestor_held.failures.remove(&module);
            self.ancestor_held.refused.remove(&module);
            self.failure_dependencies.remove(&module);
            self.reload_references.remove(&module);
            self.unsaved_texts.remove(&module);
            let mut file_to_module = self
                .shared
                .file_to_module
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let files: Vec<std::path::PathBuf> = file_to_module
                .iter()
                .filter(|(_, mapped)| **mapped == module)
                .map(|(file, _)| file.clone())
                .collect();
            for file in files {
                file_to_module.remove(&file);
                self.shared
                    .recorded_sources
                    .remove(&crate::watch::source_key(&file));
            }
        }
        unloaded_without_scheduler_entry(&self.shared.scheduler, &modules)
    }

    /// Drop `module`'s table, if it has one: its generation is displaced, so
    /// its compiled owners go to the retention pool and its names stop
    /// resolving. Its scheduler entry, failure record and watch stay.
    /// The table leaves the map in one step, so no concurrent reader, such
    /// as an object pass, ever sees an empty generation of a module still
    /// registered (ACT-1127).
    pub(crate) fn drop_table(&mut self, module: &ModuleFullPath) -> Result<(), CranelispError> {
        // Opened before the table goes, so a pass claimed earlier writes
        // nothing (`design/int/int.md` §7.7, step 2).
        let open = self.shared.scheduler.open_object_generation(module);
        if let Some(displaced) = self.remove_table(open) {
            self.retire_dropped_table(module, &displaced);
            self.reset_module_session_state(module, &displaced)?;
        }
        Ok(())
    }

    /// Remove the module `open` names from the session tables in one step.
    /// The token proves its generation was opened first; nothing closes it,
    /// since the module leaves the session.
    fn remove_table(
        &self,
        open: crate::scheduler::OpenGeneration,
    ) -> Option<crate::code::SessionSymbolTable> {
        debug_assert!(
            self.shared.scheduler.holds(&open),
            "a table removed under a closed generation"
        );
        self.shared
            .symbol_tables
            .remove(open.module())
            .map(|(_, table)| table)
    }

    /// A refused code turn's discard (§2.3): unload every module registered
    /// since `before`, the turn's last passing settle, so the session holds
    /// nothing the refused input created.
    pub(crate) fn discard_turn_loads(&mut self, before: &HashSet<ModuleFullPath>) {
        let since = registered_since(before, self.loaded_modules());
        if let Err(error) = self.unload_modules(since) {
            crate::observability::record_module_event(
                crate::observability::SchedulerTraceTag::ClearModuleState,
                &format!("discard failed: {error}"),
            );
        }
    }
}

#[cfg(test)]
mod tests;

/// The unload's executing check (`tests/plan/s127-evidence-delta.md` §19.12;
/// load drive §2.3's falsifier): no unloaded module keeps a scheduler entry,
/// which a later load would wait on as a stale generation.
fn unloaded_without_scheduler_entry(
    scheduler: &crate::scheduler::CompileScheduler,
    modules: &[ModuleFullPath],
) -> Result<(), CranelispError> {
    match modules
        .iter()
        .find(|module| scheduler.is_registered(module))
    {
        None => Ok(()),
        Some(kept) => Err(CranelispError::ModuleError {
            message: format!("internal: unloaded module '{kept}' kept its scheduler entry"),
            location: ErrorLocation::from_span(cranelisp_types::Span::SYNTHETIC),
        }),
    }
}

#[cfg(test)]
mod unload_check_tests {
    use super::*;

    // tests/plan/s127-evidence-delta.md §19.12 — the unload's check fires on
    // a module that keeps its scheduler entry, and is silent once it is
    // forgotten.
    #[test]
    fn the_unload_check_detects_a_kept_scheduler_entry() {
        let root = tempfile::tempdir().unwrap();
        let mut s = CompilerSession::new(
            crate::session_v4::SessionSettings {
                no_color: true,
                no_cache: true,
                codegen_behaviour: crate::session_v4::CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 0,
                run_mode: crate::session_v4::RunMode::Repl,
            },
            root.path().to_path_buf(),
            "user",
        )
        .expect("test session bootstrap");
        let module = ModuleFullPath::from("kept");
        s.shared.scheduler.register_module_continuation(
            module.clone(),
            crate::scheduler::SourceContinuation::source(Vec::new()),
            false,
        );
        let kept =
            unloaded_without_scheduler_entry(&s.shared.scheduler, std::slice::from_ref(&module));
        assert!(kept.is_err_and(|error| error.to_string().contains("'kept'")));
        s.shared.scheduler.forget_module(&module);
        assert!(unloaded_without_scheduler_entry(&s.shared.scheduler, &[module]).is_ok());
        s.shutdown();
    }
}
