// session_v4::lifecycle — the session lifecycle impl (S87 §2.1).
//
// `impl CompilerSession` — construct (`new`), accessors, module registration,
// watcher reload, link, shutdown/Drop — plus `populate_ring0_got_slots` (a
// `new`-helper). This is the residual responsibility set `src/AGENTS.md
// §"Session/REPL module decomposition"` names for the session: one coherent
// concern (the session's own lifetime + the module-graph operations it owns)
// and the bulk of the file. The `CompilerSession`/`SharedState` struct
// definitions live in the parent (`session_v4.rs`); this is a sibling module
// carrying additional `impl CompilerSession` blocks (the same proven pattern as
// `eval.rs`/`repl.rs`). Moved verbatim from `session_v4.rs` (S87 §2.1), with
// `new` decomposed into phase-helpers (S87 §3.2).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU32};
use std::sync::{Arc, Mutex};

use cranelisp_types::{
    CranelispError, Decl, ErrorLocation, FQSymbol, Life, ModuleFullPath, Realization, Sexp, Span,
    Symbol, Type, Warning,
};

use cranelisp_typecheck::CheckState;

use crate::code::{Code, SessionSymbolTable};
use crate::scheduler::{CompileScheduler, LoadClaimAnswer, LoadRoute, OpenGeneration};
use crate::source_text::{ReadSource, SourceText};

use super::{
    Asked, CompilerSession, FailedModule, FailureCause, HeldText, SessionSettings, SharedState,
    StartupRecovery, SymbolCategory, SymbolInfo, TestRunnerState, UndeclaredAncestor,
    dedup_platform_names_preserving_order, file_display_name, nice_worker_loop,
    resolve_priority_worker_count,
};

/// One read of the entry module's `main` entry (`read_main_entry`): the
/// callable address, the declared result type, and the code lifetime owner.
///
/// These three travel together deliberately — the result owner's release
/// target must be paired with the retention owner of the code that produced
/// the result (`design/int/result-owner.md` §3.2 step 3), and the result type
/// must come from the same read that produced the pointer (§4.3), not from a
/// second lookup that could fall back.
struct MainEntryRead {
    code_ptr: *const u8,
    result_type: Type,
    code_owner: Option<Code>,
    /// `main`'s `codegen_view` body type — the release key backend itself
    /// computed its result root from (`design/int/result-owner.md` §4.3).
    codegen_result_ty: Option<cranelisp_types::ConcreteType>,
}

/// Pillar-3 (S91): bounded grace period at shutdown for the in-flight
/// importable-symbol burn-down to drain (best-effort, never a correctness
/// gate). Keeps shutdown prompt for a large reachable set.
const SHUTDOWN_INDEX_SETTLE_TIMEOUT: std::time::Duration = std::time::Duration::from_secs(3);

/// Poll interval while waiting on the shutdown burn-down settle.
const SHUTDOWN_INDEX_SETTLE_POLL: std::time::Duration = std::time::Duration::from_millis(5);

/// Refuse an entry whose name no source module may have (spec §8.1.2), with
/// or without its file, before the session makes anything.
fn refuse_reserved_entry(
    entry: &ModuleFullPath,
    project_root: &Path,
    lib_dirs: &[PathBuf],
) -> Result<(), CranelispError> {
    if crate::pipeline::may_name_source_module(entry) {
        return Ok(());
    }
    let (message, file) = match crate::pipeline::refused_module_file(entry, project_root, lib_dirs)
    {
        Some(file) => (crate::pipeline::refused_module_message(entry, &file), file),
        None => (
            crate::pipeline::refused_entry_message(entry),
            crate::pipeline::project_root_candidate(entry, project_root),
        ),
    };
    Err(CranelispError::ModuleError {
        message,
        location: ErrorLocation::from_span_file(Span::SYNTHETIC, Some(file)),
    })
}

/// What a regeneration did with the module's backing file.
#[derive(Debug, Clone, PartialEq, Eq)]
enum BackingWrite {
    Written,
    /// The table holds nothing a file would.
    NothingToSave,
    /// The file keeps its text and the session's is not in it, for this reason.
    Failed(String),
}

/// Why a backing file may not be overwritten: it holds text the session has
/// not taken ([`CompilerSession::unseen_save`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum UnseenSave {
    /// The session recorded no state for it.
    Unrecorded,
    /// Its state is not the one the session recorded.
    Changed,
}

impl CompilerSession {
    /// Create a new compiler session (pipeline-v4.md §5).
    ///
    /// Spawns `priority_workers` persistent priority worker threads and
    /// `nice_workers` persistent nice worker threads. Workers park on the
    /// scheduler's condvars and process work for the session lifetime;
    /// `shutdown()` (called from `Drop`) joins them all. Sprint 57 Wave 4
    /// G9 per `design/int/persistent-workers.md` §4.1.
    ///
    /// The effective priority worker count is derived from
    /// `settings.priority_workers`: values of 0 are interpreted as
    /// "auto-detect" (`available_parallelism()-1`, clamped to `[1, 8]`);
    /// explicit values are clamped to `[1, 8]`. Tests pass
    /// `priority_workers: 1` for determinism. Synthetic seed lifecycle
    /// refusals are returned as located bootstrap errors before workers spawn.
    pub fn new(
        settings: SessionSettings,
        project_root: PathBuf,
        entry_module_name: &str,
    ) -> Result<CompilerSession, CranelispError> {
        // S78 §1: the ENTRY module is an ordinary module. `"user"` is only its
        // default NAME (passed by `main.rs` when no CLI target is given); it is
        // NOT a privileged identity. The session seeds the REPL cursor /
        // check-state / test-runner state off this name (below), and lazily
        // creates the entry module's symbol table by its real name so any
        // pre-first-input REPL introspection (`/list`, `/imports` on an empty
        // session) finds a table. The real entry registration (`register_module`
        // → `register_entry_module`) is name-agnostic and runs later; this seed
        // is just the create-by-real-name table the cursor points at.
        let entry_module = ModuleFullPath::from(entry_module_name);

        // Lib dirs: stdlib location(s), NOT including project_root.
        // Project root is tier 2 in §8.11.2, searched separately.
        let lib_dirs = crate::session_setup::assemble_lib_dirs(&project_root);
        refuse_reserved_entry(&entry_module, &project_root, &lib_dirs)?;

        // Platform dirs: extra search locations from env var (§8.11.5).
        let platform_dirs = crate::session_setup::assemble_platform_dirs(&project_root);

        let object_cache = Self::build_object_cache(&settings, &project_root);

        // Priority-worker count: 0 = auto-detect, else explicit. Clamp to
        // [1, 8] per `persistent-workers.md` §5.1.
        let priority_workers = resolve_priority_worker_count(settings.priority_workers);
        let nice_workers = settings.nice_workers;

        // D1 ruling §4: capture the run-mode before `settings` is consumed
        // below; it is carried on `SharedState` as the explicit REPL-vs-batch
        // signal (introspection gating + layout-hash gate).
        let run_mode = settings.run_mode;

        let next_type_id = AtomicU32::new(0);

        // Symbol-table seeding (S87 §3.2 — extracted). The strict mount order
        // (entry table → primitives `into_concrete` mount → synthetic mount →
        // Ring-0 GOT-populate) is preserved inside the helper.
        let symbol_tables = Self::seed_session_symbol_tables(&entry_module, &next_type_id)?;

        let shared = Self::build_shared_state(
            project_root,
            lib_dirs,
            platform_dirs,
            object_cache,
            symbol_tables,
            next_type_id,
            run_mode,
            &entry_module,
        );

        // Arm the SIGUSR1 scheduler-state dump if CRANELISP_SCHED_DUMP_ON_SIGUSR1
        // is set (permanent in-tree lost-wakeup diagnostic; no-op otherwise).
        // Registers this session's scheduler so `kill -USR1 <pid>` on a hung
        // child prints which module is stranded + on what — see src/sched_dump.rs.
        crate::sched_dump::arm_if_enabled(&shared);

        let (priority_worker_handles, nice_worker_handles) =
            Self::spawn_worker_threads(&shared, priority_workers, nice_workers);

        Ok(CompilerSession {
            shared,
            failed_modules: BTreeMap::new(),
            turn_record: Default::default(),
            save_error: None,
            turn_notices: Vec::new(),
            typed_children: Default::default(),
            typed_failed_loads: Vec::new(),
            turn_text: Default::default(),
            saved_texts: Default::default(),
            unsaved_texts: HashMap::new(),
            held_texts: BTreeMap::new(),
            asked_files: BTreeMap::new(),
            files_settled: false,
            reload_references: HashMap::new(),
            failure_dependencies: HashMap::new(),
            ancestor_held: Default::default(),
            watcher: None,
            worker_pool: crate::worker_pool::WorkerPool::new(
                priority_worker_handles,
                nice_worker_handles,
                nice_workers,
            ),
            // S78 §1: the REPL cursor + carry-forward CheckState start at the
            // ENTRY module (its real name), not a hardcoded "user".
            current_repl_module: entry_module.clone(),
            repl_check_state: Mutex::new(Some(CheckState::new(entry_module.clone()))),
            repl_input_active: std::sync::Arc::new(AtomicBool::new(false)),
            warnings: Vec::new(),
            // Unconfigured outside the REPL; the REPL prologue calls
            // `enable_agent` before the startup banner.
            #[cfg(feature = "agent")]
            agent: None,
        })
    }

    /// Record the agent state for this REPL session: off when `enabled` is
    /// false (`--no-agent`), else the configured provider or dormant
    /// (`agent.md` §6.3–§6.4). Called once, from `main.rs`'s REPL arm.
    #[cfg(feature = "agent")]
    pub fn enable_agent(&mut self, enabled: bool, auto_accept: bool) {
        self.agent = Some(crate::agent::provider::build_agent_state_with(
            enabled,
            auto_accept,
        ));
    }

    /// Arm the Pillar-3 importable-symbol burn-down (S91, `agent.md §25.5`).
    /// REPL-only by construction (R17): `main.rs` calls this from the REPL arm
    /// ONLY. Enumerates the reachable set (lib-path ∪ project-root) onto the
    /// `IndexModule` worklist and wakes the nice workers, which drain it BEHIND
    /// object codegen (index warm-up in the slack). Idempotent. In
    /// `--run`/`--link`/`--release` this is never called, so the worklist is
    /// never enumerated and no index-driven `.meta` write ever fires
    /// (batch-mode-inert, R9).
    pub fn arm_importable_index(&self) {
        crate::session_v4::index_worker::arm_burndown(&self.shared);
    }

    /// One-shot poll for the `search index complete.` completion notice
    /// (spec §17.19.3, timing (b), S108). Returns `true` EXACTLY ONCE — when the
    /// Pillar-3 burn-down has completed AND a "indexing N modules…" not-ready
    /// note was shown this session (timing (b)). The `main.rs` REPL read loop
    /// polls this at the clean prompt boundary and, on `true`, prints the
    /// notice; the single-writer discipline (only the main/eval thread prints)
    /// and the note-shown gate keep every non-TTY golden byte-identical.
    pub fn take_search_index_completion_notice(&self) -> bool {
        self.shared.importable_indices.take_completion_notice()
    }

    /// `new` phase (S87 §3.2): build the on-disk `ObjectCache` facade.
    ///
    /// Sprint 67 Cluster B sub-fire 3: cache directory + state are folded into
    /// the `ObjectCache` facade. `Some(_)` when caching is enabled; `None`
    /// under `--no-cache`. The directory is created eagerly because the worker
    /// writes happen on the hot path.
    ///
    /// The session takes the project's cache directory only as its owner;
    /// otherwise it uses a private directory (`design/int/int.md` §7.7, *One
    /// cache owner per project directory*). The decision precedes the manifest
    /// read.
    fn build_object_cache(
        settings: &SessionSettings,
        project_root: &Path,
    ) -> std::sync::Arc<crate::cache::ObjectCache> {
        let directory = (!settings.no_cache)
            .then(|| crate::cache::CacheDirectory::open(&project_root.join(".cranelisp-cache")));
        std::sync::Arc::new(crate::cache::ObjectCache::for_session(directory))
    }

    /// `new` phase (S87 §3.2): construct + seed the session's per-module symbol
    /// tables.
    ///
    /// The mount ORDER is load-bearing and preserved exactly: (1) create the
    /// entry module's table by its REAL name; (2) `into_concrete`-mount the
    /// static `PRIMITIVES_TABLE`; (3) `mount_synthetic_modules`; (4)
    /// `populate_ring0_got_slots`. Fresh type vars for the polymorphic
    /// ADTs/primitive are allocated from `next_type_id`, advancing the
    /// high-water mark monotonically.
    fn seed_session_symbol_tables(
        entry_module: &ModuleFullPath,
        next_type_id: &AtomicU32,
    ) -> Result<dashmap::DashMap<ModuleFullPath, SessionSymbolTable>, CranelispError> {
        let symbol_tables: dashmap::DashMap<ModuleFullPath, SessionSymbolTable> =
            dashmap::DashMap::new();

        // S78 §1: create the entry module's table by its REAL name (never a
        // hardcoded "user" literal). Special forms mount at root "" and
        // synthetic modules mount in `mount_synthetic_modules` — neither needs
        // a pre-seeded entry table; this exists only so pre-first-input REPL
        // introspection has a table for the cursor's module.
        cranelisp_types::ensure_module_exists(&symbol_tables, entry_module);

        // S68 Wave 4 (Decision 0048): Arc-clone the statically-constructed
        // `PRIMITIVES_TABLE` into the session's symbol tables at
        // `ModuleFullPath::from("primitives")`. The session's primitives
        // module then *shares* the static `Arc<GotTable>` with every other
        // session in the process. `(*PRIMITIVES_TABLE).clone()` clones the
        // `SymbolTable<Code, ()>` by value; the inner `got: Arc<GotTable>`
        // field is an Arc-clone, so the underlying GotTable is shared with
        // the static. From this point on, primitives dispatch is functionally
        // equivalent to any other module via the standard cross-module
        // GOT-indirect call path.
        //
        // `mount_synthetic_modules` (next call) short-circuits the primitives-
        // module creation (its `if !contains_key` check finds the entry).
        // Subsequent `register_primitives` / `register_ring1_primitives` /
        // etc. `get_mut` the same module and *overwrite* the Symbol entries
        // by name — the typecheck-side metadata (scheme, docstring) reflects
        // the typecheck registry's view. The shared `Arc<GotTable>` carries
        // through unchanged because `register_primitives` mutates only the
        // session-local `next_got_slot` counter, allocating fresh slots that
        // `populate_ring0_got_slots` (called below) populates from the
        // static table's slot ↔ fn-ptr mapping. The dispatch invariant is
        // preserved: every primitive call lands on a GOT slot that holds
        // the static `extern "C" fn` ptr.
        // S76 (FIXME 0242-i): `PRIMITIVES_TABLE` is now `SymbolTable<(), ()>`;
        // concretise to the session `<Code, ()>` flavour via `into_concrete`
        // at the mount. The inner `got: Arc<GotTable>` is Arc-cloned, so the
        // session's primitives module shares the static GOT (slots already
        // populated with the Ring-0 shim addresses).
        symbol_tables.insert(
            ModuleFullPath::from("primitives"),
            (*cranelisp_primitives::PRIMITIVES_TABLE)
                .as_ref()
                .clone()
                .into_concrete::<Code, ()>(),
        );

        // S76 (FIXME 0242): the synthetic-module mount — int's reconstruction
        // of the deleted `cranelisp_typecheck::register_builtins` body. Seeds
        // special forms (root ""), intrinsic type names + Vec, the `macros`
        // module (Sexp/SList + sconcat), Option, IO (+ bind), Trace, and the
        // test infrastructure into the session tables. `primitives` is already
        // mounted above; this adds to it + the root "" + creates `macros`. It
        // does NOT touch the entry module (it is an ordinary module, seeded by
        // its real name above and registered name-agnostically later — S78 §1).
        // Fresh type vars for the polymorphic ADTs/primitive are allocated
        // from `next_type_id`, advancing the high-water mark monotonically.
        crate::bootstrap::mount_synthetic_modules(&symbol_tables, next_type_id)?;

        // Per FIXME 0174 + Decision 43: Ring 0 primitives (`add-i64`, `not`,
        // …) are now ordinary `ModuleEntry::Def` entries with `got_slot:
        // Some(_)`. Pair each name with its Rust shim address and write the
        // pointer into the primitives module's GOT slot so the standard
        // GOT-indirect dispatch path (and the mappable-path
        // `(let [f not] (f true))`) resolves correctly. Inline substitution
        // in backend remains a separate optimisation.
        populate_ring0_got_slots(&symbol_tables);

        Ok(symbol_tables)
    }

    /// `new` phase (S87 §3.2): assemble the `Arc<SharedState>` + patch the
    /// `test_runner_state.tc_modules` single-writer pointer.
    ///
    /// The single-writer-pre-spawn invariant is preserved: this builds the Arc
    /// and patches the `tc_modules` pointer (via the `set_tc_modules` setter)
    /// BEFORE `spawn_worker_threads` is called by `new` — so no concurrent
    /// reader exists when the write happens.
    #[allow(clippy::too_many_arguments)]
    fn build_shared_state(
        project_root: PathBuf,
        lib_dirs: Vec<PathBuf>,
        platform_dirs: Vec<PathBuf>,
        object_cache: std::sync::Arc<crate::cache::ObjectCache>,
        symbol_tables: dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
        next_type_id: AtomicU32,
        run_mode: super::RunMode,
        entry_module: &ModuleFullPath,
    ) -> Arc<SharedState> {
        // Sprint 66 Wave 3a-γ: build the session-wide TestRunnerState. The
        // `tc_modules` pointer is derived from the `symbol_tables` DashMap
        // owned by the Arc<SharedState> we're about to construct. Since
        // `SharedState` is held behind `Arc` for the session lifetime and
        // never moved, the pointer is stable. The `current_module` field is
        // a `Mutex` so `/mod` may update it without rebuilding the state.
        // S78 §1: seed off the ENTRY module name, not a hardcoded "user".
        // `tc_modules` is null until patched immediately after Arc construction
        // (via the `set_tc_modules` setter — S87 §2.2).
        let test_runner_state = Box::new(TestRunnerState::new(entry_module.clone()));

        let shared = Arc::new_cyclic(|this| SharedState {
            this: this.clone(),
            parked_shell_homes: Default::default(),
            scheduler: CompileScheduler::new(),
            project_root,
            lib_dirs: Mutex::new(lib_dirs),
            platform_dirs: Mutex::new(platform_dirs),
            cache: object_cache,
            promote_nice_workers: AtomicBool::new(false),
            file_to_module: Mutex::new(HashMap::new()),
            recorded_sources: dashmap::DashMap::new(),
            symbol_tables,
            next_type_id,
            module_aliases: cranelisp_types::ModuleAliases::default(),
            prelude_fallback: cranelisp_typecheck::PreludeFallback::default(),
            // FIXME 0604 §2.2: the declared-export closure map starts empty;
            // populated per session by the `install_exports` seam.
            declared_exports: crate::imports::DeclaredExports::default(),
            typecheck_products: dashmap::DashMap::new(),
            // Sprint 58 Wave 3b: kept_jits / kept_linkers dissolved per
            // Decision 35; Arc retention now lives on each Code::Jit /
            // Code::Linker on `ModuleEntry::Def.code`.
            kept_dlls: Mutex::new(Vec::new()),
            owed_platform_releases: Default::default(),
            platform_interfaces: Default::default(),
            // D1b: the introspection STORE is REPL-only — `Some(empty map)`
            // under `RunMode::Repl`, `None` in `--run`/`--link` (no allocation
            // in batch). Same `run_mode` carrier that gates population (D1 §4).
            introspection: run_mode
                .populates_introspection()
                .then(dashmap::DashMap::new),
            // Pillar-3 indices start empty + unarmed; the burn-down is armed at
            // REPL startup only (R17 — REPL-only by construction). In
            // `--run`/`--link`/`--release` the worklist is never enumerated.
            importable_indices: crate::session_v4::ImportableIndices::default(),
            retained_code: Mutex::new(Vec::new()),
            owed_trace_recompiles: Default::default(),
            fresh_jit_drop_glues: dashmap::DashMap::new(),
            run_mode,
            entry_module: entry_module.clone(),
            entered_forms: std::sync::atomic::AtomicU64::new(0),
            test_runner_state,
        });

        // Patch the `tc_modules` pointer inside `test_runner_state` to point
        // at `shared.symbol_tables`. Safe: `shared` is `Arc<SharedState>`,
        // never moved; the `symbol_tables` field has a stable address for
        // the session lifetime. The `Box<TestRunnerState>` itself sits inside
        // the `SharedState` struct, so a `&mut` through `Arc` would alias
        // shared state — instead we cast through a raw pointer to flip the
        // single `*const` field. This write happens exactly once, before any
        // worker thread is spawned (so before any reader observes the field).
        // SAFETY: single-writer, pre-spawn; no concurrent reader exists yet
        // (`spawn_worker_threads` runs strictly after this returns). The unsafe
        // raw-pointer write is encapsulated inside
        // `TestRunnerState::set_tc_modules` (S87 §2.2) — the field stays private
        // to `test_runner.rs`.
        unsafe {
            shared
                .test_runner_state
                .set_tc_modules(&shared.symbol_tables as *const _);
        }

        // Every table construction made but the entry's, which its load will
        // claim, is ready and no typecheck will make it so
        // (`design/int/s130-src-defects.md` §20.2): the importable seeds, and
        // the root, which holds the special forms. No worker runs yet, so none
        // reads them before the record.
        let seeded: Vec<ModuleFullPath> = shared
            .symbol_tables
            .iter()
            .map(|table| table.key().clone())
            .filter(|module| *module != shared.entry_module)
            .collect();
        for module in seeded {
            shared.scheduler.install_ready(&module, || {});
        }

        shared
    }

    /// `new` phase (S87 §3.2): spawn the persistent priority + nice worker
    /// threads.
    ///
    /// MUST run AFTER `build_shared_state` (so the `tc_modules` single-writer
    /// patch has completed before any worker observes the field — the
    /// single-writer-pre-spawn invariant). Returns the join handles for the
    /// `WorkerPool`.
    #[allow(clippy::type_complexity)]
    fn spawn_worker_threads(
        shared: &Arc<SharedState>,
        priority_workers: usize,
        nice_workers: usize,
    ) -> (
        Vec<std::thread::JoinHandle<()>>,
        Vec<std::thread::JoinHandle<()>>,
    ) {
        // Spawn persistent priority worker threads (Sprint 57 Wave 4 G9).
        // Workers park on `scheduler.priority_work_available` and process
        // modules until shutdown. Joined in `shutdown()` / `Drop`.
        let mut priority_worker_handles = Vec::with_capacity(priority_workers);
        for i in 0..priority_workers {
            let worker_shared = Arc::clone(shared);
            let handle = super::types::compile_thread(format!("priority-worker-{}", i))
                .spawn(move || {
                    crate::worker::priority_worker_loop_shared(&worker_shared);
                })
                .expect("failed to spawn priority worker thread");
            priority_worker_handles.push(handle);
        }

        // Spawn persistent nice worker threads for object codegen (.o files).
        // Workers park on scheduler condvar and wake when modules reach
        // TypecheckDone. They run for the session lifetime and are joined
        // in shutdown().
        let mut nice_worker_handles = Vec::with_capacity(nice_workers);
        for i in 0..nice_workers {
            let worker_shared = Arc::clone(shared);
            let handle = super::types::compile_thread(format!("nice-worker-{}", i))
                .spawn(move || {
                    nice_worker_loop(&worker_shared);
                })
                .expect("failed to spawn nice worker thread");
            nice_worker_handles.push(handle);
        }

        (priority_worker_handles, nice_worker_handles)
    }

    /// Convenience accessor: project root.
    pub fn project_root(&self) -> &Path {
        &self.shared.project_root
    }

    /// Convenience accessor: lib search directories (snapshot clone).
    pub fn lib_dirs(&self) -> Vec<PathBuf> {
        self.shared
            .lib_dirs
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone()
    }

    /// Convenience accessor: platform DLL search directories (snapshot clone).
    pub fn platform_dirs(&self) -> Vec<PathBuf> {
        self.shared
            .platform_dirs
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone()
    }

    /// Update the lib directory set. Sprint 57 Wave 4 G9: tests and the
    /// CLI call this after `new()` to override defaults; workers take a
    /// fresh clone for each file-resolution call, so the change is
    /// observed by subsequent typechecks.
    pub fn set_lib_dirs(&mut self, dirs: Vec<PathBuf>) {
        *self
            .shared
            .lib_dirs
            .lock()
            .unwrap_or_else(|e| e.into_inner()) = dirs;
    }

    /// Update the platform search directory set. Same semantics as
    /// `set_lib_dirs`.
    pub fn set_platform_dirs(&mut self, dirs: Vec<PathBuf>) {
        *self
            .shared
            .platform_dirs
            .lock()
            .unwrap_or_else(|e| e.into_inner()) = dirs;
    }

    /// Append a single platform search directory to the current set.
    /// Convenience wrapper around `set_platform_dirs` for tests/CLI.
    pub fn push_platform_dir(&mut self, dir: PathBuf) {
        let mut guard = self
            .shared
            .platform_dirs
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        guard.push(dir);
    }

    // -- Convenience accessors for shared TC state --

    // `tc_env` deleted (W-Absorb): all former callers switched to the
    // types-crate `ensure_module_exists` free fn; no remaining use for a
    // session-built `TypeCheckEnv`.

    /// Get the current module path (REPL carry-forward).
    ///
    /// Sprint 67 Cluster B sub-fire 2d: reads the CompilerSession-owned
    /// `current_repl_module` field (PIF-relocated from
    /// `SharedState.current_module` per facade L222 — REPL is single-threaded
    /// against this state).
    pub(crate) fn current_module_path(&self) -> ModuleFullPath {
        self.current_repl_module.clone()
    }

    /// Reset what a failed load left: the one operation every failed load
    /// runs (`design/int/repl-lifecycle.md` §1.3.1, A failed load's record,
    /// steps 1 and 4). Of the modules standing `Failed` outside `held`, it
    /// drops the table of each that never reached a terminal typecheck, other
    /// than `kept`'s, and resets the session state keyed by the module from
    /// that table as the rebuild prologue does, so no alias, export or
    /// introspection record outlives it. It then resets exactly those
    /// modules in the scheduler and returns their records. `kept`'s record is
    /// returned too, and it stays registered `Failed` until the caller
    /// rebuilds it.
    ///
    /// The table goes before the registration, so no table stands for an
    /// untracked module: in between, a reader finds no table and is refused
    /// by the standing failure (`design/int/s130-src-defects.md` §20.6). A
    /// table that cannot be reset cleanly does not stop the others; the first
    /// such error is returned beside the records.
    ///
    /// A failed load writes import bindings into the live table before its
    /// body fails, so a kept never-compiled table reads as loaded to the
    /// `import` fast path and to qualified resolution (I1, 0571.2; ACT-1013).
    /// A module that once compiled keeps its table: a cascade victim's
    /// definitions are valid (0571.3).
    pub(crate) fn reset_failed(
        &self,
        held: &BTreeSet<ModuleFullPath>,
        kept: Option<&ModuleFullPath>,
    ) -> (
        Vec<crate::scheduler::ResetModule>,
        Result<(), CranelispError>,
    ) {
        let scheduler = &self.shared.scheduler;
        let failed: BTreeSet<ModuleFullPath> = scheduler
            .failed_modules()
            .difference(held)
            .cloned()
            .collect();
        let mut dropped = Ok(());
        for module in &failed {
            if kept == Some(module) || scheduler.has_loaded(module) {
                continue;
            }
            if let Some((module, table)) = self.shared.symbol_tables.remove(module) {
                dropped = dropped.and(self.reset_module_session_state(&module, &table));
            }
            #[cfg(test)]
            super::nice_worker::hooks::reach(
                &super::nice_worker::hooks::RESET_TABLE_DROPPED,
                module,
            );
        }
        (scheduler.reset_failed(&failed, kept), dropped)
    }

    /// Set the current module path (REPL carry-forward).
    ///
    /// Sprint 67 Cluster B sub-fire 2d: writes the CompilerSession-owned
    /// `current_repl_module` field and mirrors the change into the
    /// session-stable `test_runner_state.current_module` (still on
    /// `SharedState` because the JIT-emitted test intrinsics dereference
    /// it via a raw pointer that must outlive the session). Also resets
    /// `shared.repl_check_state` to a fresh `CheckState` for the new
    /// module — REPL carry-forward state (subst, env, overloads) is lost
    /// on module switch, matching the prior behaviour.
    pub(crate) fn set_current_module(&mut self, path: ModuleFullPath) {
        self.current_repl_module = path.clone();
        // Sprint 66 Wave 3a-γ: keep the test-runner state's `current_module`
        // in sync so `discover-tests` (with empty module arg) targets the
        // active REPL namespace after a `/mod` switch. The
        // `test_runner_state` lives behind the `Arc<SharedState>` so the
        // JIT-emitted intrinsics may dereference a stable pointer; only
        // the inner `Mutex<ModuleFullPath>` needs updating here.
        *self
            .shared
            .test_runner_state
            .current_module
            .lock()
            .unwrap_or_else(|e| e.into_inner()) = path.clone();
        // Create a new CheckState for the new module.
        *self
            .repl_check_state
            .lock()
            .unwrap_or_else(|e| e.into_inner()) = Some(CheckState::new(path));
    }

    /// Get a read guard for the current module's symbol table.
    pub(crate) fn current_symbol_table(
        &self,
    ) -> dashmap::mapref::one::Ref<'_, ModuleFullPath, SessionSymbolTable> {
        let module = self.current_module_path();
        self.shared.symbol_tables.get(&module).unwrap_or_else(|| {
            unreachable!("invariant: current_module always exists in symbol_tables")
        })
    }

    /// Get a read guard for any module's symbol table.
    pub(crate) fn module_table(
        &self,
        path: &ModuleFullPath,
    ) -> Option<dashmap::mapref::one::Ref<'_, ModuleFullPath, SessionSymbolTable>> {
        self.shared.symbol_tables.get(path)
    }

    /// The source file the session has mapped to `module`, if any (the
    /// watcher's `file_to_module` reverse map).
    pub(crate) fn find_module_source(&self, module: &ModuleFullPath) -> Option<std::path::PathBuf> {
        let guard = self
            .shared
            .file_to_module
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        guard.iter().find_map(|(file, mp)| {
            if mp == module {
                Some(file.clone())
            } else {
                None
            }
        })
    }

    /// Initialize the file watcher for REPL mode (repl/spec.md §14).
    ///
    /// Creates an OS-level file watcher and registers all currently known
    /// module source files. Call once after `wait_inmem_complete()` so
    /// that `file_to_module` is populated.
    pub fn init_watcher(&mut self) {
        let mut fw = match crate::watch::FileWatcher::new() {
            Some(fw) => fw,
            None => return,
        };

        // Register all source files already loaded (prelude + its deps).
        let file_to_mod = self
            .shared
            .file_to_module
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        for path in file_to_mod.keys() {
            fw.watch_file(path);
        }
        drop(file_to_mod);

        self.watcher = Some(fw);
    }

    // -----------------------------------------------------------------------
    // Sprint 67 W3 — Facade-prescribed introspection accessors
    // (FIXME 0176 partial close; `design/int/int.md` §4.3)
    //
    // Pure read-side projections over `shared.symbol_tables` + `shared.introspection`.
    // No `&mut self` required for reads; the two mutating REPL-state methods
    // (`set_current_repl_module`, `set_repl_input_active`) write to
    // `CompilerSession`-side state per the SharedState alignment plan.
    //
    // Today these forward to the existing slash-command handler internals
    // (`handle_source`, `get_introspection`, etc.); subsequent /dev (int) fires
    // will pivot the slash-command handlers to call these new accessors first
    // so the accessors become the canonical entry points.
    // -----------------------------------------------------------------------

    /// REPL `/source` — original source text of a symbol, or `None` if the
    /// symbol has no introspection record (production batch mode) or no
    /// captured source. Reads `shared.introspection[fq]`.
    pub fn symbol_source(&self, fq: &FQSymbol) -> Option<String> {
        self.shared
            .introspection
            .as_ref()
            .and_then(|m| m.get(fq))
            .and_then(|intr| intr.source.clone())
    }

    /// REPL `/sexp` — parsed s-expression of a symbol's defining form, or
    /// `None`. Reads `shared.introspection[fq]`.
    pub fn symbol_sexp(&self, fq: &FQSymbol) -> Option<Sexp> {
        self.shared
            .introspection
            .as_ref()
            .and_then(|m| m.get(fq))
            .and_then(|intr| intr.sexp.clone())
    }

    /// REPL `/clif` — the CLIF of the code `fq` currently runs, one
    /// `function` per compiled body, or `None` when the owner-code read does
    /// not answer current (`design/int/int.md` §4.3.2).
    pub fn symbol_clif(&self, fq: &FQSymbol) -> Option<String> {
        match crate::code_facts::read_owner_code(&self.shared, fq) {
            crate::code_facts::OwnerCode::Current(pieces) => crate::code_facts::clif_text(&pieces),
            _ => None,
        }
    }
}

/// The number of persisted definitions `source` holds, for the startup restore
/// notice (`repl/spec/15-session-persistence.md` §15.2.2). The notice is
/// emitted only when the entry compiled, so every definition of the file was
/// restored. `None` (no notice) for an empty file or one with no definition.
fn restored_definition_count(source: &str) -> Option<usize> {
    let forms = cranelisp_frontend::parse(source).ok()?;
    let count = forms
        .iter()
        .filter(|f| is_persisted_definition_form(f))
        .count();
    (count > 0).then_some(count)
}

/// Is `form` a top-level definition form (§15.7 persisted forms), one the
/// restore notice counts? Imports, exports, `mod`, `platform` and expressions
/// are not.
fn is_persisted_definition_form(form: &cranelisp_types::Sexp) -> bool {
    let cranelisp_types::Sexp::List(children, _) = form else {
        return false;
    };
    let Some(cranelisp_types::Sexp::Symbol(head, _, _)) = children.first() else {
        return false;
    };
    matches!(
        head.as_str(),
        "defn"
            | "defn-"
            | "def"
            | "def-"
            | "const"
            | "const-"
            | "deftype"
            | "deftrait"
            | "defmacro"
            | "defmacro-"
            | "impl"
    )
}

impl CompilerSession {
    /// REPL `/list` — user-defined symbols in the current REPL module (excludes
    /// imports + special forms). Returns a `Vec<SymbolInfo>` per facade
    /// §"Introspection records".
    pub fn list_user_definitions(&self) -> Vec<SymbolInfo> {
        let current = self.current_module_path();
        let mut out = Vec::new();
        if let Some(table) = self.shared.symbol_tables.get(&current) {
            for (name, entry) in table.all_symbols() {
                // Skip internal compiler artifacts — `$`-mangled overload/mono
                // names and the synthetic `(expression)` top-level-expression wrapper
                // are not user definitions (repl/spec.md §3.3; shared predicate
                // with `handle_list` / `/exports` / the harvest).
                if crate::worker::is_internal_listing_entry(name.as_ref(), entry) {
                    continue;
                }
                // Bucketing is the shared `classify_listing_entry` classifier
                // (FIXME 0440); `/list`'s structured surface skips special forms
                // + imports — those are surfaced by `/imports` separately. The
                // scheme/docstring facets are pulled per-entry below.
                let category = match crate::worker::classify_listing_entry(entry) {
                    Some(SymbolCategory::SpecialForm) | None => continue,
                    Some(c) => c,
                };
                let (scheme, docstring) = match &entry.declaration {
                    Decl::Callable(callable) => (
                        Some(callable.arm.scheme.clone()),
                        callable.docstring.clone(),
                    ),
                    Decl::Overloaded(declaration) => (
                        declaration
                            .arms
                            .first()
                            .map(|arm| arm.callable.scheme.clone()),
                        declaration.docstring.clone(),
                    ),
                    Decl::Macro(declaration) => (None, declaration.docstring.clone()),
                    Decl::Trait(record) => (None, record.docstring.clone()),
                    _ => (None, None),
                };
                out.push(SymbolInfo {
                    name: name.clone(),
                    category,
                    scheme,
                    docstring,
                });
            }
        }
        out
    }

    /// The `(import …)` declarations a module's table records, as written:
    /// each spec keeps its alias and its entries, a rename's `local` included.
    /// Re-exports are listed separately by `module_exports`.
    pub fn module_imports(&self, module: &ModuleFullPath) -> Vec<cranelisp_types::ImportSpec> {
        self.shared
            .symbol_tables
            .get(module)
            .map_or_else(Vec::new, |table| table.imports.clone())
    }

    /// REPL `/exports MODULE` — list the publicly-visible symbols of a module.
    /// A symbol is public iff its `ModuleEntry` carries `Visibility::Public`
    /// (Def / TypeDef / TraitDecl / Macro / Constructor / Reexport).
    pub fn module_exports(
        &self,
        module: &ModuleFullPath,
    ) -> Vec<(Symbol, cranelisp_types::Binding<Code>)> {
        let mut out = Vec::new();
        if let Some(table) = self.shared.symbol_tables.get(module) {
            for (name, entry) in table.public_symbols() {
                out.push((name.clone(), entry.clone()));
            }
        }
        out
    }

    /// Current REPL module (per facade §"CompilerSession.current_repl_module").
    ///
    /// Sprint 67 Cluster B sub-fire 2d: now reads the CompilerSession-owned
    /// field directly (PIF-relocate landed). Returns a `&ModuleFullPath` per
    /// facade L125 — no clone needed at the accessor boundary.
    pub fn current_repl_module(&self) -> &ModuleFullPath {
        &self.current_repl_module
    }

    /// Switch the REPL's active module (per `/mod NAME`). Writes
    /// `shared.current_module` + `shared.test_runner_state.current_module` +
    /// resets `shared.repl_check_state` to a fresh `CheckState` for the new
    /// module.
    pub fn set_current_repl_module(&mut self, module: ModuleFullPath) {
        self.set_current_module(module);
    }

    /// Update the watcher-input-active flag (per exec-flow-repl STEP 1 / STEP 3).
    ///
    /// Sprint 67 Cluster B sub-fire 2c: now writes the
    /// CompilerSession-owned `repl_input_active: Arc<AtomicBool>` field
    /// (PIF-relocate landed). The watcher event handler holds an
    /// `Arc::clone` of this atomic and consults it before triggering
    /// cascade reloads — wiring the watcher to actually consult the flag
    /// is FIXME 0205's broader scope (S68 facade refresh); landing the
    /// field + accessor here is the load-bearing structural change.
    pub fn set_repl_input_active(&self, active: bool) {
        self.repl_input_active
            .store(active, std::sync::atomic::Ordering::Release);
    }

    /// Accumulated session warnings (per facade L140).
    ///
    /// Sprint 67 Cluster B sub-fire 2c: returns the CompilerSession-owned
    /// `warnings` accumulator. Workers route warnings through this Vec via
    /// the eventual `warnings_mut()` / work-completion merge path
    /// (FIXME 0205); landing the accessor here is the facade method-surface
    /// landing — S68 wires workers without changing this call site.
    pub fn warnings(&self) -> &[Warning] {
        &self.warnings
    }

    /// Mutable accessor for the warnings accumulator. `eval` overwrites it with
    /// the merged per-cluster warning set at the end of a turn (`eval.rs`).
    pub fn warnings_mut(&mut self) -> &mut Vec<Warning> {
        &mut self.warnings
    }

    /// Register any newly-loaded module source files with the watcher.
    ///
    /// Called after eval/import so that newly discovered modules get watched.
    /// The watcher internally deduplicates already-watched directories.
    pub fn sync_watcher(&mut self) {
        let watcher = match &mut self.watcher {
            Some(w) => w,
            None => return,
        };
        let file_to_mod = self
            .shared
            .file_to_module
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        for path in file_to_mod.keys() {
            watcher.watch_file(path);
        }
    }

    /// The reload edges of every module the session holds a table or failure
    /// dependencies for: what each module depends on for reload selection and
    /// order, computed once per plan (`design/int/repl-lifecycle.md` §1.2).
    /// One predicate serves both, so a module that is selected is also ordered
    /// after what it depends on.
    fn reload_edge_graph(&self) -> HashMap<ModuleFullPath, BTreeSet<ModuleFullPath>> {
        use crate::cache::dependency_record::reload_edges;
        let mut graph: HashMap<ModuleFullPath, BTreeSet<ModuleFullPath>> = self
            .shared
            .symbol_tables
            .iter()
            .map(|entry| {
                let module = entry.key();
                let fallback = self
                    .shared
                    .prelude_fallback
                    .get(module)
                    .is_some_and(|enabled| *enabled);
                let mut edges = reload_edges(module, entry.value(), fallback);
                // A failed compile records no callee or lookup dependency, so
                // the established reference keeps a failed module reachable
                // from the dependency whose repair releases it.
                if let Some(reference) = self.reload_references.get(module) {
                    let reference_fallback = crate::imports::gets_prelude_fallback(
                        module,
                        &reference.imports,
                        &reference.exports,
                    );
                    edges.extend(reload_edges(module, reference, reference_fallback));
                }
                (module.clone(), edges)
            })
            .collect();
        // A module that never compiled records no edge on any table, and a
        // startup-failed one has no table (§1.2.1).
        for (module, dependencies) in &self.failure_dependencies {
            graph.entry(module.clone()).or_default().extend(
                dependencies
                    .iter()
                    .filter(|dependency| *dependency != module)
                    .cloned(),
            );
        }
        graph
    }

    /// The modules a changed file maps to, in first-seen order.
    fn watcher_roots(&self, changed_paths: &[PathBuf]) -> Vec<(ModuleFullPath, PathBuf)> {
        let file_to_mod = self
            .shared
            .file_to_module
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let mut roots: Vec<(ModuleFullPath, PathBuf)> = Vec::new();
        for path in changed_paths {
            if let Some(module) = file_to_mod.get(path)
                && !roots.iter().any(|(existing, _)| existing == module)
            {
                roots.push((module.clone(), path.clone()));
                continue;
            }
            for (asker, _) in self
                .asked_files
                .iter()
                .filter(|(_, requests)| requests.iter().any(|(_, places)| places.contains(path)))
            {
                if !roots.iter().any(|(existing, _)| existing == asker) {
                    roots.push((asker.clone(), self.source_file_of(asker)));
                }
            }
        }
        roots
    }

    /// The reload plan for `roots`: the roots plus every module that reaches
    /// one of them transitively over reload edges, ordered dependency first
    /// (`design/int/repl-lifecycle.md` §1.2). A dependent is admitted only when
    /// a path maps to it. One whose file is missing is admitted too:
    /// its compiled code calls the slots the rebuilt module reuses
    /// (`design/int/s130-src-defects.md` §23.8).
    fn reload_plan(&self, roots: &[(ModuleFullPath, PathBuf)]) -> Vec<(ModuleFullPath, PathBuf)> {
        let graph = self.reload_edge_graph();
        let file_to_mod = self
            .shared
            .file_to_module
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let mut plan: Vec<(ModuleFullPath, PathBuf)> = Vec::new();
        for (module, path) in roots {
            if !plan.iter().any(|(existing, _)| existing == module) {
                plan.push((module.clone(), path.clone()));
            }
        }
        let mut reached: HashSet<ModuleFullPath> =
            plan.iter().map(|(module, _)| module.clone()).collect();
        let selection = with_derived_ancestors(&graph);
        loop {
            let mut layer = selection
                .iter()
                .filter(|(dependent, edges)| {
                    !reached.contains(*dependent) && edges.iter().any(|edge| reached.contains(edge))
                })
                .map(|(dependent, _)| dependent.clone())
                .collect::<Vec<_>>();
            layer.sort_by(|left, right| left.as_ref().cmp(right.as_ref()));
            let admitted = layer
                .into_iter()
                .filter_map(|dependent| {
                    file_to_mod
                        .iter()
                        .find(|(_, module)| **module == dependent)
                        .map(|(path, _)| (dependent, path.clone()))
                })
                .collect::<Vec<_>>();
            if admitted.is_empty() {
                break;
            }
            for (dependent, path) in admitted {
                reached.insert(dependent.clone());
                plan.push((dependent, path));
            }
        }
        drop(file_to_mod);
        order_reload_modules(plan, &graph)
    }

    /// Rebuild `roots` and their dependents from their saved files — the one
    /// executor every reload of a saved file runs through: the watcher poll,
    /// and `/mod`'s recompile of a cache-installed module
    /// (`design/int/repl-lifecycle.md` §1.2). It returns each plan
    /// member's last outcome, in the order the module first entered a plan.
    ///
    /// Each root is attempted, because its saved source decides what it
    /// depends on. Any other member that reaches a module standing failed is
    /// not attempted and waits (§1.2, Waiting).
    ///
    /// The plan is ordered from edges recorded before it runs, so a rebuilt
    /// module whose new source reaches a module the same plan rebuilt later
    /// compiled against that module's displaced generation, whose GOT slots
    /// the later rebuild reused. The order check rebuilds each such module
    /// again, with its dependents, in a follow-on plan. Each rebuild names the
    /// modules its pass rebuilds after it, so the publication check does not
    /// read their unsettled edges (`design/int/int.md` §6.11). A follow-on set
    /// that recurs cannot come from acyclic successes: its modules are failed
    /// rather than reported rebuilt (§1.2, Recurrence stop).
    pub(crate) fn run_reload_plan(
        &mut self,
        roots: Vec<(ModuleFullPath, PathBuf)>,
    ) -> Vec<ReloadOutcome> {
        self.run_reload_passes(roots).outcomes
    }

    /// Keep the source of each member of `plan` whose file is missing, never
    /// written or deleted since, rendered as its save would write it, before
    /// anything is displaced: the rebuild reads it in place of the file
    /// (`design/int/s130-src-defects.md` §23.8, §23.9). A module restored from
    /// the cache has no text recorded for each definition; the text it was
    /// restored with supplies them, as its file does for a save. A text already
    /// kept stays. A module displaced before its file went has no definitions
    /// left to keep, so nothing is kept for it and its read fails.
    ///
    /// `roots` are the modules whose files started the reload.
    fn keep_unsaved_texts(
        &mut self,
        plan: &[(ModuleFullPath, PathBuf)],
        roots: &[(ModuleFullPath, PathBuf)],
    ) {
        for (module, file) in plan {
            if !is_missing(file) {
                self.unsaved_texts.remove(module);
                continue;
            }
            if !self.unsaved_texts.contains_key(module) && self.opens_empty(module) {
                // Nothing was kept: it is rebuilt empty (§32, row 8).
                let kept = super::UnsavedText::new(Ok(String::new()));
                self.unsaved_texts.insert(module.clone(), kept);
            }
            if !self.unsaved_texts.contains_key(module) {
                if self.reload_references.contains_key(module) {
                    continue;
                }
                let Some(table) = self.shared.symbol_tables.get(module) else {
                    continue;
                };
                if let Some(introspection) = &self.shared.introspection
                    && let Some(loaded) = self.shared.scheduler.source_text(module)
                {
                    crate::save::rehydrate_introspection_from_source(
                        &table,
                        introspection,
                        module,
                        loaded.as_str(),
                    );
                }
                let source = crate::save::saved_source(
                    &table,
                    self.shared.introspection.as_ref(),
                    module,
                    None,
                );
                drop(table);
                let kept = super::UnsavedText::new(source);
                self.unsaved_texts.insert(module.clone(), kept);
            }
            if let Some(kept) = self.unsaved_texts.get_mut(module) {
                kept.reloaded_for(roots);
            }
        }
    }

    /// [`Self::run_reload_plan`] with the cycles the plan settled. A reload
    /// plans from settled pools: it first waits for every load in flight, so
    /// a pass of an earlier start cannot report after the reload has begun
    /// (`design/int/s130-src-defects.md` §38 point 8).
    pub(crate) fn run_reload_passes(&mut self, roots: Vec<(ModuleFullPath, PathBuf)>) -> ReloadRun {
        self.shared.scheduler.wait_no_load_in_flight();
        let mut settled_cycles: Vec<BTreeSet<ModuleFullPath>> = Vec::new();
        let mut settled: BTreeSet<ModuleFullPath> = BTreeSet::new();
        let mut outcomes: Vec<ReloadOutcome> = Vec::new();
        let mut newly_failed: Vec<ReloadOutcome> = Vec::new();
        let mut followed: HashSet<BTreeSet<ModuleFullPath>> = HashSet::new();
        let mut pending = roots.clone();
        while !pending.is_empty() {
            #[allow(unused_mut)]
            let mut plan = self.reload_plan(&pending);
            #[cfg(test)]
            hooks::order(&mut plan);
            self.keep_unsaved_texts(&plan, &roots);
            let mut deferred: Vec<DeferredAttempt> = Vec::new();
            for (index, (module, file)) in plan.iter().enumerate() {
                let is_root = pending.iter().any(|(root, _)| root == module);
                let reached = if is_root {
                    None
                } else {
                    self.failed_module_reached(module)
                };
                let attempt = match reached {
                    Some(failed) => {
                        let status = self.wait_unattempted(module, file, &failed);
                        let rebuilt_later =
                            plan[index + 1..].iter().any(|(later, _)| *later == failed);
                        match status {
                            ReloadStatus::Waiting if rebuilt_later => Attempt::Deferred(Deferral {
                                refusing: failed,
                                standing: Unsettled::Waiting,
                            }),
                            status => Attempt::Settled(status),
                        }
                    }
                    None => {
                        let later_members: BTreeSet<ModuleFullPath> = plan[index + 1..]
                            .iter()
                            .map(|(later, _)| later.clone())
                            .collect();
                        let unsettled = later_members
                            .iter()
                            .cloned()
                            .chain(deferred.iter().map(|attempt| attempt.module.clone()))
                            .collect();
                        let reload = self.reload_module(module, file, later_members, &unsettled);
                        newly_failed.extend(reload.newly_failed);
                        reload.attempt
                    }
                };
                match attempt {
                    Attempt::Settled(status) => record_outcome(&mut outcomes, module, file, status),
                    Attempt::Deferred(deferral) => {
                        // Reported only by its final outcome, which replaces this.
                        record_outcome(&mut outcomes, module, file, ReloadStatus::Waiting);
                        deferred.push(DeferredAttempt {
                            module: module.clone(),
                            file: file.clone(),
                            deferral,
                        });
                    }
                }
            }
            pending = self.rebuilt_before_a_later_dependency(&plan, &outcomes);
            let resumed = self.settle_deferred(deferred, &mut outcomes);
            for attempt in &resumed {
                if !pending.iter().any(|(module, _)| *module == attempt.module) {
                    pending.push((attempt.module.clone(), attempt.file.clone()));
                }
            }
            if let Some(cycle) = self.refused_cycle(&plan, &outcomes, &settled) {
                let reentered = self.reenter_cycle(&cycle, &plan, &roots, &mut outcomes);
                newly_failed.retain(|failed| !cycle.contains(&failed.module));
                pending.retain(|(module, _)| !reentered.contains(module));
                settled.extend(cycle.iter().cloned());
                settled_cycles.push(cycle);
            }
            pending.retain(|(module, _)| !settled.contains(module));
            if let Some(recurring) = recurring_follow_on(&mut followed, &pending) {
                self.stop_unsettled_reload(&recurring, &mut outcomes, resumed);
                break;
            }
        }
        self.release_unreached_ancestor_failures();
        // A root text no attempt consumed is not kept for a later plan.
        self.saved_texts.clear();
        // The plan has ended: no rebuild is in flight, so the deferred
        // impl-shell rollbacks take their tables (row SH-1).
        crate::worker::drain_pending_rollbacks(&self.shared);
        // A module the pass newly loaded that came to stand failed is reported
        // after the plan's own outcomes, unless a later plan already settled it
        // (§1.2, Three outcomes).
        for failed in newly_failed {
            if !outcomes
                .iter()
                .any(|outcome| outcome.module == failed.module)
            {
                outcomes.push(failed);
            }
        }
        for outcome in &mut outcomes {
            // A failed module with no kept text failed on its file, present or
            // not, and its error is the file's.
            let failed_on_file = matches!(outcome.status, ReloadStatus::Failed(_))
                && !self.unsaved_texts.contains_key(&outcome.module);
            outcome.has_file = failed_on_file || !is_missing(&outcome.file);
        }
        ReloadRun {
            outcomes,
            settled_cycles,
        }
    }

    /// The members of the first cycle an attempt of `plan` was refused on
    /// whose members are not yet settled (`design/int/repl-lifecycle.md`
    /// §1.2, Settling a cycle by a fresh load): the refused member and every
    /// module on a cycle with it over the new edges.
    fn refused_cycle(
        &self,
        plan: &[(ModuleFullPath, PathBuf)],
        outcomes: &[ReloadOutcome],
        settled: &BTreeSet<ModuleFullPath>,
    ) -> Option<BTreeSet<ModuleFullPath>> {
        let graph = self.reload_edge_graph();
        plan.iter().find_map(|(module, _)| {
            let refused = outcomes.iter().any(|outcome| {
                outcome.module == *module && matches!(outcome.status, ReloadStatus::Failed(_))
            });
            if settled.contains(module) || !refused || !self.shared.scheduler.cycle_failure(module)
            {
                return None;
            }
            let members: BTreeSet<ModuleFullPath> = reachable_from(&graph, module)
                .into_iter()
                .filter(|member| reachable_from(&graph, member).contains(module))
                .chain([module.clone()])
                .collect();
            (members.len() > 1).then_some(members)
        })
    }

    /// Settle `cycle` by a fresh load (`design/int/repl-lifecycle.md` §1.2):
    /// unload its members and every plan member that reaches them, keeping
    /// their watcher mappings, then rebuild each unloaded plan member outside
    /// the cycle in plan order, and the entry module if it reaches the cycle,
    /// so the ordinary drive loads the members in a restart's nesting. Each
    /// re-entered module's outcome, and each member's as the re-entry leaves
    /// it, replaces its earlier one. Returns the re-entered modules.
    ///
    /// When that attempts no member and reports no cycle, the member of `roots`,
    /// whose save started the reload, is rebuilt too: a changed file's module is
    /// recompiled, whoever uses it (`repl/spec/14-file-watching.md` §14.2), and
    /// it fails on the cycle (`design/int/s130-src-defects.md` §25.1).
    fn reenter_cycle(
        &mut self,
        cycle: &BTreeSet<ModuleFullPath>,
        plan: &[(ModuleFullPath, PathBuf)],
        roots: &[(ModuleFullPath, PathBuf)],
        outcomes: &mut Vec<ReloadOutcome>,
    ) -> BTreeSet<ModuleFullPath> {
        let graph = self.reload_edge_graph();
        let reaches = |module: &ModuleFullPath| {
            reachable_from(&graph, module)
                .iter()
                .any(|reached| cycle.contains(reached))
        };
        let mut reentry: Vec<(ModuleFullPath, PathBuf)> = plan
            .iter()
            .filter(|(module, _)| !cycle.contains(module) && reaches(module))
            .cloned()
            .collect();
        let entry = self.shared.entry_module.clone();
        // The entry is re-entered when it reaches the cycle or is on it: a
        // restart enters it first.
        let entry_enters = cycle.contains(&entry) || reaches(&entry);
        // An entry with no saved file is not unloaded, and no restart parity is
        // claimed. Its rebuild from its kept text loads what that text names.
        let entry_kept = self.unsaved_texts.contains_key(&entry);
        let entry_saved = self.source_file_of(&entry).is_file();
        if !entry_saved {
            reentry.retain(|(module, _)| *module != entry);
        }
        if entry_enters
            && (entry_saved || entry_kept)
            && !reentry.iter().any(|(module, _)| *module == entry)
        {
            reentry.push((entry.clone(), self.source_file_of(&entry)));
        }
        let unloaded: BTreeSet<ModuleFullPath> = cycle
            .iter()
            .cloned()
            .chain(reentry.iter().map(|(module, _)| module.clone()))
            .filter(|module| entry_saved || *module != entry)
            .collect();
        let watched: Vec<(PathBuf, ModuleFullPath, Option<crate::watch::FileState>)> = self
            .shared
            .file_to_module
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .iter()
            .filter(|(_, module)| unloaded.contains(*module))
            .map(|(file, module)| {
                (
                    file.clone(),
                    module.clone(),
                    self.shared.recorded_source(file),
                )
            })
            .collect();
        if let Err(error) = self.unload_modules(unloaded.iter().cloned()) {
            crate::observability::record_module_event(
                crate::observability::SchedulerTraceTag::ClearModuleState,
                &format!("cycle re-entry unload failed: {error}"),
            );
        }
        {
            let mut file_to_module = self
                .shared
                .file_to_module
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            for (file, module, state) in watched {
                if let Some(state) = state {
                    self.shared.record_source(&file, state);
                }
                file_to_module.insert(file, module);
            }
        }
        let mut loaded: Vec<ReloadOutcome> = Vec::new();
        for (module, file) in &reentry {
            self.reenter(module, file, &mut loaded, outcomes);
        }
        let reported = cycle.iter().any(|member| self.reentry_attempted(member))
            || reentry
                .iter()
                .any(|(module, _)| self.shared.scheduler.cycle_failure(module));
        if !reported
            && let Some((member, file)) = roots
                .iter()
                .chain(plan)
                .find(|(module, _)| cycle.contains(module))
        {
            self.reenter(member, file, &mut loaded, outcomes);
            // Its load can fail another member on the cycle, and then it only
            // waits for that one. Its own classification cannot read that: the
            // modules between them were reset with the load
            // (`design/int/s130-src-defects.md` §25.2, item 4).
            if loaded.iter().any(|failed| cycle.contains(&failed.module)) {
                self.failed_modules.remove(member);
                record_outcome(outcomes, member, file, ReloadStatus::Waiting);
            }
            reentry.push((member.clone(), file.clone()));
        }
        for member in cycle {
            if reentry.iter().any(|(module, _)| module == member) {
                continue;
            }
            let file = self.source_file_of(member);
            let status = match loaded.iter().position(|failed| failed.module == *member) {
                Some(position) => loaded.swap_remove(position).status,
                None if self.shared.symbol_tables.contains_key(member)
                    && !self.shared.scheduler.is_failed(member) =>
                {
                    ReloadStatus::Rebuilt
                }
                None => ReloadStatus::Waiting,
            };
            let reached = self.shared.symbol_tables.contains_key(member)
                || self.shared.scheduler.is_registered(member);
            if reached || outcomes.iter().any(|outcome| outcome.module == *member) {
                record_outcome(outcomes, member, &file, status);
            }
        }
        outcomes.extend(loaded);
        reentry.into_iter().map(|(module, _)| module).collect()
    }

    /// Rebuild one unloaded module of a cycle's re-entry and record its
    /// outcome; `loaded` gains the modules its load newly failed.
    fn reenter(
        &mut self,
        module: &ModuleFullPath,
        file: &Path,
        loaded: &mut Vec<ReloadOutcome>,
        outcomes: &mut Vec<ReloadOutcome>,
    ) {
        let reload = self.reload_module(module, file, BTreeSet::new(), &BTreeSet::new());
        loaded.extend(reload.newly_failed);
        match reload.attempt {
            Attempt::Settled(status) => record_outcome(outcomes, module, file, status),
            Attempt::Deferred(deferral) => {
                let attempt = DeferredAttempt {
                    module: module.clone(),
                    file: file.to_path_buf(),
                    deferral,
                };
                self.settle_unresumed(attempt, outcomes);
            }
        }
    }

    /// Whether a cycle's re-entry has loaded `module`, which it unloaded: the
    /// load registered it, or failed and left its record in the session.
    fn reentry_attempted(&self, module: &ModuleFullPath) -> bool {
        self.shared.scheduler.is_registered(module)
            || self.failed_modules.contains_key(module)
            || self.failure_dependencies.contains_key(module)
    }

    /// Settle the members whose refusal by an unsettled member deferred their
    /// outcome (`design/int/repl-lifecycle.md` §1.2, Refused by a later
    /// member), each once the member that refused it has settled. A member
    /// whose refusing member rebuilt, or itself resumes, is returned to join
    /// the follow-on roots; any other is classified by its refusal chain as it
    /// now stands, and its outcome replaced. Members deferred only on each
    /// other refused each other: they are classified from the last in plan
    /// order, so the last fails with the cycle diagnostic and the others wait
    /// on it (§1.3.1, A refusal chain must end at a failure).
    fn settle_deferred(
        &mut self,
        mut deferred: Vec<DeferredAttempt>,
        outcomes: &mut Vec<ReloadOutcome>,
    ) -> Vec<DeferredAttempt> {
        let mut resumed: Vec<DeferredAttempt> = Vec::new();
        while let Some(position) = deferred.iter().position(|attempt| {
            !deferred
                .iter()
                .any(|other| other.module == attempt.deferral.refusing)
        }) {
            let attempt = deferred.remove(position);
            let refusing = &attempt.deferral.refusing;
            let refusing_rebuilt = resumed.iter().any(|other| other.module == *refusing)
                || outcomes
                    .iter()
                    .any(|outcome| outcome.module == *refusing && outcome.status.is_rebuilt());
            if refusing_rebuilt {
                resumed.push(attempt);
            } else {
                self.settle_unresumed(attempt, outcomes);
            }
        }
        while let Some(attempt) = deferred.pop() {
            self.settle_unresumed(attempt, outcomes);
        }
        resumed
    }

    /// Settle a deferred member whose refusing member did not rebuild: a
    /// refused attempt is classified by its refusal chain and its outcome
    /// recorded; a member held waiting keeps its waiting outcome.
    fn settle_unresumed(&mut self, attempt: DeferredAttempt, outcomes: &mut Vec<ReloadOutcome>) {
        let Unsettled::Refused { error, cause, .. } = attempt.deferral.standing else {
            return;
        };
        let status = self.classify_failed_attempt(
            &attempt.module,
            &attempt.file,
            *error,
            cause,
            &Refusals::new(),
        );
        record_outcome(outcomes, &attempt.module, &attempt.file, status);
    }

    /// A module standing failed, other than `module`, that `module` reaches
    /// over the reload edges as they stand now (`design/int/repl-lifecycle.md`
    /// §1.2, Waiting, before its attempt). Failures and waits earlier in the
    /// pass have already recorded their edges, so waiting is transitive. The
    /// implicit prelude edge is followed like any import.
    ///
    /// A failed prelude that itself reaches `module` is on a cycle with it,
    /// not a dependency of it: `module` is attempted, and the cycle rules
    /// decide it as a restart does (`design/int/int.md` §6.12, Refusal by a
    /// failed prelude).
    fn failed_module_reached(&self, module: &ModuleFullPath) -> Option<ModuleFullPath> {
        if self
            .failed_modules
            .keys()
            .chain(&self.ancestor_held.refused)
            .all(|failed| failed == module)
        {
            return None;
        }
        let graph = self.reload_edge_graph();
        let prelude = ModuleFullPath::from(crate::expander::PRELUDE_MODULE);
        reachable_from(&graph, module)
            .into_iter()
            .filter(|reached| self.stands_failed(reached))
            .find(|failed| *failed != prelude || !reachable_from(&graph, failed).contains(module))
    }

    /// Hold a plan member that waits on `failed` without an attempt
    /// (`design/int/repl-lifecycle.md` §1.2, Waiting): run the rebuild
    /// prologue and nothing after it, so no generation compiled against the
    /// failed module stays reachable by name, and leave the module out of the
    /// failed set, `Failed` in the scheduler with `failed` as its refusing
    /// and failure dependency.
    fn wait_unattempted(
        &mut self,
        module: &ModuleFullPath,
        file: &Path,
        failed: &ModuleFullPath,
    ) -> ReloadStatus {
        // The same one-operation hold as a rebuild's (`design/int/int.md`
        // §7.1, rule 5); the waiting generation below replaces it.
        let _held = self.shared.scheduler.hold_for_rebuild(module);
        crate::observability::record_module_event(
            crate::observability::SchedulerTraceTag::ClearModuleState,
            module.as_ref(),
        );
        // Its file is as it was, so its declarations are too.
        if let Err(error) = self.install_declaring_generation(module) {
            self.shared
                .scheduler
                .fail_generation(module, crate::scheduler::error_copy(&error));
            self.stand_failed(module, file, FailureCause::FailedSource);
            return ReloadStatus::Failed(Box::new(error));
        }
        self.shared
            .scheduler
            .hold_waiting_generation(module, failed);
        self.record_failure_dependencies(module, [failed.clone()]);
        self.failed_modules.remove(module);
        ReloadStatus::Waiting
    }

    /// The recurrence stop (`design/int/repl-lifecycle.md` §1.2): fail each
    /// module of a recurring follow-on set, replacing its outcome; each joins
    /// the failed set and reports that the reload order did not settle. A
    /// member `resumed` after a deferral whose attempt failed on a cycle keeps
    /// that error: a cycle is a property of the saved sources, which the
    /// recurrence confirms. Any other refusal is by a member that has since
    /// rebuilt, so it is stale.
    fn stop_unsettled_reload(
        &mut self,
        recurring: &BTreeSet<ModuleFullPath>,
        outcomes: &mut [ReloadOutcome],
        mut resumed: Vec<DeferredAttempt>,
    ) {
        for outcome in outcomes
            .iter_mut()
            .filter(|outcome| recurring.contains(&outcome.module))
        {
            if let Some(position) = resumed
                .iter()
                .position(|attempt| attempt.module == outcome.module && attempt.deferral.is_cycle())
            {
                let attempt = resumed.swap_remove(position);
                if let Unsettled::Refused { error, cause, .. } = attempt.deferral.standing {
                    self.stand_failed(&outcome.module, &outcome.file, cause);
                    outcome.status = ReloadStatus::Failed(error);
                }
                continue;
            }
            self.stand_failed(&outcome.module, &outcome.file, FailureCause::FailedSource);
            outcome.status = ReloadStatus::Failed(Box::new(CranelispError::ModuleError {
                message: format!(
                    "the reload order of module '{}' did not settle; save its file again once its dependencies compile",
                    outcome.module
                ),
                location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
            }));
        }
    }

    /// The order check: each module of `plan` that rebuilt successfully and
    /// whose new edges reach a module `plan` rebuilt after it.
    fn rebuilt_before_a_later_dependency(
        &self,
        plan: &[(ModuleFullPath, PathBuf)],
        outcomes: &[ReloadOutcome],
    ) -> Vec<(ModuleFullPath, PathBuf)> {
        let graph = self.reload_edge_graph();
        let position: HashMap<&ModuleFullPath, usize> = plan
            .iter()
            .enumerate()
            .map(|(index, (module, _))| (module, index))
            .collect();
        plan.iter()
            .enumerate()
            .filter(|(index, (module, _))| {
                let rebuilt = outcomes
                    .iter()
                    .any(|outcome| outcome.module == *module && outcome.status.is_rebuilt());
                rebuilt
                    && graph.get(module).is_some_and(|edges| {
                        edges
                            .iter()
                            .any(|edge| position.get(edge).is_some_and(|later| later > index))
                    })
            })
            .map(|(_, root)| root.clone())
            .collect()
    }

    /// The modules whose tables stand with neither a registration nor a
    /// record of having loaded, which is always a defect: every later import of
    /// one is refused. The prompt's loop asks after startup and after each
    /// line, so a defect stops the session at the line that made it
    /// (`design/int/s130-src-defects.md` §20.7). A table is removed only on
    /// the calling thread, and made only after its module is registered, so a
    /// load in flight is never reported.
    #[cfg(any(test, debug_assertions))]
    pub fn untracked_tables(&self) -> Vec<ModuleFullPath> {
        let tables: Vec<ModuleFullPath> = self
            .shared
            .symbol_tables
            .iter()
            .map(|table| table.key().clone())
            .collect();
        self.shared.scheduler.untracked(tables)
    }

    /// One watcher poll point (`design/int/repl-lifecycle.md` §1.2, Poll
    /// points): watch newly loaded files, then reload changed files with their
    /// dependents. The read loop runs it before each turn is admitted and
    /// after each turn; it returns the notifications to print.
    pub fn poll_watcher(&mut self) -> Vec<String> {
        self.sync_watcher();
        let mut notices = std::mem::take(&mut self.turn_notices);
        notices.extend(self.poll_and_reload());
        notices
    }

    /// Arm the next poll to compare every recorded source with its record: a
    /// completed `/sh` turn's own saves are rebuilt and reported before the
    /// next prompt whether or not their notifications have arrived
    /// (`design/int/repl-lifecycle.md` §1.2, Poll points).
    pub(crate) fn compare_recorded_sources_at_next_poll(&mut self) {
        if let Some(watcher) = &mut self.watcher {
            watcher.compare_recorded_sources();
        }
    }

    /// Poll the file watcher for changed source files and rebuild them with
    /// their dependents (`design/int/repl-lifecycle.md` §1.2).
    ///
    /// Returns one §14 notification per rebuilt or failed module:
    /// `[updated: file.cl]`, or `[errors: file.cl]` and the module's own
    /// error. A waiting module has none.
    pub fn poll_and_reload(&mut self) -> Vec<String> {
        // An asker that compiled, was unloaded or was dropped asks no more.
        let gone: Vec<ModuleFullPath> = (self.asked_files.keys())
            .filter(|asker| !self.failed_modules.contains_key(*asker))
            .cloned()
            .collect();
        gone.iter().for_each(|asker| self.forget_requests(asker));
        // This turn's step, if it ran, was its try before any plan.
        let settled = std::mem::take(&mut self.files_settled);
        let watcher = match &mut self.watcher {
            Some(w) => w,
            None => return Vec::new(),
        };

        let changed_paths = watcher
            .poll_changes(&self.shared.recorded_sources)
            .unwrap_or_default();
        let mut roots = self.watcher_roots(&changed_paths);
        for (module, file) in self.relinked_roots() {
            if !roots.iter().any(|(root, _)| *root == module) {
                roots.push((module, file));
            }
        }
        if roots.is_empty() {
            return Vec::new();
        }
        // A definition is lost only while its write still fails (§32): tried
        // here unless this turn's step tried it.
        if !settled {
            self.settle_files();
            self.files_settled = false;
        }
        self.reload_roots(roots)
    }

    /// Reload `roots`, saved files, with their dependents, as a save does
    /// (REPL §14.2), and answer the notices.
    pub(crate) fn reload_roots(
        &mut self,
        mut roots: Vec<(ModuleFullPath, PathBuf)>,
    ) -> Vec<String> {
        // What the roots join is read once no load is in flight.
        self.shared.scheduler.wait_no_load_in_flight();
        // The text that compiled is held before a rebuild can fail (§32).
        self.take_compiled_texts();
        let retries = self.reached_retries(&roots);
        roots.extend(retries);
        let aliases = self.same_place_modules(&roots);
        roots.extend(aliases);
        let parents = self.undeclaring_parents(&roots);
        if !parents.is_empty() {
            self.clear_chain_failures(&mut roots, parents);
        }
        let retired = self.retire_undeclared_children(&mut roots);
        let entry = self.shared.entry_module.clone();
        let empty = self.opens_empty(&entry);
        let mut notices: Vec<String> = self
            .run_reload_plan(roots)
            .into_iter()
            .filter_map(|outcome| outcome.notice())
            .collect();
        self.take_compiled_texts();
        if empty && self.is_live(&entry) && !self.opens_empty(&entry) {
            let file = self.backing_file_path_for(&entry);
            notices.push(format!(
                "[updated: {entry}] {} is missing and never compiled; nothing was kept",
                file_display_name(&file, &entry)
            ));
        }
        notices.extend(self.leave_retired_module(&retired));
        notices
    }

    /// Each module `roots` reach, over requests, the ancestors that must
    /// declare a requested module and failure dependencies, that stands
    /// failed on a missing file one of whose requests now resolves: the save
    /// tries it too (§32 V4). One failed on its own text is not tried.
    fn reached_retries(
        &self,
        roots: &[(ModuleFullPath, PathBuf)],
    ) -> Vec<(ModuleFullPath, PathBuf)> {
        let lib_dirs = self.lib_dirs();
        let resolves = |module: &ModuleFullPath| {
            crate::pipeline::resolve_module_file(module, &self.shared.project_root, &lib_dirs)
                .is_some()
        };
        let requests = |module: &ModuleFullPath| {
            self.asked_files
                .get(module)
                .into_iter()
                .flatten()
                .map(|(request, _)| &request.module)
        };
        let mut stack: Vec<ModuleFullPath> =
            roots.iter().map(|(module, _)| module.clone()).collect();
        let mut seen: BTreeSet<ModuleFullPath> = stack.iter().cloned().collect();
        let mut retries = Vec::new();
        while let Some(module) = stack.pop() {
            let mut next: Vec<ModuleFullPath> = (requests(&module))
                .flat_map(|requested| {
                    let segments: Vec<&str> = requested.as_ref().split('.').collect();
                    (1..=segments.len()).map(move |n| ModuleFullPath::from(segments[..n].join(".")))
                })
                .collect();
            next.extend(
                self.failure_dependencies
                    .get(&module)
                    .into_iter()
                    .flatten()
                    .cloned(),
            );
            for reached in next
                .into_iter()
                .filter(|reached| seen.insert(reached.clone()))
            {
                let missing = matches!(
                    self.failed_modules
                        .get(&reached)
                        .map(|failed| &failed.cause),
                    Some(FailureCause::Missing {
                        asked: Asked::By(_),
                        ..
                    })
                );
                if missing && requests(&reached).any(resolves) {
                    retries.push((reached.clone(), self.source_file_of(&reached)));
                }
                stack.push(reached);
            }
        }
        retries
    }

    /// Whether `module` is the entry, never compiled and its file missing:
    /// a rebuild opens it empty (REPL §14.9; `design/int/s130-src-defects.md`
    /// §32, *A module that never compiled, and whose file is gone*).
    fn opens_empty(&self, module: &ModuleFullPath) -> bool {
        *module == self.shared.entry_module
            && self
                .held_texts
                .get(module)
                .is_some_and(|held| held.text.is_none() && !held.owes())
            && is_missing(&self.backing_file_path_for(module))
    }

    /// Join `(mod name)` to the turn's module's held text, for each child the
    /// turn's typed form saved, and owe it to the file, which the step after
    /// the turn writes: while locked the table need not be the file's text,
    /// and the unit may have been refused (§35, row 6c;
    /// `design/int/s130-src-defects.md` §32, *A typed child's declaration*).
    pub(crate) fn declare_typed_children(&mut self) {
        let module = self.current_module_path();
        // The turn's cut text declares each child, whether its unit was
        // accepted or not.
        let typed = cranelisp_frontend::parse(self.turn_text.as_str()).unwrap_or_default();
        let declared: Vec<cranelisp_types::ModDecl> =
            crate::process_form::mod_declarations(&typed, &module)
                .into_iter()
                .filter(|decl| {
                    let child = crate::imports::declared_child_path(&module, decl.name.as_ref());
                    self.typed_children.contains(&child)
                })
                .collect();
        if declared.is_empty() {
            return;
        }
        let file = self.backing_file_path_for(&module);
        let held = self
            .held_texts
            .entry(module.clone())
            .or_insert_with(|| HeldText {
                text: match crate::source_file::look_text(&file) {
                    Ok(text) => Some(text),
                    Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                        Some(String::new())
                    }
                    // No text was read, so none is held to write over it.
                    Err(_) => None,
                },
                ..HeldText::default()
            });
        if let Some(text) = &held.text {
            held.text = Some(with_declarations(text, &declared, &module));
        }
        held.mods.extend(declared);
        held.fresh = true;
    }

    /// The declaration `form` makes, when it is a `mod` of a child that the
    /// current module declares with the other visibility (REPL §18.1, Q-0099).
    pub(crate) fn visibility_changed_by(&self, form: &Sexp) -> Option<cranelisp_types::ModDecl> {
        let module = self.current_module_path();
        let form = std::slice::from_ref(form);
        let typed = crate::process_form::mod_declarations(form, &module).pop()?;
        let held = if self.is_live(&module) {
            self.shared.symbol_tables.get(&module)?.submodules.clone()
        } else {
            // Its table need not be its file's text.
            let text = crate::source_file::look_text(&self.backing_file_path_for(&module)).ok()?;
            let forms = cranelisp_frontend::parse(&text).ok()?;
            crate::process_form::mod_declarations(&forms, &module)
        };
        let mut named = held.iter().filter(|held| held.name == typed.name);
        named
            .any(|held| held.visibility != typed.visibility)
            .then_some(typed)
    }

    /// The change of visibility `typed`, one part of a turn, makes, with what
    /// the module's file is to hold for it. A `mod` form that is a save is
    /// refused, before anything is written, when the file does not say one
    /// plain thing about the child (§35, *After `review` of row 6h*, 1). A
    /// file the user changed since it was read takes no new visibility.
    pub(crate) fn changed_visibility(
        &self,
        typed: &str,
    ) -> Result<Option<VisibilityChange>, CranelispError> {
        let module = self.current_module_path();
        let forms = cranelisp_frontend::parse(typed).unwrap_or_default();
        let Some((mut decl, changes)) = forms.iter().find_map(|form| {
            let changes = self.visibility_changed_by(form).is_some();
            let form = std::slice::from_ref(form);
            let decl = crate::process_form::mod_declarations(form, &module).pop()?;
            (changes || decl.inline_body.is_some()).then_some((decl, changes))
        }) else {
            return Ok(None);
        };
        let file = self.backing_file_path_for(&module);
        let refused = |reason: String| CranelispError::ModuleError {
            message: format!("'{}' {reason}; no file is changed", file.display()),
            location: cranelisp_types::ErrorLocation::from_span(decl.span),
        };
        let on_disk = crate::source_file::look_text(&file);
        match &on_disk {
            Ok(text) => {
                if let Some(fault) = child_fault(text, &decl, &module) {
                    return Err(refused(format!("{fault}: mend it and save it first")));
                }
            }
            // The step after the turn writes a missing file, and one that
            // cannot be opened, from what is held; a text not held may hold
            // the child's body, which a later start would put back.
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error)
                if !changes
                    && crate::watch::cannot_open(error)
                    && (self.is_live(&module)
                        || (self.held_texts.get(&module)).is_some_and(|h| h.text.is_some())) => {}
            Err(error) => return Err(refused(format!("cannot be read: {error}"))),
        }
        if !changes {
            return Ok(None);
        }
        if self.unseen_save(&file, &on_disk).is_some() {
            return Err(refused(format!("cannot be written: {CHANGED}")));
        }
        let parent = on_disk.ok().and_then(|read| {
            let text = crate::save::visibility_into(&read, &decl, &module)?;
            Some(crate::inline_mod::ParentText { read, text })
        });
        decl.inline_body = None;
        Ok(Some(VisibilityChange { decl, parent }))
    }

    /// Record `change`, whose file is written, on the table and the held text
    /// of the current module and of each other module of its file, and answer
    /// each one's child that is loaded, to be reloaded with its dependents. A
    /// table that lacks the child is a failed start's.
    pub(crate) fn record_visibility(
        &mut self,
        change: VisibilityChange,
    ) -> Vec<(ModuleFullPath, PathBuf)> {
        let VisibilityChange { decl, parent } = change;
        let module = self.current_module_path();
        let mut parents = vec![(module.clone(), self.backing_file_path_for(&module))];
        parents.extend(self.same_place_modules(&parents));
        let mut children = Vec::new();
        for (module, file) in parents {
            if let Some(mut table) = self.shared.symbol_tables.get_mut(&module) {
                let mut held = table.submodules.iter_mut();
                if let Some(held) = held.find(|held| held.name == decl.name) {
                    held.visibility = decl.visibility;
                }
            }
            if let Some(held) = self.held_texts.get_mut(&module) {
                for text in [&mut held.text, &mut held.accepted].into_iter().flatten() {
                    if let Some(changed) = crate::save::visibility_into(text, &decl, &module) {
                        *text = changed;
                    }
                }
                let owed = held.mods.iter_mut().filter(|owed| owed.name == decl.name);
                owed.for_each(|owed| owed.visibility = decl.visibility);
            }
            if let Some(parent) = &parent {
                let hash = cranelisp_backend::cache::manifest::hash_source(&parent.text);
                self.shared
                    .record_source(&file, crate::watch::FileState::Source(hash.clone()));
                if self.is_live(&module) {
                    self.key_to_written_source(&module, &hash);
                }
            }
            let child = crate::imports::declared_child_path(&module, decl.name.as_ref());
            if self.shared.symbol_tables.contains_key(&child) || self.stands_failed(&child) {
                let file = self.source_file_of(&child);
                children.push((child, file));
            }
        }
        children
    }

    /// The failed modules that asked for the file of a child the turn's typed
    /// form saved: the session wrote it, so no poll sees it appear (§35,
    /// *After `review` of row 6h*, 5).
    pub(crate) fn typed_children_askers(&self) -> Vec<(ModuleFullPath, PathBuf)> {
        let (root, lib_dirs) = (&self.shared.project_root, self.lib_dirs());
        let written: Vec<PathBuf> = (self.typed_children.iter())
            .map(|child| crate::pipeline::expected_module_file(child, root, &lib_dirs))
            .flat_map(|file| [crate::watch::source_key(&file), file])
            .collect();
        (self.asked_files.iter())
            .filter(|(asker, _)| self.failed_modules.contains_key(*asker))
            .filter(|(_, requests)| {
                let mut places = requests.iter().flat_map(|(_, places)| places);
                places.any(|place| written.contains(place))
            })
            .map(|(asker, _)| (asker.clone(), self.source_file_of(asker)))
            .collect()
    }

    /// Write what each module owes its file, and a file missing or that
    /// cannot be opened, from its held text (`design/int/s130-src-defects.md`
    /// §32, *The step*): after every turn, and before a reload's plan. A file
    /// changed unseen is the user's, and is not written over.
    pub(crate) fn settle_files(&mut self) {
        self.files_settled = true;
        // A table another thread holds is not waited for: what is owed is
        // written at the next turn (§22.4, *As built*, item 2).
        let mut tables: Vec<ModuleFullPath> = self.held_texts.keys().cloned().collect();
        tables.extend([self.shared.entry_module.clone(), self.current_module_path()]);
        if tables
            .iter()
            .any(|module| self.shared.symbol_tables.try_get(module).is_locked())
        {
            return;
        }
        self.take_compiled_texts();
        let graph = self.reload_edge_graph();
        let mut used = reachable_from(&graph, &self.shared.entry_module);
        used.extend(reachable_from(&graph, &self.current_module_path()));
        used.extend([self.shared.entry_module.clone(), self.current_module_path()]);
        let modules: Vec<ModuleFullPath> = self.held_texts.keys().cloned().collect();
        for module in modules {
            if let Err(reason) = self.settle_file(&module, &used) {
                self.record_save_error(&module, &reason);
            }
            if let Some(held) = self.held_texts.get_mut(&module) {
                held.fresh = false;
            }
        }
    }

    /// Hold the text of each live module that compiled from a registration
    /// not held yet: a load or a rebuild clears what is owed.
    fn take_compiled_texts(&mut self) {
        for module in self.loaded_modules() {
            let Some(text) = self.shared.scheduler.source_text(&module) else {
                continue;
            };
            if !self.is_live(&module) {
                continue;
            }
            let held = self.held_texts.entry(module).or_default();
            if held
                .from
                .as_ref()
                .is_none_or(|from| !Arc::ptr_eq(from, &text))
            {
                held.text = Some(text.as_str().to_string());
                held.accepted = held.text.clone();
                held.from = Some(text);
                held.paid();
            }
        }
    }

    /// [`Self::settle_files`] for a turn that did not reach `eval`, which runs
    /// it itself; the read loop calls this after every turn.
    pub fn settle_turn_files(&mut self) {
        if !self.files_settled {
            self.settle_files();
        }
    }

    /// Whether `module` has a table that is its text: loaded, and neither
    /// failed nor waiting.
    fn is_live(&self, module: &ModuleFullPath) -> bool {
        self.shared.symbol_tables.contains_key(module)
            && !self.stands_failed(module)
            && !self.shared.scheduler.is_failed(module)
    }

    /// One module's part of [`Self::settle_files`].
    fn settle_file(
        &mut self,
        module: &ModuleFullPath,
        used: &[ModuleFullPath],
    ) -> Result<(), String> {
        use std::io::ErrorKind;
        let path = self.backing_file_path_for(module);
        let on_disk = crate::source_file::look_text(&path);
        let held = &self.held_texts[module];
        let owes = held.owes();
        // A module whose file is not where the project's tier puts it came
        // from a library directory (spec §8.11.2).
        let library =
            path != crate::pipeline::project_root_candidate(module, &self.shared.project_root);
        match &on_disk {
            Ok(_) if !owes => return Ok(()),
            // A file changed unseen is the user's: it is not written, and only
            // a turn that owed to it says so.
            Ok(_) if !held.fresh && self.unseen_save(&path, &on_disk).is_some() => return Ok(()),
            Ok(_) => {}
            Err(error) if error.kind() == ErrorKind::NotFound => {
                // A module never compiled holds nothing to write (row 8).
                if !owes && (library || !used.contains(module) || held.text.is_none()) {
                    return Ok(());
                }
            }
            Err(error) if crate::watch::cannot_open(error) => {}
            // Any other error is no reason to write over a file.
            Err(error) if owes => return Err(error.to_string()),
            Err(_) => return Ok(()),
        }
        // A table the file does not receive is ahead of it: its cache
        // generation is retired (`design/int/s125-binary-clean.md` §4.3).
        let table = self
            .is_live(module)
            .then(|| self.shared.symbol_tables.get(module).map(|st| st.clone()))
            .flatten();
        let live = table.is_some();
        match self.write_backing_file(module, table.as_ref(), on_disk) {
            BackingWrite::Written => Ok(()),
            BackingWrite::NothingToSave => {
                self.shared.cache.record_divergence(module);
                Ok(())
            }
            BackingWrite::Failed(reason) => {
                if live {
                    self.shared.cache.record_divergence(module);
                }
                Err(reason)
            }
        }
    }

    /// Every other loaded module whose file has the place of a root's file, as
    /// through a linked folder: a write of the file is a write of each
    /// (§35 PL2; places compared as §42 compares them).
    fn same_place_modules(
        &self,
        roots: &[(ModuleFullPath, PathBuf)],
    ) -> Vec<(ModuleFullPath, PathBuf)> {
        let place = |file: &Path| crate::source_file::place_read(file);
        let places: Vec<PathBuf> = roots.iter().map(|(_, file)| place(file)).collect();
        let loaded: Vec<ModuleFullPath> = self
            .shared
            .symbol_tables
            .iter()
            .map(|table| table.key().clone())
            .collect();
        loaded
            .into_iter()
            .filter(|module| !roots.iter().any(|(root, _)| root == module))
            .map(|module| {
                let file = self.source_file_of(&module);
                (module, file)
            })
            .filter(|(_, file)| file.exists() && places.contains(&place(file)))
            .collect()
    }

    /// After a failed start, the parents `parents` repairs join the roots,
    /// and each module below the topmost of a chain, a saved child included,
    /// has its standing failure cleared before the plan runs, so no route
    /// that reaches it is refused by its failure (§35 row 6e).
    fn clear_chain_failures(
        &mut self,
        roots: &mut Vec<(ModuleFullPath, PathBuf)>,
        parents: Vec<(ModuleFullPath, PathBuf)>,
    ) {
        roots.extend(parents);
        let members: Vec<ModuleFullPath> = roots.iter().map(|(module, _)| module.clone()).collect();
        let top_of = |module: &ModuleFullPath| {
            members
                .iter()
                .filter(|above| module.as_ref().starts_with(&format!("{above}.")))
                .min_by_key(|above| above.as_ref().len())
        };
        // Each member below a top, and each module between them.
        let mut below = BTreeSet::new();
        for module in &members {
            let Some(top) = top_of(module) else { continue };
            let mut name = module.as_ref();
            while name.len() > top.as_ref().len() {
                below.insert(ModuleFullPath::from(name));
                name = name.rsplit_once('.').map_or("", |(above, _)| above);
            }
        }
        // A module below that once compiled stands failed by a failed save,
        // and is rebuilt by its own root; only a chain the start left
        // unloaded is cleared.
        if below
            .iter()
            .any(|module| self.shared.scheduler.has_loaded(module))
        {
            return;
        }
        for module in &below {
            self.failed_modules.remove(module);
        }
        let held = self
            .shared
            .scheduler
            .failed_modules()
            .difference(&below)
            .cloned()
            .collect();
        let _ = self.reset_failed(&held, None);
    }

    /// The ancestors, with their files, whose tables do not declare the child
    /// below them, of one among `roots`, though their files do, as after a
    /// failed start: each is reloaded with the child (evidence §13.153 PP2). A parent whose file does
    /// not declare it is left, and the child stays refused.
    fn undeclaring_parents(
        &self,
        roots: &[(ModuleFullPath, PathBuf)],
    ) -> Vec<(ModuleFullPath, PathBuf)> {
        let mut parents: Vec<(ModuleFullPath, PathBuf)> = Vec::new();
        // Every ancestor in turn: one may declare its child though one above
        // it does not.
        let mut chain: Vec<ModuleFullPath> = roots.iter().map(|(child, _)| child.clone()).collect();
        while let Some(child) = chain.pop() {
            let Some((parent, name)) = child.rsplit_once('.') else {
                continue;
            };
            let parent = ModuleFullPath::from(parent);
            let declares = |table: &SessionSymbolTable| {
                table
                    .submodules
                    .iter()
                    .any(|decl| decl.name.as_ref() == name)
            };
            let file = self.source_file_of(&parent);
            let undeclared = self
                .shared
                .symbol_tables
                .get(&parent)
                .is_some_and(|t| !declares(&t));
            let listed = |m: &ModuleFullPath| roots.iter().chain(&parents).any(|(r, _)| r == m);
            let in_file = || {
                let text = std::fs::read_to_string(&file).unwrap_or_default();
                let forms = cranelisp_frontend::parse(&text).unwrap_or_default();
                let declared = crate::process_form::mod_declarations(&forms, &parent);
                declared.iter().any(|decl| decl.name.as_ref() == name)
            };
            chain.push(parent.clone());
            if undeclared && !listed(&parent) && in_file() {
                parents.push((parent, file));
            }
        }
        parents
    }

    /// A module whose file was a link and is now a file of its own, or the
    /// reverse, is under a new key: the old key goes, and the module is
    /// reloaded from its file unless the new key is its already (§13.154 PL1).
    fn relinked_roots(&self) -> Vec<(ModuleFullPath, PathBuf)> {
        let mut map = self
            .shared
            .file_to_module
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        let mut roots = Vec::new();
        let keys: Vec<_> = map.iter().map(|(k, m)| (k.clone(), m.clone())).collect();
        for (key, module) in keys {
            let named = self
                .shared
                .typecheck_products
                .get(&module)
                .and_then(|tp| tp.file_path.clone());
            let Some(now) = named
                .filter(|named| named.exists())
                .map(|n| crate::watch::source_key(&n))
            else {
                continue;
            };
            if now != key {
                map.remove(&key);
                if map.get(&now) != Some(&module) {
                    roots.push((module, now));
                }
            }
        }
        roots
    }

    /// Whether `module` stands failed: in the failed set, or held by an
    /// ancestor failure without a lock (`design/int/s127-module-load-drive.md`
    /// §2.3). Either refuses what reaches it, and a dependent waits on it.
    fn stands_failed(&self, module: &ModuleFullPath) -> bool {
        self.failed_modules.contains_key(module) || self.ancestor_held.refused.contains(module)
    }

    /// Turn admission beside a held refusal (`design/int/s127-module-load-drive.md`
    /// §2.3, *No lock*; `design/int/repl-lifecycle.md` §1.3.1, Turn admission):
    /// code run in the current module, when it reaches or is a module an
    /// ancestor failure refused, is refused naming the refused modules' files
    /// and the files of the failing ancestors they reach, with the remedy.
    /// `None` when nothing refuses it.
    pub(crate) fn ancestor_held_refusal(&self) -> Option<String> {
        self.held_refusal(HeldReach::CurrentModule)
    }

    /// The same refusal for code run in every loaded module (`/run-all-tests`),
    /// which reaches every module an ancestor failure refused.
    pub(crate) fn ancestor_held_refusal_of_every_module(&self) -> Option<String> {
        self.held_refusal(HeldReach::EveryLoadedModule)
    }

    fn held_refusal(&self, reach: HeldReach) -> Option<String> {
        if self.ancestor_held.refused.is_empty() {
            return None;
        }
        let graph = self.reload_edge_graph();
        let (subject, refused): (String, Vec<&ModuleFullPath>) = match reach {
            HeldReach::CurrentModule => {
                let current = self.current_module_path();
                let mut reached = reachable_from(&graph, &current);
                reached.push(current.clone());
                let refused = self
                    .ancestor_held
                    .refused
                    .iter()
                    .filter(|refused| reached.contains(*refused))
                    .collect();
                let verb = if self.ancestor_held.refused.contains(&current) {
                    "it is or reaches"
                } else {
                    "it reaches"
                };
                (format!("in '{current}': {verb}"), refused)
            }
            HeldReach::EveryLoadedModule => (
                "in every loaded module: the session holds".to_string(),
                self.ancestor_held.refused.iter().collect(),
            ),
        };
        if refused.is_empty() {
            return None;
        }
        let modules = if refused.len() == 1 {
            "a module whose rebuild a failing ancestor refused"
        } else {
            "modules whose rebuilds a failing ancestor refused"
        };
        let mut refusal = format!("Cannot evaluate {subject} {modules}:");
        let selection = with_derived_ancestors(&graph);
        for module in refused {
            let path = self.source_file_of(module);
            let has_file = !is_missing(&path);
            let file = if has_file {
                file_display_name(&path, module).to_string()
            } else {
                super::unsaved_display_name(module)
            };
            let reached = reachable_from(&selection, module);
            let ancestors: Vec<String> = self
                .ancestor_held
                .failures
                .iter()
                .filter(|(failure, _)| reached.contains(failure))
                .map(|(failure, path)| file_display_name(path, failure).to_string())
                .collect();
            refusal.push_str(&format!("\n  {file}"));
            if !ancestors.is_empty() {
                refusal.push_str(&held_remedy(has_file.then_some(file.as_str()), &ancestors));
            }
        }
        Some(refusal)
    }

    /// Whether the session is locked: some module stands failed
    /// (`design/int/repl-lifecycle.md` §1.3.1).
    pub fn is_locked(&self) -> bool {
        !self.failed_modules.is_empty()
    }

    /// Make `module` stand failed with `cause`, awaiting a save of `file`.
    pub(crate) fn stand_failed(
        &mut self,
        module: &ModuleFullPath,
        file: &Path,
        cause: FailureCause,
    ) {
        let requests = self.shared.scheduler.missing_requests(module);
        self.stand_failed_with(module, file, cause, requests);
    }

    /// [`Self::stand_failed`] with `requests`, those the attempt's failure
    /// record holds, taken before a reset dropped them (§32 W4). They replace
    /// the module's requests whatever the cause (§32, *One source for
    /// requests*).
    fn stand_failed_with(
        &mut self,
        module: &ModuleFullPath,
        file: &Path,
        cause: FailureCause,
        requests: Vec<crate::scheduler::MissingRequest>,
    ) {
        self.set_requests(module, requests);
        self.ancestor_held.failures.remove(module);
        self.ancestor_held.refused.remove(module);
        let cause = match self.unsaved_texts.get(module) {
            Some(kept) => kept.failure_cause(),
            None => cause,
        };
        let (file, cause) = match (&cause, self.undeclared_cause(module)) {
            (FailureCause::FailedSource, Some(undeclared)) => {
                self.watch_refused_module(module, file);
                let file = match &undeclared {
                    UndeclaredAncestor::NotDeclaring { ancestor, .. } => {
                        // The ancestor's save selects the refused module
                        // (`design/int/s127-module-load-drive.md` §2.1, §5).
                        self.record_failure_dependencies(module, [ancestor.clone()]);
                        self.source_file_of(ancestor)
                    }
                    UndeclaredAncestor::NoSource { .. } => file.to_path_buf(),
                };
                (file, FailureCause::Undeclared(undeclared))
            }
            (FailureCause::Cycle(cycle), _) => {
                // A save of any member can end the cycle, so each selects
                // the module (§25.2, item 2).
                let members: Vec<ModuleFullPath> = cycle
                    .iter()
                    .filter(|member| *member != module)
                    .cloned()
                    .collect();
                let lib_dirs = self.lib_dirs();
                for member in &members {
                    // The file the member resolves to, in a library too.
                    let file = crate::pipeline::resolve_module_file(
                        member,
                        &self.shared.project_root,
                        &lib_dirs,
                    )
                    .unwrap_or_else(|| self.source_file_of(member));
                    self.watch_refused_module(member, &file);
                    // A member never loaded is recorded as read now, so its
                    // save is a change.
                    if let Ok(file) = file.canonicalize()
                        && self.shared.recorded_sources.get(&file).is_none()
                        && let Some(state) =
                            crate::watch::FileState::of_read(&crate::source_file::look_text(&file))
                    {
                        self.shared.record_source(&file, state);
                    }
                }
                self.record_failure_dependencies(module, members);
                (file.to_path_buf(), cause)
            }
            (FailureCause::FailedSource, None) => {
                let cause = self.missing_cause(module).unwrap_or(cause);
                (file.to_path_buf(), cause)
            }
            _ => (file.to_path_buf(), cause),
        };
        self.failed_modules
            .insert(module.clone(), FailedModule { file, cause });
    }

    /// `module`'s requests, replaced by those of `text`, the text that just
    /// failed: each place a missing module would be read from is recorded
    /// absent and asked for, so its appearance tries `module` again; the
    /// first missing module is the cause (§32, *Revised after `review` on
    /// h5*). No folder is watched for one.
    fn missing_cause(&self, module: &ModuleFullPath) -> Option<FailureCause> {
        let (request, places) = self.asked_files.get(module)?.first()?;
        Some(FailureCause::Missing {
            module: request.module.clone(),
            file: places.first()?.clone(),
            asked: Asked::By(request.kind.clone()),
        })
    }

    /// `module`'s requests replaced by `requests`: each place a module still
    /// missing would be read from is recorded absent and asked for, so its
    /// appearance tries `module` again (§32, *Revised after `review` on h5*).
    fn set_requests(
        &mut self,
        module: &ModuleFullPath,
        requests: Vec<crate::scheduler::MissingRequest>,
    ) {
        self.forget_requests(module);
        let (root, lib_dirs) = (self.shared.project_root.clone(), self.lib_dirs());
        let mut asked = Vec::new();
        for request in requests {
            if !crate::pipeline::may_name_source_module(&request.module)
                || crate::pipeline::resolve_module_file(&request.module, &root, &lib_dirs).is_some()
            {
                continue;
            }
            let candidates =
                crate::pipeline::module_file_candidates(&request.module, &root, &lib_dirs);
            let places: Vec<PathBuf> = candidates
                .into_iter()
                .map(|file| {
                    let dir = file.parent().and_then(|dir| dir.canonicalize().ok());
                    dir.zip(file.file_name())
                        .map_or(file.clone(), |(dir, name)| dir.join(name))
                })
                .collect();
            for place in &places {
                self.shared
                    .recorded_sources
                    .entry(place.clone())
                    .or_insert(crate::watch::FileState::Absent);
            }
            asked.push((request, places));
        }
        if !asked.is_empty() {
            self.asked_files.insert(module.clone(), asked);
        }
    }

    /// `asker`'s requests removed: a place no other asker asks for is
    /// unmapped, and its absent record goes unless a loaded module's file
    /// is there.
    fn forget_requests(&mut self, asker: &ModuleFullPath) {
        let Some(requests) = self.asked_files.remove(asker) else {
            return;
        };
        let places = requests.into_iter().flat_map(|(_, places)| places);
        let loaded = self
            .shared
            .file_to_module
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .clone();
        for place in places {
            if !self
                .asked_files
                .values()
                .flatten()
                .any(|(_, others)| others.contains(&place))
                && !loaded.contains_key(&place)
            {
                self.shared
                    .recorded_sources
                    .remove_if(&place, |_, state| *state == crate::watch::FileState::Absent);
            }
        }
    }

    /// Map a module the drive refused before registering it to its own file,
    /// so the save that retries it selects it.
    fn watch_refused_module(&self, module: &ModuleFullPath, file: &Path) {
        if let Ok(canonical) = file.canonicalize() {
            self.shared
                .file_to_module
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .entry(canonical)
                .or_insert_with(|| module.clone());
        }
    }

    /// The ancestor that refuses `module` at the drive's step 5, read from
    /// settled state (`design/int/s127-module-load-drive.md` §2.1): the
    /// record names the file whose save can clear it.
    fn undeclared_cause(&self, module: &ModuleFullPath) -> Option<UndeclaredAncestor> {
        let lib_dirs = self.lib_dirs();
        let root = &self.shared.project_root;
        super::settle::undeclared_ancestor(
            module,
            |ancestor| {
                crate::pipeline::resolve_module_file(ancestor, root, &lib_dirs)
                    .map(|_| ())
                    .ok_or_else(|| crate::pipeline::expected_module_file(ancestor, root, &lib_dirs))
            },
            |ancestor, segment| {
                self.shared.symbol_tables.get(ancestor).map(|table| {
                    table
                        .submodules
                        .iter()
                        .any(|decl| decl.name.as_ref() == segment)
                })
            },
        )
    }

    /// Add `dependencies` to `module`'s failure dependencies since it last
    /// compiled (`design/int/repl-lifecycle.md` §1.2.1, Session record).
    fn record_failure_dependencies(
        &mut self,
        module: &ModuleFullPath,
        dependencies: impl IntoIterator<Item = ModuleFullPath>,
    ) {
        let mut dependencies = dependencies.into_iter().peekable();
        if dependencies.peek().is_some() {
            self.failure_dependencies
                .entry(module.clone())
                .or_default()
                .extend(dependencies);
        }
    }

    /// The source file `module` is loaded from: the typecheck product's
    /// recorded path, else the watcher's mapping, else the default backing
    /// path.
    pub(crate) fn source_file_of(&self, module: &ModuleFullPath) -> PathBuf {
        self.shared
            .typecheck_products
            .get(module)
            .and_then(|product| product.file_path.clone())
            .or_else(|| self.find_module_source(module))
            .unwrap_or_else(|| self.backing_file_path_for(module))
    }

    /// Classify a failed attempt of `module` from its refusing dependency
    /// (`design/int/repl-lifecycle.md` §1.3.1, Failure and waiting): it waits
    /// when the refusal chain ends at a module standing failed, fails with
    /// the cycle diagnostic when the chain returns to it, and otherwise stands
    /// failed with its own `error` and `cause`. `reset` holds the refusals of
    /// the modules this attempt newly failed, which were reset since and which
    /// the scheduler no longer holds.
    fn classify_failed_attempt(
        &mut self,
        module: &ModuleFullPath,
        file: &Path,
        error: CranelispError,
        cause: FailureCause,
        reset: &Refusals,
    ) -> ReloadStatus {
        let chain = refusal_chain(
            module,
            |refused| {
                reset
                    .get(refused)
                    .cloned()
                    .or_else(|| self.shared.scheduler.refusing_dependency(refused))
            },
            |dependency| self.stands_failed(dependency),
        );
        match chain {
            RefusalChain::EndsAtFailure => {
                self.failed_modules.remove(module);
                ReloadStatus::Waiting
            }
            RefusalChain::Cycle(cycle) => {
                self.shared
                    .scheduler
                    .record_cycle_failure(module, cycle.clone());
                self.stand_failed(module, file, failed_cause(module, Some(cycle.clone())));
                ReloadStatus::Failed(Box::new(cycle_error(cycle)))
            }
            RefusalChain::Unrefused | RefusalChain::Broken => {
                self.stand_failed(module, file, cause);
                ReloadStatus::Failed(Box::new(error))
            }
        }
    }

    /// A failed load's record (`design/int/repl-lifecycle.md` §1.3.1, steps 2
    /// and 3): carry each reset module's failure dependencies into the
    /// session record, then classify it. A module nothing refused stands
    /// failed; one whose refusal chain ends at a module standing failed waits.
    /// Returns the error of each module that came to stand failed.
    pub(crate) fn record_failed_load(
        &mut self,
        reset: &mut [crate::scheduler::ResetModule],
    ) -> HashMap<ModuleFullPath, CranelispError> {
        for module in reset.iter() {
            self.record_failure_dependencies(
                &module.module,
                module.failure_dependencies.iter().cloned(),
            );
        }
        // The recorded error itself, at its own location (review A2).
        let take_error = |module: &mut crate::scheduler::ResetModule| {
            module
                .error
                .take()
                .unwrap_or_else(|| CranelispError::ModuleError {
                    message: format!("module '{}' failed to load", module.module),
                    location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
                })
        };
        let mut errors = HashMap::new();
        for module in reset.iter_mut().filter(|m| m.refusing_dependency.is_none()) {
            let file = self.source_file_of(&module.module);
            let cause = failed_cause(&module.module, module.cycle.clone());
            self.stand_failed_with(&module.module, &file, cause, module.missing.clone());
            errors.insert(module.module.clone(), take_error(module));
        }
        let refusals = refusals_of(reset);
        // Every chain is judged against the failed set as it stands now, so
        // the outcome does not depend on the reset's order, and a broken chain
        // grounds no wait for another module of this record.
        let standing: BTreeSet<ModuleFullPath> = self.failed_modules.keys().cloned().collect();
        let chains: Vec<(usize, RefusalChain)> = reset
            .iter()
            .enumerate()
            .filter(|(_, m)| m.refusing_dependency.is_some())
            .map(|(index, module)| {
                let chain = refusal_chain(
                    &module.module,
                    |refused| match refusals.get(refused) {
                        Some(dependency) => Some(dependency.clone()),
                        None => self.shared.scheduler.refusing_dependency(refused),
                    },
                    |dependency| standing.contains(dependency),
                );
                (index, chain)
            })
            .collect();
        for (index, chain) in chains {
            let module = &mut reset[index];
            let (error, cause) = match chain {
                RefusalChain::EndsAtFailure => {
                    self.failed_modules.remove(&module.module);
                    continue;
                }
                RefusalChain::Cycle(cycle) => (
                    cycle_error(cycle.clone()),
                    failed_cause(&module.module, Some(cycle)),
                ),
                RefusalChain::Unrefused | RefusalChain::Broken => (
                    take_error(module),
                    failed_cause(&module.module, module.cycle.clone()),
                ),
            };
            let file = self.source_file_of(&module.module);
            self.stand_failed_with(&module.module, &file, cause, module.missing.clone());
            errors.insert(module.module.clone(), error);
        }
        errors
    }
}

/// Why a save does not write over a file changed unseen.
const CHANGED: &str = "it changed on disk since the session last read it, and will be reloaded";

/// A typed form's change of a declared child's visibility.
#[derive(Debug)]
pub(crate) struct VisibilityChange {
    decl: cranelisp_types::ModDecl,
    /// What the module's file is to hold; `None` when it says so already, or
    /// is missing.
    pub(crate) parent: Option<crate::inline_mod::ParentText>,
}

/// `text` with `(mod name)` for each of `mods` it does not declare, placed as
/// a save places a `mod` (§22.3). A text that does not parse is left as it is.
pub(super) fn with_declarations(
    text: &str,
    mods: &[cranelisp_types::ModDecl],
    module: &ModuleFullPath,
) -> String {
    let Ok(forms) = cranelisp_frontend::parse(text) else {
        return text.to_string();
    };
    let declared = crate::process_form::mod_declarations(&forms, module);
    let missing: Vec<cranelisp_types::ModDecl> = mods
        .iter()
        .filter(|decl| !declared.iter().any(|d| d.name == decl.name))
        .cloned()
        .collect();
    crate::save::declarations_into(text, &missing, module).unwrap_or_else(|| text.to_string())
}

/// What `text`, the file of `module`, says of the child `typed` declares that
/// a typed form cannot take: it does not parse, declares the child more than
/// once, or still holds its body.
fn child_fault(
    text: &str,
    typed: &cranelisp_types::ModDecl,
    module: &ModuleFullPath,
) -> Option<String> {
    let Ok(forms) = cranelisp_frontend::parse(text) else {
        return Some("does not parse".to_string());
    };
    let mut held = crate::process_form::mod_declarations(&forms, module);
    held.retain(|held| held.name == typed.name);
    match held.as_slice() {
        [_, _, ..] => Some(format!("declares `{}` more than once", typed.name)),
        [held] if held.inline_body.is_some() => {
            let head = crate::save::mod_head(held);
            let name = &typed.name;
            Some(format!(
                "still holds the body of `{name}`, where `({head} {name})` belongs"
            ))
        }
        _ => None,
    }
}

/// Every module `start` reaches over `graph`'s edges, `start` excluded unless
/// a cycle returns to it, in breadth-first order.
fn reachable_from(
    graph: &HashMap<ModuleFullPath, BTreeSet<ModuleFullPath>>,
    start: &ModuleFullPath,
) -> Vec<ModuleFullPath> {
    let mut seen: HashSet<ModuleFullPath> = HashSet::new();
    let mut order = Vec::new();
    let mut frontier = std::collections::VecDeque::from([start.clone()]);
    while let Some(current) = frontier.pop_front() {
        for dependency in graph.get(&current).into_iter().flatten() {
            if seen.insert(dependency.clone()) {
                order.push(dependency.clone());
                frontier.push_back(dependency.clone());
            }
        }
    }
    order
}

/// The remedy for the module of `file`, refused while `ancestors` (at least
/// one) do not compile. A module with no file has no reference to drop from it.
fn held_remedy(file: Option<&str>, ancestors: &[String]) -> String {
    let named = match ancestors {
        [] | [_] => ancestors.concat(),
        [init @ .., last] => format!("{} and {last}", init.join(", ")),
    };
    let (does, versions, compile, them) = if ancestors.len() == 1 {
        ("does", "a version", "compiles", "the reference to it")
    } else {
        ("do", "versions", "compile", "the references to them")
    };
    let otherwise = match file {
        Some(file) => format!("drop {them} from {file}"),
        None => "restart, which discards what was not saved".to_string(),
    };
    format!(
        " — {named} {does} not compile; save {versions} of {named} that {compile}, or {otherwise}"
    )
}

/// Which modules a refused turn's code runs in.
#[derive(Debug, Clone, Copy)]
enum HeldReach {
    /// The current module and every module it reaches.
    CurrentModule,
    /// Every loaded module.
    EveryLoadedModule,
}

/// Where a refused module's refusal chain ends (`design/int/repl-lifecycle.md`
/// §1.3.1, A refusal chain must end at a failure).
#[derive(Debug, PartialEq, Eq)]
enum RefusalChain {
    /// No dependency refused the attempt: its failure is its own.
    Unrefused,
    /// The chain reaches a module standing failed: the module waits.
    EndsAtFailure,
    /// The chain returns to the module: a cycle whose check never ran
    /// because a fail-fast fired first. Carries the chain, first and last
    /// the module.
    Cycle(Vec<ModuleFullPath>),
    /// The chain stops at a module that neither stands failed nor was
    /// refused, or loops without the module. Waiting would leave no failed
    /// module to release it, so the module stands failed.
    Broken,
}

/// The module that refused each refused module.
type Refusals = HashMap<ModuleFullPath, ModuleFullPath>;

/// The refusals the scheduler held for `reset` modules.
fn refusals_of(reset: &[crate::scheduler::ResetModule]) -> Refusals {
    reset
        .iter()
        .filter_map(|reset| {
            let refusing = reset.refusing_dependency.clone()?;
            Some((reset.module.clone(), refusing))
        })
        .collect()
}

/// Follow `module`'s refusing dependencies until one stands failed.
fn refusal_chain(
    module: &ModuleFullPath,
    refusing: impl Fn(&ModuleFullPath) -> Option<ModuleFullPath>,
    stands_failed: impl Fn(&ModuleFullPath) -> bool,
) -> RefusalChain {
    let Some(mut current) = refusing(module) else {
        return RefusalChain::Unrefused;
    };
    let mut chain = vec![module.clone()];
    loop {
        if current == *module {
            chain.push(current);
            return RefusalChain::Cycle(chain);
        }
        if stands_failed(&current) {
            return RefusalChain::EndsAtFailure;
        }
        if chain.contains(&current) {
            return RefusalChain::Broken;
        }
        chain.push(current.clone());
        match refusing(&current) {
            Some(next) => current = next,
            None => return RefusalChain::Broken,
        }
    }
}

/// The circular-dependency diagnostic for a refusal chain that closes a cycle.
/// The cause of `module`'s own failure: the cycle it is on, unless the cycle
/// closes through the prelude, which is refused as before (§25.2, item 1).
fn failed_cause(module: &ModuleFullPath, cycle: Option<Vec<ModuleFullPath>>) -> FailureCause {
    let prelude = ModuleFullPath::from("prelude");
    match cycle {
        Some(cycle) if cycle.contains(module) && !cycle.contains(&prelude) => {
            FailureCause::Cycle(cycle)
        }
        _ => FailureCause::FailedSource,
    }
}

fn cycle_error(cycle: Vec<ModuleFullPath>) -> CranelispError {
    CranelispError::ModuleError {
        message: format!(
            "circular dependency detected: {}",
            crate::scheduler::CycleError { cycle }.render()
        ),
        location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
    }
}

/// Replace `module`'s earlier outcome in `outcomes`, or append its first.
fn record_outcome(
    outcomes: &mut Vec<ReloadOutcome>,
    module: &ModuleFullPath,
    file: &Path,
    status: ReloadStatus,
) {
    let outcome = ReloadOutcome {
        module: module.clone(),
        file: file.to_path_buf(),
        has_file: true,
        status,
    };
    match outcomes.iter_mut().find(|prior| prior.module == *module) {
        Some(prior) => *prior = outcome,
        None => outcomes.push(outcome),
    }
}

/// The recurrence stop's decision (`design/int/repl-lifecycle.md` §1.2): the
/// module set of a non-empty follow-on `pending` that `followed` has already
/// seen, else `None` after recording it.
fn recurring_follow_on(
    followed: &mut HashSet<BTreeSet<ModuleFullPath>>,
    pending: &[(ModuleFullPath, PathBuf)],
) -> Option<BTreeSet<ModuleFullPath>> {
    if pending.is_empty() {
        return None;
    }
    let follow_on: BTreeSet<ModuleFullPath> =
        pending.iter().map(|(module, _)| module.clone()).collect();
    if followed.insert(follow_on.clone()) {
        None
    } else {
        Some(follow_on)
    }
}

/// Pool every compiled owner `table` holds — callables, overload arms,
/// instances and macro clauses — as a frozen entry, before the displaced table
/// can drop (`design/int/session-transaction.md` §6.1, §7.3.1).
fn retain_compiled_owners(
    pool: &crate::redefine::RetentionPool,
    module: &ModuleFullPath,
    table: &SessionSymbolTable,
) {
    let mut retained = pool.lock().unwrap_or_else(|e| e.into_inner());
    for (target, arm) in table.codegen_targets() {
        let owner = match &target {
            cranelisp_types::CallableTarget::Binding(owner)
            | cranelisp_types::CallableTarget::OverloadArm { owner, .. }
            | cranelisp_types::CallableTarget::MacroClause { owner, .. } => owner,
            _ => continue,
        };
        if let Life::Concrete {
            slot,
            realization: Realization::Body {
                code: Some(code), ..
            },
            ..
        } = &arm.life
        {
            retained.push(crate::redefine::RetainedCode::frozen(
                module,
                &owner.symbol,
                Some(slot.index()),
                code.clone(),
            ));
        }
    }
}

/// Reload selection's graph: each module's reload edges together with the
/// derived ancestors of each module they name
/// (`design/int/s127-module-load-drive.md` §5), so a save of an ancestor that
/// changes a declaration selects the module that asked through it. Over-
/// selection costs a recompile. Order and the cycle checks read the reload
/// edges alone.
fn with_derived_ancestors(
    graph: &HashMap<ModuleFullPath, BTreeSet<ModuleFullPath>>,
) -> HashMap<ModuleFullPath, BTreeSet<ModuleFullPath>> {
    use crate::cache::dependency_record::derived_ancestors;
    graph
        .iter()
        .map(|(module, edges)| {
            let mut selected = edges.clone();
            selected.extend(
                edges
                    .iter()
                    .flat_map(|edge| derived_ancestors(module, edge)),
            );
            (module.clone(), selected)
        })
        .collect()
}

/// Topologically order a complete reload plan after condensing its strongly
/// connected components over `graph`'s edges. Members of one component use
/// lexical order only inside that indivisible unit.
fn order_reload_modules(
    modules: Vec<(ModuleFullPath, PathBuf)>,
    graph: &HashMap<ModuleFullPath, BTreeSet<ModuleFullPath>>,
) -> Vec<(ModuleFullPath, PathBuf)> {
    fn finish_order(
        node: usize,
        edges: &[Vec<usize>],
        seen: &mut [bool],
        finished: &mut Vec<usize>,
    ) {
        if std::mem::replace(&mut seen[node], true) {
            return;
        }
        for &next in &edges[node] {
            finish_order(next, edges, seen, finished);
        }
        finished.push(node);
    }

    fn collect_component(
        node: usize,
        reverse: &[Vec<usize>],
        component: usize,
        assigned: &mut [Option<usize>],
        members: &mut Vec<usize>,
    ) {
        if assigned[node].is_some() {
            return;
        }
        assigned[node] = Some(component);
        members.push(node);
        for &next in &reverse[node] {
            collect_component(next, reverse, component, assigned, members);
        }
    }

    if modules.len() < 2 {
        return modules;
    }
    let index = modules
        .iter()
        .enumerate()
        .map(|(index, (module, _))| (module.clone(), index))
        .collect::<HashMap<_, _>>();
    let mut edges = vec![Vec::new(); modules.len()];
    let mut reverse = vec![Vec::new(); modules.len()];
    for (consumer_index, (consumer, _)) in modules.iter().enumerate() {
        let Some(dependencies) = graph.get(consumer) else {
            continue;
        };
        for dependency_index in dependencies
            .iter()
            .filter_map(|dependency| index.get(dependency))
        {
            edges[*dependency_index].push(consumer_index);
            reverse[consumer_index].push(*dependency_index);
        }
    }

    let mut seen = vec![false; modules.len()];
    let mut finished = Vec::with_capacity(modules.len());
    for node in 0..modules.len() {
        finish_order(node, &edges, &mut seen, &mut finished);
    }
    let mut assigned = vec![None; modules.len()];
    let mut components = Vec::<Vec<usize>>::new();
    while let Some(node) = finished.pop() {
        if assigned[node].is_some() {
            continue;
        }
        let component = components.len();
        let mut members = Vec::new();
        collect_component(node, &reverse, component, &mut assigned, &mut members);
        components.push(members);
    }

    let component_of = |node: usize| match assigned[node] {
        Some(component) => component,
        None => unreachable!("invariant: every reload plan node is assigned a component"),
    };
    let mut component_edges = vec![HashSet::new(); components.len()];
    let mut indegree = vec![0usize; components.len()];
    for (dependency, consumers) in edges.iter().enumerate() {
        let dependency_component = component_of(dependency);
        for &consumer in consumers {
            let consumer_component = component_of(consumer);
            if dependency_component != consumer_component
                && component_edges[dependency_component].insert(consumer_component)
            {
                indegree[consumer_component] += 1;
            }
        }
    }

    let component_key = |component: usize| {
        components[component]
            .iter()
            .map(|&member| modules[member].0.as_ref())
            .min()
            .unwrap_or("")
    };
    let mut ready = indegree
        .iter()
        .enumerate()
        .filter_map(|(component, degree)| (*degree == 0).then_some(component))
        .collect::<Vec<_>>();
    let mut component_order = Vec::with_capacity(components.len());
    while !ready.is_empty() {
        ready.sort_by(|left, right| component_key(*left).cmp(component_key(*right)));
        let component = ready.remove(0);
        component_order.push(component);
        for &consumer in &component_edges[component] {
            indegree[consumer] -= 1;
            if indegree[consumer] == 0 {
                ready.push(consumer);
            }
        }
    }

    let mut slots = modules.into_iter().map(Some).collect::<Vec<_>>();
    let mut ordered = Vec::with_capacity(slots.len());
    for component in component_order {
        let mut members = components[component].clone();
        members.sort_by(|left, right| {
            let name = |member: &usize| slots[*member].as_ref().map(|(module, _)| module.clone());
            name(left).cmp(&name(right))
        });
        ordered.extend(
            members
                .into_iter()
                .filter_map(|member| slots[member].take()),
        );
    }
    ordered
}

/// Whether no file is at `path`, so its module's definitions are in the session
/// alone: the file was never written, or was deleted since. A file that is
/// there and cannot be read is not missing.
fn is_missing(path: &Path) -> bool {
    matches!(path.try_exists(), Ok(false))
}

/// One module's outcome in a reload plan (`design/int/repl-lifecycle.md` §1.2,
/// Three outcomes).
pub(crate) struct ReloadOutcome {
    pub(crate) module: ModuleFullPath,
    file: PathBuf,
    /// Whether the outcome is of `file`: a module whose file is missing is
    /// rebuilt from its kept text ([`super::UnsavedText`]).
    has_file: bool,
    pub(crate) status: ReloadStatus,
}

/// A reload plan's outcomes and the members of each cycle it settled
/// (`design/int/repl-lifecycle.md` §1.2, Settling a cycle by a fresh load).
pub(crate) struct ReloadRun {
    pub(crate) outcomes: Vec<ReloadOutcome>,
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) settled_cycles: Vec<BTreeSet<ModuleFullPath>>,
}

#[cfg(test)]
impl ReloadRun {
    pub(crate) fn notices(&self) -> Vec<String> {
        self.outcomes
            .iter()
            .filter_map(ReloadOutcome::notice)
            .collect()
    }
}

/// A plan member's attempt: settled, or deferred until the member that
/// refused it settles (`design/int/repl-lifecycle.md` §1.2, Refused by a later
/// member).
pub(crate) enum Attempt {
    Settled(ReloadStatus),
    Deferred(Deferral),
}

/// A plan member's attempt with the outcome of each module it newly left
/// standing failed.
pub(crate) struct ReloadAttempt {
    pub(crate) attempt: Attempt,
    newly_failed: Vec<ReloadOutcome>,
}

impl ReloadAttempt {
    fn settled(status: ReloadStatus) -> Self {
        ReloadAttempt {
            attempt: Attempt::Settled(status),
            newly_failed: Vec::new(),
        }
    }
}

/// A plan member whose outcome waits for `refusing`, a member the same pass
/// has not settled.
pub(crate) struct Deferral {
    refusing: ModuleFullPath,
    standing: Unsettled,
}

impl Deferral {
    fn is_cycle(&self) -> bool {
        matches!(self.standing, Unsettled::Refused { cycle: true, .. })
    }
}

/// How a deferred member stands until its refusing member settles.
pub(crate) enum Unsettled {
    /// Its attempt was refused, with the error and cause it stands failed
    /// with if its refusal chain does not end at a failure.
    Refused {
        error: Box<CranelispError>,
        cause: FailureCause,
        /// Whether the attempt failed on a module cycle, the one failure the
        /// recurrence stop reports as its own.
        cycle: bool,
    },
    /// It reaches a failed module the pass rebuilds later and was held
    /// waiting without an attempt (§1.2, Waiting on a later member).
    Waiting,
}

/// A deferred attempt and the plan member it belongs to.
struct DeferredAttempt {
    module: ModuleFullPath,
    file: PathBuf,
    deferral: Deferral,
}

/// How a plan member ended. Only `Rebuilt` counts as success for the order
/// check and `/mod`.
pub(crate) enum ReloadStatus {
    /// The module compiled from its saved file.
    Rebuilt,
    /// The module stands failed with its own error.
    Failed(Box<CranelispError>),
    /// The module waits on a dependency standing failed.
    Waiting,
}

impl ReloadStatus {
    pub(crate) fn is_rebuilt(&self) -> bool {
        matches!(self, ReloadStatus::Rebuilt)
    }
}

impl ReloadOutcome {
    /// The §14 notification (`repl/spec/14-file-watching.md` §14.3):
    /// `[updated: <file>]`, or `[errors: <file>]` and the indented error. A
    /// waiting module is not reported (§14.5). A module with no file has none
    /// to report updated, and its errors stand under its own name.
    pub(crate) fn notice(&self) -> Option<String> {
        let name = if self.has_file {
            file_display_name(&self.file, &self.module)
        } else {
            self.module.as_ref()
        };
        match &self.status {
            ReloadStatus::Rebuilt => self.has_file.then(|| format!("[updated: {name}]")),
            ReloadStatus::Failed(error) => Some(failure_notice(name, error)),
            ReloadStatus::Waiting => None,
        }
    }
}

impl CompilerSession {
    /// Record a failed load of a child whose body a typed turn wrote, as a
    /// failing save leaves it: each module stands failed, and its notice.
    pub(crate) fn stand_failed_load(
        &mut self,
        reset: &mut [crate::scheduler::ResetModule],
    ) -> Vec<String> {
        let errors: BTreeMap<_, _> = self.record_failed_load(reset).into_iter().collect();
        errors
            .iter()
            .map(|(module, error)| {
                let file = self.source_file_of(module);
                failure_notice(file_display_name(&file, module), error)
            })
            .collect()
    }
}

/// The §14.3 failure notification of the module or file `name`:
/// `[errors: <name>]` and its own indented error. The reload notice and the
/// startup report share it.
fn failure_notice(name: &str, error: &dyn std::fmt::Display) -> String {
    format!("[errors: {name}]\n  {error}")
}

impl CompilerSession {
    /// Regenerate the backing .cl file for the current module.
    ///
    /// Called after successful eval of a definition (defn, deftype, deftrait,
    /// impl, defmacro) or structural change (import, mod, platform).
    /// Reads the current module's symbol table and structural metadata,
    /// generates source text, and writes atomically.
    ///
    /// A save that fails leaves the session as it is, and its error for
    /// [`Self::take_save_error`].
    ///
    /// S78: the former post-write republish into `SharedState::module_sexps`
    /// is gone — that cross-thread parking map is deleted. A persistent worker
    /// only typechecks a module from sexps that ride its scheduler work packet
    /// (`register_module` / `re_register_module`), so there is no shared sexps
    /// entry to keep current and no "no parsed sexps for module" residue to
    /// guard against.
    /// The startup restore notice (FIXME 0674, `repl/spec.md` §15.2.2). When REPL
    /// startup restores a **non-empty** backing file for `module`, returns
    /// `; resumed N definitions from <file>` where N is the count of restored
    /// **definitions** (§15.7 persisted forms — `defn`/`def`/`deftype`/`deftrait`/
    /// `defmacro`/`impl`/`const`, not transient expressions). Returns `None`
    /// (SUPPRESSED) when the backing file is **absent or empty**, so a first
    /// session in an empty directory reaches the prompt with no extra output
    /// (fresh-dir transcripts stay byte-identical, §6.2). Startup-only chrome —
    /// never persisted, never part of a value/definition response. REPL-only.
    ///
    /// After a failed start, `recovery` says whether the entry compiled; when
    /// it did not, there is no notice (`design/int/repl-lifecycle.md` §1.3.1,
    /// Startup, Restore notice).
    pub fn startup_restore_notice(
        &self,
        module: &ModuleFullPath,
        recovery: Option<&StartupRecovery>,
    ) -> Option<String> {
        if recovery.is_some_and(|recovery| !recovery.entry_compiled) {
            return None;
        }
        let file_path = self.backing_file_path_for(module);
        let source = std::fs::read_to_string(&file_path).ok()?;
        let count = restored_definition_count(&source)?;
        let name = file_path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("the backing file");
        let plural = if count == 1 {
            "definition"
        } else {
            "definitions"
        };
        Some(format!("; resumed {count} {plural} from {name}"))
    }

    /// Whether the backing file at `path` was changed by a save the session
    /// has not loaded: it exists, and its state on disk, from `on_disk`,
    /// differs from the state the session last recorded for it
    /// (`design/int/repl-lifecycle.md` §1.3.1, Write chokepoint, Unseen save).
    /// Then nothing may write it: the user's bytes win, and the watcher
    /// reloads the file. A missing file is written. A module registered with
    /// no file records it absent, so one created later differs from its record.
    fn unseen_save(&self, path: &Path, on_disk: &std::io::Result<String>) -> Option<UnseenSave> {
        let state = crate::watch::FileState::of_read(on_disk)?;
        match self.shared.recorded_source(path) {
            // Every registration records a state, so a module with a file to
            // save always has one; the file is kept rather than overwritten.
            None => Some(UnseenSave::Unrecorded),
            Some(recorded) if recorded != state => Some(UnseenSave::Changed),
            Some(_) => None,
        }
    }

    /// Resolve `module`'s backing `.cl` path — the typecheck product's recorded
    /// path, else the project-root file the module mapping names (the
    /// fresh-session default; `design/int/repl-lifecycle.md` §6). Shared by
    /// [`Self::regenerate_backing_file`] and [`Self::startup_restore_notice`].
    pub(crate) fn backing_file_path_for(&self, module: &ModuleFullPath) -> std::path::PathBuf {
        self.shared
            .typecheck_products
            .get(module)
            .and_then(|tp| tp.file_path.clone())
            .unwrap_or_else(|| {
                crate::pipeline::project_root_candidate(module, &self.shared.project_root)
            })
    }

    /// Owe what the turn installed to its module's file, and write it
    /// (`design/int/s130-src-defects.md` §32). A turn whose inline `mod`
    /// saved its children into a module that stands failed or waits owes
    /// only their declaration (§35).
    pub fn regenerate_backing_file(&mut self) {
        self.owe_turn();
        self.settle_files();
    }

    /// Owe the turn's definitions and declarations to its module's file.
    pub(crate) fn owe_turn(&mut self) {
        self.take_compiled_texts();
        let module = self.current_module_path();
        if !self.typed_children.is_empty()
            && (self.stands_failed(&module) || self.shared.scheduler.is_failed(&module))
        {
            self.declare_typed_children();
            return;
        }
        let held = self.held_texts.entry(module.clone()).or_default();
        let installed = self.turn_record.installed().iter();
        held.fresh = true;
        held.definitions
            .extend(installed.filter(|symbol| symbol.module == module).cloned());
        held.declarations
            .extend(self.turn_record.declarations().iter().cloned());
    }

    /// Keep the error of a failed save of `module`, counting everything it
    /// owes (`repl/spec/15-session-persistence.md` §15.1).
    fn record_save_error(&mut self, module: &ModuleFullPath, reason: &str) {
        let path = self.backing_file_path_for(module);
        let (unsaved, pronoun) = self
            .held_texts
            .get(module)
            .map_or_else(|| self.turn_record.unsaved(), HeldText::unsaved);
        // Each file's error is kept, and the same error is told once.
        let error = format!(
            "failed to save {}: {reason}; {unsaved}; until saved, a reload from an existing \
             backing file or a restart loses {pronoun}.",
            path.display()
        );
        self.save_error = match self.save_error.take() {
            Some(kept) if kept.lines().any(|line| line == error) => Some(kept),
            Some(kept) => Some(format!("{kept}\n{error}")),
            None => Some(error),
        };
    }

    /// The save error the last turn owes. Whoever shows a turn's answer takes
    /// this and shows it next, whatever the answer was.
    pub fn take_save_error(&mut self) -> Option<String> {
        self.save_error.take()
    }

    /// Write `source` to `path` as the session's own save of `module`, and
    /// return its hash. The written state is recorded, so the watcher does not
    /// report it as a change (`design/int/session-persistence.md` §4;
    /// `design/int/repl-lifecycle.md` §1.2, Content hash), and the file is
    /// registered so that the watcher finds its module. A failed write records
    /// nothing, and neither does one whose file is no longer `on_disk`.
    fn write_source(
        &self,
        module: &ModuleFullPath,
        path: &Path,
        source: &str,
        on_disk: Option<&str>,
    ) -> Result<String, crate::source_file::NotWritten> {
        let hash = cranelisp_backend::cache::manifest::hash_source(source);
        crate::source_file::write(path, source, on_disk)?;
        self.shared
            .record_source(path, crate::watch::FileState::Source(hash.clone()));
        if let Ok(canonical) = path.canonicalize() {
            self.shared
                .file_to_module
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .insert(canonical, module.clone());
        }
        Ok(hash)
    }

    /// Make `edit` in `module`'s file and then in its table, or refuse with
    /// the reason, having changed neither (`design/int/s130-src-defects.md`
    /// §22.2). `Ok` is returned only after the file is written.
    ///
    /// The edited fields are serialised, so the edit takes the module's
    /// bracket: no `.meta.json` holds the edit under the old file's key
    /// (`design/int/int.md` §7.7, *Edits of persisted fields take the
    /// bracket*).
    #[cfg(feature = "agent")]
    pub(crate) fn save_document_edit(
        &mut self,
        module: &ModuleFullPath,
        edit: &crate::save::document_edit::DocumentEdit,
    ) -> Result<(), String> {
        // The write chokepoint, as `regenerate_backing_file` has it.
        if let Some(refusal) = self
            .session_lock_refusal()
            .or_else(|| self.ancestor_held_refusal())
        {
            return Err(refusal);
        }
        let open = self.shared.scheduler.open_object_generation(module);
        debug_assert!(
            self.shared.scheduler.holds(&open),
            "documentation edited under a closed generation"
        );
        match self.write_document_edit(&open, edit) {
            Ok(()) => {
                open.close(&self.shared.scheduler);
                Ok(())
            }
            Err(refusal) => {
                open.restore(&self.shared.scheduler);
                Err(refusal)
            }
        }
    }

    /// [`Self::save_document_edit`] inside its bracket: the file, then the
    /// table and the function's record, then the module's key.
    #[cfg(feature = "agent")]
    fn write_document_edit(
        &self,
        open: &crate::scheduler::OpenGeneration,
        edit: &crate::save::document_edit::DocumentEdit,
    ) -> Result<(), String> {
        use crate::save::document_edit::{DocumentEdit, EditedRecord, edited_source};

        let module = open.module();
        let path = self.backing_file_path_for(module);
        let file = path
            .strip_prefix(&self.shared.project_root)
            .unwrap_or(&path)
            .display();
        let not_saved = |reason: String| format!("could not save {file}: {reason}");

        let Some(table) = self.shared.symbol_tables.get(module).map(|st| st.clone()) else {
            return Err(format!("module '{module}' is not loaded"));
        };
        let changed = || {
            not_saved(
                "it changed on disk since the session last read it; it is kept and will be \
                 reloaded"
                    .to_string(),
            )
        };
        let on_disk = crate::source_file::look_text(&path);
        match self.unseen_save(&path, &on_disk) {
            None => {}
            Some(UnseenSave::Unrecorded) => {
                return Err(not_saved("the session has not read it".to_string()));
            }
            Some(UnseenSave::Changed) => return Err(changed()),
        }
        let read = on_disk.as_ref().ok().cloned();

        // A table that was behind its file before the edit still is after it.
        let mut agrees =
            self.shared.cache.agreement(module) == crate::session_setup::FileAgreement::Agrees;
        let introspection = self.shared.introspection.as_ref();
        let old = match on_disk {
            Ok(old) => {
                // The records still missing take their positions from the text
                // the others' positions are from, so before it changes.
                if let Some(introspection) = introspection {
                    crate::save::rehydrate_introspection_from_source(
                        &table,
                        introspection,
                        module,
                        &old,
                    );
                }
                old
            }
            // No file yet: the edit is made in the whole text a save would
            // write, so the file it makes and the table agree.
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                agrees = true;
                crate::save::saved_source(&table, introspection, module, None).map_err(not_saved)?
            }
            Err(error) => return Err(not_saved(error.to_string())),
        };

        let (authored, edited_record) = match edit {
            DocumentEdit::Preamble(_) => (None, None),
            DocumentEdit::Docstring { symbol, .. } => introspection
                .and_then(|records| {
                    records.get(&FQSymbol {
                        module: module.clone(),
                        symbol: symbol.clone(),
                    })
                })
                .and_then(|record| {
                    let authored = crate::save::authored_form(&record)?;
                    let edited = EditedRecord::of(&record, &authored, edit, module);
                    Some((Some(authored), edited))
                })
                .unwrap_or_default(),
        };
        let source = edited_source(&old, edit, module, authored.as_ref()).map_err(not_saved)?;
        let hash = self
            .write_source(module, &path, &source, read.as_deref())
            .map_err(|error| match error {
                crate::source_file::NotWritten::Changed => changed(),
                error => not_saved(error.to_string()),
            })?;
        self.shared
            .symbol_tables
            .get_mut(module)
            .ok_or_else(|| "no table".to_string())
            .and_then(|mut table| edit.apply(&mut table))
            .expect("invariant: the edited definition is in the module's table");
        if let (Some(introspection), Some(record)) = (introspection, edited_record) {
            record.install(introspection, module);
        }
        if agrees {
            self.shared.cache.record_regenerated_source(open, &hash);
        }
        Ok(())
    }

    /// `module`'s file and table agree: no record holds a form the file
    /// lost, so none is superseded (`design/int/s130-src-defects.md` §22.3).
    fn file_read_or_written(&self, module: &ModuleFullPath) {
        if let Some(introspection) = self.shared.introspection.as_ref() {
            for mut record in introspection.iter_mut() {
                if record.key().module == *module {
                    record.superseded = None;
                    record.retyped = false;
                }
            }
        }
    }

    /// Fill the records of `module` that hold no authored form from the text
    /// it was read from, before a turn replaces one, so the save knows the
    /// form it replaced (`design/int/s130-src-defects.md` §22.3, *The
    /// superseded form*). A module whose entries are all recorded is not read.
    pub(crate) fn record_file_forms(&self, module: &ModuleFullPath) {
        let Some(introspection) = self.shared.introspection.as_ref() else {
            return;
        };
        // A table another thread holds is not waited for: a turn refused at
        // its parse reads none (`design/int/s117-conformance-recovery.md`
        // §2.4.1), and the save fills what is missing then.
        let Some(table) = self
            .shared
            .symbol_tables
            .try_get(module)
            .try_unwrap()
            .map(|st| st.clone())
        else {
            return;
        };
        if !crate::save::has_unrecorded_entries(&table, introspection, module) {
            return;
        }
        if let Some(text) = self.read_text(module) {
            crate::save::rehydrate_introspection_from_source(&table, introspection, module, &text);
        }
    }

    /// The text `module` was read from, else its file's.
    fn read_text(&self, module: &ModuleFullPath) -> Option<String> {
        match self.shared.scheduler.source_text(module) {
            Some(text) => Some(text.as_str().to_string()),
            None => crate::source_file::look_text(&self.backing_file_path_for(module)).ok(),
        }
    }

    /// Fill the records of `symbols` in `module` from the text it was read
    /// from, over what a turn refused by §9.6.1 changed, so a later save writes
    /// the file's forms (`design/int/s130-src-defects.md` §22.4, rule 3). A
    /// record the text does not define keeps its own.
    pub(crate) fn refill_file_forms(&self, module: &ModuleFullPath, symbols: &[FQSymbol]) {
        let Some(introspection) = self.shared.introspection.as_ref() else {
            return;
        };
        let table = self.shared.symbol_tables.try_get(module).try_unwrap();
        let (Some(table), Some(text)) = (table.map(|st| st.clone()), self.read_text(module)) else {
            return;
        };
        let mut kept = Vec::new();
        for symbol in symbols.iter().filter(|symbol| symbol.module == *module) {
            if let Some(mut record) = introspection.get_mut(symbol) {
                let fields = (
                    record.sexp.take(),
                    record.source.take(),
                    record.superseded.take(),
                );
                kept.push((symbol.clone(), fields, std::mem::take(&mut record.retyped)));
            }
        }
        crate::save::rehydrate_introspection_from_source(&table, introspection, module, &text);
        for (symbol, (sexp, source, superseded), retyped) in kept {
            if let Some(mut record) = introspection.get_mut(&symbol)
                && record.sexp.is_none()
            {
                (record.sexp, record.source) = (sexp, source);
                (record.superseded, record.retyped) = (superseded, retyped);
            }
        }
    }

    /// A live module's text: `base`, the file's or the held text, with the
    /// table's changes and what is owed made in it (§22.4, §32). The held
    /// text takes it whether or not the write works.
    fn table_text(
        &mut self,
        module: &ModuleFullPath,
        st: &SessionSymbolTable,
        base: Option<&str>,
    ) -> Result<String, String> {
        // Entries installed from the backing file (cache restore, or a fresh
        // load of declarations) have no authored-form records; the file they
        // were installed from supplies them (session-persistence.md §2.4.2).
        if let Some(intro) = self.shared.introspection.as_ref()
            && let Some(backing_source) = base
        {
            crate::save::rehydrate_introspection_from_source(st, intro, module, backing_source);
        }
        let source =
            crate::save::saved_source(st, self.shared.introspection.as_ref(), module, base)?;
        let held = self.held_texts.entry(module.clone()).or_default();
        let source = with_declarations(&source, &held.mods, module);
        held.text = Some(source.clone());
        Ok(source)
    }

    /// The one writer of a module's file (`design/int/s130-src-defects.md`
    /// §32): its text made from the held text and the table `st` when it is
    /// live; else its held text, or, for a file that failed on its own save,
    /// that file's bytes with what is owed. An unseen save, a refused render,
    /// empty source or a write failure stops it.
    fn write_backing_file(
        &mut self,
        module: &ModuleFullPath,
        st: Option<&SessionSymbolTable>,
        on_disk: std::io::Result<String>,
    ) -> BackingWrite {
        // Get the backing file path (typecheck-product-recorded, else default).
        let file_path = self.backing_file_path_for(module);

        // The one read of the backing file, `on_disk`, serves the unseen-save
        // check and rehydration.
        if self.unseen_save(&file_path, &on_disk).is_some() {
            return BackingWrite::Failed(CHANGED.to_string());
        }

        // A file missing or that cannot be opened is written from the held
        // text.
        let held_text = self
            .held_texts
            .get(module)
            .and_then(|held| held.text.clone())
            .filter(|text| !text.is_empty());
        let (read, base) = match &on_disk {
            Ok(text) => (Some(text.as_str()), Some(text.as_str())),
            Err(error)
                if error.kind() == std::io::ErrorKind::NotFound
                    || crate::watch::cannot_open(error) =>
            {
                (None, held_text.as_deref())
            }
            Err(error) => return BackingWrite::Failed(error.to_string()),
        };
        // A file that cannot be opened, of a module with no accepted text, is
        // not written over (REPL §14.9).
        if let Err(error) = &on_disk
            && crate::watch::cannot_open(error)
            && self
                .held_texts
                .get(module)
                .is_some_and(|held| held.text.is_none())
        {
            return BackingWrite::Failed(error.to_string());
        }
        // The text: a live module's from its table; a module failed or
        // waiting has its held text whole, but a file that failed on its own
        // save, which the session has not accepted, keeps its bytes and takes
        // only what is owed.
        let (source, own_save) = match st {
            Some(st) => match self.table_text(module, st, base) {
                Ok(source) => (source, false),
                Err(reason) => return BackingWrite::Failed(reason),
            },
            None => {
                // The file is the user's when it is neither the text the
                // session last accepted nor the held text.
                let held = &self.held_texts[module];
                match (read, &held.text) {
                    (Some(file), Some(text))
                        if file != text && held.accepted.as_deref() != Some(file) =>
                    {
                        (with_declarations(file, &held.mods, module), true)
                    }
                    (_, Some(text)) => (text.clone(), false),
                    (file, None) => (
                        with_declarations(file.unwrap_or_default(), &held.mods, module),
                        true,
                    ),
                }
            }
        };

        // Skip writing empty source (no user-defined content).
        if st.is_some() && read.is_none() && source.trim().is_empty() {
            return BackingWrite::NothingToSave;
        }

        // A text with nothing to change is not written; the module's key is
        // recorded as after a write.
        let hash = if read == Some(source.as_str()) {
            cranelisp_backend::cache::manifest::hash_source(&source)
        } else {
            match self.write_source(module, &file_path, &source, read) {
                Ok(hash) => hash,
                Err(crate::source_file::NotWritten::Changed) => {
                    return BackingWrite::Failed(CHANGED.to_string());
                }
                Err(error) => return BackingWrite::Failed(error.to_string()),
            }
        };
        // The user's text that does not parse took no declaration, so each stays
        // owed.
        let took = !own_save || cranelisp_frontend::parse(&source).is_ok();
        if let Some(held) = self.held_texts.get_mut(module) {
            if took {
                held.paid();
            }
            // The file is now the session's text, unless it kept the user's
            // bytes.
            if !own_save {
                held.accepted = Some(source.clone());
            }
        }
        if st.is_none() {
            if !own_save && read != Some(source.as_str()) {
                // Recorded as absent, the next poll loads it as a new file.
                self.shared
                    .record_source(&file_path, crate::watch::FileState::Absent);
                self.compare_recorded_sources_at_next_poll();
            }
            return BackingWrite::Written;
        }
        self.file_read_or_written(module);

        // The table's positions are not the written file's, so the module is
        // keyed so that no start accepts its stored entry
        // (`design/int/int.md` §7.6.5). The `.o`/`.meta` pair is still
        // rewritten from the live table, and `/quit`'s `wait_object_complete`
        // drains it (session-transaction.md §8.2).
        // Opened before the hash changes (`design/int/int.md` §7.7, step 2);
        // the close then queues the rewrite.
        self.key_to_written_source(module, &hash);

        // S78: the former `module_sexps[module]` republish is gone — there is
        // no shared sexps map to keep current. A persistent worker only
        // typechecks `module` from sexps that ride its scheduler work packet
        // (`register_module` / `re_register_module`), and the REPL eval path
        // re-derives from the form it is processing; neither reads a shared
        // map. The H5 "no parsed sexps for module" residue this republish
        // guarded cannot occur (the map it republished into is deleted).
        BackingWrite::Written
    }

    /// Key `module`'s stored entry to its written file's `hash`, and queue it.
    fn key_to_written_source(&self, module: &ModuleFullPath, hash: &str) {
        let open = self.shared.scheduler.open_object_generation(module);
        debug_assert!(
            self.shared.scheduler.holds(&open),
            "a hash recorded under a closed generation"
        );
        self.shared.cache.record_regenerated_source(&open, hash);
        open.close(&self.shared.scheduler);
    }

    /// Rebuild `module_path` from its saved file: a whole-file rebuild whose
    /// new generation is exactly what the saved source establishes
    /// (`design/int/session-transaction.md` §7.3; `repl-lifecycle.md` §1.2,
    /// §1.3.1). Visible only to the session's own modules: every other caller
    /// reaches it through [`Self::run_reload_plan`], so no reload runs outside
    /// a plan. `later_members` are the modules the pass rebuilds after it.
    ///
    /// Success
    /// releases the module from the failed set, its established reference and
    /// its failure dependencies. On failure, the modules the attempt newly
    /// left `Failed`, such as a module it newly loaded that failed in its own
    /// source, first run the failed load's record. The module then stands
    /// failed with this attempt's cause, or waits when a dependency standing
    /// failed refused it. A refusal by one of the `unsettled` members, whose
    /// failure is not yet its outcome, defers the outcome until that member
    /// settles.
    pub(in crate::session_v4) fn reload_module(
        &mut self,
        module_path: &ModuleFullPath,
        file_path: &Path,
        later_members: BTreeSet<ModuleFullPath>,
        unsettled: &BTreeSet<ModuleFullPath>,
    ) -> ReloadAttempt {
        let failed_before = self.shared.scheduler.failed_modules();
        let loaded_before = self.loaded_modules();
        let error = match self.rebuild_from_file(module_path, file_path, later_members) {
            Ok(()) => {
                if let Some(refused) =
                    self.settle_rebuild(module_path, &failed_before, &loaded_before)
                {
                    return ReloadAttempt::settled(refused);
                }
                self.ancestor_held.failures.remove(module_path);
                self.ancestor_held.refused.remove(module_path);
                self.failed_modules.remove(module_path);
                self.reload_references.remove(module_path);
                self.failure_dependencies.remove(module_path);
                self.unsaved_texts.remove(module_path);
                self.file_read_or_written(module_path);
                return ReloadAttempt::settled(ReloadStatus::Rebuilt);
            }
            Err(error) => error,
        };
        let dependencies = self.shared.scheduler.failure_dependencies(module_path);
        self.record_failure_dependencies(module_path, dependencies);
        if let Err(hold_error) =
            self.hold_failed_attempt_ancestors(module_path, &failed_before, &loaded_before)
        {
            self.stand_failed(module_path, file_path, FailureCause::FailedSource);
            return ReloadAttempt::settled(ReloadStatus::Failed(Box::new(hold_error)));
        }
        let (newly_failed, reset) = match self.record_newly_failed(module_path, &failed_before) {
            Ok(recorded) => recorded,
            Err(purge_error) => {
                self.stand_failed(module_path, file_path, FailureCause::FailedSource);
                return ReloadAttempt::settled(ReloadStatus::Failed(Box::new(purge_error)));
            }
        };
        // The refusal record belongs to this attempt's generation, so a cause
        // never carries over from an earlier attempt.
        let cause = match self.shared.scheduler.structural_type_refusal(module_path) {
            Some(refusal) => FailureCause::RestartRequired(refusal.type_name),
            None => failed_cause(module_path, self.shared.scheduler.cycle_of(module_path)),
        };
        let attempt = match self.shared.scheduler.refusing_dependency(module_path) {
            Some(refusing) if unsettled.contains(&refusing) => Attempt::Deferred(Deferral {
                refusing,
                standing: Unsettled::Refused {
                    error: Box::new(error),
                    cause,
                    cycle: self.shared.scheduler.cycle_failure(module_path),
                },
            }),
            _ => {
                let status =
                    self.classify_failed_attempt(module_path, file_path, error, cause, &reset);
                Attempt::Settled(status)
            }
        };
        ReloadAttempt {
            attempt,
            newly_failed,
        }
    }

    /// The save route's settle (`design/int/s127-module-load-drive.md` §2.3,
    /// *The save route*), after `module` rebuilt: wait until no load is in
    /// flight; a module newly `Failed` then is an ancestor failure, since every
    /// module `module` waited on had passed. `module` is refused without a
    /// lock: its generation is displaced so its definitions stop resolving,
    /// it is held `Failed` with the ancestor as its refusing dependency, and
    /// each ancestor failure is purged, keeping its watcher mapping, with what
    /// the attempt registered in its subtree unloaded. `None` when nothing
    /// newly failed.
    fn settle_rebuild(
        &mut self,
        module: &ModuleFullPath,
        failed_before: &BTreeSet<ModuleFullPath>,
        loaded_before: &HashSet<ModuleFullPath>,
    ) -> Option<ReloadStatus> {
        self.shared.scheduler.wait_no_load_in_flight();
        let mut held = failed_before.clone();
        held.insert(module.clone());
        let newly: Vec<ModuleFullPath> = self
            .shared
            .scheduler
            .failed_modules()
            .difference(&held)
            .cloned()
            .collect();
        let ancestor = newly
            .iter()
            .find(|failed| self.shared.scheduler.refusing_dependency(failed).is_none())
            .or_else(|| newly.first())?
            .clone();
        if let Err(error) = self.install_declaring_generation(module) {
            return Some(ReloadStatus::Failed(Box::new(error)));
        }
        let reset = match self.hold_ancestor_failures(&newly, &held, loaded_before) {
            Ok(reset) => reset,
            Err(error) => return Some(ReloadStatus::Failed(Box::new(error))),
        };
        let error = reset
            .iter()
            .find(|failed| failed.module == ancestor)
            .and_then(|failed| failed.error.as_ref())
            .map(|error| super::settle::chained_failure(&ancestor, error))
            .unwrap_or_else(|| CranelispError::ModuleError {
                message: format!("module '{ancestor}' failed"),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            });
        // The held error names `module`'s file, or `module` if it has none, so a turn it refuses, and a
        // dependent's chained refusal, name the file to repair or save. Its
        // position is the ancestor's fault.
        let file = self.source_file_of(module);
        let refused = if is_missing(&file) {
            module.to_string()
        } else {
            file.display().to_string()
        };
        self.shared.scheduler.hold_refused_generation(
            module,
            &ancestor,
            CranelispError::ModuleError {
                message: format!(
                    "{refused} is refused until its ancestor '{ancestor}' compiles: {}",
                    crate::scheduler::wrapped_message(&error)
                ),
                location: error.location().clone(),
            },
        );
        self.ancestor_held.refused.insert(module.clone());
        self.record_failure_dependencies(module, [ancestor]);
        Some(ReloadStatus::Failed(Box::new(error)))
    }

    /// Hold `failures`, a reload's ancestor failures, outside the failed set
    /// (`design/int/s127-module-load-drive.md` §2.3, *The ancestor
    /// failures*): reset every `Failed` module outside `keep`, purge each
    /// never-compiled table while keeping its watcher mapping, and unload
    /// what the attempt registered in an ancestor failure's subtree. Returns
    /// the reset modules, whose errors the refusal chains.
    fn hold_ancestor_failures(
        &mut self,
        failures: &[ModuleFullPath],
        keep: &BTreeSet<ModuleFullPath>,
        loaded_before: &HashSet<ModuleFullPath>,
    ) -> Result<Vec<crate::scheduler::ResetModule>, CranelispError> {
        let files: Vec<(ModuleFullPath, PathBuf)> = failures
            .iter()
            .map(|failed| (failed.clone(), self.source_file_of(failed)))
            .collect();
        let (reset, dropped) = self.reset_failed(keep, None);
        dropped?;
        let in_failed_subtree: Vec<ModuleFullPath> =
            super::settle::registered_since(loaded_before, self.loaded_modules())
                .into_iter()
                .filter(|loaded| {
                    failures
                        .iter()
                        .any(|failed| loaded != failed && loaded.is_in_subtree_of(failed))
                })
                .collect();
        self.unload_modules(in_failed_subtree)?;
        self.ancestor_held.failures.extend(files);
        Ok(reset)
    }

    /// The failed attempt's ancestor failures, held apart before the failed
    /// load's record runs over the rest (`design/int/s127-module-load-drive.md`
    /// §2.3, *`X` failed for another cause*): the session locks for what
    /// `module` failed against, never for an ancestor failure beside it.
    fn hold_failed_attempt_ancestors(
        &mut self,
        module: &ModuleFullPath,
        failed_before: &BTreeSet<ModuleFullPath>,
        loaded_before: &HashSet<ModuleFullPath>,
    ) -> Result<(), CranelispError> {
        self.shared.scheduler.wait_no_load_in_flight();
        let newly: BTreeSet<ModuleFullPath> = self
            .shared
            .scheduler
            .failed_modules()
            .into_iter()
            .filter(|failed| failed != module && !failed_before.contains(failed))
            .collect();
        let scheduler = &self.shared.scheduler;
        let failures = super::settle::ancestor_failures(module, &newly, |reader| {
            let mut edges = scheduler.failure_dependencies(reader);
            edges.extend(scheduler.refusing_dependency(reader));
            edges
        });
        if failures.is_empty() {
            return Ok(());
        }
        let keep: BTreeSet<ModuleFullPath> = scheduler
            .failed_modules()
            .into_iter()
            .filter(|failed| !failures.contains(failed))
            .collect();
        let failures: Vec<ModuleFullPath> = failures.into_iter().collect();
        self.hold_ancestor_failures(&failures, &keep, loaded_before)
            .map(|_| ())
    }

    /// Unload each ancestor failure that no module's reload edges, or their
    /// derived ancestors, reach any longer: the save that dropped the last
    /// reference releases it (`design/int/s127-module-load-drive.md` §2.3,
    /// *Release*). So is a failed module with no held text and no file
    /// (`design/int/s130-src-defects.md` §32, row 8).
    fn release_unreached_ancestor_failures(&mut self) {
        let gone: Vec<ModuleFullPath> = self
            .failed_modules
            .iter()
            .filter(|(module, failed)| {
                **module != self.shared.entry_module
                    && is_missing(&failed.file)
                    && self
                        .held_texts
                        .get(*module)
                        .is_none_or(|held| held.text.is_none())
            })
            .map(|(module, _)| module.clone())
            .collect();
        if self.ancestor_held.failures.is_empty() && gone.is_empty() {
            return;
        }
        let selection = with_derived_ancestors(&self.reload_edge_graph());
        let unreached: Vec<ModuleFullPath> = self
            .ancestor_held
            .failures
            .keys()
            .chain(&gone)
            .filter(|failure| {
                !selection
                    .iter()
                    .any(|(reader, edges)| reader != *failure && edges.contains(*failure))
            })
            .cloned()
            .collect();
        for module in gone.iter().filter(|module| !unreached.contains(module)) {
            let asker = selection
                .iter()
                .find(|(reader, edges)| *reader != module && edges.contains(module))
                .map(|(reader, _)| self.source_file_of(reader));
            if let (Some(failed), Some(asker)) = (self.failed_modules.get_mut(module), asker) {
                failed.cause = FailureCause::Missing {
                    module: module.clone(),
                    file: failed.file.clone(),
                    asked: Asked::StillImportedBy(asker),
                };
            }
        }
        if let Err(error) = self.unload_modules(unreached) {
            crate::observability::record_module_event(
                crate::observability::SchedulerTraceTag::ClearModuleState,
                &format!("release failed: {error}"),
            );
        }
    }

    /// Run the failed load's record over the modules `module`'s failed attempt
    /// newly left `Failed`: those `Failed` now that were not in `failed_before`,
    /// other than `module` (`repl-lifecycle.md` §1.3.1, Set sites). They are
    /// reset, classified and purged as a failed `/mod` load's are, so the
    /// failed set accounts for every module the scheduler holds `Failed`.
    /// Returns the outcome of each that came to stand failed, reported as any
    /// failed module is (§1.4), and what refused each of the others, which the
    /// reset took from the scheduler.
    fn record_newly_failed(
        &mut self,
        module: &ModuleFullPath,
        failed_before: &BTreeSet<ModuleFullPath>,
    ) -> Result<(Vec<ReloadOutcome>, Refusals), CranelispError> {
        let failed_now = self.shared.scheduler.failed_modules();
        if failed_now
            .iter()
            .all(|failed| failed == module || failed_before.contains(failed))
        {
            return Ok(Default::default());
        }
        let held: BTreeSet<ModuleFullPath> = failed_now
            .into_iter()
            .filter(|failed| failed == module || failed_before.contains(failed))
            .collect();
        let (mut reset, dropped) = self.reset_failed(&held, None);
        let refusals = refusals_of(&reset);
        let errors = self.record_failed_load(&mut reset);
        dropped?;
        let outcomes = errors
            .into_iter()
            .filter_map(|(failed, error)| {
                let file = self.failed_modules.get(&failed)?.file.clone();
                Some(ReloadOutcome {
                    module: failed,
                    file,
                    has_file: true,
                    status: ReloadStatus::Failed(Box::new(error)),
                })
            })
            .collect();
        Ok((outcomes, refusals))
    }

    /// The drive's step 5 for a dotted module this session loads or rebuilds
    /// itself (row SM-1; `design/int/s127-module-load-drive.md` §2.2): its
    /// ancestors load, with no wait, and must declare it. An undotted module
    /// has none.
    ///
    /// An ancestor can reach `module` as soon as it loads, so `module` is
    /// registered first: `_registered` is the registration of its claim or of
    /// its rebuild's hold (`design/int/s130-src-defects.md` §20.6).
    fn establish_dotted_ancestors(
        &self,
        module: &ModuleFullPath,
        _registered: crate::scheduler::Registration,
    ) -> Result<(), CranelispError> {
        if !module.as_ref().contains('.') {
            return Ok(());
        }
        self.with_eval_compiler(module, |ctx| {
            crate::process_form::establish_ancestors(
                ctx,
                module,
                module,
                crate::process_form::Asker::Reference,
                Span::SYNTHETIC,
            )
        })
    }

    fn rebuild_from_file(
        &mut self,
        module_path: &ModuleFullPath,
        file_path: &Path,
        later_members: BTreeSet<ModuleFullPath>,
    ) -> Result<(), CranelispError> {
        crate::observability::record_module_event(
            crate::observability::SchedulerTraceTag::RecompileModule,
            module_path.as_ref(),
        );
        // The prologue runs before anything that can fail, so every failure
        // cause, a read or parse failure included, leaves the module with the
        // fresh table (`design/int/session-transaction.md` §7.3.1, ACT-1044).
        crate::observability::record_module_event(
            crate::observability::SchedulerTraceTag::ClearModuleState,
            module_path.as_ref(),
        );
        // The rebuild's first act is to take the module's registration
        // (`design/int/int.md` §7.1, rules 5 and 6): from here a drive that
        // meets the module finds it registered and starts nothing, and a pass
        // already running is stale, so it publishes nothing. The hold returns
        // after that pass's end report and any open claim or cached load.
        #[cfg(test)]
        super::nice_worker::hooks::reach(&super::nice_worker::hooks::REBUILD_SETTLED, module_path);
        let registration = self.shared.scheduler.hold_for_rebuild(module_path);
        #[cfg(test)]
        super::nice_worker::hooks::reach(
            &super::nice_worker::hooks::REBUILD_REGISTERED,
            module_path,
        );
        // The drive's step 5 gates the rebuild before any table is installed
        // (row SM-1).
        if let Err(error) = self.establish_dotted_ancestors(module_path, registration) {
            return Err(self.refuse_undeclared_rebuild(
                module_path,
                file_path,
                registration,
                error,
            ));
        }
        let prepared = self
            .install_fresh_generation(module_path)
            .and_then(|reference| {
                self.read_saved_source(module_path, file_path)
                    .map(|source| (reference, source))
            });
        // A failure before the source is installed fails the registration.
        let (reference, source) = match prepared {
            Ok(prepared) => prepared,
            Err(error) => {
                self.shared.scheduler.fail_rebuild(
                    module_path,
                    registration,
                    crate::scheduler::error_copy(&error),
                );
                return Err(error);
            }
        };

        // Module-preamble wiring (§8.16.5; design/frontend/module-preamble.md
        // §5): the leading `;;` block of the saved source, onto the fresh table.
        crate::process_form::publish_module_head(
            &self.shared.symbol_tables,
            module_path,
            registration,
            source.text().as_str(),
            source.forms(),
        );
        self.shared
            .record_read_source(module_path, source.text().as_str());

        // Only this registration carries whole-source provenance. Releasing
        // the hold queues the module's pass under it.
        let reloaded =
            crate::scheduler::SourceContinuation::whole_source(&source, reference, later_members);
        self.shared
            .scheduler
            .release_rebuild(module_path, registration, reloaded);

        // The outcome is this module's own terminal state, never another
        // module still standing `Failed` (`repl-lifecycle.md` §1.3 Outcome).
        match self
            .shared
            .scheduler
            .wait_module_inmem_complete_blocking(module_path)
        {
            Err(error) => Err(CranelispError::from(error)),
            Ok(()) if self.shared.scheduler.is_failed(module_path) => {
                Err(CranelispError::ModuleError {
                    message: format!("module '{}' failed to compile", module_path.as_ref()),
                    location: ErrorLocation::from_span_file(Span::new(0, 0), None),
                })
            }
            Ok(()) => Ok(()),
        }
    }

    /// A rebuild the drive's step 5 refused: the module keeps no table, and
    /// one it held is dropped, so nothing of it is visible past the refusal;
    /// the refusal registers nothing, so the parent's later `mod` loads it
    /// afresh. It stays held and watched, with this save recorded as seen,
    /// so its save after the parent declares it is the remedy
    /// (`design/int/s127-module-load-drive.md` §2.1; repl-lifecycle §1.3.1).
    fn refuse_undeclared_rebuild(
        &mut self,
        module_path: &ModuleFullPath,
        file_path: &Path,
        registration: crate::scheduler::Registration,
        error: CranelispError,
    ) -> CranelispError {
        if let Some(state) = crate::watch::FileState::of_read(&std::fs::read_to_string(file_path)) {
            self.shared.record_source(file_path, state);
        }
        let dropped = self.drop_table(module_path);
        // The rebuild's held registration ends with nothing registered.
        self.shared
            .scheduler
            .forget_rebuild(module_path, registration);
        if let Err(drop_error) = dropped {
            return drop_error;
        }
        error
    }

    /// The saved source of `module_path`: the text the plan's declaration
    /// phase read for a root, moved here so the rebuild never reads its file
    /// a second time (`design/int/s130-src-defects.md` §2), else one read now.
    /// The recorded source state names that text. A file that is missing is
    /// recorded absent, whether its module is rebuilt from its kept text or
    /// fails, so any file that then appears is a change and is loaded (§23.9
    /// there). The fresh typecheck product keeps the backing path regeneration
    /// writes to and, for introspection, the text that form processing slices
    /// verbatim records from (`design/int/repl-lifecycle.md` §1.2).
    fn read_saved_source(
        &mut self,
        module_path: &ModuleFullPath,
        file_path: &Path,
    ) -> Result<ReadSource, CranelispError> {
        let text = match self.unsaved_texts.get(module_path) {
            Some(kept) => kept.read()?,
            None => self
                .saved_texts
                .remove(module_path)
                // A loaded child whose file this changes is the next poll's.
                .unwrap_or_else(|| {
                    super::SavedText::read(file_path)
                        .settled(&self.shared, module_path, file_path)
                        .0
                }),
        };
        let state = text.state.unwrap_or(crate::watch::FileState::Absent);
        self.shared.record_source(file_path, state);
        let (text, source) = text.read.map_err(|e| CranelispError::ModuleError {
            message: format!("cannot read {}: {e}", file_path.display()),
            location: ErrorLocation::from_span_file(Span::new(0, 0), Some(file_path.to_path_buf())),
        })?;
        self.shared.typecheck_products.insert(
            module_path.clone(),
            crate::session_v4::TypecheckProduct {
                file_path: Some(file_path.to_path_buf()),
                source_text: self
                    .shared
                    .introspection
                    .is_some()
                    .then(|| text.as_str().to_string()),
                unresolved_dispatch: Vec::new(),
            },
        );
        source
    }

    /// The whole-file rebuild's prologue (`design/int/session-transaction.md`
    /// §7.3.1): displace the module's table, hold its established reference
    /// (§7.3.2) — the one already held, else the displaced table — and only
    /// then reset the session state keyed by the module from the displaced
    /// table, so the reset's early return can neither drop an unpooled owner
    /// nor lose the reference.
    pub(super) fn install_fresh_generation(
        &mut self,
        module: &ModuleFullPath,
    ) -> Result<Arc<SessionSymbolTable>, CranelispError> {
        let open = self.shared.scheduler.open_object_generation(module);
        let displaced = self.displace_table(&open);
        #[cfg(test)]
        super::nice_worker::hooks::reach(&super::nice_worker::hooks::REBUILD_OPENED, module);
        let reference = Arc::clone(
            self.reload_references
                .entry(module.clone())
                .or_insert_with(|| Arc::clone(&displaced)),
        );
        self.reset_module_session_state(module, &displaced)?;
        Ok(reference)
    }

    /// [`Self::install_fresh_generation`] for a module held `Failed` whose
    /// file's declarations stand: they are put back on the fresh table, since a
    /// child rebuilt meanwhile asks it for them (§35, points 4 and 9).
    fn install_declaring_generation(
        &mut self,
        module: &ModuleFullPath,
    ) -> Result<(), CranelispError> {
        let declared = (self.shared.symbol_tables.get(module)).map(|t| t.submodules.clone());
        self.install_fresh_generation(module)?;
        if let Some(mut table) = self.shared.symbol_tables.get_mut(module) {
            table.submodules = declared.unwrap_or_default();
        }
        Ok(())
    }

    /// Retain the compiled owners of a table removed from the session.
    pub(super) fn retire_dropped_table(&self, module: &ModuleFullPath, table: &SessionSymbolTable) {
        retain_compiled_owners(&self.shared.retained_code, module, table);
    }

    /// Replace `module`'s table with a fresh one that keeps its GOT, and pool
    /// every compiled owner the displaced table holds before it can drop.
    ///
    /// The module is read from `open`, the proof that its object generation
    /// was opened first, so no object pass can be claimed against the
    /// placeholder (`design/int/int.md` §7.7, step 2).
    pub(super) fn displace_table(&self, open: &OpenGeneration) -> Arc<SessionSymbolTable> {
        debug_assert!(
            self.shared.scheduler.holds(open),
            "a table displaced under a closed generation"
        );
        let module = open.module();
        let displaced = {
            let mut live = self
                .shared
                .symbol_tables
                .entry(module.clone())
                .or_insert_with(|| SessionSymbolTable::new_with_params(module.clone()));
            let mut fresh = SessionSymbolTable::new_with_params(module.clone());
            fresh.got = Arc::clone(&live.got);
            Arc::new(std::mem::replace(&mut *live, fresh))
        };
        retain_compiled_owners(&self.shared.retained_code, module, &displaced);
        displaced
    }

    /// Reset the session state the displaced generation of `module`
    /// established outside its own table (§7.3.1), each under its own guard.
    /// The rebuild's Pass 0 and publication re-establish what the saved source
    /// keeps.
    pub(super) fn reset_module_session_state(
        &self,
        module: &ModuleFullPath,
        displaced: &SessionSymbolTable,
    ) -> Result<(), CranelispError> {
        let import_aliases = displaced
            .imports
            .iter()
            .filter_map(|spec| spec.alias.as_ref());
        let mounts = displaced
            .exports
            .iter()
            .filter_map(|spec| spec.alias.as_ref());
        for alias in import_aliases.chain(mounts) {
            self.shared
                .module_aliases
                .remove(&cranelisp_types::module_alias_key(module, alias.as_ref()));
        }
        self.shared.declared_exports.remove(module);
        self.shared.prelude_fallback.remove(module);
        for record in displaced
            .written_trait_impls
            .iter()
            .filter(|record| record.trait_name.module != *module)
        {
            // A shell is not persisted (IS-1), so the removal changes no
            // content a snapshot writes and opens no generation
            // (`design/int/int.md` §7.7, *Writes into a foreign trait home's
            // table*).
            let Some(mut home) = self.shared.symbol_tables.get_mut(&record.trait_name.module)
            else {
                continue;
            };
            let key = cranelisp_types::trait_impl_key(&record.impl_type, &record.trait_name);
            let written_here = matches!(
                home.get(key.as_ref()).map(|binding| &binding.declaration),
                Some(Decl::ImplShell(shell)) if shell.impl_module == *module
            );
            if written_here {
                home.remove_non_callable(&key)
                    .map_err(|error| CranelispError::ModuleError {
                        message: format!(
                            "cannot remove the implementation shell `{key}` that module '{module}' wrote: {error}"
                        ),
                        location: ErrorLocation::from_span(Span::SYNTHETIC),
                    })?;
            }
        }
        if let Some(introspection) = &self.shared.introspection {
            introspection.retain(|key, _| key.module != *module);
        }
        Ok(())
    }

    /// Register a module by name (pipeline-v4.md §3.1).
    ///
    /// Resolves source file, parses, enqueues for typechecking.
    /// TODO: currently runs inline worker loop. Will just enqueue
    /// once persistent workers are wired.
    pub fn register_module(&mut self, module_name: &str) -> Result<(), CranelispError> {
        self.register_entry_module(module_name)?;
        Ok(())
    }

    /// Register a module with explicit source: the entry, and the `user` a
    /// retirement leaves the prompt on.
    ///
    /// Once the source parses, the module's load is claimed, as every other
    /// load's is, and the claim ends by queueing the module
    /// (`design/int/s130-src-defects.md` §20.6). The claim is held while a
    /// dotted module's ancestors load, so an ancestor that reaches the module
    /// waits for it. A thread waits for a claim's end only when the module has
    /// no table, and this one has, so holding the claim across those loads
    /// blocks no thread.
    ///
    /// The caller blocks until every registered module reaches inmem_done or
    /// failure. A module already registered is not queued again.
    pub fn register_module_with_source(
        &mut self,
        module_name: &str,
        source: &str,
        entry_module_path: &Path,
    ) -> Result<Vec<Warning>, CranelispError> {
        let module = ModuleFullPath::from(module_name);
        let read = SourceText::of_file(entry_module_path, source.to_string()).read()?;
        let LoadClaimAnswer::Won(claim) = self
            .shared
            .scheduler
            .claim_module_load(&module, LoadRoute::Fresh)
        else {
            self.shared.scheduler.wait_inmem_complete_blocking()?;
            return Ok(Vec::new());
        };

        // Module-preamble wiring (§8.16.5; design/frontend/module-preamble.md §5):
        // the leading `;;` block of the same source, with the module's whole
        // declaration list.
        crate::process_form::publish_module_head(
            &self.shared.symbol_tables,
            &module,
            claim.registration(),
            source,
            read.forms(),
        );

        // S102 CS-D2 (§15.4 rule 1, §15.1 authorship fidelity): record the
        // module's source text for verbatim introspection capture — REPL only,
        // mirroring the dep-load path (`dependency.rs::register_dep` step 4).
        // Without it the ENTRY module's load-time introspection records fall
        // back to `pretty_print` (which desugars reader shorthand), so adopting
        // a hand-authored backing file destroyed the user's authored text on
        // the first regenerating turn (/port D2). Every consumer of the
        // recorded text consistency-gates its span slice
        // (`verbatim_source_slice`), so later REPL-turn spans against this
        // load-time text can never mis-record.
        if self.shared.introspection.is_some() && !source.is_empty() {
            crate::worker::ensure_typecheck_product(&self.shared.typecheck_products, &module);
            if let Some(mut tp) = self.shared.typecheck_products.get_mut(&module) {
                // S102 CS-D3a (§6.2.1): make `file_path` authoritative on the
                // entry route too — `regenerate_backing_file` reads it as the
                // save target (its `{root}/{module}.cl` fallback stops being
                // load-bearing), and it converges with the dep-load + cache
                // routes on one file authority.
                tp.file_path = Some(entry_module_path.to_path_buf());
                tp.source_text = Some(source.to_string());
            }
        }

        self.shared.record_read_source(&module, source);

        // A dotted entry takes the drive's step 5 before it is queued: its
        // ancestors load, with no wait, and must declare it (row SM-1;
        // `design/int/s127-module-load-drive.md` §2.2). A refusal fails the
        // claim, so a module waiting on this one is refused by it. The
        // whole-world wait below reports an ancestor's failure.
        if let Err(error) = self.establish_dotted_ancestors(&module, claim.registration()) {
            claim.fail(crate::scheduler::error_copy(&error));
            return Err(error);
        }
        #[cfg(test)]
        super::nice_worker::hooks::reach(
            &super::nice_worker::hooks::ENTRY_ANCESTORS_ESTABLISHED,
            &module,
        );
        claim.register_fresh(&read, false);

        // Block until every registered module reaches inmem_done (or a
        // module fails). The persistent priority workers do the typecheck
        // + in-memory codegen and call `notify_inmem_codegen_complete` /
        // `notify_typecheck_done`, which wakes the scheduler's completion
        // condvar.
        self.shared.scheduler.wait_inmem_complete_blocking()?;

        Ok(Vec::new())
    }

    /// Execute the entry module's main function via the trampoline.
    ///
    /// For the v4 scheduler path: GOT is already populated by the worker
    /// loop. For the old path: flushes codegen queue first.
    ///
    /// Looks up `main` in the GOT, calls it, and runs the IO trampoline
    /// if the return type is IO.
    ///
    /// Returns the [`OwnedProgramResult`](crate::result_owner::OwnedProgramResult)
    /// — NOT a free-standing `(i64, Type)` tuple. The caller observes it (exit
    /// conversion) and finalizes it BEFORE any teardown
    /// (`design/int/result-owner.md` §4.3).
    pub fn trampoline(
        &mut self,
        module_name: &str,
    ) -> Result<crate::result_owner::OwnedProgramResult, super::BatchError> {
        // Enforce the batch-mode signature `(Fn [] (IO _))` before running
        // (spec §10.6 / §12.6). `--run` and `--link` share this gate; the REPL
        // never calls `trampoline`, so it stays exempt (§10.6.2).
        self.validate_entry_main(&ModuleFullPath::from(module_name))?;
        // §16.6: refuse a program that references `discover-tests` before any
        // of it runs (`design/int/test-runner.md` §7.3).
        self.refuse_dev_session_externs()?;
        // A trace body compiled before the prelude published is recompiled
        // before the program runs (`design/int/s125-binary-clean.md` §6.2).
        crate::trace_recompile::drain(&self.shared)?;
        let ready = self.shared.ready_to_execute()?;

        // Look up main's compiled code on its symbol-table entry (G6). ONE read
        // yields the callable address, the declared result type, AND the code
        // lifetime owner — `design/int/result-owner.md` §4.3: the owner
        // constructor takes its type from the same read that produced the code
        // pointer, never from a second lookup that could fall back.
        let main = self.read_main_entry(module_name);
        let code_ptr = main.code_ptr;
        let result_type = main.result_type.clone();

        // Run the program through the C-ABI driver the linked startup stub
        // also uses. A fault, a platform dispatch fault included, ends the
        // process inside it, so it returns only the clean result word
        // (`design/int/io-integration.md` §1.2).
        //
        // SAFETY: `code_ptr` is non-null — returned from `lookup_main_code_ptr`
        // which errors on None. It points to finalized JIT code compiled by
        // Cranelift via `compile_and_register_defn`, with the
        // `extern "C" fn() -> i64` calling convention (zero-arg defn, i64
        // return) the driver transmutes to.
        let value = ready.run_program(code_ptr, result_type.is_io());

        // Ownership of the word crosses into the one program-result owner
        // here. The host (`main.rs::run`) then observes the exit code and
        // releases, in that order, before any teardown (result-owner §4.3).
        let resolver = crate::result_owner::SessionGlueResolver::for_result_code(
            main.code_owner.as_ref(),
            &self.shared.fresh_jit_drop_glues,
        );
        Ok(crate::result_owner::OwnedProgramResult::new(
            value,
            result_type,
            main.codegen_result_ty,
            &ModuleFullPath::from(module_name),
            &self.shared.symbol_tables,
            &resolver,
        )?)
    }

    /// The batch `main` gate over the entry module (`design/int/
    /// io-integration.md` §1): the one producer of the missing-`main` refusal,
    /// and of every refusal about a bound `main`, located at its definition
    /// origin. An absent entry table is an entry with no `main`.
    fn validate_entry_main(&self, module: &ModuleFullPath) -> Result<(), super::BatchError> {
        let table = self.module_table(module);
        // 0611: the entry module's unresolved-return-poly-dispatch carrier
        // (EMPTY for every valid module) routes a `main` whose body carries one
        // to the §3.11 ambiguity (class (b)).
        let dispatch = self
            .shared
            .typecheck_products
            .get(module)
            .map(|tp| tp.unresolved_dispatch.clone())
            .unwrap_or_default();
        let entry_file = self
            .shared
            .typecheck_products
            .get(module)
            .and_then(|tp| tp.file_path.clone())
            .unwrap_or_else(|| {
                unreachable!("invariant: batch registration resolved the entry module's file")
            });
        crate::exe::validate_main(table.as_deref(), &dispatch, &entry_file).map_err(|refusal| {
            match refusal {
                super::BatchError::Compiler(error) => {
                    super::BatchError::Compiler(self.located_in_module(module, error))
                }
                missing @ super::BatchError::MissingMain { .. } => missing,
            }
        })
    }

    /// `error`, a refusal about `module` raised after its load, with its
    /// position fixed against the text `module` was read from.
    fn located_in_module(&self, module: &ModuleFullPath, error: CranelispError) -> CranelispError {
        match self.shared.scheduler.source_text(module) {
            Some(text) => text.located(error),
            None => error,
        }
    }

    /// The §16.6 batch refusal of a dev-session-only extern, located through
    /// each module table's written origins and each module's file
    /// (`design/int/test-runner.md` §7.3).
    pub(crate) fn refuse_dev_session_externs(&self) -> Result<(), CranelispError> {
        crate::exe::refuse_dev_session_externs(&self.shared.symbol_tables, |module, refusal| {
            self.located_in_module(module, refusal)
        })
    }

    /// One read of the entry module's `main` entry, yielding everything the
    /// run path needs: the callable address, the declared result type, and the
    /// code lifetime owner that the result owner's release target must be
    /// paired with (`design/int/result-owner.md` §3.2 step 3 / §4.3).
    ///
    /// Replaces the former `lookup_main_code_ptr` + `lookup_main_return_type`
    /// pair. That pair took two independent reads and the type half fell back
    /// to `Type::Int` when the entry was absent — a fallback that must never
    /// reach the owner constructor as an authoritative classification. With
    /// one read there is no second lookup and therefore no fallback: an absent
    /// or non-`Fn`-schemed `main` produces the same "no `main`" diagnostic the
    /// pointer half always produced.
    fn read_main_entry(&self, module_name: &str) -> MainEntryRead {
        let module_path = ModuleFullPath::from(module_name);
        // GOT is the single source of callable addresses (D41/D35); read
        // `main`'s pointer from its GOT slot rather than a `Code::ptr`.
        // The callable slot now rides on the `DefKind` variant (S83 reshape,
        // FIXME 0356/0357) — read it via the `callable_got_slot()` chokepoint.
        let table = self
            .shared
            .symbol_tables
            .get(&module_path)
            .unwrap_or_else(|| {
                unreachable!("invariant: the `main` gate accepted this entry's table")
            });
        let entry = table
            .get("main")
            .unwrap_or_else(|| unreachable!("invariant: the `main` gate accepted a bound `main`"));
        let Some(callable) = entry.callable() else {
            unreachable!("invariant: the `main` gate accepted a callable `main`");
        };
        let Life::Concrete {
            realization:
                Realization::Body {
                    code: Some(code_owner),
                    ..
                },
            ..
        } = &callable.arm.life
        else {
            unreachable!("invariant: an accepted `main` has published compiled code");
        };
        let slot = entry
            .callable_got_slot()
            .unwrap_or_else(|| unreachable!("invariant: compiled `main` has a GOT slot"));
        let code_ptr = table.got.load_slot(slot);
        if code_ptr.is_null() {
            unreachable!("invariant: compiled `main`'s GOT slot is populated");
        }
        // The gate guarantees `(Fn [] (IO _))`.
        let Type::Fn(_, ret) = &callable.arm.scheme.ty else {
            unreachable!("invariant: the `main` gate accepted a function type");
        };
        MainEntryRead {
            code_ptr,
            result_type: *ret.clone(),
            code_owner: Some(code_owner.clone()),
            codegen_result_ty: entry.codegen_view().map(|view| view.body.ty().clone()),
        }
    }

    /// Wait until all registered modules have object codegen complete.
    ///
    /// Block until all in-memory codegen (JIT) is complete.
    /// The batch wait before `main` runs: every load has compiled in
    /// memory. On its return no compile is in flight and this thread holds
    /// no table guard, so a deferred rollback takes its table before the
    /// program runs (row SH-1; s117 §2.4.1, drain site 5).
    pub fn wait_inmem_complete(&self) -> Result<(), crate::scheduler::SchedulerError> {
        let ready = self.shared.scheduler.wait_inmem_complete();
        crate::worker::drain_pending_rollbacks(&self.shared);
        ready
    }

    /// Hand the ENTRY module over to the eval thread (S93, Invariant SW —
    /// structural successor to the retired `eval_owned` flag). Called by the
    /// REPL driver (`main.rs`) once startup typecheck has completed and the eval
    /// loop is about to take over.
    ///
    /// After startup the entry module sits in its terminal pool
    /// (`TypecheckDone`) — it is NOT in any typecheck queue, so no pool worker
    /// can re-claim it for typecheck. The eval thread is therefore its sole
    /// orchestrator *by construction*: a dependency gap the eval thread hits
    /// during a REPL form is driven by the eval thread's own wait+retry
    /// (`register_dep_for_eval`), and the entry never enters `TypecheckBlocked`
    /// (the eval path records a cycle-check edge via
    /// `register_dep_edge_for_cycle_check` instead), so `try_unblock_locked`
    /// cannot requeue it. This closes the B1 dual-orchestration with no role
    /// flag. The call drops the entry's startup sexps so even a stray dispatch
    /// would find an empty cluster (belt-and-braces).
    pub fn mark_entry_eval_owned(&self) {
        self.shared
            .scheduler
            .release_entry_sexps(&self.shared.entry_module);
    }

    /// Promotes nice workers to normal priority before blocking, ensuring
    /// object codegen completes promptly (e.g., before linking). Wakes
    /// the `object_work_available` condvar so workers observe the promotion
    /// flag on their next loop iteration.
    pub fn wait_object_complete(&self) -> Result<(), crate::scheduler::SchedulerError> {
        // When no nice workers are running (e.g., tests with nice_workers: 0),
        // no .o files will be produced. Skip the wait to avoid blocking
        // forever. Sprint 67 Cluster B sub-fire 2a/2b: nice-worker count
        // read via the `WorkerPool` facade method.
        if self.worker_pool.nice_worker_count() == 0 {
            crate::worker::drain_pending_rollbacks(&self.shared);
            return Ok(());
        }

        // Promote nice workers so object codegen runs at full speed.
        self.shared
            .promote_nice_workers
            .store(true, std::sync::atomic::Ordering::Release);
        // Wake workers so they observe the promotion flag.
        self.shared.scheduler.wake_object_workers();

        for held in self.shared.scheduler.begin_object_wait() {
            self.shared.cache.settle_object_pass(
                &held.module,
                Err(super::nice_worker::unpublished_member_stop(&held.member)),
            );
            self.shared
                .scheduler
                .notify_object_codegen_complete(&held.module);
        }
        let result = self.shared.scheduler.wait_object_complete();
        self.shared.scheduler.end_object_wait();

        // Flush the cache manifest to disk so the next session can detect
        // cache hits, including entries whose records settled after their
        // module was written.
        crate::cache::dependency_record::record_deferred_entries(&self.shared);
        self.shared.cache.flush_manifest();
        // The `--link` batch wait (s117 §2.4.1, drain site 5).
        crate::worker::drain_pending_rollbacks(&self.shared);

        result
    }

    /// Flush the final `.o`/`.meta.json` persist for the REPL's mutated
    /// modules (S101 R18 — deterministic final persist at `/quit`).
    ///
    /// Defining turns already re-enqueue their module per-turn
    /// (`regenerate_backing_file` → `mark_object_stale`), but EXPRESSION
    /// turns mutate the live table too (the synthetic `(expression)` wrapper
    /// allocates a live GOT slot on the module's monotone counter) without
    /// any persist trigger — so the on-disk meta's `next_got_slot` snapshot
    /// raced whatever turn the nice worker last observed. Marking the REPL's
    /// active modules stale here, BEFORE the caller's `wait_object_complete`,
    /// pins the persisted snapshot to the session's FINAL table state.
    pub fn flush_final_persist(&self) {
        self.shared
            .scheduler
            .mark_object_stale(&self.shared.entry_module);
        if self.current_repl_module != self.shared.entry_module {
            self.shared
                .scheduler
                .mark_object_stale(&self.current_repl_module);
        }
    }

    /// Shut down the session: signal workers to drain and exit.
    ///
    /// Sets the scheduler shutdown flag (wakes all condvars) and joins
    /// both the persistent priority and nice worker pools. Workers
    /// observe the shutdown flag via `take_priority_work_blocking` /
    /// `take_object_codegen` returning `None` and exit their loops.
    ///
    /// Idempotent: safe to call twice; the second call joins no
    /// additional handles. Called automatically by `Drop` as a safety net
    /// for tests that never call `shutdown()` explicitly.
    /// Sprint 57 Wave 4 G9 per `persistent-workers.md` §5.2.
    pub fn shutdown(&mut self) {
        // S91 Pillar 3 — bounded settle for the importable-symbol burn-down
        // (REPL only; the index is armed only in REPL, R17). Give the in-flight
        // burn-down a BRIEF chance to finish so a short interactive (or piped)
        // session over a small reachable set still warms the index `.meta`s
        // (§25.5 "the small burn-down completes promptly"). This is a bounded
        // best-effort grace period, NOT a drain-to-completion correctness gate:
        // R18 (abandon-on-shutdown) holds — atomic `.meta` writes mean a
        // timeout leaves at worst some modules unindexed (re-derived next
        // session), never a corrupt `.meta`. The cap keeps shutdown prompt for a
        // large reachable set (the worklist is simply abandoned).
        if self.shared.run_mode.is_repl() && self.shared.importable_indices.is_armed() {
            // Un-promote the nice workers for the settle: `wait_object_complete`
            // (the pre-shutdown caller) may have set `promote_nice_workers`,
            // which makes the nice-worker loop object-codegen-scoped (it skips
            // index work while promoted, R18 abandon-on-flush). Clearing it +
            // waking the workers lets the in-flight burn-down drain in the grace
            // window. (Object codegen is already complete by this point — the
            // REPL loop ran `wait_object_complete`.)
            self.shared
                .promote_nice_workers
                .store(false, std::sync::atomic::Ordering::Relaxed);
            self.shared.scheduler.wake_object_workers();
            let deadline = std::time::Instant::now() + SHUTDOWN_INDEX_SETTLE_TIMEOUT;
            while self.shared.importable_indices.pending_count() > 0 {
                if std::time::Instant::now() >= deadline {
                    if std::env::var("CRANELISP_MODULE_TRACE").is_ok() {
                        eprintln!(
                            "index: gave up at the end of the session, still pending: {:?}",
                            self.shared.importable_indices.pending_modules()
                        );
                    }
                    break;
                }
                std::thread::sleep(SHUTDOWN_INDEX_SETTLE_POLL);
            }
        }
        self.shared.scheduler.shutdown();
        // Sprint 67 Cluster B sub-fire 2a/2b: join routing migrated through
        // `WorkerPool::shutdown` (the facade method-surface landing). The
        // priority + nice handle drains live inside `WorkerPool`; this call
        // is the load-bearing entry point — S68 may reshape internals
        // freely without changing this call site.
        self.worker_pool.shutdown();
        // No worker writes the cache any more: end the session's hold on its
        // directory (§7.7, *One cache owner*).
        self.shared.cache.end_session();
    }

    /// Scaffold a default `{project_root}/Cranelisp.toml` if one does not
    /// already exist (S91 FIXME 0410). REPL-only convenience: the caller
    /// (`main.rs` REPL arm, gated on the §0.5 rule-3 directory target) renders
    /// the `[created Cranelisp.toml]` notice from an `Ok(true)` return.
    ///
    /// Delegates to `session_setup::scaffold_project_config` against this
    /// session's own resolved `project_root` — never overwrites, atomic,
    /// graceful on a read-only dir, resolution-neutral (every key commented).
    pub fn scaffold_project_config(&self) -> std::io::Result<bool> {
        crate::session_setup::scaffold_project_config(&self.shared.project_root)
    }

    /// Recover from a failed REPL startup load (`design/int/repl-lifecycle.md`
    /// §1.3.1, Startup; `repl/spec/15-session-persistence.md` §15.2.3). The
    /// prompt is reached; the session is locked while any module stands
    /// failed, and only a save that compiles releases it. `error` is the
    /// startup failure.
    ///
    /// 1. An entry the scheduler does not track failed before it registered,
    ///    because its file does not parse: it stands failed with `error`.
    /// 2. The failed load's record runs over every module the start left
    ///    `Failed`: each stands failed or waits, and never-compiled tables
    ///    other than the entry's are purged. The entry stays registered
    ///    `Failed`.
    /// 3. An entry that did not compile is rebuilt empty
    ///    ([`Self::rebuild_empty`]), so it is terminal and eval-owned as on a
    ///    healthy start.
    ///
    /// The returned report holds one notification per module standing failed,
    /// in the failed set's order.
    pub fn recover_startup_failure(
        &mut self,
        module_name: &str,
        error: &CranelispError,
    ) -> StartupRecovery {
        let entry = ModuleFullPath::from(module_name);
        let mut errors: HashMap<ModuleFullPath, String> = HashMap::new();
        let entry_registered = self.shared.scheduler.is_registered(&entry);
        if entry_registered {
            // The start reports its first failed module; the entry may still be
            // settling, and its outcome decides whether it compiled.
            let _ = self
                .shared
                .scheduler
                .wait_module_inmem_complete_blocking(&entry);
        } else {
            let file = self.source_file_of(&entry);
            self.stand_failed(&entry, &file, FailureCause::FailedSource);
            errors.insert(entry.clone(), error.to_string());
        }

        let (mut reset, dropped) = self.reset_failed(&BTreeSet::new(), Some(&entry));
        errors.extend(
            self.record_failed_load(&mut reset)
                .into_iter()
                .map(|(module, error)| (module, error.to_string())),
        );
        if let Err(purge_error) = dropped {
            let file = self.source_file_of(&entry);
            self.stand_failed(&entry, &file, FailureCause::FailedSource);
            errors.insert(entry.clone(), purge_error.to_string());
        }

        let entry_compiled = entry_registered && !reset.iter().any(|m| m.module == entry);
        if !entry_compiled && let Err(prologue_error) = self.rebuild_empty(&entry) {
            let file = self.source_file_of(&entry);
            self.stand_failed(&entry, &file, FailureCause::FailedSource);
            errors.insert(entry.clone(), prologue_error.to_string());
        }

        let report: Vec<String> = self
            .failed_modules
            .iter()
            .filter_map(|(module, failed)| {
                errors
                    .get(module)
                    .map(|error| failure_notice(file_display_name(&failed.file, module), error))
            })
            .collect();
        StartupRecovery {
            report: (!report.is_empty()).then(|| report.join("\n")),
            entry_compiled,
        }
    }

    /// Rebuild `module`, which the prompt stands on and whose file did not
    /// compile, with no definition: the entry at startup, or the `user` a
    /// retirement moves the prompt to. It gets a fresh table that keeps its
    /// GOT, dropping every definition, and a pass over an
    /// empty source makes it terminal. The module never compiled, so it holds
    /// no established reference to compare a later rebuild against.
    ///
    /// The rebuild takes the module's registration first, as every rebuild
    /// does, so the table never stands without one
    /// (`design/int/s130-src-defects.md` §20.6).
    pub(super) fn rebuild_empty(&mut self, module: &ModuleFullPath) -> Result<(), CranelispError> {
        let registration = self.shared.scheduler.hold_for_rebuild(module);
        let open = self.shared.scheduler.open_object_generation(module);
        let displaced = self.displace_table(&open);
        // The empty table is not what the module's file establishes, so no
        // cache artifact is written from it under the file's hash until the
        // file and the table agree again (`design/int/int.md` §7.7).
        self.shared.cache.record_divergence(module);
        self.reload_references.remove(module);
        if let Err(error) = self.reset_module_session_state(module, &displaced) {
            self.shared.scheduler.fail_rebuild(
                module,
                registration,
                crate::scheduler::error_copy(&error),
            );
            return Err(error);
        }
        self.shared.scheduler.release_rebuild(
            module,
            registration,
            crate::scheduler::SourceContinuation::source(Vec::new()),
        );
        let _ = self
            .shared
            .scheduler
            .wait_module_inmem_complete_blocking(module);
        // A worker marks the module in-memory complete before its pass
        // reaches the terminal pool that makes the module eval-owned.
        self.shared.scheduler.wait_module_typecheck_settled(module);
        // Its empty table is no text the session accepted (§32, row 8).
        self.held_texts.insert(
            module.clone(),
            HeldText {
                from: self.shared.scheduler.source_text(module),
                ..HeldText::default()
            },
        );
        Ok(())
    }

    /// §3.1: Register entry module by name. Session resolves the source
    /// file from project_root + lib_dirs, reads it, and registers with
    /// the scheduler.
    ///
    /// When no file resolves, the REPL registers an empty module; every batch
    /// mode refuses before registering anything, naming the project-root file
    /// (`repl/spec/00-cli-invocation.md` §0.5.5 rule 2).
    pub fn register_entry_module(
        &mut self,
        module_name: &str,
    ) -> Result<Vec<Warning>, CranelispError> {
        let module = ModuleFullPath::from(module_name);
        // Resolve source file: project_root (tier 2) then lib_dirs (tier 3).
        let lib_dirs = self.lib_dirs();
        let file_path =
            crate::pipeline::resolve_module_file(&module, &self.shared.project_root, &lib_dirs);
        let (source, entry_path) = match file_path {
            Some(path) => {
                // Record the resolved file in every mode, as dependency loads
                // do; `run_tests` reads it (`design/int/test-runner.md` §4.1).
                // It is mapped for the watcher before the read, so a save can
                // release an entry that cannot be read.
                crate::worker::ensure_typecheck_product(&self.shared.typecheck_products, &module);
                if let Some(mut tp) = self.shared.typecheck_products.get_mut(&module) {
                    tp.file_path = Some(path.clone());
                }
                self.map_entry_file(&module, &path);
                // A read failure, invalid UTF-8 included, is never an empty
                // source (`design/int/int.md` §6.1.1, Unreadable entry).
                let read = std::fs::read_to_string(&path);
                if let Some(state) = crate::watch::FileState::of_read(&read) {
                    self.shared.record_source(&path, state);
                }
                let src = read.map_err(|e| CranelispError::ModuleError {
                    message: format!(
                        "cannot read entry module source file `{}`: {e}",
                        path.display()
                    ),
                    location: ErrorLocation::from_span_file(Span::new(0, 0), Some(path.clone())),
                })?;
                let settled = self.shared.settle_inline_mods(&module, &path, src)?;
                (settled.text, path)
            }
            None if self.shared.run_mode.is_repl() => {
                // The empty module is referenced from the start, so a file
                // created at its path later is an unseen save, not a new file
                // (`design/int/repl-lifecycle.md` §1.2, Absent is a recorded
                // state).
                let default_path =
                    crate::pipeline::project_root_candidate(&module, &self.shared.project_root);
                self.shared
                    .record_source(&default_path, crate::watch::FileState::Absent);
                (String::new(), default_path)
            }
            None => {
                let expected =
                    crate::pipeline::project_root_candidate(&module, &self.shared.project_root);
                return Err(CranelispError::ModuleError {
                    message: format!(
                        "entry module source file `{}` does not exist",
                        expected.display()
                    ),
                    location: ErrorLocation::from_span_file(Span::SYNTHETIC, Some(expected)),
                });
            }
        };

        // Register the entry module's own file in file_to_module so the
        // file watcher can detect changes to it (not just its dependencies).
        self.map_entry_file(&module, &entry_path);

        let warnings = self.register_module_with_source(module_name, &source, &entry_path)?;
        self.debug_assert_every_body_has_code(&module);
        Ok(warnings)
    }

    /// In a debug build, stop a start that leaves `module` with a compiled
    /// function that has no code: a call to it would jump to an empty slot.
    /// The entry is compiled from its file into an empty table, so each body it
    /// holds was compiled (`design/int/s130-src-defects.md` §29). `--link`
    /// compiles nothing in memory, so there is nothing to look at.
    fn debug_assert_every_body_has_code(&self, module: &ModuleFullPath) {
        if !cfg!(debug_assertions) || matches!(self.shared.run_mode, super::RunMode::Link) {
            return;
        }
        let Some(table) = self.shared.symbol_tables.get(module) else {
            return;
        };
        let mut without: Vec<&str> = table
            .all_symbols()
            .filter(|(_, binding)| crate::worker::binding_has_body_without_code(binding))
            .map(|(name, _)| name.as_ref())
            .collect();
        without.sort_unstable();
        assert!(
            without.is_empty(),
            "internal: the start of `{module}` left a body with no code: {}",
            without.join(", ")
        );
    }

    /// Map the entry's file to it for the watcher, whether or not it exists.
    fn map_entry_file(&self, module: &ModuleFullPath, path: &Path) {
        self.shared
            .file_to_module
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(crate::watch::source_key(path), module.clone());
    }

    /// §8: Link by module name. Collects .o files produced by nice workers,
    /// generates a startup stub, and invokes the system linker.
    ///
    /// Must be called after `wait_object_complete()` — all .o files must
    /// be ready.
    pub fn link_by_name(
        &mut self,
        module_name: &str,
        output_override: Option<&Path>,
    ) -> Result<(), super::BatchError> {
        let module = ModuleFullPath::from(module_name);

        // Enforce the batch-mode signature `(Fn [] (IO _))` (spec §10.6 /
        // §12.6). A valid `main` always returns `IO _` after this gate — the
        // startup stub therefore always trampolines the IO result.
        self.validate_entry_main(&module)?;
        // §16.6: refuse a program that references `discover-tests` before
        // anything is written (`design/int/test-runner.md` §7.3).
        self.refuse_dev_session_externs()?;
        self.refuse_stopped_object_passes()?;
        Ok(self.link_accepted_entry(&module, output_override)?)
    }

    /// Refuse the link while any module's latest object pass stopped
    /// (`design/int/int.md` §7.7). Linked without that module's object, the
    /// system linker would fail later on a symbol that names neither the
    /// module nor the cause.
    fn refuse_stopped_object_passes(&self) -> Result<(), CranelispError> {
        let stopped = self.shared.cache.stopped_passes();
        if stopped.is_empty() {
            return Ok(());
        }
        let passes: Vec<String> = stopped
            .iter()
            .map(|(module, stop)| format!("the object pass for `{module}` {stop}"))
            .collect();
        Err(CranelispError::ModuleError {
            message: format!("cannot link: {}", passes.join("; ")),
            location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
        })
    }

    /// The file the session resolved and read `entry` from. A batch mode
    /// refuses an entry with no file before it registers anything, so a
    /// missing record is an internal error, never a path guessed from the name
    /// (`design/int/s130-src-defects.md` §21).
    fn entry_source_file(&self, entry: &ModuleFullPath) -> Result<PathBuf, CranelispError> {
        self.shared
            .typecheck_products
            .get(entry)
            .and_then(|product| product.file_path.clone())
            .ok_or_else(|| CranelispError::ModuleError {
                message: format!("internal error: no source file is recorded for entry '{entry}'"),
                location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
            })
    }

    /// Link an entry whose `main` the gate accepted (`link_by_name`).
    fn link_accepted_entry(
        &mut self,
        module: &ModuleFullPath,
        output_override: Option<&Path>,
    ) -> Result<(), CranelispError> {
        let module = module.clone();
        let entry_table = self.module_table(&module).unwrap_or_else(|| {
            unreachable!("invariant: the `main` gate accepted this entry's table")
        });
        // Sprint 58 Wave 2 / Decision 36: read the entry module's `main`
        // GOT slot index now (before dropping the table guard). The alias
        // `.o` (emitted below) routes the system linker's `_main` import
        // through this slot of the GOT symbol the entry's table answers.
        let main_got_slot = crate::exe::entry_main_got_slot(&entry_table)?;
        let entry_got_symbol = entry_table.got_data_symbol();

        // `design/int/result-owner.md` §3.3 — the linked startup
        // stub's typed-context exit. `validate_main` has already guaranteed
        // `main : (Fn [] (IO a))`, so the SAME scheme read that produced the
        // GOT slot yields the inner `a`. Classify it (§1.1, the shared
        // predicate — no int-side heap-type list) to decide whether the stub
        // (a) narrows the result word to the exit code or exits 0, and (b)
        // imports and calls a canonical release symbol. A non-concrete inner
        // type is a located link-time error naming the module and the type,
        // never a silent skip.
        let main_entry = entry_table
            .get("main")
            .unwrap_or_else(|| unreachable!("invariant: validate_main accepted this entry"));
        let codegen_result_ty = main_entry.codegen_view().map(|view| view.body.ty().clone());
        let inner_result_ty = match &main_entry.declaration {
            Decl::Callable(callable) => match &callable.arm.scheme.ty {
                Type::Fn(_, ret) if ret.is_io() => ret.unwrap_io().clone(),
                other => other.clone(),
            },
            _ => unreachable!("invariant: validate_main accepted this entry"),
        };
        let result_exit = crate::result_owner::startup_result_exit(
            &inner_result_ty,
            codegen_result_ty,
            &module,
            &self.shared.symbol_tables,
        )?;
        drop(entry_table);

        // Every main accepted by `validate_main` returns `IO _`, so the startup
        // stub always includes the IO trampoline.
        let main_returns_io = true;

        // Collect .o paths from nice workers. Sprint 67 Cluster B sub-fire 3:
        // ObjectCache facade.
        let o_paths = self.shared.cache.all_paths();

        if o_paths.is_empty() {
            return Err(CranelispError::ModuleError {
                message: "no .o files produced — cannot link".into(),
                location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
            });
        }

        // Sprint 67 Cluster B sub-fire 3: cache dir via ObjectCache facade.
        let cache_dir =
            self.shared
                .cache
                .cache_dir()
                .ok_or_else(|| CranelispError::ModuleError {
                    message: "cache directory not configured — cannot write startup .o".into(),
                    location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
                })?;

        // One record per platform the program loaded at compile time, with the
        // archives to force-load and the release objects to link
        // (`design/int/io-integration.md` §2.8).
        let platform_inputs = self.linked_platform_inputs(&cache_dir)?;

        // Sprint 58 Wave 2 / Decision 36: every user-defined function is
        // declared bare-`Linkage::Local` by `compile_to_module` (no
        // module-qualified naming). The startup stub references the user-main
        // symbol as `Linkage::Import`; the linker resolves it against the alias
        // `.o` we emit below, which exports that symbol and tail-calls through
        // the entry module's GOT.
        //
        // FIXME 0324 (§11.3): the entry-stub and user-main symbol names are
        // host-dependent. macOS keeps `start` / `main` (custom crt-bypassing
        // entry). Linux routes through crt by emitting the stub as C `main`, so
        // the user-main alias is renamed `cranelisp_user_main` to avoid
        // colliding with the C `main`. Both come from `host_entry_symbols()`.
        let (stub_entry_symbol, entry_fn_name) = crate::exe::host_entry_symbols()?;

        let startup_bytes = crate::exe::generate_startup_object(
            &platform_inputs.platforms,
            main_returns_io,
            entry_fn_name,
            stub_entry_symbol,
            &result_exit,
            // After the environment supply, so file-supplied values bake too.
            &cranelisp_intrinsics::runtime_switches::capture_runtime_switches(),
        )?;

        let startup_o_path = cache_dir.join("__startup.o");
        std::fs::write(&startup_o_path, &startup_bytes).map_err(|e| {
            CranelispError::ModuleError {
                message: format!("failed to write startup .o: {e}"),
                location: ErrorLocation::from_span_file(
                    Span::SYNTHETIC,
                    Some(startup_o_path.clone()),
                ),
            }
        })?;

        // Sprint 58 Wave 2 / Decision 36 `--link` exception: emit the
        // `_main` Export alias `.o` that tail-calls into the entry
        // module's GOT slot for `main`. Without this alias the system
        // linker has no `_main` symbol to resolve (the entry module's
        // bare `main` is `Linkage::Local`), and link fails with
        // "undefined symbol _main".
        let alias_bytes = crate::exe::generate_main_alias_object(
            &entry_got_symbol,
            main_got_slot,
            entry_fn_name,
        )?;
        let alias_o_path = cache_dir.join("__main_alias.o");
        std::fs::write(&alias_o_path, &alias_bytes).map_err(|e| CranelispError::ModuleError {
            message: format!("failed to write main alias .o: {e}"),
            location: ErrorLocation::from_span_file(Span::SYNTHETIC, Some(alias_o_path.clone())),
        })?;

        // Find the runtime bundle library.
        let bundle_lib = crate::exe::find_bundle_lib()?;

        // The executable stands beside the file this session compiled, under
        // its stem, unless `-o` names a path (repl/spec.md §0.2.1.1).
        let output_path =
            derive_link_output_path(&self.entry_source_file(&module)?, output_override);

        // Collision floor (§0.2.1.1 MUST): a directory at the resolved output
        // path is a clear cranelisp diagnostic naming the path, never a raw
        // `ld`/`cc` "cannot open output file … Is a directory" error.
        reject_output_path_is_directory(&output_path)?;

        // Compose the final .o list: nice-worker module .o files +
        // the `_main` alias .o. The alias is appended last so its Export
        // `_main` resolves the startup stub's Import.
        let mut all_o_paths = o_paths;
        all_o_paths.extend(platform_inputs.release_objects);
        all_o_paths.push(alias_o_path);

        // Link.
        crate::exe::link_executable(
            &output_path,
            &all_o_paths,
            &startup_o_path,
            &bundle_lib,
            &platform_inputs.rlib_paths,
        )
    }

    /// The `--link` inputs for the platforms the program loaded at compile
    /// time, one per platform however many times its form was processed
    /// (`design/int/io-integration.md` §2.8; platform-interface.md §7.3).
    ///
    /// Each record holds the platform's name, its layout check if it exported
    /// a hash, and its releases. The expected hash is regenerated from the
    /// live tables, so a drifted archive aborts at start. The releases are
    /// compiled into an object beside the startup object; a refusal is
    /// located at the form of the platform's last retained load.
    pub(crate) fn linked_platform_inputs(
        &self,
        cache_dir: &Path,
    ) -> Result<PlatformLinkInputs, CranelispError> {
        // `kept_dlls` holds one handle per processed `platform` form, and a
        // retry-from-top re-processes the entry's form, so a platform can
        // appear several times; each contributes one record. The last handle
        // is the load that was retained last.
        let loads: Vec<(String, Span, bool)> = {
            let guard = self
                .shared
                .kept_dlls
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            let names =
                dedup_platform_names_preserving_order(guard.iter().map(|p| p.name.as_str()));
            names
                .into_iter()
                .map(|name| {
                    let last = guard
                        .iter()
                        .rev()
                        .find(|p| p.name == name)
                        .unwrap_or_else(|| unreachable!("invariant: a deduped name was kept"));
                    let has_hash = last.layout_hash.is_some();
                    let span = last.span;
                    (name, span, has_hash)
                })
                .collect()
        };

        let names: Vec<String> = loads.iter().map(|(name, ..)| name.clone()).collect();
        let rlib_paths = crate::exe::find_platform_rlibs(
            &names,
            &self.shared.project_root,
            &self.lib_dirs(),
            &self.platform_dirs(),
        )?;

        let mut platforms = Vec::with_capacity(loads.len());
        let mut release_objects = Vec::new();
        for (name, span, has_hash) in loads {
            let layout_check = has_hash.then(|| {
                let roots = self
                    .shared
                    .symbol_tables
                    .get(&crate::platform::platform_module_path(&name))
                    .map(|t| cranelisp_backend::schema::platform_effect_roots(&t))
                    .unwrap_or_default();
                cranelisp_backend::exe::PlatformLayoutCheck {
                    name: name.clone(),
                    expected_hash: cranelisp_backend::schema::compute_layout_hash(
                        &self.shared.symbol_tables,
                        &roots,
                    ),
                }
            });
            let (releases, object) = crate::exe::write_release_object(
                &name,
                &self.shared.symbol_tables,
                span,
                cache_dir,
            )?;
            release_objects.extend(object);
            platforms.push(crate::exe::LinkedPlatform {
                name,
                layout_check,
                releases,
            });
        }

        Ok(PlatformLinkInputs {
            platforms,
            rlib_paths,
            release_objects,
        })
    }
}

/// The platform inputs of one `--link` (`CompilerSession::linked_platform_inputs`).
pub(crate) struct PlatformLinkInputs {
    /// One record per linked platform, in first-load order.
    pub(crate) platforms: Vec<crate::exe::LinkedPlatform>,
    /// The archives the linker force-loads.
    pub(crate) rlib_paths: Vec<PathBuf>,
    /// The platforms' release objects; a platform with nothing to release
    /// has none.
    pub(crate) release_objects: Vec<PathBuf>,
}

impl Drop for CompilerSession {
    fn drop(&mut self) {
        // Defensive: ensure workers are signalled and joined before this
        // session is destroyed. Prevents hangs (and mmap'd JIT pages going
        // out of scope while a worker still dereferences them) if the
        // session is dropped without an explicit `shutdown()` call — e.g.
        // during test teardown or panic unwinding. Sprint 57 Wave 4 G9
        // per `persistent-workers.md` §5.2.
        //
        // `shutdown()` is idempotent; calling it in Drop is safe even if
        // the caller already called it.
        self.shutdown();
        // The workers are joined, so no compile exists: the last drain, and
        // the check that no impl-shell rollback outlives the session (row
        // SH-1; s117 §2.4.1).
        crate::worker::drain_at_teardown(&self.shared);
    }
}

pub(crate) fn populate_ring0_got_slots(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
) {
    let primitives_path = ModuleFullPath::from("primitives");
    let Some(table) = symbol_tables.get(&primitives_path) else {
        // primitives module not seeded — register_builtins ordering broken.
        // Quietly skip; the regular pipeline error path will surface the
        // missing-module condition when a Ring 0 call is compiled.
        return;
    };
    // PRIMITIVES_TABLE: LazyLock<Arc<SymbolTable<Code, ()>>>. Deref the
    // LazyLock to the Arc, then `.as_ref()` to get `&SymbolTable`.
    let static_table = (*cranelisp_primitives::PRIMITIVES_TABLE).as_ref();
    // The callable slot rides on the `DefKind` variant (S83 reshape, FIXME
    // 0356/0357) — read both the static-source and session-dest slots via the
    // `callable_got_slot()` chokepoint.
    for (name, static_entry) in static_table.all_symbols() {
        let Some(src_slot) = static_entry.callable_got_slot() else {
            continue;
        };
        let ptr = static_table.got.load_slot(src_slot);
        let Some(session_entry) = table.get(name.as_ref()) else {
            continue;
        };
        let Some(dst_slot) = session_entry.callable_got_slot() else {
            continue;
        };
        table.got.store_slot(dst_slot, ptr);
    }
}

/// The `--link` executable's path (`repl/spec.md` §0.2.1.1): `source`, the file
/// the entry was compiled from, with its `.cl` extension replaced by the
/// platform's executable extension, or by none. `examples/hello.cl` gives
/// `examples/hello`, a project's `myproject/user.cl` gives `myproject/user`,
/// and the entry `a.b` gives `a/b`. The module's name and the target's
/// spelling are not read (`design/int/s130-src-defects.md` §21).
///
/// An explicit `-o <path>` wins verbatim; a relative one is left relative, so
/// the linker resolves it against the process cwd.
pub(crate) fn derive_link_output_path(source: &Path, output_override: Option<&Path>) -> PathBuf {
    match output_override {
        Some(path) => path.to_path_buf(),
        None => source.with_extension(std::env::consts::EXE_EXTENSION),
    }
}

/// Collision-diagnostic floor (`repl/spec.md` §0.2.1.1, MUST): if the resolved
/// `--link` output path is an existing **directory**, reject with a clear
/// cranelisp diagnostic naming the path, rather than surfacing a raw `ld`/`cc`
/// "cannot open output file … Is a directory" error (FIXME 0550).
fn reject_output_path_is_directory(output_path: &Path) -> Result<(), CranelispError> {
    if output_path.is_dir() {
        return Err(CranelispError::ModuleError {
            message: format!(
                "output path '{}' is a directory — use -o <path> to choose a \
                 different output",
                output_path.display()
            ),
            location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
        });
    }
    Ok(())
}

#[cfg(test)]
mod link_output_path_tests {
    use super::*;

    // spec: repl/spec.md §0.2.1.1 — design/int/s130-src-defects.md §21 row 1:
    // the executable takes its source's directory and stem, wherever the
    // source is, and never the project directory's name.
    #[test]
    fn the_output_is_the_sources_stem_in_its_directory() {
        for (source, output) in [
            ("/work/examples/hello.cl", "/work/examples/hello"),
            ("/work/myproject/user.cl", "/work/myproject/user"),
            ("/work/a/b.cl", "/work/a/b"),
            ("/work/a/b/c.cl", "/work/a/b/c"),
            ("/lib/m.cl", "/lib/m"),
            ("a/b.cl", "a/b"),
        ] {
            assert_eq!(
                derive_link_output_path(Path::new(source), None),
                PathBuf::from(format!("{output}{}", std::env::consts::EXE_SUFFIX)),
                "{source}"
            );
        }
    }

    // spec: repl/spec.md §0.2.1.1 — `-o <path>` wins verbatim, absolute or
    // relative.
    #[test]
    fn output_override_wins_verbatim() {
        for given in ["/tmp/out/bin", "build/app", "app.cl"] {
            assert_eq!(
                derive_link_output_path(Path::new("/work/a/b.cl"), Some(Path::new(given))),
                PathBuf::from(given)
            );
        }
    }

    // spec: repl/spec.md §0.2.1.1 — collision floor: an existing directory at
    // the output path yields a clear cranelisp diagnostic naming it as a
    // directory, exit-worthy, NOT a raw `ld`/`cc` error.
    #[test]
    fn existing_directory_output_path_is_rejected_with_diagnostic() {
        let td = tempfile::tempdir().unwrap();
        let dir_path = td.path().join("user");
        std::fs::create_dir(&dir_path).unwrap();
        let err = reject_output_path_is_directory(&dir_path)
            .expect_err("a directory output path must be rejected");
        let msg = format!("{err:?}");
        assert!(
            msg.to_lowercase().contains("directory"),
            "diagnostic must name that the path is a directory: {msg}"
        );
        // Negative: no raw linker error phrasing leaks from the cranelisp floor.
        assert!(
            !msg.contains("cannot open output file"),
            "must not be a raw ld error: {msg}"
        );
    }

    // spec: repl/spec.md §0.2.1.1 — a non-directory (or absent) output path is
    // accepted by the collision floor.
    #[test]
    fn non_directory_output_path_is_accepted() {
        let td = tempfile::tempdir().unwrap();
        // Absent path: fine.
        assert!(reject_output_path_is_directory(&td.path().join("user")).is_ok());
        // A regular file at the path: fine (it will be overwritten by the linker).
        let file_path = td.path().join("prog");
        std::fs::write(&file_path, b"old").unwrap();
        assert!(reject_output_path_is_directory(&file_path).is_ok());
    }
}

#[cfg(test)]
mod restore_notice_tests {
    use super::{is_persisted_definition_form, restored_definition_count};

    fn parse_one(src: &str) -> cranelisp_types::Sexp {
        cranelisp_frontend::parse(src).unwrap().remove(0)
    }

    // FIXME 0674 — the startup restore notice counts §15.7 persisted DEFINITION
    // forms; imports/exports/expressions are excluded (so an imports-only file
    // suppresses the notice).
    // spec: repl/spec.md §15.2.2 — restored-definition count.
    #[test]
    fn persisted_definition_forms_are_classified() {
        for src in [
            "(defn f [] 1)",
            "(defn- g [] 2)",
            "(def x 1)",
            "(const c 3)",
            "(deftype Color Red Green)",
            "(deftrait Show (show [a] a))",
            "(defmacro m [] 1)",
            "(impl Show Int (defn show [x] x))",
        ] {
            assert!(
                is_persisted_definition_form(&parse_one(src)),
                "def form: {src}"
            );
        }
    }

    #[test]
    fn non_definition_forms_are_excluded() {
        for src in [
            "(import [primitives [Int]])",
            "(export [foo [bar]])",
            "(mod child)",
            "(+ 1 2)",
            "42",
        ] {
            assert!(
                !is_persisted_definition_form(&parse_one(src)),
                "non-def: {src}"
            );
        }
    }

    // spec: repl/spec/15-session-persistence.md §15.2.2 — the notice counts
    // the file's persisted definitions; it is emitted only when the entry
    // compiled, so each of them was restored.
    #[test]
    fn restored_count_counts_every_persisted_definition() {
        let source = "(import [primitives [Int]])\n(defn f [] 1)\n(def x 1)\n";
        assert_eq!(restored_definition_count(source), Some(2));
    }

    // Empty / imports-only backing file suppresses (None).
    #[test]
    fn restored_count_empty_and_imports_only_suppress() {
        assert_eq!(restored_definition_count(""), None);
        assert_eq!(restored_definition_count("   \n"), None);
        assert_eq!(
            restored_definition_count("(import [primitives [Int]])\n"),
            None
        );
    }
}

#[cfg(test)]
mod watcher_reload_plan_tests {
    use super::*;
    use cranelisp_types::{CodegenBehaviour, ImportNames, ImportSpec};

    fn plan_session() -> (CompilerSession, tempfile::TempDir) {
        let root = tempfile::tempdir().expect("create watcher-plan project root");
        let mut session = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: true,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 0,
                run_mode: crate::session_v4::RunMode::Repl,
            },
            root.path().to_path_buf(),
            "user",
        )
        .expect("create watcher-plan session");
        session.set_lib_dirs(Vec::new());
        (session, root)
    }

    fn install_plan_module(
        session: &CompilerSession,
        root: &Path,
        module: &str,
        dependencies: &[&str],
    ) -> PathBuf {
        let module_path = ModuleFullPath::from(module);
        let path = root.join(format!("{module}.cl"));
        let mut table = SessionSymbolTable::new_with_params(module_path.clone());
        table
            .imports
            .extend(dependencies.iter().map(|dependency| ImportSpec {
                module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from(*dependency)),
                alias: None,
                names: ImportNames::Glob,
                span: Span::SYNTHETIC,
            }));
        session
            .shared
            .symbol_tables
            .insert(module_path.clone(), table);
        session
            .shared
            .file_to_module
            .lock()
            .unwrap_or_else(|error| error.into_inner())
            .insert(path.clone(), module_path);
        path
    }

    /// The plan the watcher builds for `changed` files.
    fn watcher_plan(
        session: &CompilerSession,
        changed: &[PathBuf],
    ) -> Vec<(ModuleFullPath, PathBuf)> {
        session.reload_plan(&session.watcher_roots(changed))
    }

    fn plan_names(plan: &[(ModuleFullPath, PathBuf)]) -> Vec<&str> {
        plan.iter().map(|(module, _)| module.as_ref()).collect()
    }

    /// Install `module` with no declared edge and a recorded lookup
    /// dependency on each of `recorded`, as a qualified reference records it.
    fn install_qualified_dependent(
        session: &CompilerSession,
        root: &Path,
        module: &str,
        recorded: &[&str],
    ) -> PathBuf {
        let path = install_plan_module(session, root, module, &[]);
        let mut table = session
            .shared
            .symbol_tables
            .get_mut(&ModuleFullPath::from(module))
            .expect("module just installed");
        for dependency in recorded {
            table.record_lookup_dependency(ModuleFullPath::from(*dependency));
        }
        path
    }

    fn position_of(names: &[&str], module: &str) -> usize {
        names
            .iter()
            .position(|name| *name == module)
            .unwrap_or_else(|| panic!("`{module}` selected: {names:?}"))
    }

    // spec: design/int/repl-lifecycle.md §1.2 Guards — a module whose only
    // edge to the changed module is a recorded (qualified-reference) edge is
    // selected, transitively through its own importer; a module with no edge
    // is not.
    #[test]
    fn reload_plan_selects_recorded_edge_dependents_transitively() {
        let (mut session, root) = plan_session();
        let changed = install_plan_module(&session, root.path(), "zlib", &[]);
        install_qualified_dependent(&session, root.path(), "app", &["zlib"]);
        install_plan_module(&session, root.path(), "app_user", &["app"]);
        install_plan_module(&session, root.path(), "unrelated", &[]);

        let plan = watcher_plan(&session, &[changed]);
        let names = plan_names(&plan);
        assert!(
            position_of(&names, "zlib") < position_of(&names, "app")
                && position_of(&names, "app") < position_of(&names, "app_user"),
            "{names:?}"
        );
        assert!(!names.contains(&"unrelated"), "{names:?}");
        session.shutdown();
    }

    // spec: repl/spec/14-file-watching.md §14.2; design/int/s130-src-defects.md
    // §23.8 — a dependent whose file is recorded absent is selected like any
    // other, since its compiled code calls the slots the changed module reuses.
    // An unrelated one is not.
    #[test]
    fn reload_plan_selects_a_dependent_recorded_absent() {
        let (mut session, root) = plan_session();
        let changed = install_plan_module(&session, root.path(), "zlib", &[]);
        for (module, dependencies) in [("app", &["zlib"][..]), ("unrelated", &[])] {
            let file = install_plan_module(&session, root.path(), module, dependencies);
            session
                .shared
                .record_source(&file, crate::watch::FileState::Absent);
        }
        assert_eq!(
            plan_names(&watcher_plan(&session, &[changed])),
            vec!["zlib", "app"]
        );
        session.shutdown();
    }

    // spec: design/int/repl-lifecycle.md §1.2 Guards; session-transaction.md
    // §7.3.2 — a dependent whose last rebuild failed has a partial table that
    // records no edge, and is still selected through its held reference's
    // qualified-reference edge when that dependency changes.
    #[test]
    fn reload_plan_selects_a_failed_dependent_through_its_reference() {
        let (mut session, root) = plan_session();
        let changed = install_plan_module(&session, root.path(), "zlib", &[]);
        install_plan_module(&session, root.path(), "app", &[]);
        let mut reference = SessionSymbolTable::new_with_params(ModuleFullPath::from("app"));
        reference.record_lookup_dependency(ModuleFullPath::from("zlib"));
        session
            .reload_references
            .insert(ModuleFullPath::from("app"), Arc::new(reference));

        let plan = watcher_plan(&session, &[changed]);
        let names = plan_names(&plan);
        assert!(
            position_of(&names, "zlib") < position_of(&names, "app"),
            "{names:?}"
        );
        session.shutdown();
    }

    // spec: design/int/repl-lifecycle.md §1.2 Guards — a dependent reached
    // only through a qualified reference, whose name sorts before its
    // dependency, is ordered after it when both change together.
    #[test]
    fn reload_plan_orders_qualified_dependent_after_its_dependency() {
        let (mut session, root) = plan_session();
        let app = install_qualified_dependent(&session, root.path(), "app", &["zlib"]);
        let zlib = install_plan_module(&session, root.path(), "zlib", &[]);

        let plan = watcher_plan(&session, &[app, zlib]);
        let names = plan_names(&plan);
        assert!(
            position_of(&names, "zlib") < position_of(&names, "app"),
            "{names:?}"
        );
        session.shutdown();
    }

    // spec: repl/spec.md §14.2 — an admitted dependency SCC is one ordering
    // component. Every member precedes a downstream consumer even when that
    // consumer's name sorts first.
    #[test]
    fn watcher_plan_orders_dependency_scc_before_lexical_downstream() {
        let (mut session, root) = plan_session();
        let changed = install_plan_module(&session, root.path(), "zz_root", &[]);
        install_plan_module(
            &session,
            root.path(),
            "middle_cycle_a",
            &["zz_root", "middle_cycle_b"],
        );
        install_plan_module(&session, root.path(), "middle_cycle_b", &["middle_cycle_a"]);
        install_plan_module(&session, root.path(), "aaa_downstream", &["middle_cycle_a"]);
        install_plan_module(&session, root.path(), "unrelated", &[]);

        let plan = watcher_plan(&session, &[changed]);
        let names = plan_names(&plan);
        let downstream = names
            .iter()
            .position(|name| *name == "aaa_downstream")
            .expect("downstream consumer selected");
        for dependency in ["middle_cycle_a", "middle_cycle_b"] {
            assert!(
                names.iter().position(|name| *name == dependency).unwrap() < downstream,
                "dependency component must precede downstream consumer: {names:?}"
            );
        }
        for selected in [
            "zz_root",
            "middle_cycle_a",
            "middle_cycle_b",
            "aaa_downstream",
        ] {
            assert_eq!(
                names.iter().filter(|name| **name == selected).count(),
                1,
                "each selected module occurs once: {names:?}"
            );
        }
        assert!(!names.contains(&"unrelated"));
        session.shutdown();
    }

    // spec: repl/spec.md §14.2 — simultaneously changed roots participate in
    // the same complete ordering plan; incoming HashSet order cannot put a
    // changed consumer ahead of its changed dependency.
    #[test]
    fn watcher_plan_orders_related_changed_roots_in_both_input_orders() {
        let (mut session, root) = plan_session();
        let dependency = install_plan_module(&session, root.path(), "changed_dependency", &[]);
        let consumer = install_plan_module(
            &session,
            root.path(),
            "changed_consumer",
            &["changed_dependency"],
        );
        install_plan_module(&session, root.path(), "unrelated", &[]);

        for changed in [
            vec![consumer.clone(), dependency.clone()],
            vec![dependency.clone(), consumer.clone()],
        ] {
            let plan = watcher_plan(&session, &changed);
            let names = plan_names(&plan);
            let dependency_index = names
                .iter()
                .position(|name| *name == "changed_dependency")
                .unwrap();
            let consumer_index = names
                .iter()
                .position(|name| *name == "changed_consumer")
                .unwrap();
            assert!(
                dependency_index < consumer_index,
                "changed dependency must precede changed consumer for either input order: {names:?}"
            );
            assert_eq!(
                names.len(),
                2,
                "unrelated module stays outside plan: {names:?}"
            );
        }
        session.shutdown();
    }

    // spec: design/int/repl-lifecycle.md §1.2 Guards, §1.2.1 — after startup
    // recovery of the chain `user` → `lib` → `base` with `base` failing, the
    // plan for `base` selects `lib` and `user`, in that order, although `lib`
    // keeps no table and neither dependent ever compiled a reference (ACT-1011).
    #[test]
    fn reload_plan_selects_startup_failed_dependents_through_failure_dependencies() {
        let (mut session, root) = plan_session();
        for (name, text) in [
            ("base.cl", "(defn b [] (undefined-name 1))\n"),
            ("lib.cl", "(import [base [b]])\n(defn f [] (b))\n"),
            ("user.cl", "(import [lib [f]])\n(defn g [] 1)\n"),
        ] {
            std::fs::write(root.path().join(name), text).expect("write chain file");
        }
        let error = session
            .register_module("user")
            .expect_err("precondition: the start fails");
        let recovery = session.recover_startup_failure("user", &error);
        assert!(recovery.report().is_some());
        let base = root
            .path()
            .join("base.cl")
            .canonicalize()
            .expect("base.cl exists");

        let plan = watcher_plan(&session, &[base]);

        assert_eq!(plan_names(&plan), vec!["base", "lib", "user"]);
        session.shutdown();
    }

    fn follow_on(modules: &[&str]) -> Vec<(ModuleFullPath, PathBuf)> {
        modules
            .iter()
            .map(|module| {
                (
                    ModuleFullPath::from(*module),
                    PathBuf::from(format!("{module}.cl")),
                )
            })
            .collect()
    }

    // spec: design/int/repl-lifecycle.md §1.2 (Recurrence stop) — the pure
    // step passes a new follow-on set and an empty one, and names a set that
    // recurs, whatever order its members arrive in.
    #[test]
    fn recurring_follow_on_names_only_a_set_seen_before() {
        let mut followed = HashSet::new();
        assert_eq!(
            recurring_follow_on(&mut followed, &follow_on(&["a", "b"])),
            None
        );
        assert_eq!(recurring_follow_on(&mut followed, &follow_on(&["a"])), None);
        assert_eq!(recurring_follow_on(&mut followed, &[]), None);
        assert_eq!(
            recurring_follow_on(&mut followed, &follow_on(&["b", "a"])),
            Some(BTreeSet::from([
                ModuleFullPath::from("a"),
                ModuleFullPath::from("b")
            ]))
        );
    }

    // spec: design/int/repl-lifecycle.md §1.2 (Recurrence stop) — the stop
    // fails every module of a recurring set, each joining the failed set with
    // failed source, and never reports it rebuilt; a module outside the set
    // keeps its outcome.
    #[test]
    fn recurrence_stop_fails_the_recurring_set() {
        let (mut session, _root) = plan_session();
        let mut outcomes = Vec::new();
        for module in ["a", "b", "c"] {
            record_outcome(
                &mut outcomes,
                &ModuleFullPath::from(module),
                Path::new("x.cl"),
                ReloadStatus::Rebuilt,
            );
        }
        let recurring = BTreeSet::from([ModuleFullPath::from("a"), ModuleFullPath::from("b")]);

        session.stop_unsettled_reload(&recurring, &mut outcomes, Vec::new());

        for outcome in &outcomes {
            let in_set = recurring.contains(&outcome.module);
            assert_eq!(
                matches!(outcome.status, ReloadStatus::Failed(_)),
                in_set,
                "{:?}",
                outcome.notice()
            );
            assert_eq!(
                session
                    .failed_modules
                    .get(&outcome.module)
                    .map(|failed| &failed.cause),
                in_set.then_some(&FailureCause::FailedSource)
            );
        }
        session.shutdown();
    }

    /// A member resumed after a deferral whose attempt failed with `message`,
    /// on a cycle when `cycle`.
    fn resumed_attempt(module: &str, message: &str, cycle: bool) -> DeferredAttempt {
        DeferredAttempt {
            module: ModuleFullPath::from(module),
            file: PathBuf::from(format!("{module}.cl")),
            deferral: Deferral {
                refusing: ModuleFullPath::from("x"),
                standing: Unsettled::Refused {
                    error: Box::new(CranelispError::ModuleError {
                        message: message.to_string(),
                        location: ErrorLocation::from_span(Span::SYNTHETIC),
                    }),
                    cause: FailureCause::FailedSource,
                    cycle,
                },
            },
        }
    }

    // spec: design/int/repl-lifecycle.md §1.2 (Refused by a later member),
    // §1.3.2 (Recurrence stop) — when the stop fires, a resumed member whose
    // attempt failed on a cycle keeps that error; one refused on a non-cycle
    // error by a since-rebuilt module reports that the order did not settle.
    #[test]
    fn recurrence_stop_keeps_only_a_cycle_failure_of_a_resumed_member() {
        let (mut session, _root) = plan_session();
        let mut outcomes = Vec::new();
        for module in ["p", "q"] {
            record_outcome(
                &mut outcomes,
                &ModuleFullPath::from(module),
                Path::new("x.cl"),
                ReloadStatus::Waiting,
            );
        }
        let recurring = BTreeSet::from([ModuleFullPath::from("p"), ModuleFullPath::from("q")]);
        let resumed = vec![
            resumed_attempt("p", "circular dependency detected: x -> p -> x", true),
            resumed_attempt("q", "stale refusal by x", false),
        ];

        session.stop_unsettled_reload(&recurring, &mut outcomes, resumed);

        let notice = |module: &str| {
            outcomes
                .iter()
                .find(|outcome| outcome.module.as_ref() == module)
                .and_then(|outcome| outcome.notice())
                .unwrap_or_default()
        };
        assert!(notice("p").contains("x -> p -> x"), "{}", notice("p"));
        assert!(notice("q").contains("did not settle"), "{}", notice("q"));
        assert!(!notice("q").contains("stale refusal"), "{}", notice("q"));
        session.shutdown();
    }

    fn chain_of(module: &str, refusals: &[(&str, &str)], failed: &[&str]) -> RefusalChain {
        let refusals: HashMap<ModuleFullPath, ModuleFullPath> = refusals
            .iter()
            .map(|(refused, by)| (ModuleFullPath::from(*refused), ModuleFullPath::from(*by)))
            .collect();
        refusal_chain(
            &ModuleFullPath::from(module),
            |refused| refusals.get(refused).cloned(),
            |dependency| failed.contains(&dependency.as_ref()),
        )
    }

    // spec: design/int/repl-lifecycle.md §1.3.1 (A refusal chain must end at a
    // failure), §1.3.2 (Refusal chain) — a module refused through a chain that
    // ends at a module standing failed waits, directly or transitively; two
    // modules refused only by each other, with no module standing failed, make
    // a cycle, so the refused module fails with the circular-dependency
    // diagnostic and the session stays locked; a chain stopping at a module
    // that neither stands failed nor was refused does not wait.
    #[test]
    fn refusal_chain_waits_only_when_it_ends_at_a_failure() {
        assert_eq!(chain_of("a", &[], &[]), RefusalChain::Unrefused);
        assert_eq!(
            chain_of("a", &[("a", "math")], &["math"]),
            RefusalChain::EndsAtFailure
        );
        assert_eq!(
            chain_of("a", &[("a", "b"), ("b", "math")], &["math"]),
            RefusalChain::EndsAtFailure
        );
        assert_eq!(
            chain_of("a", &[("a", "b"), ("b", "a")], &[]),
            RefusalChain::Cycle(vec![
                ModuleFullPath::from("a"),
                ModuleFullPath::from("b"),
                ModuleFullPath::from("a"),
            ])
        );
        let diagnostic = cycle_error(vec![
            ModuleFullPath::from("a"),
            ModuleFullPath::from("b"),
            ModuleFullPath::from("a"),
        ])
        .to_string();
        assert!(
            diagnostic.contains("circular dependency detected: a -> b -> a"),
            "{diagnostic}"
        );
        assert_eq!(chain_of("a", &[("a", "fresh")], &[]), RefusalChain::Broken);
        assert_eq!(
            chain_of("a", &[("a", "b"), ("b", "c"), ("c", "b")], &[]),
            RefusalChain::Broken
        );
    }
}

#[cfg(test)]
mod error_copy_tests {
    use super::*;

    // design/int/s130-src-defects.md §17.3, Copies — the copy is the same
    // variant at the same fixed position, with one located prefix.
    #[test]
    fn a_recorded_error_copy_keeps_the_variant_and_one_prefix() {
        let text = SourceText::of_file(Path::new("/p/m.cl"), "é missing".to_string());
        let error = text.located(CranelispError::TypeError {
            message: "undefined variable: missing".to_string(),
            location: ErrorLocation::from_span(Span::new(3, 10)),
        });
        let copy = crate::scheduler::error_copy(&error);
        assert!(matches!(copy, CranelispError::TypeError { .. }));
        assert_eq!(
            copy.to_string(),
            "type error at 2..9: undefined variable: missing"
        );
        assert_eq!(copy.location().file(), Some(Path::new("/p/m.cl")));
        assert_eq!(copy.location().line_col(), error.location().line_col());

        let refused = crate::scheduler::error_copy(&crate::worker::module_capacity_error(
            crate::worker::exhaustion_for_test("m", "overflow"),
        ));
        assert!(matches!(refused, CranelispError::ModuleCapacity { .. }));
    }
}

#[cfg(test)]
mod entry_registration_tests {
    use super::*;
    use crate::session_v4::RunMode;
    use cranelisp_types::CodegenBehaviour;

    fn session(root: &Path, run_mode: RunMode, lib_dirs: Vec<PathBuf>) -> CompilerSession {
        let mut s = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: true,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 0,
                run_mode,
            },
            root.to_path_buf(),
            "user",
        )
        .expect("test session bootstrap");
        s.set_lib_dirs(lib_dirs);
        s
    }

    // spec: design/int/s130-src-defects.md §16 row 2 — an entry whose stored
    // table holds one import holds exactly one at the next launch, launch after
    // launch.
    #[test]
    fn warm_launches_record_the_entrys_import_once() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(
            root.path().join("user.cl"),
            "(import [primitives [pure]])\n(defn main [] (pure 1))\n",
        )
        .unwrap();
        let counts: Vec<usize> = (0..3)
            .map(|_| cached_launch(root.path()).imports.len())
            .collect();
        assert_eq!(counts, [1, 1, 1]);
    }

    /// The slot facts a cached launch persists for `user`.
    #[derive(Debug, PartialEq, Eq)]
    struct PersistedSlots {
        retired: Vec<usize>,
        high_water: Option<usize>,
        authored: BTreeMap<Symbol, Option<usize>>,
    }

    impl PersistedSlots {
        fn of(table: &cranelisp_types::SymbolTable) -> Self {
            let retired: Vec<usize> = table
                .retired_slots()
                .iter()
                .map(|retired| retired.slot.index())
                .collect();
            let mut high_water = retired.iter().copied().max();
            let mut authored = BTreeMap::new();
            for (name, binding) in table.all_symbols() {
                let slot = binding.callable_got_slot();
                high_water = high_water.max(slot);
                if !is_minted_instance(binding)
                    && name.as_ref() != cranelisp_types::EXPRESSION_WRAPPER
                {
                    authored.insert(name.clone(), slot);
                }
            }
            PersistedSlots {
                retired,
                high_water,
                authored,
            }
        }
    }

    /// Run one `--run`-shaped launch of `user` over the project cache and
    /// return the table it persisted. Each minted instance must have code.
    fn cached_launch(root: &Path) -> cranelisp_types::SymbolTable {
        let mut s = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: false,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 1,
                run_mode: RunMode::Run,
            },
            root.to_path_buf(),
            "user",
        )
        .expect("test session bootstrap");
        s.set_lib_dirs(Vec::new());
        s.register_module("user").unwrap();
        s.wait_object_complete().unwrap();
        let module = ModuleFullPath::from("user");
        {
            let live = s.shared.symbol_tables.get(&module).unwrap();
            for (name, binding) in live.all_symbols() {
                let Some(callable) = binding.callable() else {
                    continue;
                };
                if let Life::Concrete {
                    minted_from: Some(_),
                    realization,
                    ..
                } = &callable.arm.life
                {
                    assert!(
                        matches!(
                            realization,
                            cranelisp_types::Realization::Body { code: Some(_), .. }
                        ),
                        "minted instance `{name}` has code"
                    );
                }
            }
        }
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");
        let cached = cranelisp_backend::cache::try_load_cached_module(&cache_dir, &module)
            .unwrap()
            .expect("the launch persists `user`");
        s.shutdown();
        cached.symbol_table
    }

    // spec: design/int/session-transaction.md §7.5, §8.2 — a cached restart of
    // unchanged source consumes no GOT capacity: the persisted tombstones and
    // slot high-water stay those of the first launch, each authored definition
    // keeps its slot, and each minted instance has code.
    #[test]
    fn cached_restarts_persist_no_new_tombstones_or_slots() {
        const GENERICS: usize = 4;
        let root = tempfile::tempdir().unwrap();
        let mut source = String::from("(import [primitives [*]])\n");
        for i in 0..GENERICS {
            source.push_str(&format!(
                "(defn id{i} [x] x)\n(defn use{i} [] (id{i} {i}))\n"
            ));
        }
        source.push_str("(defn main [] (add-i64 (use0) (use3)))\n");
        std::fs::write(root.path().join("user.cl"), source).unwrap();

        let first = PersistedSlots::of(&cached_launch(root.path()));
        assert!(
            first.authored.contains_key(&Symbol::from("use0")),
            "precondition: the authored callers persist with slots: {first:?}"
        );
        let second = PersistedSlots::of(&cached_launch(root.path()));
        let third = PersistedSlots::of(&cached_launch(root.path()));
        assert_eq!(
            second, first,
            "the second launch persists the first's slots"
        );
        assert_eq!(third, first, "the third launch persists the first's slots");
    }

    fn is_registered(s: &CompilerSession) -> bool {
        s.shared
            .scheduler
            .is_registered(&ModuleFullPath::from("user"))
    }

    /// A batch mode refuses a missing entry, naming the project-root file in
    /// the message and the location, before the scheduler learns of it.
    fn assert_missing_entry_refused(run_mode: RunMode) {
        let root = tempfile::tempdir().unwrap();
        let mut s = session(root.path(), run_mode, Vec::new());
        let expected = root.path().join("user.cl");
        let Err(error) = s.register_module("user") else {
            panic!("{run_mode:?}: a missing entry must not register as an empty module");
        };
        assert!(
            error.to_string().contains(&expected.display().to_string()),
            "{run_mode:?}: the error must name `{}`: {error}",
            expected.display()
        );
        assert_eq!(error.location().file(), Some(expected.as_path()));
        assert!(
            !is_registered(&s),
            "{run_mode:?}: the refusal must precede scheduler registration"
        );
        s.shutdown();
    }

    // spec: repl/spec/00-cli-invocation.md §0.5.5 Error Handling — rule 2:
    // `--run` (and `--test`, which compiles in `Run` mode) on a missing entry
    // file is an error naming it (design/int/int.md §6.1.1).
    #[test]
    fn run_mode_refuses_a_missing_entry_before_registration() {
        assert_missing_entry_refused(RunMode::Run);
    }

    // spec: repl/spec/00-cli-invocation.md §0.5.5 Error Handling — rule 2,
    // `--link`. Catches a mode test written as "is `Run`" instead of "is not
    // REPL".
    #[test]
    fn link_mode_refuses_a_missing_entry_before_registration() {
        assert_missing_entry_refused(RunMode::Link);
    }

    /// A cached `--link` session over the entry `entry` whose object work has
    /// drained, and the executable path it links to.
    fn drained_link_session(root: &Path, entry: &str) -> (CompilerSession, PathBuf) {
        std::fs::write(root.join(format!("{entry}.cl")), MAIN).unwrap();
        let s = compiled_link_session(root, entry, Vec::new());
        (s, root.join("linked"))
    }

    const MAIN: &str = "(import [primitives [pure]]) (defn main [] (pure 0))\n";

    /// A cached `--link` session opened on `root` and `lib_dirs` whose entry
    /// has compiled and whose object work has drained.
    fn compiled_link_session(root: &Path, entry: &str, lib_dirs: Vec<PathBuf>) -> CompilerSession {
        // The bundle is built beside the binary, one level above this test
        // executable's `deps/` directory.
        let bundle = std::env::current_exe()
            .unwrap()
            .parent()
            .and_then(Path::parent)
            .unwrap()
            .join("libcranelisp_exe_bundle.a");
        // SAFETY: nextest runs each test in its own process, and this runs
        // before the session spawns its workers.
        unsafe { std::env::set_var("CRANELISP_BUNDLE_PATH", bundle) };
        let mut s = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: false,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 1,
                run_mode: RunMode::Link,
            },
            root.to_path_buf(),
            entry,
        )
        .expect("test session bootstrap");
        s.set_lib_dirs(lib_dirs);
        s.register_module(entry).unwrap();
        s.wait_object_complete().unwrap();
        s
    }

    // spec: design/int/int.md §7.7 — under `--link`, a module whose object
    // pass stopped refuses the link before the system linker runs, with an
    // error naming the module and the cause.
    #[test]
    fn a_link_refuses_a_stopped_object_pass_before_the_system_linker() {
        let root = tempfile::tempdir().unwrap();
        let (mut s, executable) = drained_link_session(root.path(), "user");
        s.shared.cache.settle_object_pass(
            &ModuleFullPath::from("user"),
            Err(crate::cache::StoppedPass {
                stage: crate::cache::PassStage::Object,
                cause: "no space left on device".into(),
            }),
        );

        let refusal = match s.link_by_name("user", Some(&executable)) {
            Err(crate::session_v4::BatchError::Compiler(error)) => error.to_string(),
            other => panic!("a stopped object pass refuses the link: {other:?}"),
        };
        assert!(refusal.contains("`user`"), "{refusal}");
        assert!(refusal.contains("no space left on device"), "{refusal}");
        assert!(!executable.exists(), "the system linker did not run");
        s.shutdown();
    }

    // spec: design/int/int.md §7.7 — a clean `--link` session holds no
    // stopped-pass record and links.
    #[test]
    fn a_clean_link_session_holds_no_record_and_links() {
        let root = tempfile::tempdir().unwrap();
        let (mut s, executable) = drained_link_session(root.path(), "user");
        assert!(s.shared.cache.stopped_passes().is_empty());

        s.link_by_name("user", Some(&executable))
            .unwrap_or_else(|e| panic!("a clean session links: {e:?}"));
        assert!(executable.exists());
        s.shutdown();
    }

    /// Link `entry`, opened on `root` and `lib_dirs`, with no `-o`.
    fn link_without_output(
        root: &Path,
        entry: &str,
        lib_dirs: Vec<PathBuf>,
    ) -> Result<(), crate::session_v4::BatchError> {
        let mut s = compiled_link_session(root, entry, lib_dirs);
        let linked = s.link_by_name(entry, None);
        s.shutdown();
        linked
    }

    fn executable(path: PathBuf) -> PathBuf {
        path.with_extension(std::env::consts::EXE_EXTENSION)
    }

    // spec: repl/spec/00-cli-invocation.md §0.2.1.1 —
    // design/int/s130-src-defects.md §21 row 2: the executable of a dotted
    // entry stands beside its source, whichever root it is opened on, and
    // nothing is written under the module's name.
    #[test]
    fn a_dotted_entry_links_beside_its_source_from_either_root() {
        let root = tempfile::tempdir().unwrap();
        let root = root.path();
        std::fs::create_dir(root.join("a")).unwrap();
        std::fs::write(root.join("a.cl"), "(mod b)\n").unwrap();
        std::fs::write(root.join("a/b.cl"), MAIN).unwrap();
        let beside = executable(root.join("a/b"));
        let named = root.join(format!("a.b{}", std::env::consts::EXE_SUFFIX));
        for (opened, entry) in [(root.join("a"), "b"), (root.to_path_buf(), "a.b")] {
            link_without_output(&opened, entry, Vec::new())
                .unwrap_or_else(|e| panic!("{entry} links: {e:?}"));
            assert!(beside.exists(), "{entry}: {}", beside.display());
            assert!(!named.exists(), "{entry}: {}", named.display());
            std::fs::remove_file(&beside).unwrap();
        }
    }

    // spec: repl/spec/00-cli-invocation.md §0.2.1.1 — §21 row 3: the same two
    // directories down, and for an entry found only in a library directory.
    #[test]
    fn a_nested_and_a_library_entry_link_beside_their_sources() {
        let dir = tempfile::tempdir().unwrap();
        let (root, lib) = (dir.path().join("root"), dir.path().join("lib"));
        std::fs::create_dir_all(root.join("a/b")).unwrap();
        std::fs::create_dir(&lib).unwrap();
        std::fs::write(root.join("a.cl"), "(mod b)\n").unwrap();
        std::fs::write(root.join("a/b.cl"), "(mod c)\n").unwrap();
        std::fs::write(root.join("a/b/c.cl"), MAIN).unwrap();
        std::fs::write(lib.join("m.cl"), MAIN).unwrap();
        let mut misplaced = Vec::new();
        for (entry, lib_dirs, beside) in [
            ("a.b.c", Vec::new(), root.join("a/b/c")),
            ("m", vec![lib.clone()], lib.join("m")),
        ] {
            link_without_output(&root, entry, lib_dirs)
                .unwrap_or_else(|e| panic!("{entry} links: {e:?}"));
            let named = root.join(format!("{entry}{}", std::env::consts::EXE_SUFFIX));
            if !executable(beside).exists() || named.exists() {
                misplaced.push(entry);
            }
        }
        assert!(misplaced.is_empty(), "{misplaced:?}");
    }

    // spec: repl/spec/00-cli-invocation.md §0.2.1.1 — §21 row 4: a directory
    // where the executable would stand refuses the link, naming that path.
    #[test]
    fn a_directory_beside_the_entrys_source_refuses_the_link() {
        let root = tempfile::tempdir().unwrap();
        let root = root.path();
        let directory = executable(root.join("a/b"));
        std::fs::create_dir_all(&directory).unwrap();
        std::fs::write(root.join("a.cl"), "(mod b)\n").unwrap();
        std::fs::write(root.join("a/b.cl"), MAIN).unwrap();
        let refusal = match link_without_output(root, "a.b", Vec::new()) {
            Err(crate::session_v4::BatchError::Compiler(error)) => error.to_string(),
            other => panic!("a directory refuses the link: {other:?}"),
        };
        assert!(
            refusal.contains(&format!(
                "output path '{}' is a directory",
                directory.display()
            )),
            "{refusal}"
        );
    }

    // spec: spec/08-modules.md §8.9.3 — GOT symbol encoding: the symbol the
    // link step gives the `main` alias is the one the entry's own object
    // defines, for an entry whose path begins as a platform's export does.
    #[test]
    fn a_linked_entry_named_like_a_platform_starts_through_its_own_got_symbol() {
        let root = tempfile::tempdir().unwrap();
        let (mut s, executable) = drained_link_session(root.path(), "platform_x");
        let entry_object = s
            .shared
            .cache
            .all_paths()
            .into_iter()
            .find(|path| path.file_stem().is_some_and(|stem| stem == "platform_x"))
            .expect("the entry has an object");
        let linked = s.link_by_name("platform_x", Some(&executable));

        let alias = s.shared.cache.cache_dir().unwrap().join("__main_alias.o");
        let (imported, _) = crate::exe::got_symbols(&std::fs::read(alias).unwrap());
        let (_, defined) = crate::exe::got_symbols(&std::fs::read(entry_object).unwrap());
        assert_eq!(imported, defined);
        assert_eq!(imported.len(), 1, "{imported:?}");

        linked.unwrap_or_else(|e| panic!("the entry links: {e:?}"));
        assert!(
            std::process::Command::new(&executable)
                .status()
                .unwrap()
                .success(),
            "the linked entry runs"
        );
        s.shutdown();
    }

    // spec: repl/spec/00-cli-invocation.md §0.5.5 Error Handling — rule 2: the
    // REPL starts a missing entry as an empty module.
    #[test]
    fn repl_mode_registers_a_missing_entry_as_empty() {
        let root = tempfile::tempdir().unwrap();
        let mut s = session(root.path(), RunMode::Repl, Vec::new());
        s.register_module("user")
            .unwrap_or_else(|e| panic!("the REPL starts a missing entry empty: {e}"));
        assert!(is_registered(&s));
        s.shutdown();
    }

    // spec: repl/spec/00-cli-invocation.md §0.5.5 Error Handling — rule 2 is
    // about absence: an existing empty entry file registers in a batch mode.
    // spec: design/int/int.md §6.1.1 (Unreadable entry) — an entry file that
    // is not valid UTF-8 is a located error naming the file under `--run` and
    // in the REPL, and nothing is registered.
    #[test]
    fn an_unreadable_entry_is_a_located_error_with_no_registration() {
        for run_mode in [RunMode::Run, RunMode::Repl] {
            let root = tempfile::tempdir().unwrap();
            let path = root.path().join("user.cl");
            std::fs::write(&path, b"(defn g [] \xff)\n").unwrap();
            let mut s = session(root.path(), run_mode, Vec::new());
            let error = s
                .register_entry_module("user")
                .expect_err("an unreadable entry is refused");
            assert_eq!(
                error.location().file(),
                Some(path.as_path()),
                "{run_mode:?}"
            );
            assert!(
                error.to_string().contains("user.cl"),
                "{run_mode:?}: {error}"
            );
            assert!(!is_registered(&s), "{run_mode:?}");
            s.shutdown();
        }
    }

    #[test]
    fn run_mode_registers_an_existing_empty_entry() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("user.cl"), "").unwrap();
        let mut s = session(root.path(), RunMode::Run, Vec::new());
        s.register_module("user")
            .unwrap_or_else(|e| panic!("an existing empty entry registers: {e}"));
        assert!(is_registered(&s));
        s.shutdown();
    }

    // spec: repl/spec/00-cli-invocation.md §0.5.5 Error Handling — the entry is
    // missing only when the resolver finds no file. An entry found only in a
    // lib directory registers, so a project-root probe cannot stand in for the
    // resolver.
    #[test]
    fn run_mode_registers_an_entry_found_only_in_a_lib_directory() {
        let root = tempfile::tempdir().unwrap();
        let lib = tempfile::tempdir().unwrap();
        let lib_entry = lib.path().join("user.cl");
        std::fs::write(&lib_entry, "(defn from-lib [] 1)\n").unwrap();
        let mut s = session(root.path(), RunMode::Run, vec![lib.path().to_path_buf()]);
        s.register_module("user")
            .unwrap_or_else(|e| panic!("a lib-directory entry registers: {e}"));
        let recorded = s
            .shared
            .typecheck_products
            .get(&ModuleFullPath::from("user"))
            .and_then(|tp| tp.file_path.clone());
        assert_eq!(recorded, Some(lib_entry));
        s.shutdown();
    }
}

#[cfg(test)]
fn is_minted_instance<C: cranelisp_types::CodeStore>(
    binding: &cranelisp_types::Binding<C>,
) -> bool {
    binding.callable().is_some_and(|callable| {
        matches!(
            callable.arm.life,
            Life::Concrete {
                minted_from: Some(_),
                ..
            }
        )
    })
}

#[cfg(test)]
mod cache_owner_tests {
    use super::*;
    use crate::session_v4::RunMode;
    use cranelisp_types::CodegenBehaviour;
    use std::collections::BTreeMap;

    fn session(root: &Path) -> CompilerSession {
        let mut s = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: false,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 1,
                run_mode: RunMode::Run,
            },
            root.to_path_buf(),
            "user",
        )
        .expect("test session bootstrap");
        s.set_lib_dirs(Vec::new());
        s
    }

    /// Every file under `dir`, by relative path, with its bytes.
    fn snapshot(dir: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
        fn walk(base: &Path, dir: &Path, out: &mut BTreeMap<PathBuf, Vec<u8>>) {
            let Ok(entries) = std::fs::read_dir(dir) else {
                return;
            };
            for entry in entries.flatten() {
                let path = entry.path();
                if path.is_dir() {
                    walk(base, &path, out);
                } else {
                    let bytes = std::fs::read(&path).unwrap();
                    out.insert(path.strip_prefix(base).unwrap().to_path_buf(), bytes);
                }
            }
        }
        let mut out = BTreeMap::new();
        walk(dir, dir, &mut out);
        out
    }

    // spec: design/int/int.md §7.7, *One cache owner per project directory*
    // (ACT-1085) — while one session owns a project's cache, a second session
    // on the same root compiles into a private directory outside the project,
    // removed when it ends, and leaves the project's cache byte for byte as
    // it was. After the owner ends, a new session owns the project's cache.
    #[test]
    fn a_second_session_on_an_owned_project_uses_a_private_cache() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("user.cl"), "(defn main [] 41)\n").unwrap();
        let project_cache = root.path().join(".cranelisp-cache");

        let mut owner = session(root.path());
        assert_eq!(owner.shared.cache.cache_dir(), Some(project_cache.clone()));
        let before = snapshot(&project_cache);

        let mut contender = session(root.path());
        let private = contender.shared.cache.cache_dir().expect("cache enabled");
        assert!(
            !private.starts_with(root.path()),
            "the contender's cache is outside the project: {}",
            private.display()
        );
        contender.register_module("user").unwrap();
        contender.wait_object_complete().unwrap();
        assert!(
            private.join("user.o").is_file(),
            "the contender compiled into its private directory"
        );
        contender.shutdown();
        drop(contender);
        assert!(
            !private.exists(),
            "the private directory is removed at its end"
        );
        assert_eq!(
            snapshot(&project_cache),
            before,
            "the project's cache is unchanged"
        );

        owner.shutdown();
        drop(owner);
        let next = session(root.path());
        assert_eq!(
            next.shared.cache.cache_dir(),
            Some(project_cache),
            "the owner's lock ends with it"
        );
    }
}

#[cfg(test)]
mod displaced_alias_cleanup_tests {
    use super::*;
    use cranelisp_types::{
        CodegenBehaviour, ImportNames, ImportSpec, ModDecl, ModuleAliasEntry, ModuleName,
        Visibility,
    };

    fn session() -> (CompilerSession, tempfile::TempDir) {
        let root = tempfile::tempdir().expect("create project root");
        let mut session = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: true,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 0,
                run_mode: crate::session_v4::RunMode::Repl,
            },
            root.path().to_path_buf(),
            "user",
        )
        .expect("create session");
        session.set_lib_dirs(Vec::new());
        (session, root)
    }

    fn entry(session: &CompilerSession, key: &str) -> Option<String> {
        session
            .shared
            .module_aliases
            .get(&ModuleFullPath::from(key))
            .map(|entry| entry.target.to_string())
    }

    // spec: spec/08-modules.md §8.11.2.1 — a displaced table's cleanup removes
    // the entries its import aliases and mounts wrote, and nothing under a
    // declared child's name: an alias sharing a child's name is removed once,
    // and an entry under a child's name that no alias of the table carries
    // stays (int §6.9.8 row 4).
    #[test]
    fn displaced_cleanup_removes_aliases_and_no_child_name() {
        let (session, _root) = session();
        let module = ModuleFullPath::from("m");
        let child = |name: &str| ModDecl {
            name: ModuleName::from(name),
            visibility: Visibility::Public,
            inline_body: None,
            span: Span::SYNTHETIC,
        };
        let mut displaced = SessionSymbolTable::new_with_params(module.clone());
        displaced.submodules = vec![child("p"), child("q")];
        displaced.imports = vec![ImportSpec {
            module: cranelisp_types::ModuleReference::Path(ModuleFullPath::from("util")),
            alias: Some(ModuleName::from("p")),
            names: ImportNames::None,
            span: Span::SYNTHETIC,
        }];
        let aliases = &session.shared.module_aliases;
        for (key, target) in [("m.p", "util"), ("m.q", "elsewhere")] {
            aliases.insert(
                ModuleFullPath::from(key),
                ModuleAliasEntry::new(
                    ModuleFullPath::from(target),
                    Visibility::Private,
                    Span::SYNTHETIC,
                ),
            );
        }
        session
            .reset_module_session_state(&module, &displaced)
            .unwrap();
        assert_eq!(entry(&session, "m.p"), None, "the import alias is removed");
        assert_eq!(
            entry(&session, "m.q").as_deref(),
            Some("elsewhere"),
            "no alias of the table carries the child's name, so its entry stays"
        );
    }
}

/// Test hooks over the reload's plan.
#[cfg(test)]
pub(crate) mod hooks {
    use cranelisp_types::ModuleFullPath;
    use std::cell::Cell;
    use std::path::PathBuf;

    /// The order a reload's plan is run in.
    #[derive(Debug, Clone, Copy)]
    pub(crate) enum RootOrder {
        DeepestFirst,
        ShallowestFirst,
    }

    thread_local! {
        static ORDER: Cell<Option<RootOrder>> = const { Cell::new(None) };
    }

    /// Run `work` with every reload plan on this thread run in `order`.
    pub(crate) fn with_root_order<T>(order: RootOrder, work: impl FnOnce() -> T) -> T {
        ORDER.with(|cell| cell.set(Some(order)));
        let done = work();
        ORDER.with(|cell| cell.set(None));
        done
    }

    pub(super) fn order(roots: &mut [(ModuleFullPath, PathBuf)]) {
        let depth = |module: &ModuleFullPath| module.as_ref().matches('.').count();
        match ORDER.with(Cell::get) {
            Some(RootOrder::DeepestFirst) => {
                roots.sort_by_key(|(m, _)| std::cmp::Reverse(depth(m)))
            }
            Some(RootOrder::ShallowestFirst) => roots.sort_by_key(|(m, _)| depth(m)),
            None => {}
        }
    }
}
