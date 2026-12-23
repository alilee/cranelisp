// CompilerSession: v4 pipeline session (pipeline-v4.md §5, roadmap Steps 0-7).
//
// Wraps the existing CompilationSession. Batch compilation goes through the v4
// scheduler-driven path with lazy dependency discovery (Step 5). REPL eval
// routes through process_module_forms(Additive) with serial per-form processing
// (Step 7).

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU32};
use std::sync::{Arc, Mutex};

use cranelisp_types::{FQSymbol, ModuleFullPath, Warning};
// Re-exported for the `#[cfg(test)] mod *_tests` siblings that reach it via
// `use super::*` (they construct `SessionSettings`). The parent itself no
// longer names it directly (the `SessionSettings` field moved to `types.rs`).
#[cfg(test)]
pub(crate) use cranelisp_types::CodegenBehaviour;

use cranelisp_typecheck::CheckState;

use crate::code::SessionSymbolTable;
use crate::platform::LoadedPlatform;
use crate::scheduler::CompileScheduler;

// Re-export display functions so tests can import from session_v4 instead of repl.
pub use crate::display::format_result_value;
// QUIT_SENTINEL relocated to `repl.rs` (FIXME 0109 Wave D); re-exported here to
// preserve its former `session_v4::QUIT_SENTINEL` path + public reachability.
pub use crate::repl::QUIT_SENTINEL;

// S87 §2 decomposition — submodules. The `CompilerSession`/`SharedState` struct
// definitions stay in this parent (single definition site for the sibling
// `impl CompilerSession` blocks); the free fns, DTOs, and lifecycle impls move
// into the submodules below and are re-exported here so external paths
// (`crate::session_v4::X`) resolve unchanged (the compatibility membrane).
mod types;

/// The outcome of a batch entry operation that does not run or link
/// (`design/int/io-integration.md` §1; S124-Q8). `MissingMain` is the one
/// refusal without a source position: the entry module binds no `main`.
/// Every other refusal, located or not, is `Compiler`.
#[derive(Debug)]
pub enum BatchError {
    /// The entry module binds no `main`; `entry_file` is the entry module's
    /// source file as registration resolved it.
    MissingMain {
        entry_file: std::path::PathBuf,
    },
    Compiler(cranelisp_types::CranelispError),
}

impl From<cranelisp_types::CranelispError> for BatchError {
    fn from(error: cranelisp_types::CranelispError) -> Self {
        BatchError::Compiler(error)
    }
}

// types.rs — DTOs + leaf pure helpers (S87 §2.1). Re-exported to preserve
// `session_v4::X` paths used by main.rs / eval.rs / repl.rs / worker.rs /
// cluster.rs / platform.rs.
pub(crate) use self::types::{
    Asked, AuthoredPosition, BuiltIdentity, Declarations, DeclaredChild, DefinitionOrigin,
    EntryKey, FailedModule, FailureCause, HeldText, ImplIdentities, ImplRecordMatch, MacroCall,
    SavedText, TurnDefinitions, TurnRecord, UndeclaredAncestor, UnsavedText, compile_thread,
    dedup_platform_names_preserving_order, definition_identity, file_display_name, impl_identity,
    intrinsic_type_from_name, is_comment_only, match_impl_record, parens_balanced,
    resolve_priority_worker_count, unsaved_display_name,
};
pub use self::types::{
    CommandResult, EvalResult, Introspection, RunMode, SessionSettings, StartupRecovery,
    SymbolCategory, SymbolInfo, TypecheckProduct, parens_balanced_pub,
};

// test_runner — the shared test runner behind `--test`, `/run-tests` and
// `/run-all-tests`, plus the REPL-only `discover-tests` extern and its
// `TestRunnerState` (`design/int/test-runner.md`).
mod test_runner;
pub(crate) use self::test_runner::{
    TestDefinition, classify_test_definition, discover_tests_extern, set_test_runner_state,
};
pub use self::test_runner::{TestRunReport, TestRunnerState, supervise_tests};

// nice_worker.rs — the nice-worker object-codegen subsystem (S87 §2.1 / §3.3).
// `nice_worker_loop` is called by `CompilerSession::new`; `spawn_nice_workers`
// is a test-only helper referenced from `scheduler/tests.rs` as
// `session_v4::spawn_nice_workers` — re-exported to preserve that path.
pub(crate) mod nice_worker;
pub(crate) use self::nice_worker::nice_worker_loop;
#[cfg(test)]
pub use self::nice_worker::spawn_nice_workers;

// index_worker.rs — the Pillar-3 importable-symbol indexer (S91): the
// `ImportableIndices` (the two `.meta`-derived lookup indices on `SharedState`)
// + the three-branch per-module index pass drained by the nice workers off a
// SEPARATE worklist. Default-build (NOT agent-gated); backs `/search`.
pub(crate) mod index_worker;
pub(crate) use self::index_worker::ImportableIndices;

// shared_state.rs — `ReadOnlyMacroResolver` (the `/expand` read-only recognizer),
// the one `SharedState`-adjacent behavior that is neither a `CompilerSession`
// method nor a DTO (S87 §2.1). The `SharedState` struct definition itself stays
// in this parent (§2.0). Re-exported to preserve the `session_v4::X` path used
// by repl.rs.
mod shared_state;
pub(crate) use self::shared_state::ReadOnlyMacroResolver;

// lifecycle.rs — the big `impl CompilerSession` blocks (`new`, accessors, module
// registration, watcher reload, link, shutdown) + `impl Drop` +
// `populate_ring0_got_slots` (S87 §2.1). A sibling `impl CompilerSession`
// module; the struct defs stay in this parent (§2.0). `populate_ring0_got_slots`
// is module-internal to `lifecycle` (only `new` calls it), so no re-export.
mod lifecycle;
pub(crate) use self::lifecycle::ReloadStatus;

// settle.rs — the settle after a load and the one unload operation
// (`design/int/s127-module-load-drive.md` §2.3, §2.6).
mod settle;
pub(crate) use self::settle::loaded_snapshot;

// retire.rs — a save that removes a loaded child's declaration retires it, and
// the prompt leaves a retired module (`design/int/s127-module-load-drive.md` §2.5).
mod retire;

// ---------------------------------------------------------------------------
// CompilerSession (pipeline-v4.md §5)
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// SharedState (thread-safe state for priority + nice workers)
// ---------------------------------------------------------------------------

/// Thread-safe state shared between the main thread and nice worker threads.
///
/// Separated from `CompilerSession` so that nice workers can hold `&SharedState`
/// while the main thread retains `&mut CompilerSession` for priority worker
/// operations. All fields are inherently thread-safe (Mutex, AtomicBool,
/// read-only after construction).
pub struct SharedState {
    /// Compilation scheduler. Tracks module lifecycle and coordinates
    /// work items. Internal Mutex + condvars for thread-safe access.
    pub scheduler: CompileScheduler,

    /// Project root directory (read-only after construction). Sprint 57
    /// Wave 4 G9: moved here from `CompilerSession` so persistent priority
    /// workers can access it without borrow glue.
    pub project_root: PathBuf,

    /// Lib directories for module resolution (§8.11.2 tier 3). Wrapped in
    /// `Mutex` so tests (and future runtime reconfiguration) can update the
    /// set after workers have spawned; workers hold the lock only for the
    /// duration of a single read (rare per compile). Sprint 57 Wave 4 G9:
    /// moved here from `CompilerSession` for persistent-worker access.
    pub lib_dirs: Mutex<Vec<PathBuf>>,

    /// Extra platform DLL search directories (§8.11.3 tier 3). Same Mutex
    /// rationale as `lib_dirs`. Sprint 57 Wave 4 G9: moved here from
    /// `CompilerSession` for persistent-worker access.
    pub platform_dirs: Mutex<Vec<PathBuf>>,

    // S78 in-call-stack restructure: `module_sexps` and `suspend_states` are
    // DELETED. The cluster sexps now ride the scheduler work packet
    // (`PriorityWork::Typecheck { module, sexps }`, stored on `ModuleState`);
    // the half-finished suspend state is gone (retry-from-top rebuilds it from
    // the packet sexps each pass). These two cross-thread in-progress parking
    // maps were the S60–S62 heisenbug substrate (state externalized into a
    // shared map and re-read by a different thread after an unblock); removing
    // them removes the substrate. `SharedState` drops 16 → 14 pub fields.
    /// Object cache — on-disk `.o` + sidecar pair facade
    /// (`design/int/int.md` §7). Sprint 67 Cluster B sub-fire 3 replaces the three pre-S67 SharedState fields
    /// (`cache_dir: Option<PathBuf>`, `cache_state: Mutex<Option<CacheState>>`,
    /// `compiled_o_paths: Mutex<Vec<PathBuf>>`) with this single facade
    /// owner. Workers and the initiator dispatch through `ObjectCache`
    /// methods (`is_enabled`, `cache_dir`, `record_source_hash`,
    /// `validate`, `record_cache_hit`, `record_compiled`,
    /// `source_hash`, `flush_manifest`, `append_o_path`, `all_paths`) —
    /// the method surface is the load-bearing facade landing.
    pub cache: std::sync::Arc<crate::cache::ObjectCache>,

    /// Flag for nice worker priority promotion during hot flush (Step 10).
    /// When set to true, nice workers self-promote to normal OS priority.
    ///
    /// **Sprint 67 Cluster B investigation verified LIVE.** Atomic flag is
    /// read by `spawn_nice_workers` per-iteration to detect hot-flush priority
    /// boost requests; written by `wait_object_complete` when the initiator
    /// thread requests a flush. Facade-plan `PFR — facade widens` (S67 W1
    /// row) holds. Deferred to S68 facade refresh per FIXME 0208.
    pub promote_nice_workers: AtomicBool,

    // Sprint 67 Cluster B sub-fire 2e: `cached_modules: Mutex<HashSet<...>>`
    // deleted. The scheduler's per-module `cached_modules` set is the single
    // source of truth, accessed via `CompileScheduler::cached_module_insert /
    // contains / remove` (formerly only `is_cached_module` was public). The
    // SharedState duplicate was redundant — every write to it was paired
    // with a `scheduler.register_module_cached` call that already populated
    // the scheduler-side set.
    /// File path to module path mapping. Populated during handle_import
    /// when modules are first discovered. Used by the file watcher to
    /// identify which module changed.
    pub file_to_module: Mutex<HashMap<PathBuf, ModuleFullPath>>,

    /// The state of each source file as the session last loaded, reloaded or
    /// wrote it, keyed by canonical path (`design/int/repl-lifecycle.md`
    /// §1.3.1, Write chokepoint, Unseen save). Kept whether or not the OS
    /// watcher started; regeneration refuses to write over a file whose state
    /// on disk differs from it.
    pub(crate) recorded_sources: dashmap::DashMap<PathBuf, crate::watch::FileState>,

    // Sprint 67 Cluster B sub-fire 3: `cache_state: Mutex<Option<CacheState>>`
    // was here. Folded into `ObjectCache` (above) as interior state — callers
    // now dispatch through `shared.cache.*` methods.

    // Form construction is mode-agnostic; trace runtime support is available
    // in every build mode (spec/04-expressions.md §4.12.9).

    // -- Stateless TC: shared state (Sprint 51) --
    // The single source of truth for per-module symbol data. Formerly owned
    // by TypeChecker; now on SharedState for direct access by all workers.
    /// Per-module symbol tables. The single source of truth for per-module
    /// symbol data. Workers and session methods access this directly.
    ///
    /// Sprint 58 Wave 3b (Decision 35): the integration layer's concrete
    /// `C = Code` (an enum unifying `Code::Jit { Arc<Jit>, ptr }` and
    /// `Code::Linker { Arc<Linker>, ptr }`); `L = ()` (per-symbol Linker
    /// retention via `Code::Linker.linker` covers every case where a
    /// Linker needs to outlive its construction). See `src/code.rs` for
    /// the `Code` enum definition + reclaim contract; `SessionSymbolTable`
    /// is the alias.
    pub symbol_tables: dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,

    /// Monotonic counter for fresh type variable IDs. Shared across all
    /// TypeCheckEnv instances for concurrent workers.
    pub next_type_id: AtomicU32,

    /// Session-scoped module-path aliases (§8.6.6). int owns alias
    /// installation (BC §2 invariant 2 — import/export registration is an
    /// int-side concern, struck from typecheck in S76). typecheck reads this
    /// read-only via `TypeCheckEnv`/`check_forms`; the resolution primitive
    /// (`cranelisp_types::resolve`) consults it for qualified-name longest-
    /// prefix substitution. Populated by the int-side alias installer at
    /// parse-time (`process_cluster` pre-`check_forms`).
    pub module_aliases: cranelisp_types::ModuleAliases,

    /// Per-module prelude-outer-scope fallback flags (S78 §2.7 — prelude as
    /// an OUTER SCOPE, not flattened into each table). `module_path → true`
    /// ⇒ a bare-name inner-table miss falls back to the `prelude` module's
    /// own table (chain-following its `(export [primitives [*]])` re-exports
    /// to the canonical primitive entries). Absent OR `false` ⇒ no fallback.
    /// int populates this in `inject_prelude_if_needed` (the one site that
    /// decides the ON/OFF condition via `sexps_reference_prelude`); typecheck
    /// reads it read-only via `TypeCheckEnv`/`check_forms` (the 5th param) at
    /// its two bare-name resolution chokepoints. The synthetic `prelude`
    /// module itself, and any module that references/refuses prelude, are
    /// simply never inserted (absence-is-OFF). Session-side and unserialized
    /// — recomputed per session from source, never cached.
    pub prelude_fallback: cranelisp_typecheck::PreludeFallback,

    /// Per-module declared-export closure `D(M)` (FIXME 0604 §2.2 — the S115
    /// corrected predicate's data source). `M → {names M's own (export …) specs
    /// bring in}`, recorded by the int-side `install_exports` seam and read by
    /// `check_exposed_candidate_closure` at the live commit gate
    /// (`commit_staging_to_live`)
    /// to reject a phantom PUBLIC re-export whose name is outside `M`'s declared
    /// export surface. A SEPARATE `DashMap` from `symbol_tables` (so a read never
    /// re-enters a `get_mut` shard — the deadlock hazard), session-side and
    /// **unserialized** (recomputed per session; modelled on `prelude_fallback`).
    /// No `cranelisp-types`/schema/public-api impact.
    pub declared_exports: crate::imports::DeclaredExports,

    // Sprint 67 Cluster B sub-fire 2d: `current_module: Mutex<ModuleFullPath>`
    // was here. Relocated (PIF) to `CompilerSession::current_repl_module`.
    // REPL is single-threaded
    // against this state; the Mutex was vestigial. Workers receive their
    // module per `PriorityWork` / `NiceWork` work item and never need to
    // read the REPL's current namespace.

    // Sprint 77 W-SharedState (FIXME 0176/0179): `repl_check_state:
    // Mutex<Option<CheckState>>` was here. PIF-relocated to
    // `CompilerSession.repl_check_state`. The S67
    // investigation flagged it `PIF — relocate to CompilerSession`; the S77
    // source walk confirmed every access is on the single-threaded initiator
    // (REPL `&mut self` methods, `take()`/restore around a stack-local
    // `ModuleCompiler`) — workers never touch it, so the relocation is
    // race-free. (S78 then deleted `module_sexps` / `suspend_states` outright —
    // the cluster sexps ride the scheduler work packet; no worker-shared
    // in-progress map remains.)

    // -- Target data model (session-restructure.md) --
    // DashMaps are inherently concurrent and accessible to both priority
    // and nice workers via Arc<SharedState>.
    /// Per-module typecheck products (replaces TC-internal storage).
    pub typecheck_products: dashmap::DashMap<ModuleFullPath, TypecheckProduct>,
    // Sprint 58 Step 5b (Decision 22): the `codegen_programs` transient
    // stash is gone — the nice worker walks `symbol_tables[module]
    // .defined_symbols()` directly to enumerate codegen targets, the same
    // predicate the priority worker uses, so no parallel store is needed.

    // Sprint 57 Wave 2 G6: `codegen_products: DashMap<ModuleFullPath, CodegenProduct>`
    // was here. Deleted. Compiled code is read from
    // `symbol_tables[module].get(name).code`.
    //
    // Sprint 58 Wave 3b (Decision 35): `kept_jits: Mutex<Vec<KeptJit>>` and
    // `kept_linkers: Mutex<Vec<Linker>>` retention pools dissolved. The
    // `Arc<Jit>` retention root moved per-entry onto `Code::Jit { jit, ptr }`
    // on each `ModuleEntry::Def.code`; the `Arc<Linker>` retention root
    // moved per-entry onto `Code::Linker { linker, ptr }`. When a REPL
    // user redefines a defn, the prior `ModuleEntry::Def` value drops; if
    // no other entry references the same `Arc<Jit>`, the count hits zero
    // and `Jit::Drop` calls `unsafe JITModule::free_memory()` — the
    // Decision 31 Scenario 2 per-redefinition reclaim primitive. See
    // `src/code.rs` for the `Code` enum; `design/int/int.md`
    // §5 for the dissolution rationale.
    /// Platform DLL retention pool (Sprint 57 Wave 3 G8). Holds
    /// `LoadedPlatform` handles for the session lifetime so that every
    /// platform-fn pointer in a per-module GOT (referenced by an entry's
    /// `ModuleEntry::Def.got_slot`) remains valid for as long as any code on
    /// the symbol tables might dispatch through it. (Sprint 66 Wave 0
    /// amendment — the prior `ModuleEntry::Def.fn_ptr` field has been
    /// replaced by GOT-as-single-source-of-truth.)
    ///
    /// # Safety invariant
    ///
    /// Each platform-fn GOT entry is valid for as long as the owning DLL
    /// handle is in `SharedState::kept_dlls`. Sessions retain these handles
    /// for their full lifetime; the pool is never drained. Pushing a
    /// `LoadedPlatform` is the write that makes its GOT pointers safe to
    /// call; dropping a `LoadedPlatform` invalidates its pointers. On drop
    /// (end of session) all pointers are simultaneously invalidated, which
    /// is fine because nothing can still be calling them after drop.
    pub kept_dlls: Mutex<Vec<LoadedPlatform>>,
    /// The loaded platforms whose releases are owed: inserted by a load's
    /// retain step, cleared by the settle in the readiness step before
    /// compiled code next runs (`design/int/io-integration.md` §2.7).
    pub(crate) owed_platform_releases: crate::platform::releases::OwedPlatformReleases,
    /// The interface key of every platform the session holds, published by
    /// its retain step with its table (`design/int/s130-src-defects.md` §7.1).
    pub(crate) platform_interfaces: crate::platform::PlatformInterfaces,
    /// Per-symbol introspection data, **REPL-only** (D1/D1b). `Some(map)` only
    /// under `RunMode::Repl`; `None` in `--run`/`--link` — the store does not
    /// exist in batch (it is not merely unpopulated). The compile pipeline reads
    /// nothing from it (macro `sexp`, the one compile datum, lives on the symbol
    /// table per D1). Slash commands (`/sig`,`/doc`,`/source`,`/sexp`,`/clif`)
    /// read it; absent ⇒ they no-op. (`/disasm` re-derives on demand via
    /// `produce_disasm` — it does NOT read this store.)
    pub introspection: Option<dashmap::DashMap<FQSymbol, Introspection>>,

    /// Pillar-3 importable-symbol indices (S91, `design/int/agent.md §25.3`).
    /// The two `.meta`-derived lookup indices + the `IndexModule` worklist that
    /// back `/search` over reachable-but-unimported modules. A FIFTH structure,
    /// SEPARATE from the four session-state maps above (`symbol_tables` /
    /// `module_aliases` / `prelude_fallback` / `introspection`) — the indexer
    /// never writes those (R13 no-session-state-residue). Populated by the
    /// nice-worker burn-down (REPL-only by construction, R17) off a worklist
    /// distinct from the object-codegen worklist (no `.o` entanglement, §25.1).
    /// NOT serialized, NO `CACHE_SCHEMA_VERSION` bump (rebuildable from `.meta`,
    /// R16). `pub(crate)`, guard-excluded.
    pub(crate) importable_indices: ImportableIndices,

    /// Which CLI verb launched this session (D1 ruling §4). The explicit
    /// REPL-vs-batch signal: `run_mode.populates_introspection()` gates
    /// introspection population to `Repl` only (`cluster::process_cluster`);
    /// `run_mode.is_repl()` drives the platform layout-hash gate
    /// (`worker.rs` `handle_platform`). Replaces the former
    /// `introspection.is_some()` proxy.
    pub run_mode: RunMode,

    /// The session's ENTRY module — the `main`-bearing / REPL-target module
    /// the session was asked to compile (S78 §1), fixed at construction. Named
    /// by the CLI target, defaulting to `"user"` only when no target is given.
    /// `/mod` with no argument returns the REPL cursor here; `/mod` moves the
    /// cursor, never the entry. Only the entry may declare a platform
    /// (`spec/10-io.md` §10.9.1).
    pub(crate) entry_module: ModuleFullPath,

    /// The entry sequence the next REPL-entered authored form takes
    /// (`design/int/s125-binary-clean.md` §4.2).
    pub(crate) entered_forms: std::sync::atomic::AtomicU64,

    /// Session-lifetime retention pool for superseded code
    /// (`design/int/session-transaction.md` §6). Append-only, never drained
    /// (the `kept_dlls` precedent): a publication pushes each displaced
    /// compiled owner here (frozen-slot supersession — stale closures and
    /// in-flight frames keep executing the old pages through the frozen slot).
    /// Bounded by the count of displacing redefinitions in one session;
    /// restart reclaims everything.
    /// This pool is also the cure for the former `*code = None` latent
    /// page-free hazard on the Replace/reload paths (design §6.3).
    pub(crate) retained_code: crate::redefine::RetentionPool,

    /// Modules whose trace-bearing targets were compiled while the prelude
    /// had not published, owed a recompile before compiled code next runs
    /// (`design/int/s125-binary-clean.md` §6.2).
    pub(crate) owed_trace_recompiles: crate::trace_recompile::OwedTraceRecompiles,

    /// Fresh-JIT type-directed result-release targets. Each address is paired
    /// with the `Code` owner that keeps its JIT allocation live. Prepared
    /// turns replace these rows only after their exact batch compiles.
    pub(crate) fresh_jit_drop_glues: dashmap::DashMap<
        (ModuleFullPath, cranelisp_types::ConcreteType),
        crate::worker::FreshJitDropGlue,
    >,

    /// Test runner state read by the host-promised `discover-tests` extern.
    ///
    /// Boxed so the pointer is stable for the session's lifetime. The
    /// `TEST_RUNNER` thread-local stores `*const TestRunnerState` derived from
    /// this Box; because the Box owns the allocation for the full session and
    /// the pointed-at `current_module` field is wrapped in `Mutex`, the
    /// thread-local pointer is always safe to dereference while
    /// `CompilerSession` is alive.
    ///
    /// The state is session-wide, not per-compilation, so the extern is
    /// promised unconditionally at JIT setup.
    pub test_runner_state: Box<TestRunnerState>,
    /// This state's own `Arc`, weakly: what an owner of uncommitted
    /// impl-shell tokens rolls them back through when it is dropped
    /// unpublished (`design/int/s117-conformance-recovery.md` §2.4.1). Empty
    /// for a state not held behind an `Arc`.
    pub(crate) this: std::sync::Weak<SharedState>,
    /// The trait homes with which an impl-shell rollback was parked because
    /// the home's table was held when its owner dropped (row SH-2): a hint
    /// for the drain sites, visited where no compile is in flight. The
    /// parked rollback itself lives in the home's registry
    /// (`design/int/s117-conformance-recovery.md` §2.4.1).
    pub(crate) parked_shell_homes: Mutex<std::collections::BTreeSet<ModuleFullPath>>,
    // Sprint 58 Step 5a (Decision 33): `module_structures` was a parallel
    // store for `(import …)`/`(export …)`/`(platform …)`/`(mod …)` decls in
    // source order. Those are now fields on `SymbolTable` itself
    // (populated by `src/worker.rs` form-handlers, read by `src/save.rs`
    // and the file-watcher cascade in `try_pop_changes`).
}

// `EvalInFlightGuard` — deleted in S78 Step 3 (OQ-3). The RAII guard that set
// `ModuleState::eval_in_flight` across `register_dep_for_eval` to suppress a
// worker claiming the caller module is gone with the flag it managed. The
// in-call-stack model keeps the caller's cluster state on the eval thread's
// stack frame, so no worker can observe it mid-wait — there is no race to
// suppress. The observable parity is guarded by the H5-replay gate.

/// What a save's rebuild left failed without locking the session
/// (`design/int/s127-module-load-drive.md` §2.3, *The save route*).
#[derive(Debug, Default)]
pub(crate) struct AncestorHeld {
    /// Each ancestor the rebuild loaded that failed, with the file whose save
    /// attempts it again. Its table is purged; its watcher mapping stays.
    pub(crate) failures: BTreeMap<ModuleFullPath, std::path::PathBuf>,
    /// Each rebuilt module refused by an ancestor failure: held `Failed` in the
    /// scheduler, outside the failed set, so it refuses what reaches it and
    /// its dependents wait on it.
    pub(crate) refused: BTreeSet<ModuleFullPath>,
}

/// The compiler session — scheduler-driven concurrent compilation.
///
/// One session per process. Owns the TypeChecker, codegen state, and
/// scheduler. Persistent priority + nice worker threads are spawned in
/// `new()` and joined in `shutdown()` / `Drop` (Sprint 57 Wave 4 G9).
pub struct CompilerSession {
    /// Thread-safe state shared with nice + priority worker threads. Wrapped
    /// in Arc so workers get an independent clone. Sprint 57 Wave 4 G9
    /// moved `project_root`, `lib_dirs`, `platform_dirs` here so persistent
    /// priority workers can access them without borrow glue. Convenience
    /// accessors (`project_root()`, `lib_dirs()`, `platform_dirs()`) are
    /// provided below for call sites that previously held direct fields.
    pub shared: Arc<SharedState>,

    // -- REPL-specific state (pipeline-v4.md §6) --
    /// The failed set: each module standing failed, ordered by module, with
    /// the file whose save the session awaits and the cause
    /// (`design/int/repl-lifecycle.md` §1.3.1). The session is locked exactly
    /// when it is non-empty ([`Self::is_locked`]); no lock flag is stored.
    /// Session state only, so a restart compiles the saved source afresh.
    pub(crate) failed_modules: BTreeMap<ModuleFullPath, FailedModule>,
    /// What the current or last eval turn installed (`TurnRecord`).
    pub(crate) turn_record: TurnRecord,
    /// The save error the last turn owes the prompt
    /// ([`CompilerSession::take_save_error`]).
    pub(crate) save_error: Option<String>,
    /// The notices of the reload a typed inline `mod` ran, printed at the
    /// turn's poll point (`design/int/s130-src-defects.md` §35, step 3).
    pub(crate) turn_notices: Vec<String>,
    /// The children whose bodies the turn's inline `mod` forms wrote.
    pub(crate) typed_children: std::collections::BTreeSet<ModuleFullPath>,
    /// The failed loads of those children, recorded at the turn's end.
    pub(crate) typed_failed_loads: Vec<crate::scheduler::ResetModule>,
    /// The input of the turn being evaluated, which its errors' spans count
    /// from.
    pub(crate) turn_text: std::sync::Arc<crate::source_text::SourceText>,
    /// The reload plan's saved text per root, made by its declaration phase
    /// and moved into the root's rebuild (`SavedText`).
    pub(crate) saved_texts: HashMap<ModuleFullPath, SavedText>,

    /// The source of each module that has no file and whose rebuild has not
    /// yet succeeded (`UnsavedText`). It outlives a plan: the module's table is
    /// empty while it fails or waits, so nothing else holds its definitions.
    pub(crate) unsaved_texts: HashMap<ModuleFullPath, UnsavedText>,

    /// Each module's held text and what it owes its file
    /// (`design/int/s130-src-defects.md` §32).
    pub(crate) held_texts: BTreeMap<ModuleFullPath, HeldText>,
    /// Each failed module's requests, as its last attempt's search recorded
    /// them, each with every place its module would be read from, so that a
    /// file's appearance tries the asker again. No folder is watched for one
    /// (REPL §14.1).
    pub(crate) asked_files:
        BTreeMap<ModuleFullPath, Vec<(crate::scheduler::MissingRequest, Vec<PathBuf>)>>,
    /// The step after a turn has run this turn.
    pub(crate) files_settled: bool,

    /// Each module's established reference while its whole-file rebuilds keep
    /// failing: the table the first failing rebuild displaced
    /// (`design/int/session-transaction.md` §7.3.2). Only a successful reload
    /// of the module drops it.
    pub(crate) reload_references: HashMap<ModuleFullPath, Arc<SessionSymbolTable>>,

    /// Each module's failure dependencies since it last compiled: every module
    /// through which one of its attempts failed
    /// (`design/int/repl-lifecycle.md` §1.2.1). Reload selection reads them;
    /// only a successful reload of the module clears them.
    pub(crate) failure_dependencies: HashMap<ModuleFullPath, BTreeSet<ModuleFullPath>>,

    /// The save route's failures that do not lock
    /// (`design/int/s127-module-load-drive.md` §2.3, *The save route*).
    pub(crate) ancestor_held: AncestorHeld,

    /// File watcher for REPL mode. Initialized via `init_watcher()` after
    /// construction. None in batch/link modes or if OS watcher unavailable.
    pub watcher: Option<crate::watch::FileWatcher>,

    /// Worker thread pool — priority + nice handles + nice-worker count.
    /// Sprint 67 Cluster B sub-fire 2a/2b. Replaces the three pre-S67 fields
    /// (`priority_worker_handles`, `nice_worker_handles`, `nice_workers`).
    /// Joined in `shutdown()` / `Drop`. The facade method surface
    /// (`WorkerPool::shutdown`, `WorkerPool::nice_worker_count`) is the
    /// stable touch-point for the rest of `int`; internal data shape is
    /// free to evolve in S68.
    ///
    /// `pub(crate)` (FIXME 0109 Wave D): the slash-command `handle_*` /
    /// prompt methods relocated to `repl.rs` reach this field; Rust field
    /// privacy is module-scoped, so the sibling-module `impl CompilerSession`
    /// blocks require crate visibility.
    pub(crate) worker_pool: crate::worker_pool::WorkerPool,

    /// REPL active module — per `/mod` (Sprint 67 Cluster B sub-fire 2d).
    /// PIF-relocated from `SharedState.current_module`. Plain `ModuleFullPath` (no
    /// Mutex) — initiator-only state; the REPL is single-threaded against
    /// it. Workers don't read it — they receive their module via
    /// `PriorityWork` / `NiceWork`.
    ///
    /// `pub(crate)` (FIXME 0109 Wave D) — reached by relocated `eval.rs` /
    /// `repl.rs` methods (module-scoped field privacy).
    pub(crate) current_repl_module: ModuleFullPath,

    /// REPL carry-forward: CheckState that persists across REPL evals
    /// (substitution, scope stack, overloads, module aliases). `None` in
    /// batch mode — CheckState is stack-local per worker there.
    ///
    /// **Sprint 77 W-SharedState (FIXME 0176/0179): PIF-relocated from
    /// `SharedState.repl_check_state`.**
    /// REPL-only carry-forward; every access is on the single-threaded
    /// initiator (REPL `&mut self` methods use a `take()`/restore pattern
    /// around a stack-local `ModuleCompiler`). Workers never touch it.
    /// `Mutex` retained so the inner `take()`/restore keeps the same shape as
    /// the former `SharedState` field; the `Mutex` is vestigial against
    /// `&mut self` access and may be unwrapped in a follow-up.
    ///
    /// `pub(crate)` (FIXME 0109 Wave D) — reached by relocated `eval.rs` /
    /// `repl.rs` methods (module-scoped field privacy).
    pub(crate) repl_check_state: Mutex<Option<CheckState>>,

    /// REPL input-active flag — per `repl/spec.md §14` / exec-flow-repl
    /// STEP 1 / STEP 3. Shared with the watcher event handler via `Arc`
    /// clone so the watcher can skip cascade reloads while the user is
    /// mid-input. Sprint 67 Cluster B sub-fire 2c.
    ///
    /// Today the field is the facade-prescribed home but the watcher event
    /// handler does not yet consult it — the flag landing here is the
    /// load-bearing structural change; wiring the watcher to read it is
    /// FIXME 0205's broader scope (S68 facade refresh).
    ///
    /// `pub(crate)` (FIXME 0109 Wave D) — reached by relocated `eval.rs` /
    /// `repl.rs` methods (module-scoped field privacy).
    pub(crate) repl_input_active: std::sync::Arc<AtomicBool>,

    /// Accumulated warnings — initiator-collected. Sprint 67 Cluster B
    /// sub-fire 2c.
    ///
    /// Workers route warnings through the work-completion notification path
    /// where they merge into this Vec; the field landing here gives the
    /// facade-prescribed `warnings()` accessor a real backing store. The
    /// worker → session warning merge wiring is FIXME 0205's broader scope.
    ///
    /// `pub(crate)` (FIXME 0109 Wave D) — reached by relocated `eval.rs` /
    /// `repl.rs` methods (module-scoped field privacy).
    pub(crate) warnings: Vec<Warning>,

    /// The embedded agent's state (Sprint 88 Phase 5 Wave 3 — Advisor MVP core).
    /// `#[cfg(feature="agent")]`-gated so feature-off the field does NOT exist
    /// and the binary is byte-identical to today (`design/int/agent.md §3.4`).
    /// `None` until the session is built with the agent enabled (`--agent` +
    /// the `agent` feature); when present it carries the conversation transcript
    /// + the provider model handle (or dormancy). The session adds ONE optional
    /// field, lazily wired — not a parallel state machine (int.md §4).
    #[cfg(feature = "agent")]
    pub(crate) agent: Option<crate::agent::types::AgentState>,
}

#[cfg(test)]
mod platform_enumeration_dedup_tests;

// ---------------------------------------------------------------------------
// Sprint 57 Wave 4 G9 — persistent worker lifecycle tests
// ---------------------------------------------------------------------------
//
// Covers the four scenarios from `design/int/persistent-workers.md` §9.1:
//   1. park + wake (enqueue → worker processes)
//   2. shutdown under load (Drop while work enqueued, no panic, no leak)
//   3. concurrent register_module (two modules at once, both complete)
//   4. reload-during-compile race (reload while register_module is mid-flight)
//
// These are end-to-end session tests that use trivial source so they do not
// rely on a prelude or stdlib; they validate the worker lifecycle only.

#[cfg(test)]
mod persistent_worker_tests;

// ---------------------------------------------------------------------------
// Sprint 61 Slice 1 — bare-primitive-name value path (Defect 4)
// ---------------------------------------------------------------------------
//
// Unit tests for the bare-value resolution path in
// `check_bare_symbol_introspection`: a bare re-exported name displays at its
// defining home (`design/int/int.md` §3.3, display provenance).
#[cfg(test)]
mod bare_primitive_value_path_tests;

// S101 Wave 5 (FIXME 0480) — `/info` definition-source component
// (`handle_info`, repl/spec.md §3.6).
#[cfg(test)]
mod info_source_tests;

#[cfg(test)]
mod list_classification_tests;

#[cfg(test)]
mod persistence_tests;

#[cfg(test)]
mod error_position_tests;

#[cfg(test)]
mod reserved_module_tests;

#[cfg(test)]
mod entry_claim_tests;

#[cfg(test)]
mod refused_load_tests;

#[cfg(test)]
mod authored_record_tests;

#[cfg(all(test, unix))]
mod unsaved_reload_tests;

#[cfg(test)]
pub(crate) mod cached_start_tests;
#[cfg(test)]
mod parent_record_tests;

#[cfg(all(test, unix))]
mod save_error_tests;

#[cfg(all(test, unix))]
pub(crate) mod inline_file_tests;

#[cfg(all(test, unix))]
mod kept_text_tests;
#[cfg(all(test, unix))]
mod restored_reads_tests;

#[cfg(all(test, unix))]
mod refused_mod_tests;

#[cfg(all(test, unix))]
mod typed_mod_tests;

#[cfg(test)]
mod own_module_macro_tests;

#[cfg(all(test, unix))]
mod patched_save_tests;
