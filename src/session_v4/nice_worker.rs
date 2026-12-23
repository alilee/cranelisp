// session_v4::nice_worker — nice-worker object-codegen subsystem (S87 §2.1).
//
// The low-priority thread loop + the single-module `.o`/`.meta.json` writer.
// One concern (cache-write side codegen), runs on its own threads, touches
// only `&SharedState`. The `compile_module_object` god-function is split into
// named phase-helpers (S87 §3.3); the orchestrator preserves every early
// `return` and the load-bearing ordering. Moved verbatim from `session_v4.rs`
// (S87 §2.1 / §3.3).

use std::path::Path;
#[cfg(test)]
use std::sync::Arc;

use cranelisp_types::ModuleFullPath;

use super::SharedState;
use crate::cache::MetaWrite;
use crate::cache::dependency_record::{
    Covered, CoveredBatch, ModuleEdges, UnpublishedPrelude, record_manifest_entry,
};
use crate::cache::{PassStage, StoppedPass};
use crate::code::SessionSymbolTable;
use crate::scheduler::{ObjectClaim, ObjectHold};

// ---------------------------------------------------------------------------
// Nice worker spawning + loop (Step 10)
// ---------------------------------------------------------------------------

/// Spawn nice (low-priority) worker threads inside a `std::thread::scope`.
///
/// Test-only helper kept for `nice_worker_lifecycle_spawn_and_shutdown` in
/// `src/scheduler.rs` tests. Production code uses the persistent
/// `nice_worker_handles` pool spawned in `CompilerSession::new` (Sprint 46).
/// `cfg(test)` gates this so `thread::scope` does not appear in any
/// non-test build per `design/int/persistent-workers.md` §11 acceptance
/// criterion 2.
///
/// # Panics
///
/// Panics if the OS fails to spawn a thread. Tests rely on this invariant.
#[cfg(test)]
pub fn spawn_nice_workers<'scope, 'env>(
    scope: &'scope std::thread::Scope<'scope, 'env>,
    shared: &'env Arc<SharedState>,
    n: usize,
) {
    for i in 0..n {
        let worker_shared = Arc::clone(shared);
        super::types::compile_thread(format!("nice-worker-{}", i))
            .spawn_scoped(scope, move || {
                nice_worker_loop(&worker_shared);
            })
            .expect("failed to spawn nice worker thread");
    }
}

/// Main loop for nice (low-priority) worker threads.
///
/// Runs at reduced OS scheduling priority. Claims TypecheckDone modules
/// from the scheduler, compiles them to `.o` files via Cranelift
/// ObjectModule, writes the `.o` to the cache directory, and appends
/// the path to the `ObjectCache` facade (`shared.cache.append_o_path`)
/// for the linker.
///
/// When caching is disabled (`shared.cache.cache_dir()` is None) or no
/// program is available for a module, the worker skips
/// `.o` compilation and just marks the module as object-complete.
///
/// The loop parks on `scheduler.take_object_codegen()` (condvar-based)
/// when no work is available, and exits on shutdown.
pub(crate) fn nice_worker_loop(shared: &SharedState) {
    // Set below-normal OS scheduling priority (best-effort).
    crate::thread_util::set_nice_priority();

    loop {
        // Check for priority promotion (hot flush before --link).
        let promoted = shared
            .promote_nice_workers
            .load(std::sync::atomic::Ordering::Relaxed);
        if promoted {
            crate::thread_util::set_normal_priority();
        }

        // Object codegen FIRST (the correctness path), index work in the slack
        // (S91 §25.5 / R17 — object codegen first, index warm-up yields to it).
        // Non-blocking claim so the loop can fall through to index work when no
        // object work is pending, rather than parking forever.
        if let Some(claim) = shared.scheduler.try_claim_object_pass() {
            // Attempt .o compilation if caching is enabled. Sprint 67 Cluster B
            // sub-fire 3: cache dir via ObjectCache facade.
            let outcome = match shared.cache.cache_dir() {
                Some(cache_dir) => compile_module_object(shared, &claim, &cache_dir),
                None => PassOutcome::Settled,
            };
            // A held pass reports no completion (`design/int/int.md` §7.6.4).
            // The claim completes the rest: a superseded one leaves its module
            // not done (§7.7, step 1).
            if outcome != PassOutcome::Held {
                shared.scheduler.complete_object_claim(&claim);
            }
            continue;
        }

        // No object work pending. S91 — the index burn-down (R18:
        // abandon-on-flush). A PROMOTED nice worker (pre-`--link` hot flush) is
        // object-codegen-scoped: it does NOT drain index work — the link needs
        // no index, and the index worklist yields entirely (the flush-time face
        // of R17's yield-to-codegen). It parks (re-checking object work) instead.
        if !promoted {
            // R18 abandon-on-shutdown: check the shutdown flag BETWEEN
            // `IndexModule` tasks (here, before claiming the next one) and exit
            // promptly — never "finish the whole burn-down first". A task
            // already claimed runs to completion (atomic `.meta` ⇒ no corrupt
            // file even if the next task is abandoned).
            if shared.scheduler.is_shutdown() {
                break;
            }
            if crate::session_v4::index_worker::run_one_index_task(shared) {
                continue;
            }
        }

        // No object work AND (promoted OR no index work) — park until woken by a
        // new TypecheckDone module, an index-worklist arm, or shutdown.
        if !shared.scheduler.park_nice_worker() {
            // Observability: publish this nice-worker thread's scheduler-trace
            // ring buffer so the main thread's `flush_to_stderr` can merge it
            // into the dump (design/int/observability.md §7). No-op when
            // disabled.
            crate::observability::publish_thread_buffer();
            // GOT trace events (FIXME 0099) — nice workers also emit GOT events
            // (LinkerWrite during cache-hit load).
            crate::got_trace::publish_thread_buffer();
            return; // Shutdown signaled.
        }
    }

    // Promoted-path shutdown break exits here (after the `break` above).
    crate::observability::publish_thread_buffer();
    crate::got_trace::publish_thread_buffer();
}

/// Compile a single module to `.o` and `.meta.json` files in the cache directory.
///
/// Sprint 58 Step 5b: reads `SymbolTable` directly via the shared
/// `defined_symbols()` predicate (Decision 22).
///
/// Errors are logged to stderr and do not halt the worker — the module is still
/// marked object-complete so the scheduler lifecycle proceeds. A pass that
/// stops is recorded with its cause for `--link`, and a later successful pass
/// for the module clears the record (`design/int/int.md` §7.7).
fn compile_module_object(
    shared: &SharedState,
    claim: &ObjectClaim,
    cache_dir: &Path,
) -> PassOutcome {
    run_object_pass(shared, claim, cache_dir, crate::cache::publish_object)
}

/// Writes a module's emitted object bytes to its object path.
type PublishObject = fn(&Path, &[u8]) -> std::io::Result<()>;

/// Whether an object pass settled, or went back on the object queue held on
/// an unpublished member (`design/int/int.md` §7.6.4, *Deferral*).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PassOutcome {
    Settled,
    Held,
    /// A newer generation of the module exists; the pass wrote nothing and
    /// settles nothing (`design/int/int.md` §7.7).
    Superseded,
}

/// How an object pass ended short of its object.
#[derive(Debug, PartialEq, Eq)]
enum PassEnd {
    Stopped(StoppedPass),
    Held,
}

impl From<StoppedPass> for PassEnd {
    fn from(stop: StoppedPass) -> Self {
        PassEnd::Stopped(stop)
    }
}

fn run_object_pass(
    shared: &SharedState,
    claim: &ObjectClaim,
    cache_dir: &Path,
    publish: PublishObject,
) -> PassOutcome {
    let module = &claim.module;
    let settled = match object_pass(shared, claim, cache_dir, publish) {
        Ok(MetaWrite::Superseded) => return PassOutcome::Superseded,
        Ok(_) => Ok(()),
        Err(PassEnd::Stopped(stop)) => Err(stop),
        Err(PassEnd::Held) => return PassOutcome::Held,
    };
    shared.cache.settle_object_pass(module, settled);
    PassOutcome::Settled
}

/// The stop of an object pass whose covered member had not published when
/// objects came to be awaited (`design/int/int.md` §7.6.4, *No deadlock*).
pub(crate) fn unpublished_member_stop(member: &ModuleFullPath) -> StoppedPass {
    StoppedPass {
        stage: PassStage::Object,
        cause: format!("covered module '{member}' had not published when objects were awaited"),
    }
}

/// S87 §3.3: the pass's phases in their load-bearing order — the `.meta.json`
/// is DECOUPLED from `.o` output and persists whenever the module
/// type-checked. Every artifact comes from the claim's generation, or the
/// pass writes nothing and answers [`MetaWrite::Superseded`]
/// (`design/int/int.md` §7.7, the object-pass generation rule).
fn object_pass(
    shared: &SharedState,
    claim: &ObjectClaim,
    cache_dir: &Path,
    publish: PublishObject,
) -> Result<MetaWrite, PassEnd> {
    use cranelisp_backend::cache;
    let module = &claim.module;

    // Resolve cache paths up front — `.meta.json` persistence is DECOUPLED from
    // `.o` output (S84 Phase 4B, FIXME 0387). A module that type-checked but
    // codegens nothing (a generic-only module whose sole defn is a slot-less
    // `Polymorphic` template — excluded from `defined_symbols()` since Phase 4B)
    // still persists its scheme/symbol-table snapshot so a downstream module can
    // monomorphise it on a later cold-load.
    let (meta_path, o_path) = cache::module_cache_path(cache_dir, module);

    // Phase 1: snapshot the claim's generation, then write `.meta.json`
    // (typecheck-driven; ensures the parent dir; retires the earlier `.o`). A
    // failure stops the whole pass. A module whose table is ahead of its
    // file writes nothing: its files were retired, and no entry is recorded
    // (`design/int/s125-binary-clean.md` §4.3).
    let snapshot = match take_snapshot(shared, claim) {
        Ok(snapshot) => snapshot,
        Err(ended) => return Ok(ended),
    };
    let written = write_module_meta(shared, claim, &snapshot.table, &meta_path)?;
    if written != MetaWrite::Written {
        return Ok(written);
    }

    // Phase 2: enumerate codegen-compilable symbols. A generic-only,
    // types-only or imports-only module emits no `.o` but is still recorded in
    // the manifest, so the next session restores it rather than rewriting its
    // `.meta.json` (FIXME 0387); the cache-hit loader tolerates the absent `.o`.
    let targets: Vec<_> = snapshot
        .table
        .codegen_targets()
        .map(|(target, _)| target)
        .collect();
    if targets.is_empty() {
        record_loaded_module(shared, claim, &snapshot);
        return Ok(MetaWrite::Written);
    }

    // Phase 3: build + emit the `.o` bytes. Codegen reads the live tables, so
    // the generation is checked again after it, as a seqlock's reader does.
    let obj_bytes = emit_object(shared, module, targets)?;
    if !is_current(shared, claim) {
        return Ok(MetaWrite::Superseded);
    }

    // Phase 4: write the `.o` + record in manifest + append for the linker.
    Ok(write_object_and_record(
        shared, claim, &snapshot, &o_path, &obj_bytes, publish,
    )?)
}

/// One generation of a module: its table and the hash of the source that
/// compiled it, read under the claim (`design/int/int.md` §7.7, step 3).
struct Snapshot {
    table: SessionSymbolTable,
    source_hash: Option<String>,
}

/// Whether `claim`'s generation is still the module's current one.
fn is_current(shared: &SharedState, claim: &ObjectClaim) -> bool {
    shared.scheduler.object_generation(&claim.module) == Some(claim.generation)
}

/// Clone the module's table and read its source hash, then check the
/// generation (`design/int/int.md` §7.7, step 3). Every change to the table
/// or hash bumps the generation first, so a snapshot that passes is the
/// claim's generation, never the placeholder a rebuild installs.
///
/// A module unloaded since its pass was queued has no table, and so no
/// generation to persist: an empty table written with its current source
/// hash would restore as a valid hit holding none of its definitions
/// (ACT-1127).
fn take_snapshot(shared: &SharedState, claim: &ObjectClaim) -> Result<Snapshot, MetaWrite> {
    #[cfg(test)]
    hooks::fire(&hooks::BEFORE_SNAPSHOT, claim);
    let module = &claim.module;
    let table = shared.symbol_tables.get(module).map(|guard| guard.clone());
    let source_hash = shared.cache.source_hash(module);
    if !is_current(shared, claim) {
        return Err(MetaWrite::Superseded);
    }
    let Some(table) = table else {
        return Err(MetaWrite::Unloaded);
    };
    #[cfg(test)]
    hooks::fire(&hooks::SNAPSHOT_CHECKED, claim);
    Ok(Snapshot { table, source_hash })
}

/// Phase 1 (S87 §3.3): write `.meta.json` for cache-hit restoration via the
/// unified `cache::write_meta` API (Sprint 58 Step 5b / Decision 33+34). This
/// is TYPECHECK-DRIVEN: it persists whenever the module type-checked,
/// independent of whether codegen produces an `.o` (FIXME 0387). The .meta.json
/// IS a serialised SymbolTable; `write_meta` stamps `schema_version =
/// CACHE_SCHEMA_VERSION` on the cloned table before serialising. Per Decision
/// 33, structural decls (imports/exports/platforms/submodules) are fields on
/// the SymbolTable itself, so the serialised table carries the user-authored
/// structural specifications inline (cache-hit derives transitive deps from
/// `imports` directly).
///
/// A meta-dir create failure or a failed `.meta` write stops the pass: an
/// `.o` or manifest entry written after it would pair with whichever `.meta`
/// the failed write left (`design/int/int.md` §7.7).
fn write_module_meta(
    shared: &SharedState,
    claim: &ObjectClaim,
    table: &SessionSymbolTable,
    meta_path: &Path,
) -> Result<MetaWrite, StoppedPass> {
    let module = &claim.module;
    // Ensure parent directory exists (used by both the `.meta.json` and `.o`
    // writes below).
    if let Some(parent) = meta_path.parent()
        && let Err(e) = std::fs::create_dir_all(parent)
    {
        let cause = format!("cannot create cache dir '{}': {e}", parent.display());
        eprintln!("nice-worker: {cause}");
        return Err(StoppedPass {
            stage: PassStage::Metadata,
            cause,
        });
    }

    shared
        .cache
        .commit_meta(module, table, claim.generation)
        .map_err(|e| {
            eprintln!(
                "nice-worker: .meta.json write failed for {}: {}",
                module,
                e.message()
            );
            StoppedPass {
                stage: PassStage::Metadata,
                cause: e.message().to_string(),
            }
        })
}

/// Write the manifest entry of a module this session loaded, keyed by the
/// source version it loaded and its live table's dependency closure
/// (`design/int/int.md` §7.6), both read in the claim's snapshot (§7.7). A
/// module with no stashed source hash gets none.
fn record_loaded_module(shared: &SharedState, claim: &ObjectClaim, snapshot: &Snapshot) {
    let module = &claim.module;
    let Some(source_hash) = snapshot.source_hash.clone() else {
        return;
    };
    let fallback = shared.prelude_fallback.get(module).is_some_and(|bit| *bit);
    let edges = ModuleEdges::of_table(module, &snapshot.table, fallback);
    record_manifest_entry(shared, module, claim.generation, source_hash, edges);
}

/// A stop in the object's codegen. Logged only under
/// `CRANELISP_CODEGEN_TRACE`: the in-memory compilation may have succeeded,
/// so only `--link` reads it, through the record.
fn codegen_stop(module: &ModuleFullPath, cause: String) -> StoppedPass {
    if std::env::var("CRANELISP_CODEGEN_TRACE").is_ok() {
        eprintln!("nice-worker: {cause} for {module}");
    }
    StoppedPass {
        stage: PassStage::Object,
        cause,
    }
}

/// Phase 3b (S87 §3.3): build the ObjectModule with PIC ISA and emit the `.o`
/// bytes via the unified `compile_to_module` path. Intrinsics are declared on
/// the module internally; cross-module refs resolve from `symbol_tables`.
fn emit_object(
    shared: &SharedState,
    module: &ModuleFullPath,
    targets: Vec<cranelisp_types::CallableTarget>,
) -> Result<Vec<u8>, PassEnd> {
    let isa = cranelisp_backend::build_isa(true)
        .map_err(|e| codegen_stop(module, format!("ISA build failed: {}", e.message())))?;
    let obj_builder = cranelisp_backend::cranelift_object::ObjectBuilder::new(
        isa,
        format!("cranelisp_{}", module),
        cranelisp_backend::cranelift_module::default_libcall_names(),
    )
    .map_err(|e| codegen_stop(module, format!("ObjectBuilder failed: {e}")))?;
    let mut obj_module = cranelisp_backend::cranelift_object::ObjectModule::new(obj_builder);
    let batch = object_batch(
        module,
        targets,
        &shared.symbol_tables,
        &shared.prelude_fallback,
        &shared.scheduler,
    )?;

    cranelisp_backend::compile_to_module(
        module.clone(),
        &batch.codegen_targets(),
        &shared.symbol_tables,
        &mut obj_module,
        // FIXME 0325: nice-worker `.o` codegen is always batch (cache-write
        // side) — never consumed by introspection, so skip CLIF rendering.
        false,
    )
    .map_err(|e| codegen_stop(module, format!(".o compilation failed: {e}")))?;
    Ok(obj_module
        .finish()
        .emit()
        .map_err(|e| codegen_stop(module, format!(".o emit failed: {e}")))?)
}

/// `module`'s object targets, each paired with the covered set of its module
/// of origin (`design/int/int.md` §7.6.4, *The object pass waits* and *The
/// form's home*). Every member, the prelude included, is read through the
/// published predicate commit planning uses; an unpublished member holds the
/// pass on it.
fn object_batch(
    module: &ModuleFullPath,
    targets: Vec<cranelisp_types::CallableTarget>,
    tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    scheduler: &crate::scheduler::CompileScheduler,
) -> Result<CoveredBatch, PassEnd> {
    let member = match CoveredBatch::derive(
        module,
        targets,
        tables,
        prelude_fallback,
        UnpublishedPrelude::Answer,
        |member| scheduler.has_published(member),
    ) {
        Covered::Covered(batch) => return Ok(batch),
        Covered::Unpublished(member) => member,
    };
    // A published member the walk answered has no table, and will not get one.
    if !tables.contains_key(&member) && scheduler.has_published(&member) {
        return Err(codegen_stop(
            module,
            format!("covered module '{member}' has no symbol table"),
        )
        .into());
    }
    match scheduler.hold_object_pass(module, &member) {
        ObjectHold::Held => Err(PassEnd::Held),
        ObjectHold::Stop => Err(unpublished_member_stop(&member).into()),
    }
}

/// Phase 4 (S87 §3.3): publish the `.o` file, then record the module in the
/// manifest for cache-hit detection on the next session and append the `.o`
/// path for the linker. A failed publication is logged and stops the pass
/// with no entry recorded.
///
/// The object is published under the lock its `.meta` was committed under,
/// and only while no newer generation has committed (`design/int/int.md`
/// §7.7, step 4).
fn write_object_and_record(
    shared: &SharedState,
    claim: &ObjectClaim,
    snapshot: &Snapshot,
    o_path: &Path,
    obj_bytes: &[u8],
    publish: PublishObject,
) -> Result<MetaWrite, StoppedPass> {
    // The parent dir was ensured for the `.meta.json` write, which shares it.
    let Some(published) = shared
        .cache
        .publish_admitted(&claim.module, claim.generation, || {
            publish(o_path, obj_bytes)
        })
    else {
        return Ok(MetaWrite::Superseded);
    };
    if let Err(e) = published {
        let cause = format!("cannot write '{}': {e}", o_path.display());
        eprintln!("nice-worker: {cause}");
        return Err(StoppedPass {
            stage: PassStage::Object,
            cause,
        });
    }

    record_loaded_module(shared, claim, snapshot);
    shared.cache.append_o_path(o_path.to_path_buf());
    Ok(MetaWrite::Written)
}

/// Pause points in an object pass, for interleaving tests
/// (`design/int/int.md` §7.7, *Seam for the interleaving test*). Each holds
/// an action for one generation, run once by the pass claimed at it.
#[cfg(test)]
pub(crate) mod hooks {
    use std::sync::Mutex;

    use cranelisp_types::ModuleFullPath;

    use crate::scheduler::ObjectClaim;

    type Action = Box<dyn FnOnce() + Send>;
    pub(crate) type Hook = Mutex<Option<(u64, Action)>>;

    /// Before the pass clones its module's table.
    pub(crate) static BEFORE_SNAPSHOT: Hook = Mutex::new(None);

    /// After the snapshot check (step 3) and before the commit (step 4).
    pub(crate) static SNAPSHOT_CHECKED: Hook = Mutex::new(None);

    type ModuleAction = Box<dyn FnOnce(&ModuleFullPath) + Send>;
    pub(crate) type ModuleHook = Mutex<Option<ModuleAction>>;

    /// In a live publication, after its open and before its write guard.
    pub(crate) static PUBLICATION_OPENED: ModuleHook = Mutex::new(None);

    /// In a rebuild, after its settle wait and before it takes the module's
    /// registration (the window ACT-1127's carried row forces).
    pub(crate) static REBUILD_SETTLED: ModuleHook = Mutex::new(None);

    /// In a rebuild, after it takes the module's registration and before it
    /// establishes the module's ancestors (§7.1, rule 5).
    pub(crate) static REBUILD_REGISTERED: ModuleHook = Mutex::new(None);

    /// In a rebuild, after `displace_table` opens the module's generation and
    /// before re-registration (§7.7, the rebuild seam).
    pub(crate) static REBUILD_OPENED: ModuleHook = Mutex::new(None);

    /// In the entry's load, after its ancestors are established and before its
    /// typecheck is queued (`design/int/s130-src-defects.md` §20.6).
    pub(crate) static ENTRY_ANCESTORS_ESTABLISHED: ModuleHook = Mutex::new(None);

    /// In a platform's install, after its table is inserted and before the
    /// platform is recorded as loaded (§20.6).
    pub(crate) static PLATFORM_INSERTED: ModuleHook = Mutex::new(None);

    /// In a failed load, before it waits for the loads in flight; with the
    /// prompt's module (§40).
    pub(crate) static FAILED_LOAD_WAITS: ModuleHook = Mutex::new(None);

    /// In a failed load's reset, after each module whose never-compiled table
    /// was dropped, and before any registration is removed (§20.6).
    pub(crate) static RESET_TABLE_DROPPED: ModuleHook = Mutex::new(None);

    /// In the readiness predicate, between its read of the scheduler and its
    /// read of the session's tables (§20.7).
    pub(crate) static READINESS_READ: ModuleHook = Mutex::new(None);

    /// In a live publication, after its write and before its close (§7.7,
    /// the publication seam).
    pub(crate) static PUBLICATION_OPEN: ModuleHook = Mutex::new(None);

    pub(crate) fn arm(hook: &ModuleHook, action: impl FnOnce(&ModuleFullPath) + Send + 'static) {
        *hook.lock().unwrap_or_else(|e| e.into_inner()) = Some(Box::new(action));
    }

    /// Run `hook`'s action once, on the thread that reaches it.
    pub(crate) fn reach(hook: &ModuleHook, module: &ModuleFullPath) {
        let action = hook.lock().unwrap_or_else(|e| e.into_inner()).take();
        if let Some(action) = action {
            action(module);
        }
    }

    pub(crate) fn set(hook: &Hook, generation: u64, action: impl FnOnce() + Send + 'static) {
        *hook.lock().unwrap_or_else(|e| e.into_inner()) = Some((generation, Box::new(action)));
    }

    pub(super) fn fire(hook: &Hook, claim: &ObjectClaim) {
        let action = {
            let mut held = hook.lock().unwrap_or_else(|e| e.into_inner());
            match held.as_ref() {
                Some((generation, _)) if *generation == claim.generation => held.take(),
                _ => None,
            }
        };
        if let Some((_, action)) = action {
            action();
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;
    use std::sync::{Arc, mpsc};

    use crate::scheduler::ObjectClaim;

    use cranelisp_types::{CodegenBehaviour, ModuleFullPath};

    use crate::cache::dependency_record::ModuleSources;
    use crate::cache::{PassStage, StoredObject};
    use crate::session_setup::CacheValidity;
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};

    /// What one cached launch of `lib` left: its entry's validity against the
    /// source it compiled, and what a restore would load.
    #[derive(Debug, PartialEq, Eq)]
    struct Generation {
        entry_valid: bool,
        object: StoredObject,
    }

    /// A cached `--run` session over `lib` whose object work has drained.
    fn compiled_session(root: &Path, source: &str) -> CompilerSession {
        std::fs::write(root.join("lib.cl"), source).unwrap();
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
            "lib",
        )
        .expect("test session bootstrap");
        s.set_lib_dirs(Vec::new());
        s.register_module("lib").unwrap();
        s.wait_object_complete().unwrap();
        s
    }

    fn launch(root: &Path, source: &str) -> Generation {
        let mut s = compiled_session(root, source);
        let lib = ModuleFullPath::from("lib");
        let shared = &s.shared;
        let sources = ModuleSources::new(
            root,
            &[],
            &shared.symbol_tables,
            &shared.cache,
            &shared.platform_interfaces,
        );
        let validity = shared.cache.validate(
            &lib,
            &cranelisp_backend::cache::manifest::hash_source(source),
            &sources,
        );
        let cache_dir = shared.cache.cache_dir().expect("cache enabled");
        let cached = cranelisp_backend::cache::try_load_cached_module(&cache_dir, &lib)
            .unwrap()
            .expect("the launch persists `lib`");
        let generation = Generation {
            entry_valid: matches!(validity, CacheValidity::Valid { .. }),
            object: StoredObject::of(&cached),
        };
        s.shutdown();
        generation
    }

    fn stopped_publication(object_path: &Path, bytes: &[u8]) -> std::io::Result<()> {
        crate::cache::publish_object_with(object_path, |file| {
            std::io::Write::write_all(file, &bytes[..bytes.len() / 2])?;
            Err(std::io::Error::other("the write stops part-way"))
        })
    }

    /// The stage at which each module's latest object pass stopped.
    fn stopped_stages(s: &CompilerSession) -> Vec<(ModuleFullPath, PassStage)> {
        s.shared
            .cache
            .stopped_passes()
            .into_iter()
            .map(|(module, stop)| (module, stop.stage))
            .collect()
    }

    /// The pass the scheduler would claim for `module` now.
    fn claim(s: &CompilerSession, module: &ModuleFullPath) -> ObjectClaim {
        ObjectClaim {
            module: module.clone(),
            generation: s
                .shared
                .scheduler
                .object_generation(module)
                .expect("registered"),
        }
    }

    /// An object pass claimed for `lib` now, run on its own thread and
    /// paused at `hook` until released.
    struct PausedPass {
        reached: mpsc::Receiver<()>,
        release: mpsc::Sender<()>,
        pass: std::thread::JoinHandle<super::PassOutcome>,
    }

    impl PausedPass {
        fn start(s: &CompilerSession, hook: &'static super::hooks::Hook) -> Self {
            let lib = ModuleFullPath::from("lib");
            let claim = claim(s, &lib);
            let (reached_tx, reached) = mpsc::channel();
            let (release, release_rx) = mpsc::channel::<()>();
            super::hooks::set(hook, claim.generation, move || {
                reached_tx.send(()).unwrap();
                release_rx.recv().unwrap();
            });
            let shared = Arc::clone(&s.shared);
            let cache_dir = shared.cache.cache_dir().expect("cache enabled");
            let pass = std::thread::spawn(move || {
                super::run_object_pass(&shared, &claim, &cache_dir, crate::cache::publish_object)
            });
            reached.recv().unwrap();
            PausedPass {
                reached,
                release,
                pass,
            }
        }

        fn resume(self) -> super::PassOutcome {
            drop(self.reached);
            self.release.send(()).unwrap();
            self.pass.join().unwrap()
        }
    }

    fn meta_path(s: &CompilerSession) -> std::path::PathBuf {
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");
        cranelisp_backend::cache::module_cache_path(&cache_dir, &ModuleFullPath::from("lib")).0
    }

    /// The number of compiled definitions `lib`'s stored `.meta` holds.
    fn stored_definitions(s: &CompilerSession) -> usize {
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");
        cranelisp_backend::cache::try_load_cached_module(&cache_dir, &ModuleFullPath::from("lib"))
            .unwrap()
            .expect("a stored `.meta`")
            .symbol_table
            .codegen_targets()
            .count()
    }

    // spec: design/int/int.md §7.7 — the object-pass generation rule, step
    // 4. A pass that checked its snapshot, then paused while the module was
    // rebuilt and a newer pass committed, writes nothing when it resumes:
    // the `.meta` keeps the newer generation.
    #[test]
    fn an_old_pass_resuming_after_a_newer_commit_writes_nothing() {
        let root = tempfile::tempdir().unwrap();
        let mut s = compiled_session(root.path(), "(defn g [] 41)\n");
        let lib = ModuleFullPath::from("lib");
        let old = PausedPass::start(&s, &super::hooks::SNAPSHOT_CHECKED);

        let file = root.path().join("lib.cl");
        std::fs::write(&file, "(defn g [] 41)\n(defn h [] 2)\n").unwrap();
        let rebuilt = s.reload_module(&lib, &file, Default::default(), &Default::default());
        assert!(matches!(
            rebuilt.attempt,
            crate::session_v4::lifecycle::Attempt::Settled(
                crate::session_v4::lifecycle::ReloadStatus::Rebuilt
            )
        ));
        s.wait_object_complete().unwrap();
        assert_eq!(stored_definitions(&s), 2, "the rebuild's pass committed");

        assert_eq!(old.resume(), super::PassOutcome::Superseded);
        assert_eq!(stored_definitions(&s), 2, "the old pass overwrote nothing");
        s.shutdown();
    }

    /// A cached session over `entry` with no nice worker: the test runs
    /// every object pass itself, so no claim races it.
    fn manual_session(root: &Path, entry: &str, run_mode: RunMode) -> CompilerSession {
        let mut s = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: false,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 0,
                run_mode,
            },
            root.to_path_buf(),
            entry,
        )
        .expect("test session bootstrap");
        s.set_lib_dirs(Vec::new());
        s
    }

    /// Claim and run one object pass as a nice worker would; `None` when no
    /// module is claimable.
    fn run_claimed(shared: &super::SharedState) -> Option<super::PassOutcome> {
        let claim = shared.scheduler.try_claim_object_pass()?;
        let cache_dir = shared.cache.cache_dir().expect("cache enabled");
        let outcome =
            super::run_object_pass(shared, &claim, &cache_dir, crate::cache::publish_object);
        if outcome != super::PassOutcome::Held {
            shared.scheduler.complete_object_claim(&claim);
        }
        Some(outcome)
    }

    /// Run every claimable object pass.
    fn drain(s: &CompilerSession) {
        while run_claimed(&s.shared).is_some() {}
    }

    fn artifacts(s: &CompilerSession, module: &str) -> (std::path::PathBuf, std::path::PathBuf) {
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");
        cranelisp_backend::cache::module_cache_path(&cache_dir, &ModuleFullPath::from(module))
    }

    /// The compiled definitions `module`'s stored `.meta` holds.
    fn stored_count(s: &CompilerSession, module: &str) -> usize {
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");
        cranelisp_backend::cache::try_load_cached_module(&cache_dir, &ModuleFullPath::from(module))
            .unwrap()
            .expect("a stored `.meta`")
            .symbol_table
            .codegen_targets()
            .count()
    }

    /// The source hash the manifest on disk holds for `module`.
    fn entry_on_disk(cache_dir: &Path, module: &str) -> Option<String> {
        let manifest = cranelisp_backend::cache::manifest::read_manifest(cache_dir)?;
        manifest.modules.get(module).map(|m| m.source_hash.clone())
    }

    /// The inode of the manifest on disk: each write is a new file.
    fn manifest_file(s: &CompilerSession) -> u64 {
        use std::os::unix::fs::MetadataExt;
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");
        std::fs::metadata(cache_dir.join("manifest.json"))
            .unwrap()
            .ino()
    }

    fn unnamed(object_path: &Path) {
        let left = entry_on_disk(object_path.parent().unwrap(), "lib");
        assert_eq!(left, None, "an entry beside files of a later pass");
    }

    fn stops_after_the_meta(object_path: &Path, _: &[u8]) -> std::io::Result<()> {
        unnamed(object_path);
        Err(std::io::Error::other("stopped after the .meta"))
    }

    fn stops_after_the_object(object_path: &Path, bytes: &[u8]) -> std::io::Result<()> {
        crate::cache::publish_object(object_path, bytes)?;
        unnamed(object_path);
        Err(std::io::Error::other("stopped after the .o"))
    }

    const LIB: &str = "(defn c [] 3)\n";
    const LIB_LATER: &str = "(defn c [] 4)\n";

    /// A session over a stored `lib` and its importer `user`, both written by
    /// an earlier session, whose files `text` then replaced.
    fn reloaded_lib(root: &Path, text: &str) -> CompilerSession {
        std::fs::write(root.join("lib.cl"), LIB).unwrap();
        std::fs::write(
            root.join("user.cl"),
            "(import [lib [c]])\n(defn k [] (c))\n",
        )
        .unwrap();
        for saved in [None, Some(text)] {
            let mut s = manual_session(root, "user", RunMode::Repl);
            s.register_module("user").unwrap();
            s.wait_inmem_complete().unwrap();
            drain(&s);
            s.shared.cache.flush_manifest();
            let Some(text) = saved else {
                s.shutdown();
                continue;
            };
            let file = root.join("lib.cl");
            std::fs::write(&file, text).unwrap();
            s.reload_roots(vec![(ModuleFullPath::from("lib"), file)]);
            return s;
        }
        unreachable!("the second start returns")
    }

    fn pass_over_lib(s: &CompilerSession, publish: super::PublishObject) -> super::PassOutcome {
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");
        let claim = claim(s, &ModuleFullPath::from("lib"));
        super::run_object_pass(&s.shared, &claim, &cache_dir, publish)
    }

    // spec: design/int/int.md §7.6.5, *An entry leaves the disk before the
    // files it names are replaced* — §35 row 6q (RH2): from before a pass writes
    // its `.meta` until it is recorded and flushed, the manifest on disk names
    // the module in no write, that of a flush in the pass's middle included.
    #[test]
    fn an_entry_leaves_the_disk_before_its_files_are_replaced() {
        for publish in [
            stops_after_the_meta as super::PublishObject,
            stops_after_the_object,
        ] {
            let root = tempfile::tempdir().unwrap();
            let mut s = reloaded_lib(root.path(), LIB_LATER);
            let cache_dir = s.shared.cache.cache_dir().unwrap();
            let key = cranelisp_backend::cache::manifest::hash_source;
            assert_eq!(entry_on_disk(&cache_dir, "lib"), Some(key(LIB)));
            pass_over_lib(&s, publish);
            let lib = ModuleFullPath::from("lib");
            assert_eq!(stopped_stages(&s), [(lib, PassStage::Object)]);
            s.shared.cache.flush_manifest();
            let left = entry_on_disk(&cache_dir, "lib");
            assert_eq!(left, None, "a flush put the earlier entry back");

            pass_over_lib(&s, crate::cache::publish_object);
            assert_eq!(stopped_stages(&s), []);
            s.shared.cache.flush_manifest();
            assert_eq!(entry_on_disk(&cache_dir, "lib"), Some(key(LIB_LATER)));
            s.shutdown();
        }

        // The `.meta` cannot be written: the entry has gone by then.
        let root = tempfile::tempdir().unwrap();
        let mut s = reloaded_lib(root.path(), LIB_LATER);
        let (meta, _) = artifacts(&s, "lib");
        std::fs::remove_file(&meta).unwrap();
        std::fs::create_dir_all(meta.join("in-the-way")).unwrap();
        pass_over_lib(&s, crate::cache::publish_object);
        assert_eq!(entry_on_disk(meta.parent().unwrap(), "lib"), None);
        s.shutdown();
    }

    // spec: design/int/int.md §7.6.5 — §35 row 6q: a manifest that cannot be
    // written stops the pass before it changes a file: the earlier `.meta`,
    // `.o` and entry stand.
    #[test]
    fn a_manifest_that_cannot_be_written_stops_the_pass() {
        use std::os::unix::fs::PermissionsExt;
        let root = tempfile::tempdir().unwrap();
        std::fs::create_dir(root.path().join("p")).unwrap();
        std::fs::write(root.path().join("p.cl"), "(mod c)\n").unwrap();
        let file = root.path().join("p/c.cl");
        std::fs::write(&file, LIB).unwrap();
        let mut s = manual_session(root.path(), "p", RunMode::Repl);
        s.register_module("p").unwrap();
        s.wait_inmem_complete().unwrap();
        drain(&s);
        s.shared.cache.flush_manifest();
        std::fs::write(&file, LIB_LATER).unwrap();
        let child = ModuleFullPath::from("p.c");
        s.reload_roots(vec![(child.clone(), file)]);

        let cache_dir = s.shared.cache.cache_dir().unwrap();
        let (meta, object) = artifacts(&s, "p.c");
        let stored = || {
            (
                std::fs::read(&meta).ok(),
                std::fs::read(&object).ok(),
                entry_on_disk(&cache_dir, "p.c"),
            )
        };
        let before = stored();
        assert!(before.0.is_some() && before.1.is_some() && before.2.is_some());
        let mode = |mode| {
            let mode = std::fs::Permissions::from_mode(mode);
            std::fs::set_permissions(&cache_dir, mode).unwrap();
        };
        mode(0o555);
        let claim = claim(&s, &child);
        let publish = crate::cache::publish_object;
        super::run_object_pass(&s.shared, &claim, &cache_dir, publish);
        mode(0o755);
        assert!(stored() == before, "the earlier files and entry stand");
        assert_eq!(stopped_stages(&s), [(child, PassStage::Metadata)]);
        s.shared.cache.flush_manifest();
        assert!(stored() == before, "and the entry in memory stands");
        s.shutdown();
    }

    // spec: design/int/int.md §7.6.5 — §35 row 6q: the manifest of another
    // compiler, discarded at the start, is written over before the files it
    // names are, or that compiler would load them.
    #[test]
    fn a_discarded_manifest_does_not_outlive_the_files_it_names() {
        use cranelisp_backend::cache::manifest::{read_manifest, write_manifest};
        let root = tempfile::tempdir().unwrap();
        compiled_session(root.path(), LIB).shutdown();
        let cache_dir = root.path().join(".cranelisp-cache");
        let mut other = read_manifest(&cache_dir).unwrap();
        other.compiler_mtime = "another compiler".to_string();
        write_manifest(&cache_dir, &other).unwrap();

        let mut s = manual_session(root.path(), "lib", RunMode::Run);
        s.register_module("lib").unwrap();
        s.wait_inmem_complete().unwrap();
        assert!(entry_on_disk(&cache_dir, "lib").is_some());
        pass_over_lib(&s, stops_after_the_meta);
        assert_eq!(entry_on_disk(&cache_dir, "lib"), None);
        s.shutdown();
    }

    // spec: design/int/int.md §7.6.5, *Cost* — §35 row 6q: what a start restores
    // writes no manifest, and modules reloaded together share one
    // write before the flush.
    #[test]
    fn a_manifest_is_written_only_for_what_is_compiled() {
        let root = tempfile::tempdir().unwrap();
        let mut s = reloaded_lib(root.path(), LIB_LATER);
        let stored = manifest_file(&s);
        assert_eq!(
            run_claimed(&s.shared),
            Some(super::PassOutcome::Settled),
            "precondition: a pass was due"
        );
        let first = manifest_file(&s);
        assert_ne!(first, stored);
        drain(&s);
        for module in ["lib", "user"] {
            let cache_dir = s.shared.cache.cache_dir().unwrap();
            assert_eq!(entry_on_disk(&cache_dir, module), None, "{module}");
        }
        assert_eq!(manifest_file(&s), first, "one write for both");
        s.shared.cache.flush_manifest();
        s.shutdown();

        let mut s = manual_session(root.path(), "user", RunMode::Repl);
        let stored = manifest_file(&s);
        s.register_module("user").unwrap();
        s.wait_inmem_complete().unwrap();
        s.shared.cache.flush_manifest();
        assert_eq!(manifest_file(&s), stored, "nothing is recorded yet");
        // A start compiles its entry again and nothing else.
        let claim = s.shared.scheduler.try_claim_object_pass().unwrap();
        assert_eq!(claim.module, ModuleFullPath::from("user"));
        assert_eq!(s.shared.scheduler.try_claim_object_pass(), None);
        let cache_dir = s.shared.cache.cache_dir().unwrap();
        assert!(entry_on_disk(&cache_dir, "lib").is_some());
        s.shutdown();
    }

    /// `lib` built from `source` with its object work drained and its files
    /// then removed, so any later write shows.
    fn rebuild_fixture(root: &Path, source: &str) -> CompilerSession {
        std::fs::write(root.join("lib.cl"), source).unwrap();
        let mut s = manual_session(root, "lib", RunMode::Run);
        s.register_module("lib").unwrap();
        s.wait_inmem_complete().unwrap();
        drain(&s);
        let (meta, object) = artifacts(&s, "lib");
        std::fs::remove_file(meta).unwrap();
        let _ = std::fs::remove_file(object);
        s
    }

    // spec: design/int/int.md §7.7 — the remaining stale-token order: A opens,
    // B opens, mutates and closes, then A mutates. A's token is not current,
    // so the mutation's assert fires (detection proof of the measured check).
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "a table displaced under a closed generation")]
    fn a_mutation_under_a_superseded_token_fires_its_assert() {
        let root = tempfile::tempdir().unwrap();
        let s = rebuild_fixture(root.path(), "(defn f [] 1)\n");
        let lib = ModuleFullPath::from("lib");
        let a = s.shared.scheduler.open_object_generation(&lib);
        let b = s.shared.scheduler.open_object_generation(&lib);
        let _ = s.displace_table(&b);
        b.close(&s.shared.scheduler);
        let _ = s.displace_table(&a);
        a.close(&s.shared.scheduler);
    }

    // spec: design/int/int.md §7.7 — negative leg: serial tokens, each
    // mutating under its own open generation, are silent
    #[test]
    fn serial_tokens_each_mutating_under_their_own_open_are_silent() {
        let root = tempfile::tempdir().unwrap();
        let s = rebuild_fixture(root.path(), "(defn f [] 1)\n");
        let lib = ModuleFullPath::from("lib");
        for _ in 0..2 {
            let open = s.shared.scheduler.open_object_generation(&lib);
            let _ = s.displace_table(&open);
            open.close(&s.shared.scheduler);
        }
        assert!(s.shared.scheduler.is_object_generation_closed(&lib));
    }

    /// The stored `.meta` table of `module`, if one is written.
    #[cfg(feature = "agent")]
    fn stored_table(s: &CompilerSession, module: &str) -> Option<cranelisp_types::SymbolTable> {
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");
        cranelisp_backend::cache::try_load_cached_module(&cache_dir, &ModuleFullPath::from(module))
            .unwrap()
            .map(|stored| stored.symbol_table)
    }

    /// An edit of a persisted field whose file cannot be written, with an
    /// object pass claimed before it and paused at its snapshot. The edit is
    /// refused, the paused pass writes nothing, and the pass after it writes
    /// the table without the edit.
    #[cfg(feature = "agent")]
    fn refused_edit_under_an_outstanding_claim(
        edit: impl FnOnce(&mut CompilerSession) -> Result<(), String>,
    ) {
        let root = tempfile::tempdir().unwrap();
        let mut s = rebuild_fixture(root.path(), "(defn f [] 1)\n");
        crate::source_file::hook::fail_writes_of("lib.cl");
        let old = PausedPass::start(&s, &super::hooks::BEFORE_SNAPSHOT);
        edit(&mut s).expect_err("the file cannot be written");
        assert_eq!(old.resume(), super::PassOutcome::Superseded);
        drain(&s);
        let stored = stored_table(&s, "lib").expect("the unedited table is written");
        assert_eq!(stored.module_preamble, None);
        assert_eq!(stored.get("f").unwrap().callable().unwrap().docstring, None);
    }

    // spec: design/int/int.md §7.7 — a preamble edit takes the bracket: an
    // outstanding claim writes nothing, and an edit its file does not hold is
    // in no `.meta.json`
    #[cfg(feature = "agent")]
    #[test]
    fn a_refused_preamble_edit_is_not_stored() {
        refused_edit_under_an_outstanding_claim(|s| {
            s.apply_preamble_edit(&ModuleFullPath::from("lib"), "edited")
        });
    }

    // spec: design/int/int.md §7.7 — a docstring edit takes the bracket
    #[cfg(feature = "agent")]
    #[test]
    fn a_refused_docstring_edit_is_not_stored() {
        refused_edit_under_an_outstanding_claim(|s| s.apply_docstring_edit("f", "edited"));
    }

    // spec: design/int/int.md §7.7 — negative leg: an edit its file holds is
    // stored with it
    #[cfg(feature = "agent")]
    #[test]
    fn an_edit_its_file_holds_is_stored() {
        let root = tempfile::tempdir().unwrap();
        let mut s = publication_fixture(root.path());
        s.apply_preamble_edit(&ModuleFullPath::from("user"), "edited")
            .unwrap();
        s.apply_docstring_edit("g", "doc").unwrap();
        drain(&s);
        let stored = stored_table(&s, "user").expect("the regenerated module is written");
        assert_eq!(stored.module_preamble.as_deref(), Some("edited"));
        let file = std::fs::read_to_string(root.path().join("user.cl")).unwrap();
        assert!(
            file.contains(";; edited"),
            "the file holds the edit: {file}"
        );
        assert!(
            file.contains("\"doc\""),
            "the file holds the docstring: {file}"
        );
    }

    /// A session whose entry `p` declares the child `p.c`, both loaded, then
    /// left as a refused save of the child leaves it: no table and no
    /// registration. Answers the session and the child's registration before.
    fn refused_child_fixture(root: &Path) -> (CompilerSession, crate::scheduler::Registration) {
        std::fs::write(root.join("p.cl"), "(mod c)\n").unwrap();
        std::fs::create_dir_all(root.join("p")).unwrap();
        std::fs::write(root.join("p/c.cl"), "(defn f [] 1)\n").unwrap();
        let mut s = manual_session(root, "p", RunMode::Repl);
        s.register_module("p").unwrap();
        s.wait_inmem_complete().unwrap();
        let child = ModuleFullPath::from("p.c");
        let before = s
            .shared
            .scheduler
            .registration_of(&child)
            .expect("p.c loaded");
        s.drop_table(&child).unwrap();
        s.shared.scheduler.forget_module(&child);
        (s, before)
    }

    fn rebuild_child(s: &mut CompilerSession, root: &Path) -> bool {
        let child = ModuleFullPath::from("p.c");
        let attempt = s.reload_module(
            &child,
            &root.join("p/c.cl"),
            Default::default(),
            &Default::default(),
        );
        matches!(
            attempt.attempt,
            crate::session_v4::lifecycle::Attempt::Settled(
                crate::session_v4::lifecycle::ReloadStatus::Rebuilt
            )
        )
    }

    /// Publish `(defn stale [] 9)` into `p.c` as the pass of `registration`.
    fn publish_stale(
        shared: &super::SharedState,
        registration: crate::scheduler::Registration,
    ) -> Result<(), cranelisp_types::CranelispError> {
        publish_stale_into(shared, &ModuleFullPath::from("p.c"), registration)
    }

    /// Publish `(defn stale [] 9)` into `module` as the pass of
    /// `registration`.
    fn publish_stale_into(
        shared: &super::SharedState,
        module: &ModuleFullPath,
        registration: crate::scheduler::Registration,
    ) -> Result<(), cranelisp_types::CranelispError> {
        let child = module.clone();
        let sexps = cranelisp_frontend::parse("(defn stale [] 9)").unwrap();
        let program = crate::worker::build_program_compat(&sexps).unwrap();
        let Some(Ok((prepared, _))) = crate::worker::prepare_cluster_commit(
            &shared.symbol_tables,
            &shared.module_aliases,
            &shared.prelude_fallback,
            &child,
            &program,
            shared,
        )?
        else {
            panic!("the stale generation prepares");
        };
        let mut processed = crate::cluster::ProcessedCluster::empty();
        processed.set_prepared(prepared);
        crate::worker::compile_and_publish_processed_without_notify(
            &mut processed,
            shared,
            Some(registration),
        )
    }

    /// What the rebuild's two seams observed.
    #[derive(Debug, Default)]
    struct HeldRebuild {
        held: Option<crate::scheduler::Registration>,
        after_drive: Option<crate::scheduler::Registration>,
        queued_after_drive: bool,
        closes_at_registration: usize,
        closes_at_displacement: usize,
        stale_published: Option<bool>,
    }

    // spec: design/int/int.md §7.1 rule 5 — the rebuild takes the module's
    // registration first: the parent's drive of the child at the seam admits
    // nothing, a generation stamped with the earlier registration ends
    // unpublished, and no close lands between the rebuild's open and its
    // displacement
    #[test]
    fn a_rebuild_holds_its_registration_against_the_parents_drive() {
        let root = tempfile::tempdir().unwrap();
        let (mut s, before) = refused_child_fixture(root.path());
        let seen = Arc::new(std::sync::Mutex::new(HeldRebuild::default()));
        let (shared, record) = (Arc::clone(&s.shared), Arc::clone(&seen));
        let file = root.path().join("p/c.cl");
        super::hooks::arm(&super::hooks::REBUILD_REGISTERED, move |child| {
            let scheduler = &shared.scheduler;
            let held = scheduler.registration_of(child);
            let parent = ModuleFullPath::from("p");
            let _ = crate::process_form::admit_declared_child(&shared, &parent, child, &file);
            let mut seen = record.lock().unwrap();
            seen.held = held;
            seen.after_drive = scheduler.registration_of(child);
            seen.queued_after_drive = scheduler.is_queued(child);
            seen.closes_at_registration = scheduler.object_closes(child);
        });
        let (shared, record) = (Arc::clone(&s.shared), Arc::clone(&seen));
        super::hooks::arm(&super::hooks::REBUILD_OPENED, move |child| {
            let closes = shared.scheduler.object_closes(child);
            let published = publish_stale(&shared, before).is_ok();
            let mut seen = record.lock().unwrap();
            seen.closes_at_displacement = closes;
            seen.stale_published = Some(published);
        });
        assert!(rebuild_child(&mut s, root.path()), "the rebuild settles");
        let seen = seen.lock().unwrap();
        assert!(
            seen.held.is_some(),
            "the rebuild held no registration: {seen:?}"
        );
        assert_eq!(
            seen.after_drive, seen.held,
            "the drive registered the child"
        );
        assert!(!seen.queued_after_drive, "the drive dispatched a pass");
        assert_eq!(
            seen.closes_at_displacement, seen.closes_at_registration,
            "a close landed between the rebuild's open and its displacement"
        );
        assert_eq!(
            seen.stale_published,
            Some(false),
            "the stale generation published"
        );
        let table = s
            .shared
            .symbol_tables
            .get(&ModuleFullPath::from("p.c"))
            .unwrap();
        assert!(table.get("stale").is_none() && table.get("f").is_some());
    }

    // spec: design/int/int.md §7.1 rule 5 — negative leg: a rebuild with no
    // concurrent drive proceeds as before
    #[test]
    fn a_rebuild_with_no_concurrent_drive_publishes_its_source() {
        let root = tempfile::tempdir().unwrap();
        let (mut s, _) = refused_child_fixture(root.path());
        assert!(rebuild_child(&mut s, root.path()));
        let child = ModuleFullPath::from("p.c");
        assert!(!s.shared.scheduler.is_failed(&child));
        assert!(
            s.shared
                .symbol_tables
                .get(&child)
                .unwrap()
                .get("f")
                .is_some()
        );
    }

    /// Make a docstring edit on `g` in `user` while an object claim taken
    /// before it is outstanding, complete that claim, then wait for every
    /// object with a bound, running passes as a nice worker would. Answers
    /// the edit's outcome, whether the wait returned, and the docstring `g` has
    /// in `user`'s `.meta.json` after it.
    #[cfg(feature = "agent")]
    fn edit_then_wait(s: &mut CompilerSession) -> (Result<(), String>, bool, Option<String>) {
        let user = ModuleFullPath::from("user");
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");
        let old = claim(s, &user);
        let edited = s.apply_docstring_edit("g", "doc");
        let _ = super::run_object_pass(&s.shared, &old, &cache_dir, crate::cache::publish_object);
        s.shared.scheduler.complete_object_claim(&old);
        let (done_tx, done) = mpsc::channel();
        let shared = Arc::clone(&s.shared);
        std::thread::spawn(move || {
            let _ = done_tx.send(shared.scheduler.wait_object_complete());
        });
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        let returned = loop {
            drain(s);
            if done
                .recv_timeout(std::time::Duration::from_millis(20))
                .is_ok()
            {
                break true;
            }
            if std::time::Instant::now() > deadline {
                break false;
            }
        };
        let stored = stored_table(s, "user").expect("user's `.meta.json` written");
        let docstring = stored
            .get("g")
            .unwrap()
            .callable()
            .unwrap()
            .docstring
            .clone();
        (edited, returned, docstring)
    }

    // spec: design/int/int.md §7.7 — an edit whose file cannot be written,
    // with a claim outstanding from before it: the object wait returns, and no
    // `.meta.json` holds the edit
    #[cfg(feature = "agent")]
    #[test]
    fn an_edit_whose_save_fails_ends_the_object_wait_unwritten() {
        let root = tempfile::tempdir().unwrap();
        let mut s = publication_fixture(root.path());
        crate::source_file::hook::fail_writes_of("user.cl");
        let (edited, returned, docstring) = edit_then_wait(&mut s);
        assert!(edited.is_err(), "precondition: the save failed");
        assert!(returned, "the object wait stranded on the edited module");
        assert_eq!(docstring, None, "the file lacks the edit");
    }

    // spec: design/int/int.md §7.7 — negative leg: with a save that writes,
    // the wait returns and the `.meta.json` holds the edit
    #[cfg(feature = "agent")]
    #[test]
    fn an_edit_whose_save_writes_ends_the_object_wait_written() {
        let root = tempfile::tempdir().unwrap();
        let mut s = publication_fixture(root.path());
        let (edited, returned, docstring) = edit_then_wait(&mut s);
        assert_eq!(edited, Ok(()));
        assert!(returned, "the object wait stranded on the edited module");
        assert_eq!(docstring.as_deref(), Some("doc"));
    }

    /// A publication into `lib` stamped with `registration`, run on its own
    /// thread and paused just after its open until released.
    fn paused_publication(
        s: &CompilerSession,
        registration: crate::scheduler::Registration,
    ) -> (
        mpsc::Sender<()>,
        std::thread::JoinHandle<Result<(), cranelisp_types::CranelispError>>,
    ) {
        let (reached_tx, reached) = mpsc::channel();
        let (release, release_rx) = mpsc::channel::<()>();
        super::hooks::arm(&super::hooks::PUBLICATION_OPENED, move |_| {
            reached_tx.send(()).unwrap();
            release_rx.recv().unwrap();
        });
        let shared = Arc::clone(&s.shared);
        let lib = ModuleFullPath::from("lib");
        let publication =
            std::thread::spawn(move || publish_stale_into(&shared, &lib, registration));
        reached.recv().unwrap();
        (release, publication)
    }

    // spec: design/int/int.md §7.1 rule 4 — a stale publication that resumes
    // after a rebuild's fresh publication closed the generation is refused by
    // its registration, never asserted on (debug builds carry the assert)
    #[test]
    fn a_stale_publication_resuming_after_a_fresh_close_is_refused() {
        let root = tempfile::tempdir().unwrap();
        let mut s = rebuild_fixture(root.path(), "(defn f [] 1)\n");
        let lib = ModuleFullPath::from("lib");
        let stale = s.shared.scheduler.registration_of(&lib).unwrap();
        let (release, publication) = paused_publication(&s, stale);
        assert!(rebuild(&mut s, root.path(), "(defn f [] 2)\n"));
        assert!(s.shared.scheduler.is_object_generation_closed(&lib));
        release.send(()).unwrap();
        let outcome = publication.join().expect("the stale publication asserted");
        assert!(
            outcome.is_err_and(|e| e.to_string().contains("re-registered")),
            "the stale publication was not refused by its registration"
        );
        assert!(
            s.shared
                .symbol_tables
                .get(&lib)
                .unwrap()
                .get("stale")
                .is_none()
        );
    }

    // spec: design/int/int.md §7.1 rule 4 — negative leg: the same paused
    // publication under the current registration publishes
    #[test]
    fn a_paused_publication_of_the_current_registration_publishes() {
        let root = tempfile::tempdir().unwrap();
        let s = rebuild_fixture(root.path(), "(defn f [] 1)\n");
        let lib = ModuleFullPath::from("lib");
        let current = s.shared.scheduler.registration_of(&lib).unwrap();
        let (release, publication) = paused_publication(&s, current);
        release.send(()).unwrap();
        publication.join().unwrap().unwrap();
        assert!(
            s.shared
                .symbol_tables
                .get(&lib)
                .unwrap()
                .get("stale")
                .is_some()
        );
    }

    // defect: class=claim-before-hold locus=src/session_v4/lifecycle.rs::rebuild_from_file found=S127 owner=/dev ACT-1127
    // spec: design/int/int.md §7.1 rule 5; design/int/s130-src-defects.md
    // §1.3, §1.4 — a load claimed just before the rebuild's hold, its
    // claimant on its own thread and paused mid-prologue: the hold waits for
    // the claim to end, the claimant's prologue failure records nothing on
    // the held registration, and the rebuild reports its own outcome.
    #[test]
    fn a_load_claimed_before_the_rebuilds_hold_does_not_fail_the_rebuild() {
        let root = tempfile::tempdir().unwrap();
        let (mut s, _) = refused_child_fixture(root.path());
        let claimed = Arc::new(std::sync::Mutex::new(None));
        let ended = Arc::new(std::sync::atomic::AtomicBool::new(false));
        let claimant: Arc<std::sync::Mutex<Option<std::thread::JoinHandle<()>>>> =
            Arc::new(std::sync::Mutex::new(None));
        let (shared, slot, end, thread) = (
            Arc::clone(&s.shared),
            Arc::clone(&claimed),
            Arc::clone(&ended),
            Arc::clone(&claimant),
        );
        super::hooks::arm(&super::hooks::REBUILD_SETTLED, move |child| {
            let (won_tx, won_rx) = std::sync::mpsc::channel();
            let child = child.clone();
            *thread.lock().unwrap() = Some(std::thread::spawn(move || {
                let claim = match shared
                    .scheduler
                    .claim_module_load(&child, crate::scheduler::LoadRoute::Fresh)
                {
                    crate::scheduler::LoadClaimAnswer::Won(claim) => claim,
                    crate::scheduler::LoadClaimAnswer::Lost => {
                        won_tx.send(false).unwrap();
                        return;
                    }
                };
                won_tx.send(true).unwrap();
                // Paused mid-prologue while the rebuild takes its hold.
                std::thread::sleep(std::time::Duration::from_millis(150));
                end.store(true, std::sync::atomic::Ordering::SeqCst);
                // The claimant's read fails, as `fail_before_registration`'s does.
                claim.fail(cranelisp_types::CranelispError::ModuleError {
                    message: "the claimant's read failed".to_string(),
                    location: cranelisp_types::ErrorLocation::from_span(
                        cranelisp_types::Span::SYNTHETIC,
                    ),
                });
            }));
            *slot.lock().unwrap() = Some(won_rx.recv().unwrap());
        });
        let (shared, end) = (Arc::clone(&s.shared), Arc::clone(&ended));
        let after_hold = Arc::new(std::sync::Mutex::new(None));
        let observed = Arc::clone(&after_hold);
        super::hooks::arm(&super::hooks::REBUILD_REGISTERED, move |child| {
            let lost = matches!(
                shared
                    .scheduler
                    .claim_module_load(child, crate::scheduler::LoadRoute::Fresh),
                crate::scheduler::LoadClaimAnswer::Lost
            );
            *observed.lock().unwrap() = Some((end.load(std::sync::atomic::Ordering::SeqCst), lost));
        });
        let rebuilt = rebuild_child(&mut s, root.path());
        if let Some(thread) = claimant.lock().unwrap().take() {
            thread.join().unwrap();
        }
        assert_eq!(
            *claimed.lock().unwrap(),
            Some(true),
            "the window was reached"
        );
        assert_eq!(
            *after_hold.lock().unwrap(),
            Some((true, true)),
            "the hold returns after the claim ended, and a claim after it loses"
        );
        assert!(
            rebuilt,
            "the claimant's failure replaced the rebuild's outcome"
        );
        assert!(!s.shared.scheduler.is_failed(&ModuleFullPath::from("p.c")));
        // No object generation was left open by the losing claim.
        assert!(
            s.shared
                .scheduler
                .is_object_generation_closed(&ModuleFullPath::from("p.c"))
        );
    }

    /// Run one reload plan for `lib`, its declaration phase first, writing
    /// `later` to its file between that phase and the rebuild when given.
    fn plan_reload_lib(s: &mut CompilerSession, root: &Path, later: Option<&'static str>) {
        let file = root.join("lib.cl");
        if let Some(later) = later {
            let path = file.clone();
            super::hooks::arm(&super::hooks::REBUILD_SETTLED, move |_| {
                std::fs::write(&path, later).unwrap();
            });
        }
        let mut roots = vec![(ModuleFullPath::from("lib"), file)];
        s.retire_undeclared_children(&mut roots);
        s.run_reload_plan(roots);
    }

    // spec: design/int/s130-src-defects.md §2 (L-1); load drive §2.5 step 1 —
    // a plan reads each root's text once: a save between the declaration
    // phase and the rebuild reaches neither the rebuilt body nor the recorded
    // state, so the next poll rebuilds from it.
    #[test]
    fn a_plan_rebuilds_its_root_from_the_text_its_declaration_phase_read() {
        let root = tempfile::tempdir().unwrap();
        let mut s = rebuild_fixture(root.path(), "(defn f [] 1)\n");
        let planned = "(defn planned [] 2)\n";
        std::fs::write(root.path().join("lib.cl"), planned).unwrap();
        plan_reload_lib(&mut s, root.path(), Some("(defn later [] 3)\n"));
        let lib = ModuleFullPath::from("lib");
        let table = s.shared.symbol_tables.get(&lib).unwrap();
        assert!(
            table.get("planned").is_some(),
            "the body is the planned text"
        );
        assert!(table.get("later").is_none(), "the later save is not read");
        drop(table);
        let recorded = s
            .shared
            .recorded_sources
            .get(&root.path().join("lib.cl"))
            .map(|state| state.clone());
        assert_eq!(
            recorded,
            Some(crate::watch::FileState::of_source(planned)),
            "the recorded state names the planned text, so the later save is a change"
        );
        assert!(
            s.saved_texts.is_empty(),
            "the plan keeps no text past its end"
        );
    }

    // spec: design/int/s130-src-defects.md §2 (L-1) — negative leg: with no
    // save inside the plan, the rebuild is the saved file, recorded as read.
    #[test]
    fn a_plan_with_no_save_inside_it_rebuilds_the_saved_file() {
        let root = tempfile::tempdir().unwrap();
        let mut s = rebuild_fixture(root.path(), "(defn f [] 1)\n");
        let saved = "(defn saved [] 2)\n";
        std::fs::write(root.path().join("lib.cl"), saved).unwrap();
        plan_reload_lib(&mut s, root.path(), None);
        let lib = ModuleFullPath::from("lib");
        assert!(
            s.shared
                .symbol_tables
                .get(&lib)
                .unwrap()
                .get("saved")
                .is_some()
        );
        assert_eq!(
            s.shared
                .recorded_sources
                .get(&root.path().join("lib.cl"))
                .map(|state| state.clone()),
            Some(crate::watch::FileState::of_source(saved))
        );
    }

    fn rebuild(s: &mut CompilerSession, root: &Path, source: &str) -> bool {
        let file = root.join("lib.cl");
        std::fs::write(&file, source).unwrap();
        let lib = ModuleFullPath::from("lib");
        let attempt = s.reload_module(&lib, &file, Default::default(), &Default::default());
        matches!(
            attempt.attempt,
            crate::session_v4::lifecycle::Attempt::Settled(
                crate::session_v4::lifecycle::ReloadStatus::Rebuilt
            )
        )
    }

    // spec: design/int/int.md §7.7, step 2 — the rebuild seam. With object
    // work pending, a claim attempted inside the rebuild, after
    // `displace_table` opens the generation and before re-registration, gets
    // nothing; the saved source then fails, and nothing is written for the
    // generation.
    #[test]
    fn a_claim_inside_a_rebuild_gets_nothing_and_a_failed_rebuild_writes_nothing() {
        let root = tempfile::tempdir().unwrap();
        let mut s = rebuild_fixture(root.path(), "(defn g [] 41)\n");
        s.shared
            .scheduler
            .mark_object_stale(&ModuleFullPath::from("lib"));
        let shared = Arc::clone(&s.shared);
        let (claimed_tx, claimed) = mpsc::channel();
        super::hooks::arm(&super::hooks::REBUILD_OPENED, move |_| {
            claimed_tx.send(run_claimed(&shared)).unwrap();
        });

        assert!(
            !rebuild(&mut s, root.path(), "(defn g [] (\n"),
            "the saved source fails"
        );
        drain(&s);

        assert_eq!(
            claimed.recv().unwrap(),
            None,
            "no claim while the generation is open"
        );
        let (meta, object) = artifacts(&s, "lib");
        assert!(
            !meta.exists() && !object.exists(),
            "nothing written for the generation"
        );
        s.shutdown();
    }

    // Negative leg: the rebuild seam armed with no interleaving — the
    // rebuild's own pass writes its generation.
    #[test]
    fn a_rebuild_with_its_seam_armed_and_idle_writes_its_generation() {
        let root = tempfile::tempdir().unwrap();
        let mut s = rebuild_fixture(root.path(), "(defn g [] 41)\n");
        super::hooks::arm(&super::hooks::REBUILD_OPENED, |_| {});

        assert!(rebuild(
            &mut s,
            root.path(),
            "(defn g [] 41)\n(defn h [] 2)\n"
        ));
        drain(&s);

        assert_eq!(stored_count(&s, "lib"), 2);
        s.shutdown();
    }

    /// A REPL session whose `user` holds `g`, its object work drained.
    fn publication_fixture(root: &Path) -> CompilerSession {
        std::fs::write(root.join("user.cl"), "").unwrap();
        let mut s = manual_session(root, "user", RunMode::Repl);
        s.register_module("user").unwrap();
        s.wait_inmem_complete().unwrap();
        s.eval("(defn g [] 41)").unwrap();
        drain(&s);
        s
    }

    // spec: design/int/int.md §7.7, step 2 — the publication seam. With
    // object work pending, a claim attempted inside a live publication,
    // between its open and its close, gets nothing; after the close a claim
    // gets the published generation, and its pass writes it.
    #[test]
    fn a_claim_inside_a_live_publication_gets_nothing_until_it_closes() {
        let root = tempfile::tempdir().unwrap();
        let mut s = publication_fixture(root.path());
        let user = ModuleFullPath::from("user");
        s.shared.scheduler.mark_object_stale(&user);
        let shared = Arc::clone(&s.shared);
        let (claimed_tx, claimed) = mpsc::channel();
        super::hooks::arm(&super::hooks::PUBLICATION_OPEN, move |module| {
            let claim = shared.scheduler.try_claim_object_pass();
            if let Some(claim) = &claim {
                shared.scheduler.complete_object_claim(claim);
            }
            claimed_tx.send((module.clone(), claim)).unwrap();
        });

        s.eval("(defn h [] 2)").unwrap();

        assert_eq!(
            claimed.recv().unwrap(),
            (user.clone(), None),
            "no claim while open"
        );
        let claim = s
            .shared
            .scheduler
            .try_claim_object_pass()
            .expect("claimable once closed");
        assert_eq!(
            Some(claim.generation),
            s.shared.scheduler.object_generation(&user)
        );
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");
        assert_eq!(
            super::run_object_pass(&s.shared, &claim, &cache_dir, crate::cache::publish_object),
            super::PassOutcome::Settled
        );
        assert_eq!(
            stored_count(&s, "user"),
            2,
            "the published generation is written"
        );
        s.shutdown();
    }

    // Negative leg: the publication seam armed with no interleaving — the
    // turn's generation is written as today.
    #[test]
    fn a_publication_with_its_seam_armed_and_idle_writes_its_generation() {
        let root = tempfile::tempdir().unwrap();
        let mut s = publication_fixture(root.path());
        super::hooks::arm(&super::hooks::PUBLICATION_OPEN, |_| {});

        s.eval("(defn h [] 2)").unwrap();
        s.regenerate_backing_file();
        drain(&s);

        assert_eq!(stored_count(&s, "user"), 2);
        s.shutdown();
    }

    // Negative leg of the commit seam: armed with no interleaving, the pass
    // writes its snapshot.
    #[test]
    fn a_pass_with_its_commit_seam_armed_and_idle_writes_its_snapshot() {
        let root = tempfile::tempdir().unwrap();
        let mut s = compiled_session(root.path(), "(defn g [] 41)\n");
        std::fs::remove_file(meta_path(&s)).unwrap();
        let claim = claim(&s, &ModuleFullPath::from("lib"));
        super::hooks::set(&super::hooks::SNAPSHOT_CHECKED, claim.generation, || {});
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");

        let outcome =
            super::run_object_pass(&s.shared, &claim, &cache_dir, crate::cache::publish_object);

        assert_eq!(outcome, super::PassOutcome::Settled);
        assert_eq!(stored_definitions(&s), 1);
        s.shutdown();
    }

    // spec: design/int/int.md §7.7 — startup recovery. An entry that fails at
    // startup is restarted empty; the empty table is not what its file
    // establishes, so its object pass writes no `.meta.json` under the
    // failing file's hash.
    #[test]
    fn an_entry_restarted_empty_after_a_failed_start_writes_nothing() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("user.cl"), "(defn f [] (no-such-name))\n").unwrap();
        let mut s = manual_session(root.path(), "user", RunMode::Repl);
        let started = s.register_module("user").and_then(|_| {
            s.wait_inmem_complete()
                .map_err(cranelisp_types::CranelispError::from)
        });
        let error = started.expect_err("the entry fails at startup");
        let recovery = s.recover_startup_failure("user", &error);
        assert!(!recovery.entry_compiled, "the entry was restarted empty");
        s.mark_entry_eval_owned();
        drain(&s);

        let (meta, object) = artifacts(&s, "user");
        assert!(
            !meta.exists() && !object.exists(),
            "no artifact for the empty entry"
        );
        s.shutdown();
    }

    // ACT-1127 — the production unload. A pass claimed before `drop_table`
    // and resumed after it writes nothing, and the unload keeps the dropped
    // table's compiled owners. It resumes only after the unload returns, so
    // it does not test the order of the open within `drop_table`; the
    // removal is one step, so no reader sees an intermediate table.
    #[test]
    fn a_pass_paused_across_an_unload_writes_nothing() {
        let root = tempfile::tempdir().unwrap();
        let mut s = compiled_session(root.path(), "(defn g [] 41)\n");
        let lib = ModuleFullPath::from("lib");
        std::fs::remove_file(meta_path(&s)).unwrap();
        let retained = s.shared.retained_code.lock().unwrap().len();
        let old = PausedPass::start(&s, &super::hooks::BEFORE_SNAPSHOT);

        s.drop_table(&lib).unwrap();
        assert!(
            s.shared.retained_code.lock().unwrap().len() > retained,
            "the dropped table's compiled owners are retained"
        );

        assert_eq!(old.resume(), super::PassOutcome::Superseded);
        assert!(!meta_path(&s).exists(), "no `.meta` for an unloaded module");
        assert_eq!(
            stopped_stages(&s),
            [],
            "an unloaded module is not a stopped pass"
        );
        s.shutdown();
    }

    // spec: design/int/int.md §7.7 — a pass stopped at the `.meta` write
    // records the module, and a later successful pass clears the record.
    #[test]
    fn a_pass_stopped_at_its_metadata_stands_until_a_later_pass_succeeds() {
        let root = tempfile::tempdir().unwrap();
        let mut s = compiled_session(root.path(), "(defn g [] 41)\n");
        let lib = ModuleFullPath::from("lib");
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");
        assert_eq!(stopped_stages(&s), [], "a clean pass leaves no record");
        let object_path = cranelisp_backend::cache::module_cache_path(&cache_dir, &lib).1;
        std::fs::remove_file(&object_path).unwrap();
        std::fs::create_dir(&object_path).unwrap();

        super::run_object_pass(
            &s.shared,
            &claim(&s, &lib),
            &cache_dir,
            crate::cache::publish_object,
        );
        assert_eq!(stopped_stages(&s), [(lib.clone(), PassStage::Metadata)]);

        std::fs::remove_dir(&object_path).unwrap();
        super::run_object_pass(
            &s.shared,
            &claim(&s, &lib),
            &cache_dir,
            crate::cache::publish_object,
        );
        assert_eq!(stopped_stages(&s), []);
        s.shutdown();
    }

    // spec: design/int/int.md §7.7 — a pass stopped at the object write
    // records the module with its cause, and a later successful pass clears
    // the record.
    #[test]
    fn a_pass_stopped_at_its_object_stands_until_a_later_pass_succeeds() {
        let root = tempfile::tempdir().unwrap();
        let mut s = compiled_session(root.path(), "(defn g [] 41)\n");
        let lib = ModuleFullPath::from("lib");
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");

        super::run_object_pass(&s.shared, &claim(&s, &lib), &cache_dir, stopped_publication);
        assert_eq!(stopped_stages(&s), [(lib.clone(), PassStage::Object)]);
        let stop = &s.shared.cache.stopped_passes()[&lib];
        assert!(stop.cause.contains("the write stops part-way"), "{stop}");

        super::run_object_pass(
            &s.shared,
            &claim(&s, &lib),
            &cache_dir,
            crate::cache::publish_object,
        );
        assert_eq!(stopped_stages(&s), []);
        s.shutdown();
    }

    // spec: design/int/int.md §7.7 — an object publication that stops after
    // writing part of the bytes leaves no file at the object path, nor its
    // temporary, so the next restore is a miss rather than a truncated load.
    #[test]
    fn a_stopped_object_publication_leaves_a_miss() {
        let root = tempfile::tempdir().unwrap();
        let mut s = compiled_session(root.path(), "(defn g [] 41)\n");
        let lib = ModuleFullPath::from("lib");
        let cache_dir = s.shared.cache.cache_dir().expect("cache enabled");
        let restored = || {
            let cached = cranelisp_backend::cache::try_load_cached_module(&cache_dir, &lib)
                .unwrap()
                .expect("the pass persists `lib`");
            StoredObject::of(&cached)
        };
        assert_eq!(restored(), StoredObject::Load);

        super::run_object_pass(&s.shared, &claim(&s, &lib), &cache_dir, stopped_publication);

        let leftovers: Vec<_> = std::fs::read_dir(&cache_dir)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .filter(|name| name.starts_with("lib.o"))
            .collect();
        assert_eq!(leftovers, Vec::<String>::new());
        assert_eq!(restored(), StoredObject::Missing);
        s.shutdown();
    }

    // spec: design/int/int.md §7.7 — a successful object pass leaves its new
    // `.o` and records its entry; a later pass whose table has no codegen
    // targets leaves no `.o`, so the restore registers the module with nothing
    // to load instead of the earlier generation's object.
    #[test]
    fn an_object_pass_with_no_codegen_targets_retires_the_earlier_object() {
        let root = tempfile::tempdir().unwrap();
        assert_eq!(
            launch(root.path(), "(defn g [] 41)\n"),
            Generation {
                entry_valid: true,
                object: StoredObject::Load,
            }
        );
        assert_eq!(
            launch(root.path(), "(defn id [x] x)\n"),
            Generation {
                entry_valid: true,
                object: StoredObject::NothingToLoad,
            }
        );
    }

    // spec: design/int/int.md §7.6.4 *Pairing* — the object pass derives the
    // sets commit planning derives and pairs each target with its module of
    // origin's set: `m/run`'s instance in `main` with `m`'s.
    #[test]
    fn the_object_pass_pairs_an_instance_with_its_templates_set() {
        let root = tempfile::tempdir().unwrap();
        let mut s = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: true,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 0,
                run_mode: RunMode::Run,
            },
            root.path().to_path_buf(),
            "main",
        )
        .unwrap();
        s.set_lib_dirs(Vec::new());
        let sources = [
            (
                "x",
                "(import [primitives [Int add-i64]])\n(defn f [:Int n] (add-i64 n 1))\n",
            ),
            (
                "m",
                "(import [primitives [Int]])\n(defn run [h] (trace (h 1)))\n",
            ),
            ("main", "(defn g [] (m/run x/f))\n"),
        ];
        for (module, source) in sources {
            let path = root.path().join(format!("{module}.cl"));
            s.register_module_with_source(module, source, &path)
                .unwrap();
        }
        let main = ModuleFullPath::from("main");
        let shared = &s.shared;
        let batch = super::object_batch(
            &main,
            shared
                .symbol_tables
                .get(&main)
                .unwrap()
                .codegen_targets()
                .map(|(t, _)| t)
                .collect(),
            &shared.symbol_tables,
            &shared.prelude_fallback,
            &shared.scheduler,
        )
        .unwrap();
        let set = |modules: &[&str]| -> std::collections::BTreeSet<ModuleFullPath> {
            modules.iter().copied().map(ModuleFullPath::from).collect()
        };
        let m_set = set(&["m", "primitives"]);
        let main_set = set(&["m", "main", "primitives", "x"]);
        assert_eq!(batch.set_of(&ModuleFullPath::from("m")), Some(&m_set));
        assert_eq!(batch.set_of(&main), Some(&main_set));
        let table = shared.symbol_tables.get(&main).unwrap();
        let mut instances = 0;
        for (target, paired) in batch.paired() {
            let is_instance = table
                .callable_target(target)
                .and_then(|arm| arm.template_module())
                .is_some();
            instances += usize::from(is_instance);
            let expected = if is_instance { &m_set } else { &main_set };
            assert_eq!(paired, expected, "{target:?}");
        }
        assert_eq!(instances, 1, "main holds `m/run`'s instance");
        drop(table);
        s.shutdown();
    }

    /// The modules of ACT-1087's fixture: `prelude` re-exports `m`, whose
    /// declared child `m.c` takes the implicit prelude import; `p` is the
    /// module the prelude re-exports once its Pass 0 finishes.
    mod prelude_child {
        use std::collections::BTreeSet;

        use cranelisp_types::{ExportSpec, ImportNames, ModuleFullPath, Span};

        use crate::code::SessionSymbolTable;
        use crate::scheduler::{CompileScheduler, HeldObjectPass, ObjectHold};

        use super::super::{PassEnd, object_batch};

        fn m(path: &str) -> ModuleFullPath {
            ModuleFullPath::from(path)
        }

        fn reexport(target: &str) -> ExportSpec {
            ExportSpec {
                module: cranelisp_types::ModuleReference::Path(m(target)),
                alias: None,
                names: ImportNames::Glob,
                span: Span::SYNTHETIC,
            }
        }

        /// The tables as they stand while the prelude is blocked in Pass 0
        /// after recording its `export` of `m`.
        fn in_flight_tables() -> dashmap::DashMap<ModuleFullPath, SessionSymbolTable> {
            let tables = dashmap::DashMap::new();
            for module in ["m", "m.c", "p", "primitives"] {
                tables.insert(m(module), SessionSymbolTable::new_with_params(m(module)));
            }
            let mut prelude = SessionSymbolTable::new_with_params(m("prelude"));
            prelude.exports = vec![reexport("m")];
            tables.insert(m("prelude"), prelude);
            tables
        }

        /// `m.c` typechecked, its object pass claimed, the prelude still in
        /// flight.
        /// The covered set `m.c`'s object pass derives for `m.c`'s own
        /// bodies, or how the pass ended.
        fn object_set(
            tables: &dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
            fallback: &cranelisp_typecheck::PreludeFallback,
            sched: &CompileScheduler,
        ) -> Result<BTreeSet<ModuleFullPath>, PassEnd> {
            object_batch(&m("m.c"), Vec::new(), tables, fallback, sched)
                .map(|batch| batch.set_of(&m("m.c")).cloned().unwrap())
        }

        fn scheduler() -> CompileScheduler {
            let sched = CompileScheduler::new();
            sched.register_module(m("prelude"), std::sync::Arc::from(Vec::new()), true);
            sched.register_module(m("m.c"), std::sync::Arc::from(Vec::new()), false);
            sched.notify_typecheck_done(&m("m.c"));
            assert_eq!(sched.try_take_object_codegen(), Some(m("m.c")));
            sched
        }

        // spec: design/int/int.md §7.6.4 *The object pass waits* — a child of
        // a prelude dependency, reached before the prelude publishes, holds
        // its object pass; once the prelude publishes, the object's set holds
        // the module the prelude re-exports.
        #[test]
        fn a_child_built_before_the_prelude_publishes_covers_its_reexport() {
            let tables = in_flight_tables();
            let fallback = cranelisp_typecheck::PreludeFallback::default();
            fallback.insert(m("m.c"), true);
            let sched = scheduler();
            assert_eq!(object_set(&tables, &fallback, &sched), Err(PassEnd::Held));

            tables
                .get_mut(&m("prelude"))
                .unwrap()
                .exports
                .push(reexport("p"));
            sched.notify_typecheck_done(&m("prelude"));
            let claimed: BTreeSet<_> =
                std::iter::from_fn(|| sched.try_take_object_codegen()).collect();
            assert!(claimed.contains(&m("m.c")), "{claimed:?}");
            assert_eq!(
                object_set(&tables, &fallback, &sched),
                Ok(["m", "m.c", "p", "prelude", "primitives"].map(m).into())
            );
        }

        // spec: design/int/int.md §7.6.4 *No deadlock* — a pass that meets an
        // unpublished member while objects are awaited stops, naming it.
        #[test]
        fn a_pass_reaching_an_unpublished_prelude_while_objects_are_awaited_stops() {
            let tables = in_flight_tables();
            let fallback = cranelisp_typecheck::PreludeFallback::default();
            fallback.insert(m("m.c"), true);
            let sched = scheduler();
            assert_eq!(sched.begin_object_wait(), Vec::<HeldObjectPass>::new());
            let Err(PassEnd::Stopped(stop)) = object_set(&tables, &fallback, &sched) else {
                panic!("the pass must stop while objects are awaited");
            };
            assert!(stop.cause.contains("'prelude'"), "{stop}");
            assert_eq!(
                sched.hold_object_pass(&m("m.c"), &m("prelude")),
                ObjectHold::Stop
            );
        }
    }
}
