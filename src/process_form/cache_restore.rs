//! Disk-cache restoration (S87 §1.1 extraction from `process_form.rs`).
//!
//! Restore a module from the disk cache, skipping typecheck: validity check →
//! meta decode → load claim → platform re-resolve → table install → scheduler
//! publication → transitive recurse. `try_cache_hit_load` is the single entry
//! point (called from `dependency.rs`'s structural handlers before they fall
//! through to a fresh build).
//!
//! Cross-submodule: calls `super::load_fresh` (the fresh load lives in
//! `dependency.rs`).

use std::collections::BTreeSet;
use std::path::Path;

use cranelisp_types::{
    CranelispError, Decl, ErrorLocation, ModDecl, ModuleFullPath, PlatformSpec, Span, Symbol,
    WrittenTraitImpl,
};

use crate::cache::dependency_record::{
    DependencyRecord, ModuleSources, PreludeEdge, is_compiler_owned, recorded_edges,
    reference_edges,
};
use crate::cache::{ObjectLoad, RestorableMeta};
use crate::scheduler::{LoadClaimAnswer, LoadRoute, ModuleLoadClaim, PublishedRestore};
use crate::session_setup::CacheValidity;
use crate::worker::{ModuleCompiler, ensure_typecheck_product};

use super::dependency::fq_module_is_loaded;
use super::load_fresh;

/// What [`try_cache_hit_load`] did with a dependency.
#[must_use]
pub(super) enum CacheRestore<'s> {
    /// The module's table exists and it is ready for declaration, or this
    /// call restored it.
    Satisfied,
    /// Another load claimed the module first, or its table is not yet
    /// published. The caller waits on it as on any module in flight
    /// (`design/int/int.md` §7.1, *One claim per load*, *Satisfied means
    /// published*).
    InFlight,
    /// No restore. The caller loads the module fresh, under this claim when
    /// the restore had already won one.
    Miss(Option<ModuleLoadClaim<'s>>),
}

/// Attempt to load a module from the disk cache, skipping typecheck.
///
/// A restore claims the module before it installs anything, installs the
/// decoded table only into a vacant entry, and then publishes the module and
/// walks every module its object and declarations reach, restoring or
/// registering each (Decision 37; `design/int/int.md` §7.1, §7.6.4).
pub(super) fn try_cache_hit_load<'a>(
    ctx: &mut ModuleCompiler<'a>,
    dep: &ModuleFullPath,
    dep_file: &Path,
) -> Result<CacheRestore<'a>, CranelispError> {
    // A table exists only for a registered module, so its load is under way
    // or done. It satisfies only once published: the one predicate the Pass-0
    // declaration gate reads (`design/int/int.md` §7.1, *Satisfied means
    // published*).
    if ctx.symbol_tables.contains_key(dep) {
        return Ok(if fq_module_is_loaded(ctx, dep) {
            CacheRestore::Satisfied
        } else {
            CacheRestore::InFlight
        });
    }

    // Phases 1–3: validity check + meta decode + `.o`-exists gate.
    let Some(ValidCacheEntry {
        cached,
        source,
        needs_inmem_load,
    }) = cache_validity_check(ctx, dep, dep_file)
    else {
        return Ok(CacheRestore::Miss(None));
    };

    // Phase 4: extract all data BEFORE moving the symbol table (avoids clone /
    // honours the extract-before-move ordering invariant).
    let mut specs = extract_cached_specs(dep, &cached);

    // A table that records a platform declaration restores only for the
    // entry; for any other module the fresh build refuses the form, so the
    // restore must miss rather than load the platform (`design/int/
    // io-integration.md` §2.1, restore parity).
    let entry = ctx.shared_state.map(|shared| &shared.entry_module);
    if specs
        .platforms
        .iter()
        .any(|spec| super::platform::platform_declaration_scope(dep, entry, spec).is_err())
    {
        return Ok(CacheRestore::Miss(None));
    }

    // A writer-side impl record publishes its discovery shell into the trait's
    // HOME table. Make those homes available before consuming/installing the
    // writer cache; if a home is not itself cache-restorable, treat the writer
    // as an ordinary miss so fresh typecheck can drive the dependency. This
    // also keeps malformed metadata distinct from a benign cache miss.
    if !prepare_cached_trait_homes(ctx, dep, &specs.written_trait_impls)? {
        return Ok(CacheRestore::Miss(None));
    }

    #[cfg(test)]
    hooks::before_install(ctx, dep);

    let route = if needs_inmem_load {
        LoadRoute::RestoreWithObject
    } else {
        LoadRoute::RestoreWithoutObject
    };
    let claim = match ctx.scheduler.claim_module_load(dep, route) {
        LoadClaimAnswer::Won(claim) => claim,
        LoadClaimAnswer::Lost => return Ok(CacheRestore::InFlight),
    };
    #[cfg(test)]
    hooks::claimed(ctx, dep);

    // Re-resolve platform fn ptrs before the install, so a failure leaves no
    // table: the restore misses and the claim passes to the fresh load.
    if !reresolve_cached_platforms(ctx, &specs.platforms) {
        return Ok(CacheRestore::Miss(Some(claim)));
    }

    if install_cached_table(ctx, dep, cached) == TableInstall::Occupied {
        claim.fail(occupied_table_error(dep));
        return Err(occupied_table_error(dep));
    }
    #[cfg(test)]
    hooks::table_visible(ctx, dep);

    // Phases 5–8: session environment, scheduler publication,
    // typecheck-product, record-hit, file_to_module. The object load stays
    // held until the walk, which installs the tables `dep`'s object links
    // against, has returned by any path (`design/int/int.md` §7.1).
    let symbols = std::mem::take(&mut specs.symbols);
    let restored = RestoredModule {
        symbols,
        source,
        declared_children: specs
            .submodules
            .iter()
            .map(|decl| crate::imports::declared_child_path(dep, decl.name.as_ref()))
            .collect(),
    };
    let text = std::sync::Arc::clone(&restored.source.text);
    let restore = publish_restored_module(ctx, claim, dep, dep_file, restored)?;
    // The walk's refusals count from `dep`'s text, not from the text of the
    // loader they are returned to.
    let walked =
        walk_restored_module(ctx, dep, &specs, &restore).map_err(|refusal| text.located(refusal));
    // The restore ends with its walk: `dep` turns terminal through the wait
    // on its declared children that the walk enrolled, or fails with a walk
    // that did not enrol them (`design/int/int.md` §6.11, A restored parent).
    // Its object load is released only after that end.
    let load_hold = restore.end(&walked);
    #[cfg(test)]
    if load_hold.is_some() {
        hooks::load_released(ctx, dep, &specs.walked_edges);
    }
    drop(load_hold);
    if let Some(shared) = ctx.shared_state {
        crate::session_v4::index_worker::on_restorations_settled(shared);
    }
    // The asker is told what it would read from `dep`'s recorded failure.
    walked.map_err(|refusal| {
        CranelispError::from(crate::scheduler::SchedulerError::ModuleFailed {
            module: dep.clone(),
            message: crate::scheduler::wrapped_message(&refusal),
            location: refusal.location().clone(),
        })
    })?;

    Ok(CacheRestore::Satisfied)
}

/// Phase 9 of `try_cache_hit_load`: restore or register everything `dep`'s
/// object and declarations reach. Borrowing the published restore keeps
/// `dep`'s object load held until this walk returns.
fn walk_restored_module(
    ctx: &mut ModuleCompiler,
    dep: &ModuleFullPath,
    specs: &CachedSpecs,
    _restore: &PublishedRestore<'_>,
) -> Result<(), CranelispError> {
    // The walk installs no names in `dep`; the session-installed edges are
    // already present (`design/int/int.md` §7.6.4).
    for edge in &specs.walked_edges {
        register_cached_dependency(ctx, dep, edge)?;
    }
    enrol_cached_written_impls(ctx, dep, &specs.written_trait_impls)?;
    // Declared submodules are part of the parent's load graph even when they
    // are private and never imported. A fresh parent enrolls them after its
    // own cluster commits; cache restore must mirror that structural walk or
    // commands such as `/run-tests parent.test` cannot see the child at all.
    register_cached_submodules(ctx, dep, &specs.submodules)
}

/// A cache entry that passed every restore gate.
struct ValidCacheEntry {
    cached: cranelisp_backend::cache::CachedModule,
    source: RestoredSource,
    /// Whether the module has an `.o` to load (a generic-only module has none).
    needs_inmem_load: bool,
}

/// What a validated restore registers with the scheduler.
struct RestoredModule {
    /// All `Def`-named symbols.
    symbols: std::collections::HashSet<Symbol>,
    source: RestoredSource,
    /// The children the restored table declares, which the module waits on
    /// before it is terminal.
    declared_children: Vec<ModuleFullPath>,
}

/// The source version a restore installs, recorded for the importers'
/// dependency records (`design/int/int.md` §7.6).
struct RestoredSource {
    text: std::sync::Arc<crate::source_text::SourceText>,
    source_hash: String,
    record: DependencyRecord,
}

/// Phases 1–3 of `try_cache_hit_load`: cache-dir check, source read + hash,
/// and the module's restore verdict (`design/int/int.md` §7.6.5), the one
/// decision an importer's prediction of this module also reads. Returns
/// `None` on any cache miss.
fn cache_validity_check(
    ctx: &ModuleCompiler,
    dep: &ModuleFullPath,
    dep_file: &Path,
) -> Option<ValidCacheEntry> {
    use cranelisp_backend::cache::manifest as cache_manifest;

    let shared = ctx.shared_state?;

    // 1. Check cache validity: read source, compute hash, check manifest.
    shared.cache.cache_dir()?;

    let dep_source = std::fs::read_to_string(dep_file).ok()?;
    let source_hash = cache_manifest::hash_source(&dep_source);

    let sources = ModuleSources::new(
        ctx.project_root,
        ctx.lib_dirs,
        ctx.symbol_tables,
        &shared.cache,
        &shared.platform_interfaces,
    );
    let CacheValidity::Valid { record } = shared.cache.restore_verdict(dep, &source_hash, &sources)
    else {
        return None;
    };
    // The module is restored from what this read validated, so it is the
    // state the session loaded (`design/int/repl-lifecycle.md` §1.2, Content
    // hash, Writers).
    shared.record_source(
        dep_file,
        crate::watch::FileState::Source(source_hash.clone()),
    );

    // `CRANELISP_MODULE_TRACE` — the module-discovery / compile-order / cache-hit
    // observability channel (tests/AGENTS.md §"Diagnostic Logging"). The
    // restore verdict holds; the session's own gates can still miss, so this
    // line alone does not mean the module was restored.
    if std::env::var("CRANELISP_MODULE_TRACE").is_ok() {
        eprintln!("module-trace: cache hit (.meta valid) for {dep}");
    }

    // The stored module, decoded once with the verdict's read of it. Its
    // gates are the verdict's, answered again if the `.meta` was rewritten
    // since.
    let RestorableMeta {
        module: cached,
        object,
    } = shared.cache.take_restorable(dep)?;
    let needs_inmem_load = object == ObjectLoad::Load;

    Some(ValidCacheEntry {
        cached,
        source: RestoredSource {
            text: crate::source_text::SourceText::of_file(dep_file, dep_source),
            source_hash,
            record,
        },
        needs_inmem_load,
    })
}

/// Structural specs pulled out of a `CachedModule`'s symbol table BEFORE it is
/// moved into the live tables (phase 4 of `try_cache_hit_load`). Named struct
/// (no bare tuple) per `src/AGENTS.md §Code Structure`.
struct CachedSpecs {
    /// All `Def`-named symbols (for scheduler register).
    symbols: std::collections::HashSet<Symbol>,
    /// Platform decls — re-resolved after install.
    platforms: Vec<PlatformSpec>,
    /// `(mod ...)` / `(mod- ...)` declarations — enrolled recursively just as
    /// they are after a fresh parent compile.
    submodules: Vec<ModDecl>,
    /// Canonical writer-side trait implementation records. Cache restore
    /// re-enrols each one into its trait-home table.
    written_trait_impls: Vec<WrittenTraitImpl>,
    /// Every module the restored table or object reads: its reference edges,
    /// the prelude whenever the module receives it, and the modules its
    /// recorded look-ups name. Recursed as transitive deps.
    walked_edges: BTreeSet<ModuleFullPath>,
}

/// Phase 4: extract every spec the install + register + recurse phases need out
/// of the about-to-be-moved cached symbol table (extract-before-move invariant).
fn extract_cached_specs(
    dep: &ModuleFullPath,
    cached: &cranelisp_backend::cache::CachedModule,
) -> CachedSpecs {
    use std::collections::HashSet as StdHashSet;

    let symbols: StdHashSet<Symbol> = cached
        .symbol_table
        .all_symbols()
        .filter_map(|(name, entry)| {
            matches!(
                entry.declaration,
                Decl::Callable(_) | Decl::Overloaded(_) | Decl::Macro(_)
            )
            .then(|| name.clone())
        })
        .collect();
    // Collect names of functions with GOT slots for trait impl restoration.
    // The callable slot rides on the `DefKind` variant (S83 reshape, FIXME
    // 0356/0357) — a Def with a callable slot is a got-slotted function.
    let mangled_names: Vec<String> = cached
        .symbol_table
        .codegen_targets()
        .map(|(target, _)| format!("{target:?}"))
        .collect();
    // `mangled_names` is preserved here as a marker for the cached-fn set in
    // case future audits need it (it was a no-op pass-through in the original).
    let _ = &mangled_names;
    // Sprint 58 Step 5b §3.2 — pull structural decls (platforms) out of the
    // about-to-be-moved symbol table BEFORE `restore_cached_module` consumes
    // it. We re-resolve platform DLLs after install so each
    // `PlatformEffect`-kind entry's `fn_ptr` is repopulated
    // (Decision 26 — re-derive on cache-hit load via the same
    // staged load the fresh build takes).
    let platforms: Vec<PlatformSpec> = cached.symbol_table.platforms.clone();

    // Capture the reference edges BEFORE moving the symbol table, so every
    // transitive dep's symbol table (and `__cranelisp_got_{M}` data symbol)
    // is installed before this dep's codegen worker loads its `.o`. The
    // fallback bit is the one `install_module_session_env` gives the table.
    let table = &cached.symbol_table;
    let fallback = crate::imports::gets_prelude_fallback(dep, &table.imports, &table.exports);
    // The prelude edge does not ask whether the session holds a prelude: when
    // the entry opts out, this walk is what loads it. A looked-up module is
    // walked because a constructor is compiled in place, so its type's home is
    // recorded as a look-up alone (`design/int/s130-src-defects.md` §39).
    let prelude = if fallback {
        PreludeEdge::Present
    } else {
        PreludeEdge::Absent
    };
    let mut walked_edges = reference_edges(dep, table, prelude);
    walked_edges.extend(recorded_edges(dep, table));
    let submodules = cached.symbol_table.submodules.clone();
    let written_trait_impls = cached.symbol_table.written_trait_impls.clone();

    CachedSpecs {
        symbols,
        platforms,
        submodules,
        written_trait_impls,
        walked_edges,
    }
}

/// Ensure every foreign trait-home table required by a cached writer is
/// synchronously restored before the writer table is consumed. A valid cache
/// miss returns `Ok(false)`; malformed provenance is a hard cache diagnostic.
fn prepare_cached_trait_homes(
    ctx: &mut ModuleCompiler,
    writer: &ModuleFullPath,
    records: &[WrittenTraitImpl],
) -> Result<bool, CranelispError> {
    for record in records {
        let canonical_names_present = !record.trait_name.module.as_ref().is_empty()
            && !record.trait_name.name.as_ref().is_empty()
            && !record.impl_type.module.as_ref().is_empty()
            && !record.impl_type.name.as_ref().is_empty();
        if &record.impl_module != writer || record.methods.is_empty() || !canonical_names_present {
            // Malformed persisted provenance is cache-stale: refuse this
            // sidecar before installing the writer so the caller can rebuild
            // it from source. A divergent live shell is different and remains
            // a hard error at `enrol_written_trait_impl` below.
            return Ok(false);
        }
        let home = &record.trait_name.module;
        // A home satisfies only once published, the rule a restore's own
        // answer follows; an unpublished home is in flight, so the writer
        // misses (`design/int/int.md` §7.1, *Satisfied means published*).
        if home == writer || fq_module_is_loaded(ctx, home) {
            continue;
        }
        if ctx.symbol_tables.contains_key(home) {
            return Ok(false);
        }
        let Some(home_file) =
            crate::pipeline::resolve_module_file(home, ctx.project_root, ctx.lib_dirs)
        else {
            return Ok(false);
        };
        // The drive's step 5 (row SM-1; `design/int/s127-module-load-drive.md`
        // §2.2): a dotted home's ancestors load first and must declare it. A
        // refusal is a miss; the writer's rebuild from source reports it.
        // A home in the writer's own subtree would load the writer again
        // through that step, so it is a miss too: the writer's load from
        // source publishes its declarations before it drives the home.
        if home.is_in_subtree_of(writer) {
            return Ok(false);
        }
        if super::dependency::establish_ancestors(
            ctx,
            writer,
            home,
            super::dependency::Asker::Import,
            cranelisp_types::Span::SYNTHETIC,
        )
        .is_err()
        {
            return Ok(false);
        }
        match try_cache_hit_load(ctx, home, &home_file)? {
            CacheRestore::Satisfied => {}
            CacheRestore::InFlight => return Ok(false),
            CacheRestore::Miss(claim) => {
                if let Some(claim) = claim {
                    register_fresh_without_wait(ctx, home, &home_file, Some(claim));
                }
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Publish cached writer records through the single strict trait-home
/// enrollment primitive. Divergent occupants remain hard errors.
fn enrol_cached_written_impls(
    ctx: &ModuleCompiler,
    writer: &ModuleFullPath,
    records: &[WrittenTraitImpl],
) -> Result<(), CranelispError> {
    for record in records {
        let mut home = ctx
            .symbol_tables
            .get_mut(&record.trait_name.module)
            .ok_or_else(|| CranelispError::ModuleError {
                message: format!(
                    "cannot restore impl written by '{}': trait home '{}' is not loaded",
                    writer, record.trait_name.module
                ),
                location: ErrorLocation::unknown(),
            })?;
        cranelisp_types::enrol_written_trait_impl(&mut home, record)?;
    }
    Ok(())
}

/// Whether a restore's table went into the session tables.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum TableInstall {
    Installed,
    /// The entry was occupied, which a won claim excludes; nothing changed.
    Occupied,
}

/// Install the decoded table into `dep`'s vacant entry, after advancing
/// `next_type_id` past its type variables so fresh variables cannot collide
/// with cached ones. A load never replaces a live table: code built against
/// the earlier table still addresses its GOT slab (`design/int/int.md` §7.1,
/// *One claim per load*).
fn install_cached_table(
    ctx: &ModuleCompiler,
    dep: &ModuleFullPath,
    cached: cranelisp_backend::cache::CachedModule,
) -> TableInstall {
    let dashmap::mapref::entry::Entry::Vacant(entry) = ctx.symbol_tables.entry(dep.clone()) else {
        return TableInstall::Occupied;
    };
    let concrete_table = cached.symbol_table.into_concrete::<crate::code::Code, ()>();
    cranelisp_typecheck::advance_next_id_past_table(ctx.next_type_id, &concrete_table);
    entry.insert(concrete_table);
    if let Some(shared) = ctx.shared_state {
        shared.cache.end_stored_hold(dep);
    }
    TableInstall::Installed
}

fn occupied_table_error(dep: &ModuleFullPath) -> CranelispError {
    CranelispError::ModuleError {
        message: format!(
            "restoring module '{dep}' from cache found a table already installed for it \
             under the restore's own load claim"
        ),
        location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
    }
}

/// Reload each platform recorded on the cached table and retain it through
/// the same staged step as a fresh load (`design/int/io-integration.md` §2.4,
/// §2.6). Returns `false`, a cache miss, if any platform fails to load; a
/// refused platform leaves no table.
///
/// The cached GOT is `#[serde(skip)]`, so the library's slab is wrapped again.
/// The associated-module pre-resolve is skipped: the restored table's
/// signatures were resolved when it was built. No layout-hash gate runs here:
/// only a dependency's restore reaches this leg, and a dependency whose table
/// records a platform is a miss (§2.1, §2.5).
fn reresolve_cached_platforms(ctx: &ModuleCompiler, cached_platforms: &[PlatformSpec]) -> bool {
    let shared = match ctx.shared_state {
        Some(s) => s,
        None => return true,
    };
    let search = crate::platform::PlatformSearch {
        project_root: ctx.project_root,
        lib_dirs: ctx.lib_dirs,
        platform_dirs: ctx.platform_dirs,
    };
    for spec in cached_platforms {
        match crate::platform::load_and_stage_platform(
            ctx.symbol_tables,
            ctx.module_aliases,
            &spec.name,
            &search,
            spec.span,
        ) {
            Ok(staged) => staged.retain(ctx.symbol_tables, Some(shared)),
            Err(_) => return false,
        }
    }
    true
}

/// Phases 5–8 of `try_cache_hit_load`: the session environment, the
/// scheduler publication under `claim`, the typecheck product, the cache-hit
/// record and the file_to_module mapping. Returns the published restore; a
/// refused module-path route in the restored declarations fails the module
/// and is returned.
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
fn publish_restored_module<'a>(
    ctx: &ModuleCompiler<'a>,
    claim: ModuleLoadClaim<'a>,
    dep: &ModuleFullPath,
    dep_file: &Path,
    restored: RestoredModule,
) -> Result<PublishedRestore<'a>, CranelispError> {
    let RestoredModule {
        symbols,
        source,
        declared_children,
    } = restored;

    // Establish the session-env companions (prelude-fallback bit + aliases) from
    // the just-installed table's structural fields (S102 CS-D3a, §6.2.2). The
    // cache-restore path populated none of them, so a `/mod {dep}` turn would
    // otherwise typecheck with no prelude fallback (`undefined variable: +`) and
    // no aliases — the /port D3 / FIXME 0487 env wall. A refusal ends the claim
    // through the scheduler's failure path, which wakes every waiter.
    if let Err(refusal) = crate::imports::install_module_session_env(
        ctx.symbol_tables,
        dep,
        ctx.module_aliases,
        ctx.prelude_fallback,
    ) {
        let refusal = source.text.located(refusal);
        claim.fail(CranelispError::ModuleError {
            message: format!(
                "restoring module '{dep}' from cache failed: {}",
                refusal.message()
            ),
            location: refusal.location().clone(),
        });
        return Err(refusal);
    }

    // 5. Publish: ready for declaration, and not terminal until the caller
    //    ends the restore after the walk. The returned restore owns that end
    //    and, for a restore with an object, the load's hold.
    let restore = claim.publish_restored(symbols, declared_children, Some(source.text));

    // 6. Create typecheck product with GOT table for cached module, and make
    //    `file_path` authoritative (S102 CS-D3a, §6.2.1): the restore is keyed
    //    by the source file it hashed, so `dep_file` is the module's real
    //    backing file. The rehydration chokepoint (`resolve_recheck_sexps`),
    //    `module_grain_reload`, and `regenerate_backing_file` all read this —
    //    a cache-restored module carries no introspection, so dependent
    //    recompilation reaches its stored bodies ONLY via this file authority.
    ensure_typecheck_product(ctx.typecheck_products, dep);
    if let Some(mut tp) = ctx.typecheck_products.get_mut(dep) {
        tp.file_path = Some(dep_file.to_path_buf());
    }

    // 7. Record cache hit with the record it validated under, and the
    //    file_to_module mapping.
    if let Some(shared) = ctx.shared_state {
        shared
            .cache
            .record_cache_hit(dep, source.source_hash, source.record);
        if let Ok(canonical) = dep_file.canonicalize() {
            shared
                .file_to_module
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .insert(canonical, dep.clone());
        }
    }
    Ok(restore)
}

/// Ensure one dependency of a cache-restored module is installed, by cache
/// hit or fresh-build registration (Decision 37 §3.2). Every walked edge
/// takes this step, the prelude's as any other.
///
/// - Session-installed modules (`primitives`, `macros`, `platform.*`) and
///   already-installed modules are satisfied.
/// - A module without a file, such as an absent prelude, is skipped; the
///   regular handler reports a missing one.
/// - A dotted dependency establishes its ancestors first, as the load drive
///   does (`design/int/s127-module-load-drive.md` §2.2).
/// - A cache miss registers the module with the scheduler without blocking:
///   restore runs inside the outer module's form processing, which cannot
///   also drive a fresh build.
/// - A dependency left without a table is claimed by another load inside its
///   claimant section, or has failed. The walk waits for that claim to end
///   and then requires the table, so `restored`'s object is never relocated
///   against a missing one (`design/int/int.md` §7.1, *The walk waits for a
///   claimed table*).
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
fn register_cached_dependency(
    ctx: &mut ModuleCompiler,
    restored: &ModuleFullPath,
    dependency: &ModuleFullPath,
) -> Result<(), CranelispError> {
    if is_compiler_owned(dependency) || ctx.symbol_tables.contains_key(dependency) {
        return Ok(());
    }
    let Some(dep_file) =
        crate::pipeline::resolve_module_file(dependency, ctx.project_root, ctx.lib_dirs)
    else {
        return Ok(());
    };
    // A dotted dependency is a module only under declaring ancestors (row
    // SM-1 item 2), as for any other route to a table.
    super::dependency::establish_ancestors(
        ctx,
        restored,
        dependency,
        super::dependency::Asker::Reference,
        Span::SYNTHETIC,
    )?;
    match try_cache_hit_load(ctx, dependency, &dep_file)? {
        CacheRestore::Satisfied | CacheRestore::InFlight => {}
        CacheRestore::Miss(claim) => register_fresh_without_wait(ctx, dependency, &dep_file, claim),
    }
    if ctx.symbol_tables.contains_key(dependency) {
        return Ok(());
    }
    #[cfg(test)]
    hooks::walk_waits(dependency);
    ctx.scheduler.wait_load_claim_ended(dependency);
    require_walked_table(ctx, restored, dependency)
}

/// After a walked edge's claim has ended: its table exists, or the walk fails
/// with the dependency's cause.
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
fn require_walked_table(
    ctx: &ModuleCompiler,
    restored: &ModuleFullPath,
    dependency: &ModuleFullPath,
) -> Result<(), CranelispError> {
    ctx.scheduler
        .refuse_failed_dependency(restored, dependency, Span::SYNTHETIC)?;
    if ctx.symbol_tables.contains_key(dependency) {
        return Ok(());
    }
    Err(CranelispError::ModuleError {
        message: format!(
            "module '{dependency}', which the cached object of '{restored}' links against, \
             has no table after its load claim ended"
        ),
        location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
    })
}

/// Load `dependency` fresh without waiting on it: a restore runs inside the
/// outer module's form processing, which cannot also drive a fresh build. A
/// read or parse failure is left for the regular handler to surface when it
/// reaches the dependency.
fn register_fresh_without_wait<'a>(
    ctx: &mut ModuleCompiler<'a>,
    dependency: &ModuleFullPath,
    dep_file: &Path,
    claim: Option<ModuleLoadClaim<'a>>,
) {
    let dep_file_ref = dep_file.to_path_buf();
    let dep_for_err = dependency.clone();
    // `register_dep` has already recorded a failure as the dependency's own.
    let _ = load_fresh(ctx, None, dependency, dep_file, claim, |e| {
        CranelispError::ModuleError {
            message: format!(
                "failed to read transitive dep '{}' from '{}': {}",
                dep_for_err,
                dep_file_ref.display(),
                e
            ),
            location: ErrorLocation::from_span_file(Span::SYNTHETIC, Some(dep_file_ref.clone())),
        }
    });
}

/// Enrol every child declared by a cache-restored parent. Metadata restoration
/// is synchronous when the child also hits cache; a cache miss is registered
/// for the ordinary priority-worker path. Unlike imports, visibility is
/// irrelevant: `(mod- child)` still belongs to the parent's module graph.
fn register_cached_submodules(
    ctx: &mut ModuleCompiler,
    parent: &ModuleFullPath,
    declarations: &[ModDecl],
) -> Result<(), CranelispError> {
    for decl in declarations {
        // The restored parent waits on every child from its restore's end, not
        // per enrolment, because it has no cluster to retry.
        let child = crate::imports::declared_child_path(parent, decl.name.as_ref());
        super::dependency::drive_load(
            ctx,
            parent,
            &child,
            super::dependency::Asker::RestoredChild,
            decl.span,
        )?;
    }
    Ok(())
}

/// Interleaving points a module test holds a load at
/// (`design/int/int.md` §7.1, *One claim per load*, Evidence).
#[cfg(test)]
pub(super) mod hooks {
    use crate::worker::ModuleCompiler;
    use cranelisp_types::ModuleFullPath;
    use std::cell::RefCell;
    use std::collections::BTreeSet;
    use std::sync::Mutex;

    type BeforeInstall = Box<dyn FnOnce(&mut ModuleCompiler<'_>, &ModuleFullPath)>;
    type Claimed = Box<dyn FnOnce(&ModuleCompiler<'_>, &ModuleFullPath)>;
    type WalkWaits = Box<dyn FnOnce(&ModuleFullPath)>;
    type TableVisible = Box<dyn FnMut(&ModuleCompiler<'_>, &ModuleFullPath) + Send>;
    type LoadReleased =
        Box<dyn FnMut(&ModuleCompiler<'_>, &ModuleFullPath, &BTreeSet<ModuleFullPath>)>;

    thread_local! {
        /// Run once on the restoring thread when a restore has passed every
        /// cache gate and has neither claimed the module nor installed a table.
        pub(crate) static BEFORE_INSTALL: RefCell<Option<BeforeInstall>> =
            const { RefCell::new(None) };

        /// Run once on a restorer after its won claim and before its platform
        /// re-resolution: the module is claimed and has no table.
        pub(crate) static CLAIMED: RefCell<Option<Claimed>> = const { RefCell::new(None) };

        /// Run once on a walker as it begins to wait for a claimed
        /// dependency's table.
        pub(crate) static WALK_WAITS: RefCell<Option<WalkWaits>> = const { RefCell::new(None) };

        /// Run on a restorer each time a restore's object-load hold
        /// releases, with the restored module's reference edges.
        pub(crate) static LOAD_RELEASED: RefCell<Option<LoadReleased>> =
            const { RefCell::new(None) };
    }

    /// Run on whichever thread loads a module, each time a load's table for it
    /// has just become visible in the session tables.
    pub(crate) static TABLE_VISIBLE: Mutex<Option<TableVisible>> = Mutex::new(None);

    pub(crate) fn before_install(ctx: &mut ModuleCompiler<'_>, dep: &ModuleFullPath) {
        if let Some(action) = BEFORE_INSTALL.with(|hook| hook.borrow_mut().take()) {
            action(ctx, dep);
        }
    }

    pub(crate) fn claimed(ctx: &ModuleCompiler<'_>, dep: &ModuleFullPath) {
        if let Some(action) = CLAIMED.with(|hook| hook.borrow_mut().take()) {
            action(ctx, dep);
        }
    }

    pub(crate) fn walk_waits(dependency: &ModuleFullPath) {
        if let Some(action) = WALK_WAITS.with(|hook| hook.borrow_mut().take()) {
            action(dependency);
        }
    }

    pub(crate) fn load_released(
        ctx: &ModuleCompiler<'_>,
        dep: &ModuleFullPath,
        edges: &BTreeSet<ModuleFullPath>,
    ) {
        LOAD_RELEASED.with(|hook| {
            if let Some(action) = hook.borrow_mut().as_mut() {
                action(ctx, dep, edges);
            }
        });
    }

    pub(crate) fn table_visible(ctx: &ModuleCompiler<'_>, dep: &ModuleFullPath) {
        let mut hook = TABLE_VISIBLE.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(action) = hook.as_mut() {
            action(ctx, dep);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::hooks::{BEFORE_INSTALL, CLAIMED, LOAD_RELEASED, TABLE_VISIBLE, WALK_WAITS};
    use super::{CacheRestore, try_cache_hit_load};
    use crate::eval::DependencyReadiness;
    use crate::scheduler::CachedLoadAnswer;
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    use crate::worker::ModuleCompiler;
    use cranelisp_types::{CodegenBehaviour, ModuleFullPath};
    use std::collections::BTreeSet;
    use std::path::Path;
    use std::sync::mpsc;
    use std::sync::{Arc, Mutex};

    /// What the table-visible hook saw of `module` each time a load made its
    /// table visible.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    struct VisibleTable {
        registered: bool,
        ready_for_declaration: bool,
        slab_base: usize,
    }

    /// Record every table-visible point for `module` until the guard drops.
    struct TableVisibleRecorder {
        seen: Arc<Mutex<Vec<VisibleTable>>>,
    }

    impl TableVisibleRecorder {
        fn install(module: &ModuleFullPath) -> Self {
            let seen = Arc::new(Mutex::new(Vec::new()));
            let sink = Arc::clone(&seen);
            let watched = module.clone();
            *TABLE_VISIBLE.lock().unwrap_or_else(|e| e.into_inner()) =
                Some(Box::new(move |ctx, dep| {
                    if *dep != watched {
                        return;
                    }
                    let slab_base = ctx
                        .symbol_tables
                        .get(dep)
                        .map_or(0, |table| table.got.base_ptr() as usize);
                    sink.lock().unwrap().push(VisibleTable {
                        registered: ctx.scheduler.is_registered(dep),
                        ready_for_declaration: ctx.scheduler.is_ready_for_declaration(dep),
                        slab_base,
                    });
                }));
            Self { seen }
        }

        fn seen(&self) -> Vec<VisibleTable> {
            self.seen.lock().unwrap().clone()
        }
    }

    impl Drop for TableVisibleRecorder {
        fn drop(&mut self) {
            *TABLE_VISIBLE.lock().unwrap_or_else(|e| e.into_inner()) = None;
        }
    }

    /// A restore's outcome, without the claim a miss may carry.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Outcome {
        Satisfied,
        InFlight,
        Miss,
    }

    fn outcome(restore: CacheRestore<'_>) -> Outcome {
        match restore {
            CacheRestore::Satisfied => Outcome::Satisfied,
            CacheRestore::InFlight => Outcome::InFlight,
            CacheRestore::Miss(_) => Outcome::Miss,
        }
    }

    fn slab_base(s: &CompilerSession, module: &ModuleFullPath) -> usize {
        s.shared.symbol_tables.get(module).unwrap().got.base_ptr() as usize
    }

    /// The word in the standing table's GOT slot of every restored callable.
    fn restored_slot_words(s: &CompilerSession, module: &ModuleFullPath) -> Vec<(String, usize)> {
        let table = s.shared.symbol_tables.get(module).unwrap();
        table
            .all_symbols()
            .filter_map(|(name, binding)| {
                let slot = binding.callable_got_slot()?;
                Some((name.to_string(), table.got.load_slot(slot) as usize))
            })
            .collect()
    }

    /// The eval thread's drive of `module` and its declaration wait.
    fn drive_and_wait(s: &CompilerSession, module: &ModuleFullPath) {
        let user = ModuleFullPath::from("user");
        s.with_eval_compiler(&user, |ctx| {
            crate::process_form::drive_module_dep(
                ctx,
                &user,
                module,
                cranelisp_types::Span::SYNTHETIC,
            )
        })
        .expect("the eval drive of the module succeeds");
        s.register_dep_for_eval(module, &BTreeSet::new(), DependencyReadiness::Declaration)
            .map_err(|failed| failed.error)
            .expect("the declaration wait succeeds");
    }

    fn session(root: &Path) -> CompilerSession {
        let settings = SessionSettings {
            no_color: true,
            no_cache: false,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 1,
            run_mode: RunMode::Repl,
        };
        let mut s = CompilerSession::new(settings, root.to_path_buf(), "user").unwrap();
        s.set_lib_dirs(Vec::new());
        s
    }

    /// A project whose cache holds a valid entry for `P`. With `ghost`, `P`'s
    /// stored table also declares a child `P.ghost` that has no file: the
    /// entry still validates, since neither `P`'s source nor its slot layout
    /// changed, and the restore walk fails to enrol the child.
    fn cached_project(ghost: bool) -> tempfile::TempDir {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("P.cl"), "(defn x [] 1)\n").unwrap();
        let mut warm = session(root.path());
        warm.eval("(import [P [x]])").unwrap();
        warm.wait_object_complete().unwrap();
        warm.shutdown();
        if ghost {
            let meta = root.path().join(".cranelisp-cache/P.meta.json");
            let stored = std::fs::read_to_string(&meta).unwrap();
            let declared = stored.replacen(
                "\"submodules\": []",
                r#""submodules": [{"name": "ghost", "visibility": "Public", "inline_body": null, "span": {"start": 0, "end": 0}}]"#,
                1,
            );
            assert_ne!(declared, stored, "precondition: the stored table is edited");
            std::fs::write(&meta, declared).unwrap();
        }
        root
    }

    // spec: design/int/int.md §6.11 A restored parent, failure paths ("a
    // failed walk fails the parent") — the restore passes its walk's failure
    // to the scheduler, which fails the module with the walk's cause; the twin
    // whose walk succeeds is complete when the restore returns.
    #[test]
    fn a_failed_restore_walk_fails_the_restored_module() {
        let module = ModuleFullPath::from("P");
        let user = ModuleFullPath::from("user");
        for ghost in [true, false] {
            let root = cached_project(ghost);
            let mut s = session(root.path());
            let file = root.path().join("P.cl");
            let restored = s.with_eval_compiler(&user, |ctx| {
                try_cache_hit_load(ctx, &module, &file).map(outcome)
            });
            assert!(
                s.shared.scheduler.is_cached_module(&module),
                "ghost={ghost}: precondition: `P` is restored from the cache"
            );
            if ghost {
                let error = restored.expect_err("the walk's failure is returned");
                assert!(
                    error.to_string().contains("submodule 'P.ghost' not found"),
                    "{error}"
                );
                assert!(
                    s.shared.scheduler.is_failed(&module),
                    "the restore fails `P`"
                );
                assert!(!s.shared.scheduler.is_typechecked(&module));
            } else {
                assert_eq!(restored.unwrap(), Outcome::Satisfied);
                assert!(
                    s.shared.scheduler.is_typechecked(&module),
                    "`P` is complete"
                );
            }
            s.shutdown();
        }
    }

    // spec: design/int/int.md §7.1 One claim per load, Evidence row 1 — a
    // second restore of the same module, run where the first has passed every
    // cache gate, leaves the first one's table standing: exactly one restore
    // installs a table and registers the module, and that table's slots are
    // filled once the cached loads settle.
    #[test]
    fn a_second_restorer_neither_replaces_nor_registers_the_module() {
        let module = ModuleFullPath::from("P");
        let user = ModuleFullPath::from("user");
        let root = cached_project(false);
        let mut s = session(root.path());
        let file = root.path().join("P.cl");
        let recorder = TableVisibleRecorder::install(&module);

        let base_after_second = Arc::new(Mutex::new(None));
        let sink = Arc::clone(&base_after_second);
        let second_file = file.clone();
        BEFORE_INSTALL.with(|hook| {
            *hook.borrow_mut() = Some(Box::new(move |ctx, dep| {
                let second = try_cache_hit_load(ctx, dep, &second_file).map(outcome);
                assert_eq!(
                    second.unwrap(),
                    Outcome::Satisfied,
                    "the second restore restores"
                );
                *sink.lock().unwrap() = ctx
                    .symbol_tables
                    .get(dep)
                    .map(|table| table.got.base_ptr() as usize);
            }));
        });
        let first = s.with_eval_compiler(&user, |ctx| {
            try_cache_hit_load(ctx, &module, &file).map(outcome)
        });
        assert!(
            BEFORE_INSTALL.with(|hook| hook.borrow().is_none()),
            "precondition: the second restore ran"
        );
        assert_eq!(
            first.expect("the first restore succeeds"),
            Outcome::InFlight,
            "the first restore yields to the claim the second one won"
        );

        let standing = slab_base(&s, &module);
        assert_eq!(
            *base_after_second.lock().unwrap(),
            Some(standing),
            "the table standing after the second restore is the one that stands at the end"
        );
        let installs = recorder.seen();
        assert_eq!(
            installs.len(),
            1,
            "exactly one restore installs a table for the module: {installs:?}"
        );
        assert!(installs[0].registered, "{installs:?}");

        s.shared
            .scheduler
            .wait_execution_ready()
            .expect("every load in flight settles");
        let words = restored_slot_words(&s, &module);
        assert!(
            !words.is_empty(),
            "precondition: `P` has a restored callable"
        );
        assert!(
            words.iter().all(|(_, word)| *word != 0),
            "every restored callable's slot is filled in the standing table: {words:?}"
        );
        drop(recorder);
        s.shutdown();
    }

    // spec: design/int/int.md §7.1 One claim per load, Evidence row 2 — once a
    // restore's table is visible the module is registered and not yet ready
    // for declaration, so no reader takes the table as satisfied; after the
    // restore returns, the eval drive and its declaration wait succeed.
    #[test]
    fn a_restored_table_is_never_visible_for_an_unregistered_module() {
        let module = ModuleFullPath::from("P");
        let user = ModuleFullPath::from("user");
        let root = cached_project(false);
        let mut s = session(root.path());
        let file = root.path().join("P.cl");
        let recorder = TableVisibleRecorder::install(&module);

        let restored = s.with_eval_compiler(&user, |ctx| {
            try_cache_hit_load(ctx, &module, &file).map(outcome)
        });
        assert_eq!(restored.expect("the restore succeeds"), Outcome::Satisfied);
        let seen = recorder.seen();
        assert_eq!(
            seen.len(),
            1,
            "precondition: the restore installed: {seen:?}"
        );
        assert!(
            seen[0].registered && !seen[0].ready_for_declaration,
            "the visible table belongs to a registered, unpublished module: {seen:?}"
        );
        drop(recorder);

        drive_and_wait(&s, &module);
        s.shutdown();
    }

    // spec: design/int/int.md §7.1 One claim per load, Evidence row 3 — the
    // fresh window: a declared child built from source has no table before it
    // is registered, and its drive and declaration wait succeed.
    #[test]
    fn a_fresh_child_table_is_never_visible_for_an_unregistered_module() {
        let parent = ModuleFullPath::from("P");
        let child = ModuleFullPath::from("P.c");
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("P.cl"), "(mod c)\n(defn x [] 1)\n").unwrap();
        std::fs::create_dir(root.path().join("P")).unwrap();
        std::fs::write(root.path().join("P/c.cl"), "(defn y [] 2)\n").unwrap();
        let mut s = session(root.path());
        let recorder = TableVisibleRecorder::install(&child);

        s.eval("(import [P [x]])")
            .expect("the import loads `P` and its child");
        s.shared
            .scheduler
            .wait_module_inmem_complete_blocking(&parent)
            .expect("`P` completes");
        let seen = recorder.seen();
        assert!(!seen.is_empty(), "precondition: the child was loaded fresh");
        assert!(
            seen.iter()
                .all(|visible| visible.registered && !visible.ready_for_declaration),
            "the child's table is visible only for a registered, unpublished module: {seen:?}"
        );
        drop(recorder);

        drive_and_wait(&s, &child);
        s.shutdown();
    }

    // spec: design/int/int.md §7.1 One claim per load, Evidence row 4 — the
    // control for rows 1 and 2: with both hooks idle one restore installs one
    // table, its load fills every restored slot, and the drive and wait
    // succeed.
    #[test]
    fn a_single_restore_installs_one_table_and_fills_its_slots() {
        let module = ModuleFullPath::from("P");
        let user = ModuleFullPath::from("user");
        let root = cached_project(false);
        let mut s = session(root.path());
        let file = root.path().join("P.cl");

        let restored = s.with_eval_compiler(&user, |ctx| {
            try_cache_hit_load(ctx, &module, &file).map(outcome)
        });
        assert_eq!(restored.expect("the restore succeeds"), Outcome::Satisfied);
        let installed = slab_base(&s, &module);
        assert!(s.shared.scheduler.is_cached_module(&module));

        s.shared
            .scheduler
            .wait_execution_ready()
            .expect("every load in flight settles");
        assert_eq!(slab_base(&s, &module), installed, "the table stands");
        let words = restored_slot_words(&s, &module);
        assert!(
            !words.is_empty(),
            "precondition: `P` has a restored callable"
        );
        assert!(words.iter().all(|(_, word)| *word != 0), "{words:?}");

        drive_and_wait(&s, &module);
        s.shutdown();
    }

    // ── Review findings (`design/int/int.md` §7.1, Evidence for the review
    // findings, rows 5 to 8). ─────────────────────────────────────────────

    /// A second compiler over `ctx`'s session, for another thread.
    fn sibling<'a>(ctx: &ModuleCompiler<'a>, module: &ModuleFullPath) -> ModuleCompiler<'a> {
        ModuleCompiler {
            symbol_tables: ctx.symbol_tables,
            next_type_id: ctx.next_type_id,
            module_aliases: ctx.module_aliases,
            prelude_fallback: ctx.prelude_fallback,
            check_state: cranelisp_typecheck::CheckState::new(module.clone()),
            current_module: module.clone(),
            scheduler: ctx.scheduler,
            typecheck_products: ctx.typecheck_products,
            introspection: ctx.introspection,
            lib_dirs: ctx.lib_dirs,
            platform_dirs: ctx.platform_dirs,
            project_root: ctx.project_root,
            shared_state: ctx.shared_state,
            eval_driven: true,
            registration: None,
        }
    }

    /// A project whose cache holds valid entries for `a`, `b` and `c`, where
    /// `a`'s object references `b` and `c`.
    fn cached_abc_project() -> tempfile::TempDir {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("b.cl"), "(defn g [] 2)\n").unwrap();
        std::fs::write(root.path().join("c.cl"), "(defn h [] 3)\n").unwrap();
        std::fs::write(
            root.path().join("a.cl"),
            "(import [b [g]])\n(import [c [h]])\n(defn f [] (g))\n(defn k [] (h))\n",
        )
        .unwrap();
        let mut warm = session(root.path());
        warm.eval("(import [a [f k]])").unwrap();
        warm.wait_object_complete().unwrap();
        warm.shutdown();
        root
    }

    /// What *load released* saw on `a`'s restorer.
    #[derive(Debug, Clone, PartialEq, Eq)]
    struct ReleasedLoad {
        tables: Vec<(String, bool)>,
        restored_failed: bool,
    }

    fn record_load_released() -> Arc<Mutex<Option<ReleasedLoad>>> {
        let record = Arc::new(Mutex::new(None));
        let sink = Arc::clone(&record);
        LOAD_RELEASED.with(|hook| {
            *hook.borrow_mut() = Some(Box::new(move |ctx, dep, edges| {
                if dep.as_ref() != "a" {
                    return;
                }
                *sink.lock().unwrap() = Some(ReleasedLoad {
                    tables: edges
                        .iter()
                        .map(|edge| (edge.to_string(), ctx.symbol_tables.contains_key(edge)))
                        .collect(),
                    restored_failed: ctx.scheduler.is_failed(dep),
                });
            }));
        });
        record
    }

    fn table_of(record: &ReleasedLoad, module: &str) -> bool {
        record
            .tables
            .iter()
            .find(|(edge, _)| edge == module)
            .unwrap_or_else(|| panic!("precondition: `a` references `{module}`: {record:?}"))
            .1
    }

    /// What became of thread Y's restore of `b`, parked in *claimed* until
    /// signal S.
    enum ClaimantEnd {
        Completes,
        Panics,
    }

    /// The bound on every wait of rows 5 and 6 on the parked claimant Y: a
    /// regression fails the row rather than hangs it. It does not order the
    /// interleaving.
    const CLAIMANT_BOUND: std::time::Duration = std::time::Duration::from_secs(60);

    /// Releases Y with S on every exit of X, failing ones included, before
    /// the scope joins Y. On an unwind it also shuts the scheduler down, so
    /// no scheduler wait Y reaches after its release can hold the join.
    struct ReleasedClaimant {
        signal: mpsc::Sender<()>,
        shared: Arc<crate::session_v4::SharedState>,
    }

    impl Drop for ReleasedClaimant {
        fn drop(&mut self) {
            let _ = self.signal.send(());
            if std::thread::panicking() {
                self.shared.scheduler.shutdown();
            }
        }
    }

    /// Thread Y restores `b` and parks in *claimed* until S; X (this thread)
    /// restores `a`, whose *walk waits* sends S. Every wait is bounded by
    /// `CLAIMANT_BOUND`, and a `ReleasedClaimant` releases Y on every exit of
    /// X before the scope joins it.
    fn restore_a_beside_a_claimed_b(
        s: &CompilerSession,
        root: &Path,
        claimant: ClaimantEnd,
    ) -> Result<Outcome, cranelisp_types::CranelispError> {
        let (a, b) = (ModuleFullPath::from("a"), ModuleFullPath::from("b"));
        let user = ModuleFullPath::from("user");
        let (a_file, b_file) = (root.join("a.cl"), root.join("b.cl"));
        let shared = Arc::clone(&s.shared);
        s.with_eval_compiler(&user, |ctx| {
            let mut y_ctx = sibling(ctx, &user);
            let (claimed_tx, claimed_rx) = mpsc::channel::<()>();
            let (signal_tx, signal_rx) = mpsc::channel::<()>();
            let unreleased = Arc::new(std::sync::atomic::AtomicBool::new(false));
            let y_unreleased = Arc::clone(&unreleased);
            let y_module = b.clone();
            std::thread::scope(|scope| {
                let release = ReleasedClaimant {
                    signal: signal_tx,
                    shared,
                };
                let y = scope.spawn(move || {
                    let b = y_module;
                    let panics = matches!(claimant, ClaimantEnd::Panics);
                    CLAIMED.with(|hook| {
                        *hook.borrow_mut() = Some(Box::new(move |_, _| {
                            let _ = claimed_tx.send(());
                            if signal_rx.recv_timeout(CLAIMANT_BOUND).is_err() {
                                y_unreleased.store(true, std::sync::atomic::Ordering::SeqCst);
                            }
                            if panics {
                                panic!("planted: the claimant of `b` fails in its section");
                            }
                        }));
                    });
                    let restored = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                        try_cache_hit_load(&mut y_ctx, &b, &b_file).map(outcome)
                    }));
                    assert_eq!(
                        restored.is_err(),
                        panics,
                        "Y's restore of `b` ends as planted"
                    );
                });
                claimed_rx
                    .recv_timeout(CLAIMANT_BOUND)
                    .expect("precondition: Y claims `b` before X restores `a`");
                assert!(
                    !ctx.symbol_tables.contains_key(&b),
                    "precondition: `b` has no table"
                );
                let walk_signal = release.signal.clone();
                WALK_WAITS.with(|hook| {
                    *hook.borrow_mut() = Some(Box::new(move |_| {
                        let _ = walk_signal.send(());
                    }));
                });
                let restored = try_cache_hit_load(ctx, &a, &a_file).map(outcome);
                drop(release);
                let joined = y.join();
                WALK_WAITS.with(|hook| hook.borrow_mut().take());
                joined.expect("Y ends");
                assert!(
                    !unreleased.load(std::sync::atomic::Ordering::SeqCst),
                    "Y was released within the bound"
                );
                restored
            })
        })
    }

    // spec: design/int/int.md §7.1 One claim per load, Evidence row 5 — a
    // restore's walk waits for a claimed dependency's claim to end and then
    // requires its table, before the restored module's object load is
    // released; the load then fills every restored slot.
    #[test]
    fn a_restore_walk_waits_for_a_claimed_dependency_table() {
        let root = cached_abc_project();
        let s = session(root.path());
        let a = ModuleFullPath::from("a");
        let released = record_load_released();

        let restored = restore_a_beside_a_claimed_b(&s, root.path(), ClaimantEnd::Completes);
        assert_eq!(
            restored.expect("the restore of `a` succeeds"),
            Outcome::Satisfied
        );
        let record = released
            .lock()
            .unwrap()
            .clone()
            .expect("precondition: `a`'s object load was held and released");
        assert!(
            table_of(&record, "b"),
            "`b`'s table exists when `a`'s load is released: {record:?}"
        );
        assert!(table_of(&record, "c"), "{record:?}");
        assert!(!record.restored_failed, "{record:?}");

        s.shared
            .scheduler
            .wait_execution_ready()
            .expect("every load in flight settles");
        let words = restored_slot_words(&s, &a);
        assert!(
            !words.is_empty(),
            "precondition: `a` has a restored callable"
        );
        assert!(
            words.iter().all(|(_, word)| *word != 0),
            "every restored callable of `a` has its slot filled: {words:?}"
        );
        s.shared.scheduler.shutdown();
    }

    // spec: design/int/int.md §7.1 One claim per load, Evidence row 6 — a
    // claimed dependency whose claimant fails fails the walk with its cause:
    // the restored module fails before its load is released, and its load is
    // never claimable. Row 5 is the negative leg.
    #[test]
    fn a_failed_claimant_fails_the_restore_walk() {
        let root = cached_abc_project();
        let s = session(root.path());
        let a = ModuleFullPath::from("a");
        let released = record_load_released();

        let restored = restore_a_beside_a_claimed_b(&s, root.path(), ClaimantEnd::Panics);
        let error = restored.expect_err("the restore of `a` fails with `b`");
        assert!(error.to_string().contains("'b'"), "{error}");
        assert!(s.shared.scheduler.is_failed(&a), "`a` stands Failed");
        let record = released
            .lock()
            .unwrap()
            .clone()
            .expect("precondition: `a`'s object load was held and released");
        assert!(
            record.restored_failed,
            "`a` failed before its load released: {record:?}"
        );
        assert!(matches!(
            s.shared.scheduler.try_claim_cached_load(&a),
            CachedLoadAnswer::Refused(_)
        ));
        s.shared.scheduler.shutdown();
    }

    /// What a restore and a Pass-0 import of `b` answered on another thread.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    struct ImportProbe {
        restore: Outcome,
        blocked_on_b: bool,
        continued: bool,
        g_installed: bool,
    }

    /// From `ctx`'s session, on another thread: `try_cache_hit_load(b)`, then
    /// a Pass-0 `(import [b [g]])` for module `d`.
    fn probe_import_of_b(ctx: &ModuleCompiler<'_>, b_file: &Path) -> ImportProbe {
        let (b, d) = (ModuleFullPath::from("b"), ModuleFullPath::from("d"));
        let mut probe_ctx = sibling(ctx, &d);
        std::thread::scope(|scope| {
            scope
                .spawn(move || {
                    probe_ctx.symbol_tables.entry(d.clone()).or_insert_with(|| {
                        crate::code::SessionSymbolTable::new_with_params(d.clone())
                    });
                    let restore =
                        outcome(try_cache_hit_load(&mut probe_ctx, &b, b_file).unwrap());
                    let spec = cranelisp_types::ImportSpec {
                        module: cranelisp_types::ModuleReference::Path(b.clone()),
                        alias: None,
                        names: cranelisp_types::ImportNames::Specific(vec![
                            cranelisp_types::ImportEntry::Name {
                                source: "g".into(),
                                local: "g".into(),
                            },
                        ]),
                        span: cranelisp_types::Span::SYNTHETIC,
                    };
                    let declared = crate::imports::SpecResolver::of(std::iter::empty(), &[], &[]);
                    let action = super::super::dependency::handle_import(
                        &mut probe_ctx,
                        &d,
                        vec![spec],
                        &declared,
                    )
                    .expect("the import does not fail");
                    use super::super::dependency::BlockAction;
                    ImportProbe {
                        restore,
                        blocked_on_b: matches!(&action, BlockAction::Block { dep_module } if *dep_module == b),
                        continued: matches!(action, BlockAction::Continue),
                        g_installed: probe_ctx
                            .symbol_tables
                            .get(&d)
                            .is_some_and(|table| !table.name_candidates(&"g".into()).is_empty()),
                    }
                })
                .join()
                .expect("the probe ends")
        })
    }

    // spec: design/int/int.md §7.1 One claim per load, Evidence row 7 —
    // *satisfied* means published: a restore asked for a module whose table
    // exists before its publication answers in flight, and an import of it
    // blocks; once it publishes, the same calls answer satisfied and install
    // the name, and an untracked module is satisfied at once.
    #[test]
    fn an_unpublished_table_answers_in_flight() {
        let (b, user) = (ModuleFullPath::from("b"), ModuleFullPath::from("user"));
        let root = tempfile::tempdir().unwrap();
        let b_file = root.path().join("b.cl");
        std::fs::write(&b_file, "(defn g [] 2)\n").unwrap();
        let s = session(root.path());

        let seen = Arc::new(Mutex::new(None));
        let sink = Arc::clone(&seen);
        let hook_file = b_file.clone();
        let watched = b.clone();
        *TABLE_VISIBLE.lock().unwrap_or_else(|e| e.into_inner()) =
            Some(Box::new(move |ctx, dep| {
                if *dep == watched && sink.lock().unwrap().is_none() {
                    *sink.lock().unwrap() = Some(probe_import_of_b(ctx, &hook_file));
                }
            }));
        s.with_eval_compiler(&user, |ctx| {
            super::load_fresh(ctx, None, &b, &b_file, None, |e| {
                cranelisp_types::CranelispError::ModuleError {
                    message: e.to_string(),
                    location: cranelisp_types::ErrorLocation::unknown(),
                }
            })
        })
        .expect("the fresh load of `b` registers");
        *TABLE_VISIBLE.lock().unwrap_or_else(|e| e.into_inner()) = None;
        let unpublished = seen
            .lock()
            .unwrap()
            .expect("precondition: the probe ran while `b`'s table was unpublished");
        assert_eq!(unpublished.restore, Outcome::InFlight, "{unpublished:?}");
        assert!(unpublished.blocked_on_b, "{unpublished:?}");

        s.shared
            .scheduler
            .wait_module_inmem_complete_blocking(&b)
            .expect("`b` completes");
        let published = s.with_eval_compiler(&user, |ctx| probe_import_of_b(ctx, &b_file));
        assert_eq!(published.restore, Outcome::Satisfied, "{published:?}");
        assert!(
            published.continued && published.g_installed,
            "{published:?}"
        );

        let primitives = ModuleFullPath::from("primitives");
        let untracked = s.with_eval_compiler(&user, |ctx| {
            try_cache_hit_load(ctx, &primitives, &b_file).map(outcome)
        });
        assert_eq!(untracked.unwrap(), Outcome::Satisfied);
        s.shared.scheduler.shutdown();
    }

    /// The answer of a claim request, without the claim.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Answered {
        Claimed,
        Loaded,
        Pending,
        NoCachedLoad,
        Refused,
    }

    /// The bound on every wait in row 8: a regression fails the row rather
    /// than hangs it. It does not order the interleaving.
    const ROW_8_BOUND: std::time::Duration = std::time::Duration::from_secs(60);

    /// Releases and joins row 8's waiter on every exit, failing ones
    /// included: shutdown answers a parked claim as refused, so the join
    /// is bounded.
    struct ReleasedWaiter {
        shared: Arc<crate::session_v4::SharedState>,
        waiter: Arc<Mutex<Option<std::thread::JoinHandle<()>>>>,
    }

    impl Drop for ReleasedWaiter {
        fn drop(&mut self) {
            self.shared.scheduler.shutdown();
            let waiter = self.waiter.lock().unwrap_or_else(|e| e.into_inner()).take();
            if let Some(waiter) = waiter {
                let _ = waiter.join();
            }
        }
    }

    // spec: design/int/int.md §7.1 One claim per load, Evidence row 8 — a
    // walk that unwinds fails its published restore through the scheduler's
    // failure path before the hold releases: the module stands Failed with
    // the restore-abandoned error, its load is refused, a waiter parked
    // before the unwind returns with the failure, and the inner restore that
    // panicked fails too. Row 4 is the negative leg. No wait is unbounded:
    // the waiter's answer is read under `ROW_8_BOUND` before any state is
    // read, and the state reads never wait.
    #[test]
    fn a_walk_that_unwinds_fails_its_restore() {
        let root = cached_abc_project();
        let s = session(root.path());
        let (a, c) = (ModuleFullPath::from("a"), ModuleFullPath::from("c"));
        let user = ModuleFullPath::from("user");
        let a_file = root.path().join("a.cl");

        let released = ReleasedWaiter {
            shared: Arc::clone(&s.shared),
            waiter: Arc::new(Mutex::new(None)),
        };
        let (answer_tx, answer_rx) = mpsc::channel();
        let parked = Arc::new(Mutex::new(None));
        let (shared, waiter_slot, parked_sink) = (
            Arc::clone(&s.shared),
            Arc::clone(&released.waiter),
            Arc::clone(&parked),
        );
        let (watched, waited) = (c.clone(), a.clone());
        *TABLE_VISIBLE.lock().unwrap_or_else(|e| e.into_inner()) =
            Some(Box::new(move |ctx, dep| {
                if *dep != watched {
                    return;
                }
                let (shared, waited, answer_tx) =
                    (Arc::clone(&shared), waited.clone(), answer_tx.clone());
                let waiter = std::thread::spawn(move || {
                    let answered = match shared.scheduler.claim_or_await_cached_load(&waited) {
                        CachedLoadAnswer::Claimed(_) => Answered::Claimed,
                        CachedLoadAnswer::Loaded => Answered::Loaded,
                        CachedLoadAnswer::Pending => Answered::Pending,
                        CachedLoadAnswer::NoCachedLoad => Answered::NoCachedLoad,
                        CachedLoadAnswer::Refused(_) => Answered::Refused,
                    };
                    let _ = answer_tx.send(answered);
                });
                *waiter_slot.lock().unwrap_or_else(|e| e.into_inner()) = Some(waiter);
                *parked_sink.lock().unwrap_or_else(|e| e.into_inner()) =
                    Some(ctx.scheduler.await_claim_waits_parked(1, ROW_8_BOUND));
                panic!("planted: the walk of `a` unwinds inside the restore of `c`");
            }));
        let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            s.with_eval_compiler(&user, |ctx| {
                let _ = try_cache_hit_load(ctx, &a, &a_file);
            })
        }));
        *TABLE_VISIBLE.lock().unwrap_or_else(|e| e.into_inner()) = None;
        assert!(unwound.is_err(), "precondition: the walk of `a` unwound");
        assert_eq!(
            *parked.lock().unwrap(),
            Some(true),
            "precondition: the waiter parked on `a` before the unwind"
        );

        let answered = answer_rx
            .recv_timeout(ROW_8_BOUND)
            .expect("the waiter parked on `a` wakes");
        assert_eq!(answered, Answered::Refused);
        let failure = s
            .shared
            .scheduler
            .module_failure(&a)
            .expect("`a` stands Failed");
        assert!(
            failure
                .to_string()
                .contains("restore of module 'a' was abandoned"),
            "{failure}"
        );
        assert!(matches!(
            s.shared.scheduler.try_claim_cached_load(&a),
            CachedLoadAnswer::Refused(_)
        ));
        assert!(s.shared.scheduler.is_failed(&c), "`c` stands Failed");
        drop(released);
    }

    /// A project whose cache holds a valid entry for the writer `w`, which
    /// implements the trait of its home `h` for its own type.
    fn cached_trait_writer_project() -> tempfile::TempDir {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(
            root.path().join("h.cl"),
            "(import [primitives [Int]])\n(deftrait Show (show [self] Int))\n",
        )
        .unwrap();
        std::fs::write(
            root.path().join("w.cl"),
            "(import [primitives [Int]])\n(import [h [Show]])\n(deftype W [:Int n])\n\
             (impl Show W (defn show [w] (match w [(W n) n])))\n",
        )
        .unwrap();
        let mut warm = session(root.path());
        warm.eval("(import [w [W]])").unwrap();
        warm.wait_object_complete().unwrap();
        warm.shutdown();
        root
    }

    /// From `ctx`'s session, on another thread: whether `w`'s cached writer
    /// records find their trait homes ready, so the writer may restore.
    fn writer_homes_prepared(ctx: &ModuleCompiler<'_>, w_file: &Path) -> bool {
        let (w, h) = (ModuleFullPath::from("w"), ModuleFullPath::from("h"));
        let mut probe_ctx = sibling(ctx, &w);
        std::thread::scope(|scope| {
            scope
                .spawn(move || {
                    let entry = super::cache_validity_check(&probe_ctx, &w, w_file)
                        .expect("precondition: `w`'s cache entry is valid");
                    let specs = super::extract_cached_specs(&w, &entry.cached);
                    assert!(
                        specs
                            .written_trait_impls
                            .iter()
                            .any(|record| record.trait_name.module == h),
                        "precondition: `w` writes an impl of a trait homed in `h`"
                    );
                    super::prepare_cached_trait_homes(
                        &mut probe_ctx,
                        &w,
                        &specs.written_trait_impls,
                    )
                    .expect("the records are well formed")
                })
                .join()
                .expect("the probe ends")
        })
    }

    // spec: design/int/int.md §7.1 One claim per load, *Satisfied means
    // published* — a cached writer whose foreign trait home has a table and
    // has not published misses, rather than enrolling its impls into the
    // home; once the home publishes, the same writer's homes are prepared.
    #[test]
    fn a_writer_with_an_unpublished_trait_home_misses() {
        let (h, user) = (ModuleFullPath::from("h"), ModuleFullPath::from("user"));
        let root = cached_trait_writer_project();
        let (h_file, w_file) = (root.path().join("h.cl"), root.path().join("w.cl"));
        let s = session(root.path());

        let seen = Arc::new(Mutex::new(None));
        let sink = Arc::clone(&seen);
        let hook_file = w_file.clone();
        let watched = h.clone();
        *TABLE_VISIBLE.lock().unwrap_or_else(|e| e.into_inner()) =
            Some(Box::new(move |ctx, dep| {
                if *dep == watched && sink.lock().unwrap().is_none() {
                    let unpublished = ctx.symbol_tables.contains_key(dep)
                        && !ctx.scheduler.is_ready_for_declaration(dep);
                    *sink.lock().unwrap() =
                        Some((unpublished, writer_homes_prepared(ctx, &hook_file)));
                }
            }));
        s.with_eval_compiler(&user, |ctx| {
            super::load_fresh(ctx, None, &h, &h_file, None, |e| {
                cranelisp_types::CranelispError::ModuleError {
                    message: e.to_string(),
                    location: cranelisp_types::ErrorLocation::unknown(),
                }
            })
        })
        .expect("the fresh load of `h` registers");
        *TABLE_VISIBLE.lock().unwrap_or_else(|e| e.into_inner()) = None;
        let (unpublished, prepared) = seen
            .lock()
            .unwrap()
            .expect("precondition: the probe ran while `h`'s table was visible");
        assert!(
            unpublished,
            "precondition: `h` has a table and has not published"
        );
        assert!(
            !prepared,
            "a writer whose trait home has not published misses"
        );

        s.shared
            .scheduler
            .wait_module_inmem_complete_blocking(&h)
            .expect("`h` completes");
        let published = s.with_eval_compiler(&user, |ctx| writer_homes_prepared(ctx, &w_file));
        assert!(published, "once `h` publishes, `w`'s homes are prepared");
        s.shared.scheduler.shutdown();
    }

    // design/int/s127-module-load-drive.md §2.1, §2.2 (row SM-1: every route
    // to a table takes the drive's step 5) — a cached writer whose foreign
    // trait home is the dotted `p.traits` restores that home only after its
    // ancestor `p` has a table declaring it. (A `p` that stops declaring the
    // child changes `w`'s cache closure, so `w` no longer validates.)
    #[test]
    fn a_cached_trait_home_takes_its_ancestors_first() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("p.cl"), "(mod traits)\n").unwrap();
        std::fs::create_dir(root.path().join("p")).unwrap();
        std::fs::write(
            root.path().join("p/traits.cl"),
            "(import [primitives [Int]])\n(deftrait Show (show [self] Int))\n",
        )
        .unwrap();
        std::fs::write(
            root.path().join("w.cl"),
            "(import [primitives [Int]])\n(import [p.traits [Show]])\n(deftype W [:Int n])\n\
             (impl Show W (defn show [w] (match w [(W n) n])))\n",
        )
        .unwrap();
        let mut warm = session(root.path());
        warm.eval("(import [w [W]])").unwrap();
        warm.wait_object_complete().unwrap();
        warm.shutdown();

        let (w, p, home) = (
            ModuleFullPath::from("w"),
            ModuleFullPath::from("p"),
            ModuleFullPath::from("p.traits"),
        );
        let w_file = root.path().join("w.cl");
        {
            let s = session(root.path());
            s.with_eval_compiler(&ModuleFullPath::from("user"), |ctx| {
                let entry = super::cache_validity_check(ctx, &w, &w_file)
                    .expect("precondition: `w`'s cache entry is valid");
                let specs = super::extract_cached_specs(&w, &entry.cached);
                let _ = super::prepare_cached_trait_homes(ctx, &w, &specs.written_trait_impls);
            });
            let _ = s.shared.scheduler.wait_no_load_in_flight();
            let home_table = s.shared.symbol_tables.contains_key(&home);
            let p_declares = s.shared.symbol_tables.get(&p).is_some_and(|table| {
                table
                    .submodules
                    .iter()
                    .any(|decl| decl.name.as_ref() == "traits")
            });
            assert!(home_table, "precondition: the writer's home was restored");
            assert!(p_declares, "`p.traits` has a table without a declaring `p`");
            s.shared.scheduler.shutdown();
        }
    }

    // design/int/s127-module-load-drive.md §2.1 (row SM-1) — a cached writer
    // whose trait home is its own declared child restores without loading
    // itself again through the home's ancestor step: `p` declares `traits`,
    // imports its trait and implements it, and a cold session's import of `p`
    // completes with both tables.
    #[test]
    fn a_writer_whose_trait_home_is_its_own_child_restores_once() {
        let root = tempfile::tempdir().unwrap();
        std::fs::create_dir(root.path().join("p")).unwrap();
        std::fs::write(
            root.path().join("p/traits.cl"),
            "(import [primitives [Int]])\n(deftrait Show (show [self] Int))\n",
        )
        .unwrap();
        std::fs::write(
            root.path().join("p.cl"),
            "(mod traits)\n(import [primitives [Int]])\n(import [p.traits [Show]])\n\
             (deftype P [:Int n])\n(impl Show P (defn show [x] (match x [(P n) n])))\n",
        )
        .unwrap();
        let mut warm = session(root.path());
        warm.eval("(import [p [P]])").unwrap();
        warm.wait_object_complete().unwrap();
        warm.shutdown();

        let mut cold = session(root.path());
        cold.eval("(import [p [P]])")
            .expect("the cold import completes");
        for module in ["p", "p.traits"] {
            assert!(
                cold.shared
                    .symbol_tables
                    .contains_key(&ModuleFullPath::from(module)),
                "{module} has a table"
            );
        }
        cold.shutdown();
    }
}
