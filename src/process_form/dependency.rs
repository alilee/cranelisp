//! Dependency-driving + structural-handler family (S87 §1.1 extraction from
//! `process_form.rs`).
//!
//! The gap-orchestration crossing point: every function here either (a) resolves
//! a structural decl (`import`/`export`/`mod`/prelude) into a scheduler
//! `register_module`/`block_for_typecheck` edge, or (b) is its file-IO support
//! (inline-mod write/splice). `register_dep` is the shared per-dep prologue;
//! `drive_module_dep` is the single FQ-autoload drive seam; `gap_target_module`
//! maps a `ResolutionGap` to the module to load. This is the SOLE crate-crossing
//! where a `ResolutionGap` becomes a scheduler call — kept as one cohesive module
//! (do not split block/notify/drive across files; S87 §5, `src/AGENTS.md
//! §Cluster-Atomic Orchestration`). `compile_macro_clause_*` stays a documented
//! single-impl-with-adapters elsewhere; this module owns the dep protocol.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use cranelisp_types::{
    CranelispError, ErrorLocation, ExportSpec, ImportSpec, ModuleFullPath, Sexp, Span, Symbol,
};

use crate::imports::{ModuleRoutes, SpecResolver, names_load};
use crate::source_text::{ReadSource, SourceText};
use crate::worker::{ModuleCompiler, ensure_typecheck_product};

use super::cache_restore::{CacheRestore, try_cache_hit_load};
use crate::scheduler::{LoadClaimAnswer, LoadRoute, MissingRequest, ModuleLoadClaim, RequestKind};

// ---------------------------------------------------------------------------
// BlockAction — import/mod handler result
// ---------------------------------------------------------------------------

/// Signals the structural-peel (Pass 0) whether to continue or that a
/// dependency was registered + blocked on.
///
/// S78: the `Block` arm no longer carries `dep_sexps` — the structural
/// handler has already parsed the dep and handed its sexps to
/// `scheduler.register_module(dep, sexps, true)` (the sexps ride the dep's
/// work packet, not a shared `module_sexps` map). The handler has also called
/// `block_for_typecheck`, recording the register-edge. The caller
/// (`process_cluster_once`) returns `ClusterOnce::Gap { dep }`.
pub(super) enum BlockAction {
    /// Continue processing the next form.
    Continue,
    /// A dependency was discovered, registered, and blocked on.
    Block { dep_module: ModuleFullPath },
}

// ---------------------------------------------------------------------------
// The load drive (`design/int/s127-module-load-drive.md` §1)
// ---------------------------------------------------------------------------

/// Who asks the load drive for a module. It fixes what "ready" means, the wait
/// the asker records and the noun the drive's diagnostics use (load drive
/// §1.2). The asker is a parameter of the one drive, never an early branch
/// whose arms repeat the load (Principle 11).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Asker {
    /// An `import`: ready for declaration; waits on the whole module.
    Import,
    /// An `export`: as `import`. A mount with names carries its alias, from
    /// the form's own spec, for the words of a missing file (§32, *The
    /// mount's words*).
    Export(Option<cranelisp_types::ModuleName>),
    /// A qualified reference's gap, `/mod` or a platform declaration: ready
    /// once loaded; waits on the module.
    Reference,
    /// `(mod name)` after its parent publishes: waits on the child's
    /// completion.
    DeclaredChild,
    /// A declared child of a cache-restored parent, which waits on every child
    /// at its restore's end: records no wait.
    RestoredChild,
}

impl Asker {
    fn noun(self) -> &'static str {
        match self {
            Asker::Import => "imported by",
            Asker::Export(_) => "re-exported by",
            Asker::Reference => "referenced by",
            Asker::DeclaredChild | Asker::RestoredChild => "declared by",
        }
    }
}

/// The drive's answer to its asker.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Drive {
    /// The named module is ready for the asker: the module asked for, or the
    /// module a path through an export mount names.
    Ready(ModuleFullPath),
    /// The asker waits on this module, then retries.
    Wait(ModuleFullPath),
}

/// Drive `dep` for `asker`, on behalf of `module` (load drive §1.1): refuse a
/// module standing failed with a table, answer a module already there, refuse
/// a file whose name no source module may have (spec §8.1.2), route a path that
/// names no file through its mount owner, establish the ancestors of a dotted
/// source module, then restore or load it and record the asker's wait. Every route that needs a module loaded calls this one sequence.
pub(crate) fn drive_load(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    asker: Asker,
    span: Span,
) -> Result<Drive, CranelispError> {
    refuse_failed_table(ctx, module, dep, span)?;
    if ctx.symbol_tables.contains_key(dep) {
        return asker_wait(ctx, module, dep, asker, span, LoadStart::Present);
    }
    if let Some(file) = crate::pipeline::refused_module_file(dep, ctx.project_root, ctx.lib_dirs) {
        return Err(CranelispError::ModuleError {
            message: crate::pipeline::refused_module_message(dep, &file),
            location: ErrorLocation::from_span_file(span, None),
        });
    }
    let Some(dep_file) = crate::pipeline::resolve_module_file(dep, ctx.project_root, ctx.lib_dirs)
    else {
        return drive_through_mount(ctx, module, dep, asker, span);
    };
    if let Some(ancestor) = ancestors_or_building(ctx, module, dep, asker.clone(), span)? {
        block_dep(ctx, module, &ancestor, span)?;
        return Ok(Drive::Wait(ancestor));
    }
    let start = load_without_wait(ctx, Some(module), dep, &dep_file, asker.clone(), span)?;
    asker_wait(ctx, module, dep, asker, span, start)
}

/// How steps 6 and 7 of the drive left a module.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum LoadStart {
    /// The module had a table, or the cache restored it.
    Present,
    /// A load from source started, here or by another claim.
    Started,
}

/// Steps 6 and 7 of the drive: record `dep`'s file for the watcher, then
/// restore it from the cache or load it from source under one claim. Waits on
/// nothing. A read or parse failure fails `dep` and refuses `loader` by it.
fn load_without_wait(
    ctx: &mut ModuleCompiler,
    loader: Option<&ModuleFullPath>,
    dep: &ModuleFullPath,
    dep_file: &Path,
    asker: Asker,
    span: Span,
) -> Result<LoadStart, CranelispError> {
    if let Some(shared) = ctx.shared_state
        && let Ok(canonical) = dep_file.canonicalize()
    {
        shared
            .file_to_module
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(canonical, dep.clone());
    }
    match try_cache_hit_load(ctx, dep, dep_file)? {
        CacheRestore::Satisfied => Ok(LoadStart::Present),
        CacheRestore::InFlight => Ok(LoadStart::Started),
        CacheRestore::Miss(claim) => {
            let asked_by = loader
                .map(|loader| format!(" ({} '{loader}')", asker.noun()))
                .unwrap_or_default();
            let read_error = |e: std::io::Error| CranelispError::ModuleError {
                message: format!(
                    "cannot read module '{dep}' from '{}'{asked_by}: {e}",
                    dep_file.display()
                ),
                location: ErrorLocation::from_span_file(span, Some(dep_file.to_path_buf())),
            };
            load_fresh(ctx, loader, dep, dep_file, claim, read_error)?;
            Ok(LoadStart::Started)
        }
    }
}

/// The drive's admission of `parent`'s declared child `child` from
/// `child_file` (steps 6 and 7), as a pool worker's pass of `parent` makes
/// it, for module tests of the rebuild's hold (`design/int/int.md` §7.1,
/// rule 5).
#[cfg(test)]
pub(crate) fn admit_declared_child(
    shared: &crate::session_v4::SharedState,
    parent: &ModuleFullPath,
    child: &ModuleFullPath,
    child_file: &Path,
) -> Result<(), CranelispError> {
    let lib_dirs: Vec<PathBuf> = shared
        .lib_dirs
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone();
    let platform_dirs: Vec<PathBuf> = shared
        .platform_dirs
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone();
    let mut ctx = ModuleCompiler {
        symbol_tables: &shared.symbol_tables,
        next_type_id: &shared.next_type_id,
        module_aliases: &shared.module_aliases,
        prelude_fallback: &shared.prelude_fallback,
        check_state: cranelisp_typecheck::CheckState::new(parent.clone()),
        current_module: parent.clone(),
        scheduler: &shared.scheduler,
        typecheck_products: &shared.typecheck_products,
        introspection: shared.introspection.as_ref(),
        lib_dirs: &lib_dirs,
        platform_dirs: &platform_dirs,
        project_root: &shared.project_root,
        shared_state: Some(shared),
        eval_driven: false,
        registration: None,
    };
    load_without_wait(
        &mut ctx,
        Some(parent),
        child,
        child_file,
        Asker::DeclaredChild,
        Span::SYNTHETIC,
    )
    .map(|_| ())
}

/// The eval path's drive of `dep` for a qualified reference in `module`, as
/// the prompt makes it, for module tests of the drive's answer.
#[cfg(test)]
pub(crate) fn drive_reference_for_eval(
    shared: &crate::session_v4::SharedState,
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
) -> Result<Drive, CranelispError> {
    let lib_dirs: Vec<PathBuf> = shared
        .lib_dirs
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone();
    let platform_dirs: Vec<PathBuf> = shared
        .platform_dirs
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone();
    let mut ctx = ModuleCompiler {
        symbol_tables: &shared.symbol_tables,
        next_type_id: &shared.next_type_id,
        module_aliases: &shared.module_aliases,
        prelude_fallback: &shared.prelude_fallback,
        check_state: cranelisp_typecheck::CheckState::new(module.clone()),
        current_module: module.clone(),
        scheduler: &shared.scheduler,
        typecheck_products: &shared.typecheck_products,
        introspection: shared.introspection.as_ref(),
        lib_dirs: &lib_dirs,
        platform_dirs: &platform_dirs,
        project_root: &shared.project_root,
        shared_state: Some(shared),
        eval_driven: true,
        registration: None,
    };
    drive_load(&mut ctx, module, dep, Asker::Reference, Span::SYNTHETIC)
}

/// Step 8 of the drive: the wait `asker` records on `dep`.
fn asker_wait(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    asker: Asker,
    span: Span,
    start: LoadStart,
) -> Result<Drive, CranelispError> {
    let present = start == LoadStart::Present;
    match asker {
        Asker::RestoredChild => Ok(Drive::Ready(dep.clone())),
        Asker::DeclaredChild if present => {
            match await_in_flight_child(ctx, module, dep.clone(), span)? {
                BlockAction::Continue => Ok(Drive::Ready(dep.clone())),
                BlockAction::Block { dep_module } => Ok(Drive::Wait(dep_module)),
            }
        }
        Asker::Import | Asker::Export(_) if present && fq_module_is_loaded(ctx, dep) => {
            Ok(Drive::Ready(dep.clone()))
        }
        Asker::Reference if present && fq_module_is_loaded(ctx, dep) => {
            // No later publication of `dep` would requeue a pool module, so
            // block and unblock it now. The eval path retries itself and never
            // blocks its module (Invariant SW).
            if !ctx.eval_driven {
                ctx.scheduler.block_for_typecheck_as(
                    ctx.registration,
                    module,
                    dep,
                    &Symbol::from("*"),
                    span,
                )?;
                ctx.scheduler.unblock_module_as(ctx.registration, module);
            }
            Ok(Drive::Ready(dep.clone()))
        }
        _ => {
            block_dep(ctx, module, dep, span)?;
            Ok(Drive::Wait(dep.clone()))
        }
    }
}

/// Step 4's mount route (spec §8.4.4; `design/int/int.md` §6.13): a path that
/// names no file is reached through the module that mounts it. When the mount
/// is installed, the path substitutes to its target, which the drive then
/// asks for. Otherwise the longest proper prefix with a file is loaded and
/// the asker retries. A declared child is never a mounted path.
fn drive_through_mount(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    asker: Asker,
    span: Span,
) -> Result<Drive, CranelispError> {
    let not_found = |ctx: &ModuleCompiler| module_not_found(ctx, module, dep, asker.clone(), span);
    if matches!(asker, Asker::DeclaredChild | Asker::RestoredChild) {
        return Err(not_found(ctx));
    }
    let substituted = match follow_mounts(ctx, dep) {
        MountWalk::Settled(Some(substituted)) => substituted,
        MountWalk::Settled(None) => return Err(not_found(ctx)),
        MountWalk::Cycle(cycle) => return Err(mount_cycle(module, dep, &cycle, span)),
        MountWalk::Unsettled(hops) => {
            return Err(mount_unsettled(module, dep, asker, &hops, span));
        }
    };
    if substituted != *dep {
        return drive_load(ctx, module, &substituted, asker, span);
    }
    let has_file = |path: &ModuleFullPath| {
        crate::pipeline::resolve_module_file(path, ctx.project_root, ctx.lib_dirs).is_some()
    };
    // A loaded owner, or none, refuses: each retry loads a module not loaded
    // before, so the retry terminates. The asker and its ancestors installed
    // their mounts before this reference, so an owner among them refuses too,
    // rather than waiting on itself as a cycle.
    let Some(owner) = owning_module_file(dep, &has_file)
        .filter(|owner| !ctx.symbol_tables.contains_key(owner) && !module.is_in_subtree_of(owner))
    else {
        return Err(not_found(ctx));
    };
    match drive_load(ctx, module, &owner, asker.clone(), span)? {
        Drive::Wait(waiting) => Ok(Drive::Wait(waiting)),
        Drive::Ready(_) => match follow_mounts(ctx, dep) {
            MountWalk::Settled(Some(through)) if through != *dep => {
                drive_load(ctx, module, &through, asker, span)
            }
            MountWalk::Settled(_) => Err(not_found(ctx)),
            MountWalk::Cycle(cycle) => Err(mount_cycle(module, dep, &cycle, span)),
            MountWalk::Unsettled(hops) => Err(mount_unsettled(module, dep, asker, &hops, span)),
        },
    }
}

/// Where a walk of a path through export mounts ends (spec §8.6.6).
#[derive(Debug, PartialEq, Eq)]
enum MountWalk {
    /// The path the drive takes: one present, or one no further mount
    /// changes. `None` when the path names no module (`super` in a top-level
    /// module).
    Settled(Option<ModuleFullPath>),
    /// A path recurred: the hops, ending at the repeat.
    Cycle(Vec<ModuleFullPath>),
    /// The walk took more hops than the chain-follow depth limit allows
    /// without settling or repeating: the hops walked.
    Unsettled(Vec<ModuleFullPath>),
}

/// Follow `dep` through export mounts, hop by hop, to the first path the
/// drive can take without coming back here: one present, or one no further
/// mount changes. The hops of the whole walk count against `limit`, as the
/// substitutions of one hop do (`design/int/s130-src-defects.md` §4.2): a
/// mount whose target extends its own path grows the path at every hop and
/// never repeats one.
fn walk_mounts(
    aliases: &cranelisp_types::ModuleAliases,
    dep: &ModuleFullPath,
    present: impl Fn(&ModuleFullPath) -> bool,
    limit: usize,
) -> MountWalk {
    let mut visited = vec![dep.clone()];
    loop {
        let current = visited.last().expect("the walk starts at `dep`");
        let Some(next) = through_mounts(aliases, current) else {
            return MountWalk::Settled(None);
        };
        if next == *current {
            return MountWalk::Settled(Some(next));
        }
        let recurs = visited.contains(&next);
        visited.push(next);
        if recurs {
            return MountWalk::Cycle(visited);
        }
        let next = visited.last().expect("just pushed");
        if present(next) {
            return MountWalk::Settled(Some(next.clone()));
        }
        if visited.len() > limit {
            return MountWalk::Unsettled(visited);
        }
    }
}

/// [`walk_mounts`] for the drive: present means a table or a file, and the
/// limit is the language's chain-follow depth limit.
fn follow_mounts(ctx: &ModuleCompiler, dep: &ModuleFullPath) -> MountWalk {
    walk_mounts(
        ctx.module_aliases,
        dep,
        |path| {
            ctx.symbol_tables.contains_key(path)
                || crate::pipeline::resolve_module_file(path, ctx.project_root, ctx.lib_dirs)
                    .is_some()
        },
        cranelisp_types::CHAIN_FOLLOW_DEPTH_LIMIT,
    )
}

/// The refusal of a path whose export mounts do not settle within the
/// chain-follow depth limit, located at the asking span.
fn mount_unsettled(
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    asker: Asker,
    hops: &[ModuleFullPath],
    span: Span,
) -> CranelispError {
    const SHOWN: usize = 3;
    let mut chain: Vec<&str> = hops.iter().take(SHOWN).map(|hop| hop.as_ref()).collect();
    if hops.len() > SHOWN {
        chain.push("…");
    }
    let noun = asker.noun();
    CranelispError::ModuleError {
        message: format!(
            "module '{dep}' not found ({noun} '{module}'): its export mounts do not settle \
             within {} steps: {} (spec §8.6.6)",
            cranelisp_types::CHAIN_FOLLOW_DEPTH_LIMIT,
            chain.join(" -> ")
        ),
        location: ErrorLocation::from_span_file(span, None),
    }
}

/// The refusal of a path whose export mounts lead back to a path already
/// followed, located at the asking span.
fn mount_cycle(
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    hops: &[ModuleFullPath],
    span: Span,
) -> CranelispError {
    let chain: Vec<&str> = hops.iter().map(|hop| hop.as_ref()).collect();
    CranelispError::ModuleError {
        message: format!(
            "module '{dep}' not found (referenced by '{module}'): its export mounts form a \
             cycle {} (spec §8.4.4)",
            chain.join(" -> ")
        ),
        location: ErrorLocation::from_span_file(span, None),
    }
}

/// The module `dep` names through other modules' export mounts alone. Every
/// asker passes a module already read through the referring module's own
/// aliases — a spec by [`SpecResolver`], a reference by typecheck's walk — so
/// the drive never reads it through them again: doing so would give one spec
/// two modules (int §6.9.7). The walk runs from the top level, where no
/// module's private alias is visible.
fn through_mounts(
    aliases: &cranelisp_types::ModuleAliases,
    dep: &ModuleFullPath,
) -> Option<ModuleFullPath> {
    cranelisp_types::substitute_module_alias(aliases, &ModuleFullPath::from(""), dep)
}

/// The path a reference at `span` of `module`'s text was written with, when
/// it leads through export mounts to `dep`: the user's words, not the
/// substitution's (§32 D on X1).
fn written_path(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    span: Span,
) -> Option<ModuleFullPath> {
    let text = ctx.scheduler.source_text(module)?;
    let written = text.as_str().get(span.start as usize..span.end as usize)?;
    let written = ModuleFullPath::from(written.rsplit_once('/')?.0);
    let leads = matches!(follow_mounts(ctx, &written), MountWalk::Settled(Some(to)) if to == *dep);
    (leads && written != *dep).then_some(written)
}

/// The refusal of a path the module search finds no file for, worded with the
/// asker's noun and located at the asking span.
fn module_not_found(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    asker: Asker,
    span: Span,
) -> CranelispError {
    // The search's answer is the asker's request (§32, *One source for
    // requests*).
    let kind = match &asker {
        Asker::Import => RequestKind::Import,
        Asker::Export(None) => RequestKind::Export,
        Asker::Export(Some(alias)) => RequestKind::Mount(alias.clone()),
        Asker::Reference => RequestKind::Reference,
        Asker::DeclaredChild | Asker::RestoredChild => {
            let name = dep.as_ref().rsplit('.').next().unwrap_or_default();
            RequestKind::Child(cranelisp_types::ModuleName::from(name))
        }
    };
    let request = MissingRequest {
        module: dep.clone(),
        kind,
    };
    ctx.scheduler
        .record_missing(ctx.registration, module, request);
    let message = match asker {
        Asker::DeclaredChild | Asker::RestoredChild => format!(
            "submodule '{dep}' not found (declared by '{module}'): expected at '{}'",
            crate::pipeline::expected_module_file(dep, ctx.project_root, ctx.lib_dirs).display()
        ),
        Asker::Reference => {
            let written = written_path(ctx, module, dep, span).unwrap_or_else(|| dep.clone());
            format!(
                "module '{dep}' referenced by '{written}/...' not found (referenced by '{module}')"
            )
        }
        Asker::Import | Asker::Export(_) => {
            format!("module '{dep}' not found ({} '{module}')", asker.noun())
        }
    };
    CranelispError::ModuleError {
        message,
        location: ErrorLocation::from_span_file(span, None),
    }
}

/// Step 5 of the drive (row SM-1 item 2; load drive §2.1): before a dotted
/// source module's table exists, every proper prefix of its path is a module
/// that declares the next segment. A prefix with no table is loaded first,
/// shortest first, with no wait, so its whole declaration list is on its
/// table; a prefix with no table and no source refuses the module, as does a
/// prefix that does not declare the next segment by `mod` or `mod-`. A
/// refusal registers nothing. A prefix whose source cannot be read or parsed
/// stands failed and refuses `module` by its failure.
pub(crate) fn establish_ancestors(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    asker: Asker,
    span: Span,
) -> Result<(), CranelispError> {
    match ancestors_or_building(ctx, module, dep, asker.clone(), span)? {
        None => Ok(()),
        Some(prefix) => {
            let segment = ancestor_steps(dep)
                .into_iter()
                .find(|(step, _)| *step == prefix)
                .map_or("", |(_, segment)| segment);
            Err(undeclared(module, dep, asker, span, &prefix, segment))
        }
    }
}

/// [`establish_ancestors`], answering instead the first ancestor whose table
/// does not declare the next segment and has not yet recorded its `mod` forms:
/// a rebuild installs a fresh table before it reads the source, so the drive's
/// asker waits for it and then decides (§35 row 6f). An ancestor that declares
/// the segment, or has recorded its forms, decides at once. `module` and its
/// own ancestors are never waited on, as they may be driving `dep`.
fn ancestors_or_building(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    asker: Asker,
    span: Span,
) -> Result<Option<ModuleFullPath>, CranelispError> {
    for (prefix, segment) in ancestor_steps(dep) {
        if !ctx.symbol_tables.contains_key(&prefix) {
            let Some(prefix_file) =
                crate::pipeline::resolve_module_file(&prefix, ctx.project_root, ctx.lib_dirs)
            else {
                return Err(not_a_module(
                    module,
                    dep,
                    asker,
                    span,
                    format!("'{prefix}' has no source file (spec §8.1.1)"),
                ));
            };
            load_without_wait(
                ctx,
                Some(module),
                &prefix,
                &prefix_file,
                Asker::Reference,
                span,
            )?;
            if !ctx.symbol_tables.contains_key(&prefix) {
                // Another claim owns the prefix's load: its table and
                // declarations appear when that claim's section ends.
                ctx.scheduler.wait_load_claim_ended(&prefix);
                ctx.scheduler.refuse_failed_dependency_as(
                    ctx.registration,
                    module,
                    &prefix,
                    span,
                )?;
            }
        }
        let declares = ctx.symbol_tables.get(&prefix).is_some_and(|table| {
            table
                .submodules
                .iter()
                .any(|decl| decl.name.as_ref() == segment)
        });
        let asking = module == &prefix || module.as_ref().starts_with(&format!("{prefix}."));
        let unrecorded = !declares && ctx.scheduler.awaits_rebuild_source(&prefix);
        match (declares, unrecorded && !asking) {
            (true, _) => {}
            (false, true) => return Ok(Some(prefix)),
            (false, false) => return Err(undeclared(module, dep, asker, span, &prefix, segment)),
        }
    }
    Ok(None)
}

fn undeclared(
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    asker: Asker,
    span: Span,
    prefix: &ModuleFullPath,
    segment: &str,
) -> CranelispError {
    let reason = format!("'{prefix}' does not declare `(mod {segment})` (spec §8.1.1)");
    not_a_module(module, dep, asker, span, reason)
}

/// Each proper prefix of `path`, shortest first, with the segment of `path`
/// that follows it.
pub(crate) fn ancestor_steps(path: &ModuleFullPath) -> Vec<(ModuleFullPath, &str)> {
    let text: &str = path.as_ref();
    text.match_indices('.')
        .map(|(end, _)| {
            let segment = text[end + 1..].split('.').next().unwrap_or_default();
            (ModuleFullPath::from(&text[..end]), segment)
        })
        .collect()
}

fn not_a_module(
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    asker: Asker,
    span: Span,
    reason: String,
) -> CranelispError {
    CranelispError::ModuleError {
        message: format!(
            "module '{dep}' is unavailable ({} '{module}'): it is not a module, because {reason}",
            asker.noun()
        ),
        location: ErrorLocation::from_span_file(span, None),
    }
}

/// Handle an import form: each spec's module is driven for an `import`, and
/// once every one is ready the form's aliases and names install together
/// ([`crate::imports::install_imports`]). Any other answer is the wait the
/// cluster retries after, with nothing written (repl §15.4).
///
/// Each spec is resolved once against the cluster's `declared` children
/// (`design/int/int.md` §6.9). The drive may answer a different module, the
/// target a path through an export mount names, and the names install from
/// that module.
pub(super) fn handle_import(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    specs: Vec<ImportSpec>,
    declared: &SpecResolver,
) -> Result<BlockAction, CranelispError> {
    let mut ready = Vec::new();
    for spec in &specs {
        let resolved = declared.resolve_import(spec);

        // A name-less import loads nothing (§8.3.7); an alias-only one still
        // registers its alias (§8.3.6), and a qualified reference through it
        // auto-loads the target (§8.5.4).
        if !names_load(&spec.names) {
            ready.push(resolved);
            continue;
        }
        match drive_load(ctx, module, resolved.module(), Asker::Import, spec.span)? {
            Drive::Wait(dep_module) => return Ok(BlockAction::Block { dep_module }),
            Drive::Ready(source) => {
                // The reader-side trace tag: the publication of `source` must
                // precede its lookup on any successful eval
                // (`design/int/heisenbug-race-closure.md` §8.2).
                crate::observability::record_module_event(
                    crate::observability::SchedulerTraceTag::RegisterImportsLookup,
                    source.as_ref(),
                );
                ready.push(resolved.reached_as(source));
            }
        }
    }
    let mut routes = ModuleRoutes::recorded(ctx.symbol_tables, &ctx.current_module, declared);
    crate::imports::install_imports(
        ctx.symbol_tables,
        &ctx.current_module,
        ctx.module_aliases,
        &mut routes,
        ctx.prelude_fallback,
        &ready,
    )?;
    Ok(BlockAction::Continue)
}

/// Pass 0's fail-fast on a declared module that has a table and stands
/// `Failed` (`design/int/int.md` §6.11): the attempt fails with that module's
/// error, and no name resolves against its failed table. A failed module with
/// no table takes the load path instead: its wait fails fast with the same
/// error or, on the eval path, retries after the purge.
fn refuse_failed_table(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    span: Span,
) -> Result<(), CranelispError> {
    if ctx.symbol_tables.contains_key(dep) {
        ctx.scheduler
            .refuse_failed_dependency_as(ctx.registration, module, dep, span)?;
    }
    Ok(())
}

/// Whether `dep` is loaded and its table ready to read without a load: the one
/// readiness predicate, for a reference, a Pass-0 `import` or `export`, and a
/// cache restore (`design/int/s130-src-defects.md` §20.6).
///
/// A module still in flight holds a seeded table without its definitions, so a
/// `contains_key` check alone is not sufficient. A tracked module must be ready
/// for declaration — terminal, or its generation published
/// (`design/int/int.md` §6.11).
///
/// A table's presence is not enough, because a module that failed to load may
/// leave one holding only its imports: reading it as loaded would report a
/// false "has no member" on a retry. `is_typechecked` is no test either: it
/// answers `true` for every module the scheduler does not track. So an
/// untracked module is loaded only if the scheduler recorded it: it once
/// reached a terminal typecheck, or its table was installed ready, as a
/// platform's and a seeded module's are ([`is_loaded`], under one lock).
///
/// The scheduler is asked first and the map second. A table goes before its
/// registration and its record, so the opposite order could find the table and
/// then a record that outlived it (`design/int/s130-src-defects.md` §20.7).
///
/// [`is_loaded`]: crate::scheduler::CompileScheduler::is_loaded
pub(super) fn fq_module_is_loaded(ctx: &ModuleCompiler, dep: &ModuleFullPath) -> bool {
    let loaded = ctx.scheduler.is_loaded(dep);
    #[cfg(test)]
    crate::session_v4::nice_worker::hooks::reach(
        &crate::session_v4::nice_worker::hooks::READINESS_READ,
        dep,
    );
    loaded && ctx.symbol_tables.contains_key(dep)
}

/// What a gap's module answers ([`gap_verdict`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum GapVerdict {
    /// The module was loaded before the attempt read any table and still is:
    /// the member is genuinely absent.
    Absent,
    /// The module was not loaded when the attempt began, or no longer is: the
    /// caller takes the load path.
    Load,
}

/// The one verdict on a gap's module (`design/int/int.md` §6.3.2). It
/// answers [`GapVerdict::Absent`] only when `dep` was loaded at `observed`,
/// taken before the attempt read any table, and is loaded now; a module that
/// became ready since then is retried. Every gap site decides through it, so
/// none decides without an observation.
pub(super) fn gap_verdict(
    ctx: &ModuleCompiler,
    observed: &crate::scheduler::ReadinessObservation,
    dep: &ModuleFullPath,
) -> GapVerdict {
    #[cfg(test)]
    super::gap_hooks::gap_decided(dep);
    if observed.was_ready(dep) && fq_module_is_loaded(ctx, dep) {
        GapVerdict::Absent
    } else {
        GapVerdict::Load
    }
}

/// Record the `module → dep` typecheck dependency edge (S93, Invariant SW —
/// the single seam that decides pool-block vs eval-cycle-edge).
///
/// **Pool path** (`ctx.eval_driven == false`): the full `block_for_typecheck` —
/// moves `module` to `TypecheckBlocked`, registers a whole-module waiter, runs
/// the acyclicity check; the scheduler requeues `module` when `dep` completes
/// (`notify_typecheck_done` → `try_unblock_locked`).
///
/// **Eval path** (`ctx.eval_driven == true`): the REPL eval thread is the sole
/// orchestrator of `module` (its entry) and waits on `dep` itself, re-running
/// the cluster from the top — so `module` MUST NOT enter `TypecheckBlocked`
/// (that would make it pool-reclaimable: the retired-`eval_owned` B1 race).
/// Records only the cycle-check edge; the eval wrapper (`register_dep_for_eval`)
/// clears it after the wait.
pub(super) fn block_dep(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    ref_span: Span,
) -> Result<(), CranelispError> {
    if ctx.eval_driven {
        ctx.scheduler
            .register_dep_edge_for_cycle_check(module, dep, ref_span)
    } else {
        ctx.scheduler.block_for_typecheck_as(
            ctx.registration,
            module,
            dep,
            &Symbol::from("*"),
            ref_span,
        )
    }
}

/// Drive `dep` for a qualified reference, `/mod` or a platform declaration
/// and return the module the caller waits on before it retries: `dep`, the
/// target a path through an export mount names, or the mount's owner while it
/// loads.
pub(crate) fn drive_module_dep(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    dep: &ModuleFullPath,
    span: Span,
) -> Result<ModuleFullPath, CranelispError> {
    match drive_load(ctx, module, dep, Asker::Reference, span)? {
        Drive::Ready(driven) | Drive::Wait(driven) => Ok(driven),
    }
}

/// The module a `ResolutionGap` names as needing to be loaded, if any.
///
/// Both gap variants reduce to "load `fq.module`": `SymbolTypechecked` is what
/// typecheck produces for an FQ value/function reference to an unknown module
/// (`QualifiedModuleUnknown` → `SymbolTypechecked`); `Type` is the
/// FQ-type-reference twin. A future non-exhaustive variant returns `None` (not
/// actionable here).
pub(crate) fn gap_target_module(gap: &cranelisp_types::ResolutionGap) -> Option<ModuleFullPath> {
    use cranelisp_types::ResolutionGap;
    match gap {
        ResolutionGap::SymbolTypechecked(fq) => Some(fq.module.clone()),
        ResolutionGap::Type(fqt) => Some(fqt.module.clone()),
        _ => None,
    }
}

/// The referenced member NAME a gap names (the symbol / type after the `/`) —
/// for the reference-site span lookup and the honest "module X has no member Y"
/// diagnostic (0571 AL-3). Empty for a non-member gap shape.
pub(crate) fn gap_member(gap: &cranelisp_types::ResolutionGap) -> String {
    use cranelisp_types::ResolutionGap;
    match gap {
        ResolutionGap::SymbolTypechecked(fq) => fq.symbol.to_string(),
        ResolutionGap::Type(fqt) => fqt.name.to_string(),
        _ => String::new(),
    }
}

/// The user-facing message for a dependency gap no load can close, naming
/// the reference as written (`module/member`).
pub(crate) fn unresolved_reference_message(gap: &cranelisp_types::ResolutionGap) -> String {
    let reference = match gap_target_module(gap) {
        Some(module) => format!("{module}/{}", gap_member(gap)),
        None => format!("{gap:?}"),
    };
    format!("unresolved cross-module reference: {reference}")
}

/// Run the per-dep prologue that every structural form handler
/// (handle_import, handle_export, handle_mod, inject_prelude_if_needed) and the
/// FQ-auto-load drive run before `scheduler.register_module`:
///
///   1. read source from dep_file
///   2. parse to sexps
///   3. record source hash in CacheState
///   4. stash source text on the typecheck product for /source
///   5. update file_to_module for the file watcher
///
/// S78 in-call-stack restructure: the prologue NO LONGER publishes to a shared
/// `module_sexps` map (that map is deleted). It returns the parsed sexps as an
/// `Arc<[Sexp]>` so the caller hands them straight to
/// `scheduler.register_module(dep, sexps, true)` — the sexps ride the dep's
/// own work packet. The publish-before-register race window (the S60–S62
/// heisenbug substrate) is gone: there is no map for a racing worker to read
/// empty.
///
/// Does NOT call `scheduler.register_module` or `block_for_typecheck` — the
/// caller does that. The caller-specific error framing (span / message
/// wording) is produced by `prologue_err`.
pub(super) fn register_dep(
    ctx: &mut ModuleCompiler,
    loader: Option<&ModuleFullPath>,
    dep: &ModuleFullPath,
    dep_file: &Path,
    claim: &mut ModuleLoadClaim<'_>,
    prologue_err: impl FnOnce(std::io::Error) -> CranelispError,
) -> Result<ReadSource, CranelispError> {
    // file_to_module mapping for the file watcher (Step 14).
    if let Some(shared) = ctx.shared_state
        && let Ok(canonical) = dep_file.canonicalize()
    {
        shared
            .file_to_module
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(canonical, dep.clone());
    }

    // 1. read source, each inline `mod` in it moved to its child's own file
    //    (`design/int/s130-src-defects.md` §35), 2. parse. A failure is the dependency's own, located in
    //    its file: it is recorded `Failed`, and the loader is refused by it
    //    (`design/int/repl-lifecycle.md` §1.3.1, A dependency that fails
    //    before it registers).
    let text = std::fs::read_to_string(dep_file);
    if let Some(shared) = ctx.shared_state
        && let Some(state) = crate::watch::FileState::of_read(&text)
    {
        shared.record_source(dep_file, state);
    }
    let read = text
        .map_err(prologue_err)
        .and_then(|text| match ctx.shared_state {
            Some(shared) => Ok(shared.settle_inline_mods(dep, dep_file, text)?.text),
            None => Ok(text),
        })
        .and_then(|text| SourceText::of_file(dep_file, text).read());
    let source = match read {
        Ok(source) => source,
        Err(error) => {
            return Err(fail_before_registration(
                ctx, loader, dep, dep_file, claim, error,
            ));
        }
    };

    // 2b. Module-preamble wiring (§8.16.5; design/frontend/module-preamble.md §5):
    //     capture the leading `;;` comment block from the SAME source string and
    //     write it onto this dependency module's live `SymbolTable.module_preamble`.
    //     Orthogonal to the structural-decl peel; one call + one field write.
    //     (Cache-hit deps skip this path entirely — they restore the preamble via
    //     serde, so no re-capture occurs on a cache hit.)
    let text = source.text().as_str();
    publish_module_head(
        ctx.symbol_tables,
        dep,
        claim.registration(),
        text,
        source.forms(),
    );
    #[cfg(test)]
    super::cache_restore::hooks::table_visible(ctx, dep);

    // 3. record source hash for manifest generation.
    if let Some(shared) = ctx.shared_state {
        shared.record_read_source(dep, text);
    }

    // 4. record the module's backing file in every mode, as cache restore does
    //    (S102 CS-D3a, §6.2.1): regeneration and the test runner's
    //    project/library classifier read it (`design/int/test-runner.md`
    //    §4.1). The source text is REPL-only, for /source introspection.
    ensure_typecheck_product(ctx.typecheck_products, dep);
    if let Some(mut tp) = ctx.typecheck_products.get_mut(dep) {
        tp.file_path = Some(dep_file.to_path_buf());
        if ctx.introspection.is_some() {
            tp.source_text = Some(text.to_string());
        }
    }

    crate::observability::record_module_event(
        crate::observability::SchedulerTraceTag::RegisterDepPublish,
        dep.as_ref(),
    );

    Ok(source)
}

/// Load `dep` from source under `claim`, or under a claim taken now
/// (`design/int/int.md` §7.1, *One claim per load*), so the table
/// [`register_dep`] creates belongs to a registered module. When another load
/// already owns `dep`, nothing is read or registered. Either way the caller
/// then waits on `dep` as on any module in flight.
pub(super) fn load_fresh<'a>(
    ctx: &mut ModuleCompiler<'a>,
    loader: Option<&ModuleFullPath>,
    dep: &ModuleFullPath,
    dep_file: &Path,
    claim: Option<ModuleLoadClaim<'a>>,
    prologue_err: impl FnOnce(std::io::Error) -> CranelispError,
) -> Result<(), CranelispError> {
    let claim = match claim {
        Some(claim) => claim,
        None => match ctx.scheduler.claim_module_load(dep, LoadRoute::Fresh) {
            LoadClaimAnswer::Won(claim) => claim,
            LoadClaimAnswer::Lost => return Ok(()),
        },
    };
    // A read or parse failure ends the claim as failed in `register_dep`.
    let mut claim = claim;
    let source = register_dep(ctx, loader, dep, dep_file, &mut claim, prologue_err)?;
    // Every dependency site passes `delays_other = true`
    // (`design/int/int.md` §6.1, queue-priority rule).
    claim.register_fresh(&source, true);
    Ok(())
}

/// Record `dep`'s read or parse failure as its failed generation, located in
/// `dep_file`, and refuse `loader` by it (`design/int/repl-lifecycle.md`
/// §1.3.1, A dependency that fails before it registers). A parse error keeps
/// its own span, an offset in `dep_file`; a read error has no position there,
/// so it sits at the file's start and never carries the loader's import span.
/// Returns the loader's refusal, which wraps the error once, else the error.
fn fail_before_registration(
    ctx: &ModuleCompiler,
    loader: Option<&ModuleFullPath>,
    dep: &ModuleFullPath,
    dep_file: &Path,
    claim: &mut ModuleLoadClaim<'_>,
    error: CranelispError,
) -> CranelispError {
    let recorded = match error {
        // The reader door already located it in `dep_file`.
        CranelispError::ParseError { .. } => error,
        // As a second inline body is, at its form.
        fixed if fixed.location().line_col().is_some() => fixed,
        read => CranelispError::ModuleError {
            message: read.message().to_string(),
            location: ErrorLocation::from_span_file(Span::new(0, 0), Some(dep_file.to_path_buf())),
        },
    };
    let unrefused = match &recorded {
        CranelispError::ParseError { message, location } => CranelispError::ParseError {
            message: message.clone(),
            location: location.clone(),
        },
        other => CranelispError::ModuleError {
            message: other.message().to_string(),
            location: other.location().clone(),
        },
    };
    // The claimant's prologue failure ends its claim; starting a failed
    // generation is the plan owner's, under its hold
    // (`design/int/s130-src-defects.md` §1.2).
    claim.fail_in_place(recorded);
    match loader {
        Some(loader) => ctx
            .scheduler
            .refuse_failed_dependency_as(
                ctx.registration.filter(|_| *loader == ctx.current_module),
                loader,
                dep,
                Span::SYNTHETIC,
            )
            .err()
            .unwrap_or(unrefused),
        None => unrefused,
    }
}

// ---------------------------------------------------------------------------
// Static import-closure cycle gate (S93 — signature/body pre-pass Phase-A)
//
// `design/int/signature-body-prepass.md` §3.1 / §4 / §7 step 1+4. Before any
// body typechecks, compute the cluster's STATIC import closure from the Pass-0
// `(import …)` declarations (resolvable without inference — the decls name the
// modules directly) and reject a cycle with a clean diagnostic at the import
// site. This is the D0030 mutual-import disposition: mutual imports are a
// compile-time cycle-error, NOT compiled (ratified user ruling, §4). It runs at
// the uniform `process_cluster_once` entry seam (worker + REPL), upstream of the
// form-by-form dep drive — so a 2-cycle surfaces as `circular dependency
// detected: a -> b -> a` instead of the H6/H7-era `'aa' not found in module 'a'`
// (the is_typechecked fast-path reading a half-published sibling).
// ---------------------------------------------------------------------------

/// The `(mod …)` and `(mod- …)` declarations among `module`'s forms. A form
/// that fails to classify declares nothing here; Pass 0 reports it.
pub(crate) fn mod_declarations(
    sexps: &[Sexp],
    module: &ModuleFullPath,
) -> Vec<cranelisp_types::ModDecl> {
    sexps
        .iter()
        .filter_map(
            |sexp| match super::form_dispatch::classify_form(sexp, module) {
                Ok(super::form_dispatch::FormKind::Mod(decl)) => Some(decl),
                _ => None,
            },
        )
        .collect()
}

/// Make `module`'s table visible with its preamble and its whole declaration
/// list already written (row SM-1, *complete on sight*; load drive §2.1). A
/// reader that finds the table, which skips the claim wait, therefore reads
/// every `mod` the source declares, never an empty list a later write fills.
/// Spec §8.2.6 places `mod` forms at the top level, before macro expansion, so
/// the list is exact. Every write that makes a table visible from a source
/// calls this: a dependency's load, the entry's load and a whole-file rebuild.
///
/// A table exists only for a registered module, so the caller passes the
/// registration its claim or hold drew (`design/int/s130-src-defects.md`
/// §20.6). A restored module takes no part: its preamble and list come from
/// the cache.
pub(crate) fn publish_module_head(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    _registered: crate::scheduler::Registration,
    source: &str,
    sexps: &[Sexp],
) {
    use dashmap::mapref::entry::Entry;
    let preamble = cranelisp_frontend::capture_module_preamble(source);
    let declarations = mod_declarations(sexps, module);
    match symbol_tables.entry(module.clone()) {
        Entry::Occupied(mut held) => {
            let table = held.get_mut();
            table.module_preamble = preamble;
            table.submodules = declarations;
        }
        Entry::Vacant(slot) => {
            let mut table = crate::code::SessionSymbolTable::new_with_params(module.clone());
            table.module_preamble = preamble;
            table.submodules = declarations;
            slot.insert(table);
        }
    }
}

/// The `import` specs among `module`'s forms, including null imports. A form
/// that fails to classify declares nothing here; Pass 0 reports it.
fn import_declarations(sexps: &[Sexp], module: &ModuleFullPath) -> Vec<ImportSpec> {
    sexps
        .iter()
        .filter_map(
            |sexp| match super::form_dispatch::classify_form(sexp, module) {
                Ok(super::form_dispatch::FormKind::Import(specs)) => Some(specs),
                _ => None,
            },
        )
        .flatten()
        .collect()
}

/// The `export` specs among `module`'s forms. A form that fails to classify
/// declares nothing here; Pass 0 reports it.
fn export_declarations(sexps: &[Sexp], module: &ModuleFullPath) -> Vec<ExportSpec> {
    sexps
        .iter()
        .filter_map(
            |sexp| match super::form_dispatch::classify_form(sexp, module) {
                Ok(super::form_dispatch::FormKind::Export(specs)) => Some(specs),
                _ => None,
            },
        )
        .flatten()
        .collect()
}

/// The resolver of a cluster of `module`'s `import` and `export` specs: the
/// declarations earlier turns recorded on the module's table together with
/// the cluster's own `mod`, `import` and `export` forms (`design/int/int.md`
/// §6.9, §6.9.7). Computed once per pass, before the static closure and
/// Pass 0, so a spec written before the `mod` or the alias it reads resolves
/// as it does after it.
pub(super) fn cluster_spec_resolver(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    sexps: &[Sexp],
) -> SpecResolver {
    let (mut declarations, mut imports, mut exports) = match ctx.symbol_tables.get(module) {
        Some(table) => (
            table.submodules.clone(),
            table.imports.clone(),
            table.exports.clone(),
        ),
        None => Default::default(),
    };
    declarations.extend(mod_declarations(sexps, module));
    imports.extend(import_declarations(sexps, module));
    exports.extend(export_declarations(sexps, module));
    SpecResolver::of(&declarations, &imports, &exports)
}

/// The resolver of a file read from disk: its `mod`, `import` and `export`
/// declarations, the three lists the loader gives the same constructor, so a
/// walk resolves an alias as the loader does (`design/int/s130-src-defects.md`
/// §38 point 6).
fn file_spec_resolver(sexps: &[Sexp], module: &ModuleFullPath) -> SpecResolver {
    SpecResolver::of(
        &mod_declarations(sexps, module),
        &import_declarations(sexps, module),
        &export_declarations(sexps, module),
    )
}

/// Which declarations of a module's forms a walk reads as dependencies.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DeclaredEdges {
    /// `import` declarations that load: the static gate's walk, whose closure
    /// is also the signature barrier's members.
    Imports,
    /// `import` declarations that load and every `export` target: a failed
    /// attempt's dependencies and the prelude-reach walk
    /// (`design/int/repl-lifecycle.md` §1.2.1, `design/int/int.md` §6.12).
    ImportsAndExports,
}

/// The modules `module`'s `sexps` depend on through their declarations, each
/// resolved against `declared`, with the span of the first such declaration
/// (for a cycle diagnostic). A name-less import or export (spec §8.3.7,
/// §8.4.0) loads nothing and is no edge.
fn declared_dependencies(
    sexps: &[Sexp],
    module: &ModuleFullPath,
    declared: &SpecResolver,
    edges: DeclaredEdges,
) -> (Vec<ModuleFullPath>, Option<Span>) {
    let mut deps = Vec::new();
    let mut first_span: Option<Span> = None;
    for sexp in sexps {
        match super::form_dispatch::classify_form(sexp, module) {
            Ok(super::form_dispatch::FormKind::Import(specs)) => {
                for spec in specs.iter().filter(|spec| names_load(&spec.names)) {
                    first_span.get_or_insert(spec.span);
                    deps.push(declared.resolve_import(spec).module().clone());
                }
            }
            Ok(super::form_dispatch::FormKind::Export(specs))
                if edges == DeclaredEdges::ImportsAndExports =>
            {
                for spec in specs.iter().filter(|spec| names_load(&spec.names)) {
                    first_span.get_or_insert(spec.span);
                    deps.push(declared.resolve_export(spec).module().clone());
                }
            }
            _ => {}
        }
    }
    (deps, first_span)
}

fn prelude_module() -> ModuleFullPath {
    ModuleFullPath::from(crate::expander::PRELUDE_MODULE)
}

/// The implicit prelude dependency of `module`'s source `sexps` (spec §8.8.1;
/// `design/int/int.md` §6.12): the prelude, unless `module` is the prelude,
/// its source names the prelude in an `import` or `export`, or there is no
/// prelude file to depend on.
fn source_prelude_edge(
    module: &ModuleFullPath,
    sexps: &[Sexp],
    prelude_file_exists: bool,
) -> Option<ModuleFullPath> {
    let prelude = prelude_module();
    (prelude_file_exists && *module != prelude && !sexps_reference_prelude(sexps))
        .then_some(prelude)
}

/// The parsed source of `module`'s file. `None` when the file cannot be
/// resolved, read or parsed; every file walk treats such a module as a leaf.
fn parse_module_file(ctx: &ModuleCompiler, module: &ModuleFullPath) -> Option<Vec<Sexp>> {
    let file = crate::pipeline::resolve_module_file(module, ctx.project_root, ctx.lib_dirs)?;
    let source = std::fs::read_to_string(file).ok()?;
    cranelisp_frontend::parse(&source).ok()
}

/// Compute the static import closure rooted at `module` (topologically ordered,
/// imports-first), returning a clean `ModuleError` cycle diagnostic if the
/// declared dependency graph has a cycle (the D0030 disposition — mutual imports
/// are a compile-time cycle-error, NOT compiled; `signature-body-prepass.md` §4).
///
/// The graph is each walked module's `import` declarations that load plus its
/// implicit prelude dependency (`design/int/int.md` §6.12): the root's follows
/// the fallback bit this attempt set, and each walked file's follows the spec
/// §8.8.1 predicate over that file. The returned [`ClosureOrder`], which the
/// body-boundary signature barrier (S93 Invariant PP) waits on, is the closure
/// over written imports alone: a module that receives the prelude has waited
/// for it before this barrier ([`inject_prelude_if_needed`]).
///
/// A cycle through the prelude found in a compile from a file is not this
/// gate's: the gate would name the module it starts from, the entry for one,
/// which is innocent. The closure is then taken again without the edges to
/// the prelude, and only a cycle that is left is refused; the module at fault
/// is refused as [`prelude_offence`] says. A typed turn (`strategy` is
/// `Additive`) is in no file that walk reads, so a cycle that holds the
/// turn's own module is refused here, prelude or not, and the root's edges
/// are its exports as well as its imports (`design/int/s130-src-defects.md`
/// §38 point 5).
///
/// Returns `None` when the cluster has no dependency to walk (fast exit).
///
/// Side-effect free apart from the failure-dependency record of a cycle: it
/// reads + parses each walked module's source ONLY to peel its declarations —
/// it does NOT register, block, typecheck, or mutate any other shared state. A
/// dependency whose file cannot be resolved or parsed is an edge-free leaf, so
/// the gate reports a cycle only when one is definitively present.
///
/// The root's imports resolve against the cluster's `declared` children; each
/// walked module's imports resolve against the `mod` forms of its own file.
pub(super) fn static_import_closure(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    (sexps, origins): (&[Sexp], Option<&crate::scheduler::SourceContinuation>),
    declared: &SpecResolver,
    strategy: cranelisp_types::ModuleStrategy,
) -> Result<Option<crate::scheduler::ClosureOrder>, CranelispError> {
    let typed = strategy == cranelisp_types::ModuleStrategy::Additive;
    let (root_imports, imports_span) =
        declared_dependencies(sexps, module, declared, DeclaredEdges::Imports);
    let (root_declared, first_span) = if typed {
        declared_dependencies(sexps, module, declared, DeclaredEdges::ImportsAndExports)
    } else {
        (root_imports.clone(), imports_span)
    };
    let prelude_file_exists =
        crate::session_setup::resolve_prelude(ctx.project_root, ctx.lib_dirs).is_some();
    let root_prelude = (prelude_file_exists
        && ctx.prelude_fallback.get(module).is_some_and(|bit| *bit))
    .then(prelude_module);
    let mut qualifiers = WalkedQualifiers::new(ctx);
    let root_submodules = mod_declarations(sexps, module);
    let root = WalkedFile {
        module,
        parsed: sexps,
        declared,
        submodules: &root_submodules,
    };
    let root_waits = wait_edges(ctx, &mut qualifiers, &root, root_prelude.clone());
    if root_waits.is_empty() {
        return Ok(None); // nothing to walk → no closure → no cycle (fast exit).
    }

    // S93 Task-3 — per-cluster memo. The transitive walk below reads and
    // parses every walked module's file, and `process_cluster_once` re-enters
    // this function at the top of EVERY pass (including every retry-from-top a
    // dependency gap triggers). The memo is keyed by a cheap fingerprint of the
    // root's direct dependencies; the filesystem is stable across a single
    // cluster's retry sequence, and `re_register_module` resets the memo when
    // a module's source changes. A cycle (Err below) is NOT memoised — it
    // aborts the cluster, so there is no retry to serve.
    let fingerprint = closure_fingerprint(&root_waits, typed);
    if let Some(cached) = ctx.scheduler.cached_static_closure(module, fingerprint) {
        return Ok(Some(cached));
    }

    // Three graphs over the walked modules: each one's wait edges, the root's
    // included; its written imports and implicit prelude edge; and its
    // written imports alone, whose closure is the barrier's order.
    let mut imports: Vec<ModuleEdgeList> = vec![(module.clone(), root_imports.clone())];
    let mut declared_graph: Vec<ModuleEdgeList> = vec![(
        module.clone(),
        root_imports
            .iter()
            .cloned()
            .chain(root_prelude.clone())
            .collect(),
    )];
    let mut dependencies: Vec<ModuleEdgeList> = vec![(module.clone(), root_waits)];
    let mut completion = CompletionGraph::default();
    let mut visited: std::collections::HashSet<ModuleFullPath> =
        std::collections::HashSet::from([module.clone()]);
    let mut queue: std::collections::VecDeque<ModuleFullPath> =
        dependencies[0].1.iter().cloned().collect();
    let mut resolved = Vec::new();
    while let Some(dep) = queue.pop_front() {
        if !visited.insert(dep.clone()) {
            continue; // already walked
        }
        let Some(parsed) = parse_module_file(ctx, &dep) else {
            continue;
        };
        let submodules = mod_declarations(&parsed, &dep);
        let dep_declared = file_spec_resolver(&parsed, &dep);
        let (dep_imports, _) =
            declared_dependencies(&parsed, &dep, &dep_declared, DeclaredEdges::Imports);
        let prelude_edge = source_prelude_edge(&dep, &parsed, prelude_file_exists);
        let walked = WalkedFile {
            module: &dep,
            parsed: &parsed,
            declared: &dep_declared,
            submodules: &submodules,
        };
        let waits = wait_edges(ctx, &mut qualifiers, &walked, prelude_edge.clone());
        let mut edges = vec![(dep.clone(), completion_edges(&walked, waits.clone()))];
        let pending = qualifiers.resolve_pending();
        resolved.extend(pending.iter().cloned());
        edges.extend(
            pending
                .into_iter()
                .map(|(writer, named)| (writer, vec![named])),
        );
        for (writer, targets) in edges {
            queue.extend(targets.iter().filter(|d| !visited.contains(*d)).cloned());
            completion.add(&writer, targets);
        }
        declared_graph.push((
            dep.clone(),
            dep_imports.iter().cloned().chain(prelude_edge).collect(),
        ));
        imports.push((dep.clone(), dep_imports));
        dependencies.push((dep, waits));
    }
    // A qualifier a later visit resolved is a wait edge of its writer.
    for (writer, named) in resolved {
        if let Some((_, waits)) = dependencies.iter_mut().find(|(m, _)| *m == writer)
            && writer != named
            && !waits.contains(&named)
        {
            waits.push(named);
        }
    }

    // A typed turn is in no file the loader reads, so a cycle of wait edges
    // that holds the turn's module is refused here, prelude or not. Any other
    // cycle is the gate's only when written imports and implicit prelude
    // edges make it, taken again without the edges to the prelude when it
    // passes through it; a cycle of other wait edges is the loader's, which
    // refuses the module that closes it.
    let prelude = prelude_module();
    let without_prelude = |graph: &[ModuleEdgeList]| -> Vec<ModuleEdgeList> {
        let kept = |(from, targets): &ModuleEdgeList| {
            let targets = targets.iter().filter(|t| **t != prelude).cloned();
            (from.clone(), targets.collect())
        };
        graph.iter().map(kept).collect()
    };
    let cycle_in = |graph: &[ModuleEdgeList]| {
        let cycle = crate::scheduler::dependency_closure(module, graph).err()?;
        if !cycle.cycle.contains(&prelude) || (typed && cycle.cycle.contains(module)) {
            return Some(cycle);
        }
        crate::scheduler::dependency_closure(module, &without_prelude(graph)).err()
    };
    let refused = typed
        .then(|| cycle_through(module, &dependencies))
        .flatten()
        .or_else(|| cycle_in(&declared_graph));
    let closure = match refused {
        // A module that only reaches a cycle is not on it: it loads, and the
        // cycle's member it drives is refused at its own import
        // (`design/int/s130-src-defects.md` §25.2, item 1; As built (h4)).
        Some(cycle) if !cycle.cycle.contains(module) => {
            return Ok(None);
        }
        Some(cycle) => Err(cycle),
        None => crate::scheduler::dependency_closure(module, &imports)
            .or_else(|_| crate::scheduler::dependency_closure(module, &without_prelude(&imports))),
    };
    match closure {
        Ok(mut closure) => {
            let reaches_root = completion.reaching(module);
            closure.at_publication = closure
                .order
                .iter()
                .filter(|member| *member != module && reaches_root.contains(*member))
                .cloned()
                .collect();
            // Memoise for this cluster's subsequent retry-from-top passes.
            ctx.scheduler
                .cache_static_closure(module, fingerprint, &closure);
            Ok(Some(closure))
        }
        Err(cycle) => {
            // The next module on the cycle, or the cycle's first module when
            // `module` only reaches it (`design/int/repl-lifecycle.md` §1.2.1).
            let next = cycle
                .cycle
                .iter()
                .position(|member| member == module)
                .and_then(|at| cycle.cycle.get(at + 1));
            let reached = next.or_else(|| cycle.cycle.first());
            ctx.scheduler.record_attempt_failure(
                ctx.registration,
                module,
                reached.cloned(),
                Some(cycle.cycle.clone()),
            );
            // The place is the root's edge into the cycle: a written qualified
            // symbol stands at itself (repl/spec.md §5.5); a declaration, or
            // an edge the walk has no place for, at the first declaration.
            let written = next
                .filter(|next| !root_declared.contains(next))
                .and_then(|next| qualifiers.place(module, next));
            let error = CranelispError::ModuleError {
                message: format!("circular dependency detected: {}", cycle.render()),
                location: ErrorLocation::from_span_file(
                    written.or(first_span).unwrap_or(Span::SYNTHETIC),
                    None,
                ),
            };
            // A symbol an expansion wrote stands at its written form.
            Err(match (written, origins) {
                (Some(place), Some(origins)) => {
                    super::reanchor_expansion_place(error, place, origins)
                }
                _ => error,
            })
        }
    }
}

/// A module and the modules it depends on.
type ModuleEdgeList = (ModuleFullPath, Vec<ModuleFullPath>);

/// The shortest cycle of `graph` that passes through `root`, whatever other
/// cycles the graph holds (`design/int/s130-src-defects.md` §38 point 7), as
/// `[root, …, root]`.
fn cycle_through(
    root: &ModuleFullPath,
    graph: &[ModuleEdgeList],
) -> Option<crate::scheduler::CycleError> {
    let mut edges: std::collections::HashMap<&ModuleFullPath, Vec<&ModuleFullPath>> =
        std::collections::HashMap::new();
    for (module, targets) in graph {
        edges.entry(module).or_default().extend(targets);
    }
    let mut reached_from: std::collections::HashMap<&ModuleFullPath, &ModuleFullPath> =
        std::collections::HashMap::new();
    let mut queue = std::collections::VecDeque::from([root]);
    while let Some(from) = queue.pop_front() {
        for &to in edges.get(from).into_iter().flatten() {
            if to == root {
                let mut cycle = vec![from.clone()];
                let mut at = from;
                while at != root {
                    at = reached_from[at];
                    cycle.push(at.clone());
                }
                cycle.reverse();
                cycle.push(root.clone());
                return Some(crate::scheduler::CycleError { cycle });
            }
            if !reached_from.contains_key(to) {
                reached_from.insert(to, from);
                queue.push_back(to);
            }
        }
    }
    None
}

/// One file the static walk visits, with the `mod` declarations it peeled.
struct WalkedFile<'w> {
    module: &'w ModuleFullPath,
    parsed: &'w [Sexp],
    declared: &'w SpecResolver,
    submodules: &'w [cranelisp_types::ModDecl],
}

/// The modules a walked module's load waits on (`design/int/s130-src-defects.md`
/// §38 point 7), resolved through its file's resolver: its `import` and
/// `export` declarations that load, its implicit prelude edge, the modules its
/// written qualified symbols name through the walked files' aliases
/// ([`WalkedQualifiers`]), and the edges its live table records. A qualifier
/// that a later visit resolves is added by the walk. Its declared children are
/// no wait: a child may import its parent.
fn wait_edges(
    ctx: &ModuleCompiler,
    qualifiers: &mut WalkedQualifiers,
    walked: &WalkedFile,
    prelude_edge: Option<ModuleFullPath>,
) -> Vec<ModuleFullPath> {
    let dep = walked.module;
    let (mut edges, _) = declared_dependencies(
        walked.parsed,
        dep,
        walked.declared,
        DeclaredEdges::ImportsAndExports,
    );
    edges.extend(prelude_edge);
    edges.extend(qualifiers.visit(dep, walked.parsed, walked.submodules));
    if let Some(table) = ctx.symbol_tables.get(dep) {
        edges.extend(crate::cache::dependency_record::recorded_edges(dep, &table));
    }
    edges.retain(|edge| edge != dep && !crate::cache::dependency_record::is_compiler_owned(edge));
    let mut seen = std::collections::HashSet::new();
    edges.retain(|edge| seen.insert(edge.clone()));
    edges
}

/// The edges of a walked module in the completion graph (`design/int/int.md`
/// §6.11, Route independence): its [`wait_edges`] and one edge to each child
/// it declares.
fn completion_edges(walked: &WalkedFile, waits: Vec<ModuleFullPath>) -> Vec<ModuleFullPath> {
    let dep = walked.module;
    let mut edges = waits;
    edges.extend(
        walked
            .submodules
            .iter()
            .map(|decl| crate::imports::declared_child_path(dep, decl.name.as_ref())),
    );
    edges
}

/// The completion graph the static walk reaches: each walked module's
/// [`completion_edges`] and the pending qualifiers later visits resolve. The
/// cycle checks do not read it; the signature
/// barrier reads it for which members share a cycle with the root.
#[derive(Default)]
struct CompletionGraph {
    dependents: std::collections::HashMap<ModuleFullPath, Vec<ModuleFullPath>>,
}

impl CompletionGraph {
    fn add(&mut self, module: &ModuleFullPath, edges: Vec<ModuleFullPath>) {
        for edge in edges {
            self.dependents
                .entry(edge)
                .or_default()
                .push(module.clone());
        }
    }

    /// Every walked module with a path to `root`.
    fn reaching(&self, root: &ModuleFullPath) -> std::collections::HashSet<ModuleFullPath> {
        let mut reached = std::collections::HashSet::new();
        let mut queue = vec![root.clone()];
        while let Some(next) = queue.pop() {
            for dependent in self.dependents.get(&next).into_iter().flatten() {
                if reached.insert(dependent.clone()) {
                    queue.push(dependent.clone());
                }
            }
        }
        reached
    }
}

/// Cheap fingerprint of a cluster's direct dependencies — the key for the
/// per-cluster static-closure memo (S93 Task-3). Hashing the direct imports
/// and the prelude edge is orders of magnitude cheaper than the transitive
/// file walk it gates. The import order is significant, which is fine — the
/// same cluster re-peels its imports in the same order every retry.
fn closure_fingerprint(root_waits: &[ModuleFullPath], typed: bool) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    root_waits.hash(&mut hasher);
    typed.hash(&mut hasher);
    hasher.finish()
}

// ---------------------------------------------------------------------------
// A failed whole-source attempt (design/int/repl-lifecycle.md §1.2.1;
// design/int/int.md §6.12)
// ---------------------------------------------------------------------------

/// The module qualifier of every qualified symbol written in `forms` outside
/// reader-quoted data, before alias substitution, each once in source order
/// with the span of the first symbol written with it. A type annotation's
/// qualifier counts. Quoted data is shielded as the expander shields it,
/// through the one quote classifier `cranelisp_types::quote_head`: a `quote`
/// subject is data, and inside a `quasiquote` only an `unquote` at the
/// template's own depth is live.
fn written_qualifiers<'a>(
    forms: impl IntoIterator<Item = &'a Sexp>,
) -> Vec<(ModuleFullPath, Span)> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for form in forms {
        walk_qualified_symbols(form, 0, &mut |qualifier, span, _| {
            if seen.insert(qualifier.clone()) {
                out.push((qualifier, span));
            }
        });
    }
    out
}

/// Visit every qualified symbol of `node` outside quoted data, with its
/// written qualifier, span and scope: the enumeration `written_qualifiers` and
/// load discovery share (`design/int/repl-lifecycle.md` §1.2.1, *Qualified
/// symbols*).
fn walk_qualified_symbols(
    node: &Sexp,
    quasiquote_depth: usize,
    visit: &mut impl FnMut(ModuleFullPath, Span, &cranelisp_types::ReferenceScope),
) {
    match node {
        Sexp::Symbol(name, span, scope) if quasiquote_depth == 0 => {
            let written = name.strip_prefix(':').unwrap_or(name);
            if let Some((qualifier, member)) = written.split_once('/')
                && !qualifier.is_empty()
                && !member.is_empty()
            {
                visit(ModuleFullPath::from(qualifier), *span, scope);
            }
        }
        Sexp::List(children, _) => match cranelisp_types::quote_head(children) {
            Some(cranelisp_types::QuoteHead::Quote) => {}
            Some(cranelisp_types::QuoteHead::Quasiquote) => {
                walk_qualified_symbols(&children[1], quasiquote_depth + 1, visit)
            }
            Some(
                cranelisp_types::QuoteHead::Unquote | cranelisp_types::QuoteHead::UnquoteSplicing,
            ) => walk_qualified_symbols(&children[1], quasiquote_depth.saturating_sub(1), visit),
            None => children
                .iter()
                .for_each(|child| walk_qualified_symbols(child, quasiquote_depth, visit)),
        },
        Sexp::Bracket(children, _) => children
            .iter()
            .for_each(|child| walk_qualified_symbols(child, quasiquote_depth, visit)),
        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => {
            walk_qualified_symbols(annotation, quasiquote_depth, visit);
            walk_qualified_symbols(subject, quasiquote_depth, visit);
        }
        _ => {}
    }
}

/// Every module `form`'s qualified symbols name, each read through the alias
/// carrier from the module its scope reads it at (`module`, or a template's
/// defining module; `design/int/expansion-qualification-scope.md` §5.3), with
/// the span of each reference, in source order.
pub(crate) fn qualified_references(
    aliases: &cranelisp_types::ModuleAliases,
    module: &ModuleFullPath,
    form: &Sexp,
) -> Vec<(ModuleFullPath, Span)> {
    let mut out = Vec::new();
    walk_qualified_symbols(form, 0, &mut |qualifier, span, scope| {
        let referring = crate::expander::reading_module(scope, module);
        // A qualifier that names no module (`super` at the top level) is
        // dropped: nothing to drive or wait on.
        if let Some(named) =
            cranelisp_types::substitute_module_alias(aliases, referring, &qualifier)
        {
            out.push((named, span));
        }
    });
    out
}

/// The modules the qualified symbols in `forms` name, each substituted
/// through `aliases` from the module its scope reads it at, as qualified
/// auto-loading substitutes it.
fn qualified_modules<'a>(
    aliases: &cranelisp_types::ModuleAliases,
    module: &ModuleFullPath,
    forms: impl IntoIterator<Item = &'a Sexp>,
) -> BTreeSet<ModuleFullPath> {
    forms
        .into_iter()
        .flat_map(|form| qualified_references(aliases, module, form))
        .map(|(named, _)| named)
        .collect()
}

/// The dependencies of one failed whole-source attempt of `module`
/// (`design/int/repl-lifecycle.md` §1.2.1): the declarations in its forms, the
/// prelude when its bit is on, its live table's reload edges, the modules its
/// qualified symbols name in its forms and in what it expanded, and its
/// accumulated macro heads. The union over-approximates, which selection
/// tolerates.
pub(super) fn attempt_dependencies(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    forms: &[Sexp],
    expanded: &[Sexp],
    macro_heads: &BTreeSet<ModuleFullPath>,
) -> BTreeSet<ModuleFullPath> {
    let fallback = ctx.prelude_fallback.get(module).is_some_and(|bit| *bit);
    let declared = cluster_spec_resolver(ctx, module, forms);
    let (declarations, _) =
        declared_dependencies(forms, module, &declared, DeclaredEdges::ImportsAndExports);
    let mut dependencies: BTreeSet<ModuleFullPath> = declarations.into_iter().collect();
    if fallback {
        dependencies.insert(prelude_module());
    }
    if let Some(table) = ctx.symbol_tables.get(module) {
        dependencies.extend(crate::cache::dependency_record::reload_edges(
            module, &table, fallback,
        ));
    }
    dependencies.extend(qualified_modules(
        ctx.module_aliases,
        module,
        forms.iter().chain(expanded),
    ));
    dependencies.extend(macro_heads.iter().cloned());
    dependencies.retain(|dependency| {
        dependency != module && !crate::cache::dependency_record::is_compiler_owned(dependency)
    });
    dependencies
}

/// The cycle of the first offender, `x -> prelude -> … -> x`, or `None` when
/// nothing the prelude reaches receives it (`design/int/s130-src-defects.md`
/// §38).
///
/// The first offender is the first module, in the order in which the prelude
/// loads what it reaches, that receives the prelude. The walk starts at the
/// prelude's file and goes depth first: each file's `import` declarations that
/// load and `export` targets in source order, then its written qualified
/// symbols. It follows no declared child, and it reads files alone, so its
/// answer is one for every order of a program's imports.
///
/// Every module before the offender on that path does not receive the prelude,
/// so none of them waits for it and the prelude always meets the offender.
///
/// The place is the offender's form that brings the prelude in, or its first
/// form when the import is implicit: `(import [prelude []])` belongs there.
fn first_prelude_offender(ctx: &ModuleCompiler) -> Option<crate::scheduler::PreludeOffence> {
    let prelude = prelude_module();
    let parsed = parse_module_file(ctx, &prelude)?;
    let mut walk = OffenderWalk {
        ctx,
        qualifiers: WalkedQualifiers::new(ctx),
        reached_from: std::collections::HashMap::new(),
        prelude: prelude.clone(),
    };
    walk.visit(&prelude, &parsed)
}

/// The offence that refuses `module`, when it is the first module the prelude
/// reaches that receives the prelude ([`first_prelude_offender`]). The
/// scheduler keeps the walk's answer for every module that asks.
pub(super) fn prelude_offence(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
) -> Option<crate::scheduler::PreludeOffence> {
    ctx.scheduler
        .prelude_offence(|| first_prelude_offender(ctx))
        .filter(|offence| offence.cycle.cycle.first() == Some(module))
}

/// Whether `module`, whose source is `sexps`, receives the prelude: by the
/// implicit import (spec §8.8.1), or by an `import` or `export` of it that
/// loads.
fn receives_prelude(module: &ModuleFullPath, sexps: &[Sexp]) -> bool {
    *module != prelude_module()
        && (!sexps_reference_prelude(sexps) || written_prelude_form(module, sexps).is_some())
}

/// The first of `sexps` that imports or exports the prelude and loads it.
fn written_prelude_form<'s>(module: &ModuleFullPath, sexps: &'s [Sexp]) -> Option<&'s Sexp> {
    let prelude = prelude_module();
    let declared = file_spec_resolver(sexps, module);
    sexps.iter().find(|form| {
        let form = std::slice::from_ref(*form);
        declared_dependencies(form, module, &declared, DeclaredEdges::ImportsAndExports)
            .0
            .contains(&prelude)
    })
}

/// The modules the written qualified symbols of walked files name, substituted
/// through the aliases the walked files declare rather than the session
/// carrier, which a walked module's Pass 0 may not yet have written
/// (`design/int/int.md` §6.12, Aliases come from the walked file). A qualifier
/// through another module's export mount (`p.s/y`) can name a module only once
/// `p` has been walked, so a qualifier that names no module file stays pending
/// and is substituted again after every visit, while the walk follows it to
/// its owner `p`. A walk that visits until its queue is empty and no pending
/// qualifier resolves reaches the least fixpoint, independent of visit order.
struct WalkedQualifiers<'c> {
    project_root: &'c Path,
    lib_dirs: &'c [PathBuf],
    aliases: cranelisp_types::ModuleAliases,
    /// `(writer, qualifier)` pairs whose qualifier names no module file yet,
    /// with the span of the first symbol written with it.
    pending: Vec<(ModuleFullPath, ModuleFullPath, Span)>,
    /// The span of the first qualified symbol by which each writer names each
    /// module it waits on.
    places: std::collections::HashMap<(ModuleFullPath, ModuleFullPath), Span>,
}

impl<'c> WalkedQualifiers<'c> {
    fn new(ctx: &ModuleCompiler<'c>) -> Self {
        WalkedQualifiers {
            project_root: ctx.project_root,
            lib_dirs: ctx.lib_dirs,
            aliases: cranelisp_types::ModuleAliases::default(),
            pending: Vec::new(),
            places: std::collections::HashMap::new(),
        }
    }

    /// Where `writer` first names `named` by a qualified symbol.
    fn place(&self, writer: &ModuleFullPath, named: &ModuleFullPath) -> Option<Span> {
        self.places.get(&(writer.clone(), named.clone())).copied()
    }

    /// Record `writer`'s edge to `named`, written at `span`.
    fn named_at(&mut self, writer: &ModuleFullPath, named: &ModuleFullPath, span: Span) {
        self.places
            .entry((writer.clone(), named.clone()))
            .or_insert(span);
    }

    fn is_module_file(&self, path: &ModuleFullPath) -> bool {
        crate::pipeline::resolve_module_file(path, self.project_root, self.lib_dirs).is_some()
    }

    /// Add `visiting`'s aliases, and return the modules its written
    /// qualifiers name now: the module, or the owner of a qualifier that names
    /// none, which stays pending.
    fn visit(
        &mut self,
        visiting: &ModuleFullPath,
        parsed: &[Sexp],
        submodules: &[cranelisp_types::ModDecl],
    ) -> Vec<ModuleFullPath> {
        // A refused route is the walked file's own Pass-0 error; here it only
        // leaves that alias out of the walk.
        crate::imports::install_declared_aliases(
            visiting,
            &self.aliases,
            &import_declarations(parsed, visiting),
            &export_declarations(parsed, visiting),
            submodules,
        )
        .ok();
        let mut edges = Vec::new();
        for (qualifier, span) in written_qualifiers(parsed) {
            // A qualifier naming no module gives no edge and does not pend.
            let Some(named) =
                cranelisp_types::substitute_module_alias(&self.aliases, visiting, &qualifier)
            else {
                continue;
            };
            if self.is_module_file(&named) {
                self.named_at(visiting, &named, span);
                edges.push(named);
                continue;
            }
            let owner =
                owning_module_file(&named, &|path: &ModuleFullPath| self.is_module_file(path));
            if let Some(owner) = &owner {
                self.named_at(visiting, owner, span);
            }
            edges.extend(owner);
            self.pending.push((visiting.clone(), qualifier, span));
        }
        edges
    }

    /// The pending qualifiers re-substituted through the aliases added since,
    /// as `(writer, module)` edges: the module a qualifier now names, or the
    /// owner of one still pending, which a later substitution may reveal (the
    /// walk drops an edge it has already followed).
    fn resolve_pending(&mut self) -> Vec<(ModuleFullPath, ModuleFullPath)> {
        let mut resolved = Vec::new();
        let mut pending = std::mem::take(&mut self.pending);
        let mut places = Vec::new();
        pending.retain(|(writer, qualifier, span)| {
            let Some(named) =
                cranelisp_types::substitute_module_alias(&self.aliases, writer, qualifier)
            else {
                return false;
            };
            let names_module = self.is_module_file(&named);
            let target = if names_module {
                Some(named)
            } else {
                owning_module_file(&named, &|path: &ModuleFullPath| self.is_module_file(path))
            };
            if let Some(target) = target {
                places.push((writer.clone(), target.clone(), *span));
                resolved.push((writer.clone(), target));
            }
            !names_module
        });
        self.pending = pending;
        for (writer, target, span) in places {
            self.named_at(&writer, &target, span);
        }
        resolved
    }
}

/// The longest proper prefix of `path` that names a module file: the module
/// whose mount spec §8.4.4 steps 2–3 resolve the rest of `path` through.
fn owning_module_file(
    path: &ModuleFullPath,
    is_module_file: &impl Fn(&ModuleFullPath) -> bool,
) -> Option<ModuleFullPath> {
    let mut prefix = path.as_ref();
    while let Some((shorter, _)) = prefix.rsplit_once('.') {
        prefix = shorter;
        let candidate = ModuleFullPath::from(prefix);
        if is_module_file(&candidate) {
            return Some(candidate);
        }
    }
    None
}

/// The depth-first walk of [`first_prelude_offender`].
struct OffenderWalk<'w, 'c> {
    ctx: &'w ModuleCompiler<'c>,
    qualifiers: WalkedQualifiers<'c>,
    reached_from: std::collections::HashMap<ModuleFullPath, ModuleFullPath>,
    prelude: ModuleFullPath,
}

impl OffenderWalk<'_, '_> {
    /// Walk what `visiting`, whose source is `parsed`, reaches. Its qualifiers
    /// are read after its declarations are walked, as it compiles, so a mount
    /// one of them installs is known.
    fn visit(
        &mut self,
        visiting: &ModuleFullPath,
        parsed: &[Sexp],
    ) -> Option<crate::scheduler::PreludeOffence> {
        let submodules = mod_declarations(parsed, visiting);
        let declared = file_spec_resolver(parsed, visiting);
        let (declarations, _) = declared_dependencies(
            parsed,
            visiting,
            &declared,
            DeclaredEdges::ImportsAndExports,
        );
        for next in declarations {
            if let Some(cycle) = self.follow(next, visiting) {
                return Some(cycle);
            }
        }
        for next in self.qualifiers.visit(visiting, parsed, &submodules) {
            if let Some(cycle) = self.follow(next, visiting) {
                return Some(cycle);
            }
        }
        for (writer, next) in self.qualifiers.resolve_pending() {
            if let Some(cycle) = self.follow(next, &writer) {
                return Some(cycle);
            }
        }
        None
    }

    /// Follow the edge `from -> next` the first time `next` is reached: the
    /// cycle when `next` receives the prelude, otherwise what `next` reaches.
    /// A module with no readable source is a leaf.
    fn follow(
        &mut self,
        next: ModuleFullPath,
        from: &ModuleFullPath,
    ) -> Option<crate::scheduler::PreludeOffence> {
        if next == self.prelude
            || next == *from
            || self.reached_from.contains_key(&next)
            || crate::cache::dependency_record::is_compiler_owned(&next)
        {
            return None;
        }
        self.reached_from.insert(next.clone(), from.clone());
        let parsed = parse_module_file(self.ctx, &next)?;
        if !receives_prelude(&next, &parsed) {
            return self.visit(&next, &parsed);
        }
        let mut path = vec![next.clone()];
        while let Some(previous) = self.reached_from.get(path.last()?) {
            path.push(previous.clone());
        }
        let place = written_prelude_form(&next, &parsed)
            .or(parsed.first())
            .map_or(Span::SYNTHETIC, Sexp::span);
        path.push(next);
        path.reverse();
        Some(crate::scheduler::PreludeOffence {
            cycle: crate::scheduler::CycleError { cycle: path },
            place,
        })
    }
}

/// Gate the cluster's body (Pass-1/Pass-2) on the signature barrier (S93,
/// Invariant PP; BC §6 ruling B). Returns `Ok(Some(member))` when a static
/// closure member is not yet ready at the readiness the closure records for it
/// (its publication or its completion) — the caller frees back to the pool (worker) or
/// waits (eval) and retries from the top; `Ok(None)` when the barrier is open and
/// the body may proceed.
///
/// **Worker path** (`ctx.eval_driven == false`): a pool worker MUST NOT park its
/// thread on the barrier. It calls the ATOMIC
/// `block_on_first_unready_closure_member` — which, under a SINGLE scheduler lock,
/// scans for the first unready member AND registers `module` as its waiter (the
/// requeue kernel), with no gap for `notify_typecheck_done(member)` to slip the
/// waiter-sweep through (the lost-wakeup Blocker fix) — and surfaces a `Gap`; the
/// scheduler requeues the body work when the member completes
/// (`notify_typecheck_done` → `try_unblock_locked`).
///
/// **Eval path** (`ctx.eval_driven == true`): the eval thread is the one genuine
/// waiter (it consumes no pool slot), so it blocks inside the scheduler on
/// `await_signature_barrier` until the whole closure is published, then proceeds
/// — no `Gap`, no requeue.
///
/// Because Pass-0 already drove every direct import to its terminal (done) state
/// — and a done import implies ITS imports were done — the barrier is, in the
/// common case, already open when the body boundary is reached; the gate is the
/// *structural* enforcement of "no body reads a sibling until the whole closure
/// is published" (§3.3), now locally verifiable in `process_cluster_once`
/// rather than only emergent from the per-dep Pass-0 convention.
pub(super) fn gate_body_on_signature_barrier(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    closure: &crate::scheduler::ClosureOrder,
) -> Result<Option<ModuleFullPath>, CranelispError> {
    // The root is the cluster being typechecked now; its own signatures are
    // registered by Pass 1 below, so it is never a member. Every other member
    // is read at the readiness `closure` records for it: a member on a cycle
    // of the completion graph with the root — a `super` parent among them —
    // at its publication, any other at its completion (`design/int/int.md`
    // §6.11, Route independence, rule 2).
    let deps = crate::scheduler::ClosureOrder {
        order: closure
            .order
            .iter()
            .filter(|m| *m != module)
            .cloned()
            .collect(),
        at_publication: closure.at_publication.clone(),
    };
    if deps.order.is_empty() {
        return Ok(None);
    }
    if ctx.eval_driven {
        // The eval thread genuinely waits — returns immediately when open.
        ctx.scheduler
            .await_signature_barrier(&deps)
            .map_err(CranelispError::from)?;
        return Ok(None);
    }
    // Pool worker: ATOMIC check-and-block (Blocker fix — single lock acquisition,
    // no lost-wakeup window). Under one scheduler lock the method scans for the
    // first unready member AND registers `module` as its waiter; there is no gap
    // for `notify_typecheck_done(member)` to slip the waiter-sweep through. On a
    // `Some(member)` the worker surfaces a `Gap` and frees back to the pool (the
    // requeue kernel re-queues it when the member completes); never parks a pool
    // thread. The former two-call `first_unready_closure_member` + `block_dep`
    // shape — a check-then-act across two lock acquisitions — is retired.
    ctx.scheduler
        .block_on_first_unready_closure_member_as(ctx.registration, module, &deps)
}

/// Handle an export form: each spec's module is driven for an `export`. Once
/// every one is ready, the form's mounts and re-exports install as one batch.
///
/// Each spec is resolved once against the cluster's `declared` children
/// (`design/int/int.md` §6.9); the drive may answer the target a path through
/// an export mount names, and the names install from that module.
pub(super) fn handle_export(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    specs: &[ExportSpec],
    declared: &SpecResolver,
) -> Result<BlockAction, CranelispError> {
    let mut ready = Vec::new();
    for spec in specs {
        let resolved = declared.resolve_export(spec);
        // A name-less export loads nothing and installs only its mount
        // (§8.4.0, §8.4.4): `(export [m []])` is a no-op.
        if !names_load(&spec.names) {
            ready.push(resolved);
            continue;
        }
        let asker = Asker::Export(spec.alias.clone());
        match drive_load(ctx, module, resolved.module(), asker, spec.span)? {
            Drive::Wait(dep_module) => return Ok(BlockAction::Block { dep_module }),
            Drive::Ready(source) => ready.push(resolved.reached_as(source)),
        }
    }
    // Record `D(M)` from these specs into the session-side map (FIXME 0604
    // §2.2) for the live commit gate; the background index path uses its own
    // isolated call with `None`.
    let mut routes = ModuleRoutes::recorded(ctx.symbol_tables, &ctx.current_module, declared);
    crate::imports::install_exports(
        ctx.symbol_tables,
        &ctx.current_module,
        Some((&mut routes, ctx.module_aliases)),
        ctx.prelude_fallback,
        ctx.shared_state.map(|s| &s.declared_exports),
        &ready,
    )?;
    Ok(BlockAction::Continue)
}

/// Drive one declared submodule after the parent cluster has committed its
/// own symbols (FIXME 0342), so a child's `super` import sees them. `Block`
/// when the parent waits on the child and retries.
fn drive_submodule(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    decl: &cranelisp_types::ModDecl,
) -> Result<BlockAction, CranelispError> {
    let sub_path = crate::imports::declared_child_path(module, decl.name.as_ref());
    Ok(
        match drive_load(ctx, module, &sub_path, Asker::DeclaredChild, decl.span)? {
            Drive::Ready(_) => BlockAction::Continue,
            Drive::Wait(dep_module) => BlockAction::Block { dep_module },
        },
    )
}

/// A parent is finished only when every declared child is, including a child
/// some other route already has in flight (`design/int/int.md` §6.11, Route
/// independence, rule 1). The wait is on the child's completion, not its
/// publication: a pool worker blocks on it and frees back to the pool; the
/// eval thread waits inside the scheduler. A child that stands `Failed`
/// refuses the parent with its failure, before the wait as during it, so the
/// parent's outcome does not depend on when the child failed.
fn await_in_flight_child(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    child: ModuleFullPath,
    span: Span,
) -> Result<BlockAction, CranelispError> {
    ctx.scheduler
        .refuse_failed_dependency_as(ctx.registration, module, &child, span)?;
    let in_flight = ctx
        .scheduler
        .module_pool(&child)
        .is_some_and(|pool| !pool.is_terminal_typecheck());
    if !in_flight {
        return Ok(BlockAction::Continue);
    }
    let completion = crate::scheduler::ClosureOrder {
        order: vec![child.clone()],
        at_publication: BTreeSet::new(),
    };
    if ctx.eval_driven {
        if let Err(error) = ctx.scheduler.await_signature_barrier(&completion) {
            ctx.scheduler
                .refuse_failed_dependency_as(ctx.registration, module, &child, span)?;
            return Err(error.into());
        }
        return Ok(BlockAction::Continue);
    }
    Ok(
        match ctx.scheduler.block_on_first_unready_closure_member_as(
            ctx.registration,
            module,
            &completion,
        )? {
            Some(dep_module) => BlockAction::Block { dep_module },
            None => BlockAction::Continue,
        },
    )
}

/// Drive all of `module`'s declared submodules to typecheck readiness AFTER the
/// parent cluster has committed its symbols (FIXME 0342). Returns the first
/// submodule that needed loading (so the caller surfaces a `Gap` and retries the
/// cluster from the top); `None` when every submodule is already live. The
/// cluster's retry-from-top makes this drain one submodule per pass — idempotent
/// (`drive_submodule` skips already-loaded ones). Each child that answers ready
/// is recorded in `turn`, a REPL unit's record.
pub(super) fn drive_submodules(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    mut turn: Option<&mut crate::session_v4::TurnDefinitions>,
) -> Result<Option<ModuleFullPath>, CranelispError> {
    // Snapshot the decls — `drive_submodule` borrows `ctx` mutably (registers
    // modules), so we cannot hold a `submodules` borrow across the call.
    let decls: Vec<cranelisp_types::ModDecl> = match ctx.symbol_tables.get(module) {
        Some(st) => st.submodules.clone(),
        None => return Ok(None),
    };
    for decl in &decls {
        let child = crate::imports::declared_child_path(module, decl.name.as_ref());
        let accepted = turn
            .as_deref()
            .is_some_and(|turn| turn.accepts_failed_child(&child));
        if !accepted && let BlockAction::Block { dep_module } = drive_submodule(ctx, module, decl)?
        {
            return Ok(Some(dep_module));
        }
        if let Some(turn) = turn.as_deref_mut() {
            turn.child_completed(&decl.name);
        }
    }
    Ok(None)
}

/// Single-source the per-module implicit-prelude fallback bit (S78 §2.7;
/// FIXME 0516 fold-in). The bit is ON iff the module is neither `prelude`
/// itself nor explicitly references prelude in an `import`/`export` form
/// (§8.8.1 — an explicit reference suppresses the implicit fallback). Both
/// arms of [`super::process_cluster_once`] call this — the ONE spot the two
/// arms write the same invariant (Principle 7); `fresh` selects the write
/// discipline:
///
/// - `fresh == true` (Replace / batch recompile): the module's table is being
///   rebuilt, so recompute from scratch. Writes the ON bit when the module
///   neither is nor references prelude; leaves the entry absent otherwise
///   (absence-is-OFF) — behaviour-identical to the former
///   `inject_prelude_if_needed` ON-path set.
/// - `fresh == false` (Additive / REPL eval): the bit was set ON at the
///   module's startup compile and module state persists across turns, so apply
///   only the incremental OFF delta — a later form that newly references
///   prelude turns the implicit fallback OFF for this module.
pub(super) fn ensure_prelude_bit(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    sexps: &[Sexp],
    fresh: bool,
) {
    let prelude_path = prelude_module();
    if fresh {
        if *module != prelude_path && !sexps_reference_prelude(sexps) {
            ctx.prelude_fallback.insert(module.clone(), true);
        }
    } else if sexps_reference_prelude(sexps) {
        ctx.prelude_fallback.insert(module.clone(), false);
    }
}

/// Make the prelude ready for a module that receives it, before any of the
/// module's own imports is read (spec §8.8.1; `design/int/s130-src-defects.md`
/// §38). A prelude that is usable needs nothing. Otherwise a module that is
/// the cycle's first offender is refused ([`prelude_offence`]), and any other
/// with the implicit import loads the prelude and waits for it, as a written
/// import does; a written import makes its own wait.
///
/// The prelude is *usable* when its generation has published and the reload
/// under way, if there is one, will not rebuild it after this module
/// (`later_members`). A module rebuilt before the prelude does not wait for
/// it: the reload starts that rebuild only once this one ends.
///
/// `Some(prelude)` is the dependency the cluster retries after. The module
/// fallback bit is [`ensure_prelude_bit`]'s; nothing here installs a name.
pub(super) fn inject_prelude_if_needed(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    sexps: &[Sexp],
    later_members: Option<&BTreeSet<ModuleFullPath>>,
) -> Result<Option<ModuleFullPath>, CranelispError> {
    if !receives_prelude(module, sexps) {
        return Ok(None);
    }
    let prelude_path = prelude_module();
    let rebuilt_later = later_members.is_some_and(|later| later.contains(&prelude_path));
    if !rebuilt_later && fq_module_is_loaded(ctx, &prelude_path) {
        return Ok(None);
    }
    if let Some(offence) = prelude_offence(ctx, module) {
        return Err(offence.refusal());
    }
    if sexps_reference_prelude(sexps) {
        return Ok(None);
    }
    if ctx.symbol_tables.contains_key(&prelude_path) {
        // A table does not mean the prelude compiled: a failed rebuild leaves
        // a fresh one.
        ctx.scheduler.refuse_failed_dependency_as(
            ctx.registration,
            module,
            &prelude_path,
            Span::SYNTHETIC,
        )?;
        if rebuilt_later {
            return Ok(None);
        }
    } else {
        // Without a prelude file there is nothing to receive: every bare-name
        // probe of the prelude misses (spec §8.8.3).
        let Some(prelude_file) =
            crate::session_setup::resolve_prelude(ctx.project_root, ctx.lib_dirs)
        else {
            return Ok(None);
        };
        match try_cache_hit_load(ctx, &prelude_path, &prelude_file)? {
            CacheRestore::Satisfied => return Ok(None),
            CacheRestore::InFlight => {}
            CacheRestore::Miss(claim) => {
                let read_error = |e: std::io::Error| CranelispError::ModuleError {
                    message: format!("cannot read prelude '{}': {e}", prelude_file.display()),
                    location: ErrorLocation::from_span_file(
                        Span::SYNTHETIC,
                        Some(prelude_file.clone()),
                    ),
                };
                load_fresh(
                    ctx,
                    Some(module),
                    &prelude_path,
                    &prelude_file,
                    claim,
                    read_error,
                )?;
            }
        }
    }
    block_dep(ctx, module, &prelude_path, Span::SYNTHETIC)?;
    Ok(Some(prelude_path))
}

/// Check whether a module's source sexps contain an explicit reference to
/// `prelude` in an import or export form (spec §8.8.1).
pub(super) fn sexps_reference_prelude(sexps: &[Sexp]) -> bool {
    for sexp in sexps {
        let Sexp::List(items, _) = sexp else { continue };
        if items.len() < 2 {
            continue;
        }
        let Sexp::Symbol(head, _, _) = &items[0] else {
            continue;
        };
        if head.as_str() != "import" && head.as_str() != "export" {
            continue;
        }
        // Check each import/export spec for a module path of "prelude".
        // Import/export specs use brackets: (import [module [names...]])
        // The inner spec is Sexp::Bracket, not Sexp::List.
        for spec_sexp in &items[1..] {
            let spec_items = match spec_sexp {
                Sexp::Bracket(items, _) => items,
                Sexp::List(items, _) => items,
                _ => continue,
            };
            if spec_items.is_empty() {
                continue;
            }
            let module_name = match &spec_items[0] {
                Sexp::Symbol(name, _, _) => Some(name.as_str()),
                // Aliased form: [(module alias) [...]] or ((module alias) [...])
                Sexp::Bracket(alias_items, _) | Sexp::List(alias_items, _)
                    if !alias_items.is_empty() =>
                {
                    match &alias_items[0] {
                        Sexp::Symbol(name, _, _) => Some(name.as_str()),
                        _ => None,
                    }
                }
                _ => None,
            };
            if module_name == Some("prelude") {
                return true;
            }
        }
    }
    false
}

// spec: spec/08-modules.md §8.11.2 item 1, §8.11.2.1 — a bare module name in
// `import` names the current module's child only when that module declares
// `(mod name)`, wherever the declaration sits in the cluster or in an earlier
// turn; a file-backed `a/q.cl` alone does not make `q` a child.
#[cfg(test)]
mod bare_module_name_tests {
    use super::*;
    use crate::code::SessionSymbolTable;
    use crate::scheduler::CompileScheduler;
    use cranelisp_types::{ModDecl, ModuleName, ModuleStrategy, Visibility};

    /// A project directory holding `files`, and the session state one cluster
    /// prologue for module `a` runs against.
    struct Project {
        dir: tempfile::TempDir,
        tables: dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
        next_type_id: std::sync::atomic::AtomicU32,
        scheduler: CompileScheduler,
        products: dashmap::DashMap<ModuleFullPath, crate::session_v4::TypecheckProduct>,
        aliases: cranelisp_types::ModuleAliases,
        fallback: cranelisp_typecheck::PreludeFallback,
    }

    impl Project {
        fn new(files: &[(&str, &str)]) -> Self {
            let dir = tempfile::tempdir().unwrap();
            for (path, source) in files {
                let path = dir.path().join(path);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, source).unwrap();
            }
            Project {
                dir,
                tables: dashmap::DashMap::new(),
                next_type_id: std::sync::atomic::AtomicU32::new(0),
                scheduler: CompileScheduler::new(),
                products: dashmap::DashMap::new(),
                aliases: Default::default(),
                fallback: Default::default(),
            }
        }

        /// Record `(mod name)` on `a`'s table, as an earlier turn would.
        fn record_earlier_declaration(&self, name: &str) {
            self.record_declaration(&ModuleFullPath::from("a"), name);
        }

        /// Record `(mod name)` on `parent`'s table.
        fn record_declaration(&self, parent: &ModuleFullPath, name: &str) {
            cranelisp_types::ensure_module_exists(&self.tables, parent);
            self.tables
                .get_mut(parent)
                .unwrap()
                .submodules
                .push(ModDecl {
                    name: ModuleName::from(name),
                    visibility: Visibility::Public,
                    inline_body: None,
                    span: Span::SYNTHETIC,
                });
        }

        /// The session state one cluster of `module` runs against.
        fn ctx(&self, module: &ModuleFullPath) -> ModuleCompiler<'_> {
            ModuleCompiler {
                symbol_tables: &self.tables,
                next_type_id: &self.next_type_id,
                module_aliases: &self.aliases,
                prelude_fallback: &self.fallback,
                check_state: cranelisp_typecheck::CheckState::new(module.clone()),
                current_module: module.clone(),
                scheduler: &self.scheduler,
                typecheck_products: &self.products,
                introspection: None,
                lib_dirs: &[],
                platform_dirs: &[],
                project_root: self.dir.path(),
                shared_state: None,
                eval_driven: true,
                registration: None,
            }
        }

        /// Run `a`'s cluster prologue over `source`: `Ok(Some(dep))` names the
        /// dependency its import blocked on.
        #[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
        fn prologue(&self, source: &str) -> Result<Option<ModuleFullPath>, CranelispError> {
            let a = ModuleFullPath::from("a");
            // A cluster runs in a module whose table is visible.
            cranelisp_types::ensure_module_exists(&self.tables, &a);
            let mut ctx = self.ctx(&a);
            let sexps = cranelisp_frontend::parse(source).unwrap();
            super::super::run_cluster_prologue(
                &mut ctx,
                &a,
                (&sexps, None),
                (ModuleStrategy::Additive, None),
                None,
            )
        }

        /// The static import closure of `root`'s own file, with `root`'s
        /// fallback bit set as its source implies (spec §8.8.1).
        #[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
        fn static_closure_of(
            &self,
            root: &str,
        ) -> Result<Option<crate::scheduler::ClosureOrder>, CranelispError> {
            let root = module(root);
            let sexps = parse_module_file(&self.ctx(&root), &root).unwrap_or_default();
            if source_prelude_edge(&root, &sexps, true).is_some() {
                self.fallback.insert(root.clone(), true);
            }
            let ctx = self.ctx(&root);
            let declared = cluster_spec_resolver(&ctx, &root, &sexps);
            static_import_closure(
                &ctx,
                &root,
                (&sexps, None),
                &declared,
                ModuleStrategy::Replace,
            )
        }

        /// The error a failed whole-source attempt of `root`'s own file
        /// reports in place of `error`, with `root`'s fallback bit set as its
        /// source implies.
        fn failed_attempt_error(&self, root: &str, error: &str) -> String {
            let root = module(root);
            let sexps = parse_module_file(&self.ctx(&root), &root).unwrap_or_default();
            if source_prelude_edge(&root, &sexps, true).is_some() {
                self.fallback.insert(root.clone(), true);
            }
            let prefix = super::super::ExpandedPrefix::resuming(
                &crate::scheduler::SourceContinuation::source(sexps.clone()),
                self.ctx(&root).scheduler.readiness_observation(),
            );
            super::super::fail_whole_source_attempt(
                &self.ctx(&root),
                &root,
                &sexps,
                &prefix,
                CranelispError::TypeError {
                    message: error.to_string(),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                },
            )
            .to_string()
        }
    }

    fn module(path: &str) -> ModuleFullPath {
        ModuleFullPath::from(path)
    }

    // spec: spec/08-modules.md §8.2.5 — the refusal of a missing declared
    // child names the file it was expected in, beside the declaring file.
    #[test]
    fn missing_declared_child_refusal_names_the_expected_file() {
        let project = Project::new(&[("a.cl", "(mod q)\n"), ("lib/a/q.cl", "(defn g [] 1)\n")]);
        let parent = module("a");
        project.record_declaration(&parent, "q");
        match drive_submodules(&mut project.ctx(&parent), &parent, None) {
            Err(CranelispError::ModuleError { message, .. }) => {
                let expected = project.dir.path().join("a").join("q.cl");
                assert!(
                    message.contains(&expected.display().to_string()),
                    "{message}"
                );
            }
            other => panic!("expected the declared child to be refused, got {other:?}"),
        }
    }

    // spec: spec/08-modules.md §8.11.2.1 — a `mod` declaration installs no
    // short name: inside `a`, `(import [q [g]])` names the top-level `q`
    // whether the declaration comes after it in the cluster or was recorded
    // by an earlier turn (int §6.9.8 row 1).
    #[test]
    fn import_of_a_declared_childs_name_names_the_top_level_module() {
        let files = [("a/q.cl", "(defn g [] 11)\n"), ("q.cl", "(defn g [] 99)\n")];
        let later_in_cluster = Project::new(&files);
        assert_eq!(
            later_in_cluster
                .prologue("(import [q [g]])\n(mod q)\n")
                .unwrap(),
            Some(module("q"))
        );
        let earlier_turn = Project::new(&files);
        earlier_turn.record_earlier_declaration("q");
        assert_eq!(
            earlier_turn.prologue("(import [q [g]])\n").unwrap(),
            Some(module("q"))
        );
        let full_path = Project::new(&files);
        assert_eq!(
            full_path.prologue("(mod q)\n(import [a.q [g]])\n").unwrap(),
            Some(module("a.q")),
            "control: the child by its full path"
        );
    }

    // spec: spec/08-modules.md §8.11.2.1 — with only the child's file, a
    // declared child's bare name is refused at once as a missing top-level
    // module (cell C6's shape).
    #[test]
    fn declared_childs_name_with_no_top_level_module_is_refused() {
        let project = Project::new(&[("a/q.cl", "(defn g [] 11)\n")]);
        match project.prologue("(mod q)\n(import [q [g]])\n") {
            Err(CranelispError::ModuleError { message, .. }) => assert!(
                message.contains("'q' not found") && !message.contains("a.q"),
                "the refusal names the top-level module: {message}"
            ),
            other => panic!("expected the top-level `q` to be missing, got {other:?}"),
        }
    }

    /// `a` declares `(mod q)`, with `a.q.r` on disk.
    fn alias_led_project() -> Project {
        Project::new(&[("a/q.cl", "(mod r)\n"), ("a/q/r.cl", "(defn h [] 11)\n")])
    }

    /// The edges the static closure and a failed attempt read from `a`'s
    /// `source`.
    fn declared_edges_of(project: &Project, source: &str) -> Vec<ModuleFullPath> {
        let a = module("a");
        cranelisp_types::ensure_module_exists(&project.tables, &a);
        let sexps = cranelisp_frontend::parse(source).unwrap();
        let ctx = project.ctx(&a);
        let resolver = cluster_spec_resolver(&ctx, &a, &sexps);
        declared_dependencies(&sexps, &a, &resolver, DeclaredEdges::ImportsAndExports).0
    }

    // spec: spec/08-modules.md §8.11.2.1, §8.3.4 — inside `a`, after
    // `(import [(a.q p) []])`, `(import [p.r [h]])` addresses `a.q.r`: the
    // drive is asked for `a.q.r` and the static closure's edge is `a.q.r`,
    // with the alias before or after the import in the cluster; the full
    // spelling is the control (int §6.9.7, §6.9.8 row 6).
    #[test]
    fn alias_led_import_is_one_module_at_the_drive_and_the_edges() {
        for source in [
            "(mod q)\n(import [(a.q p) []])\n(import [p.r [h]])\n",
            "(mod q)\n(import [p.r [h]])\n(import [(a.q p) []])\n",
            "(mod q)\n(import [a.q.r [h]])\n",
        ] {
            assert_eq!(
                alias_led_project().prologue(source).unwrap(),
                Some(module("a.q.r")),
                "the drive: {source}"
            );
            assert_eq!(
                declared_edges_of(&alias_led_project(), source),
                vec![module("a.q.r")],
                "the edges: {source}"
            );
        }
    }

    // spec: spec/08-modules.md §8.11.2.1, §8.5.4 edge 2 — the drive takes the
    // module the spec resolver answers and reads it through no alias again:
    // with no files, `(import [p.r [h]])` after the self-led alias
    // `(import [(p.x p) []])` names `p.x.r` and is refused as that missing
    // module, located at the import (int §6.9.7).
    #[test]
    fn drive_refuses_a_resolved_path_without_rereading_a_self_led_alias() {
        let project = Project::new(&[]);
        match project.prologue("(import [(p.x p) []])\n(import [p.r [h]])\n") {
            Err(CranelispError::ModuleError { message, location }) => {
                assert!(message.contains("'p.x.r' not found"), "{message}");
                assert_ne!(location.span, Span::SYNTHETIC, "located: {message}");
            }
            other => panic!("expected `p.x.r` to be missing, got {other:?}"),
        }
    }

    // spec: spec/08-modules.md §8.11.2.1 — with aliases `p` → `b` and
    // `b` → `c` and only `c/r.cl` on disk, `(import [p.r [h]])` names `b.r`:
    // the drive refuses `b.r` rather than loading `c.r`, so the module it
    // asks for and the spec's edge agree (int §6.9.7).
    #[test]
    fn drive_and_edge_agree_on_an_alias_led_path() {
        let source = "(import [(b p) []])\n(import [(c b) []])\n(import [p.r [h]])\n";
        let project = Project::new(&[("c/r.cl", "(defn h [] 13)\n")]);
        match project.prologue(source) {
            Err(CranelispError::ModuleError { message, .. }) => {
                assert!(message.contains("'b.r' not found"), "{message}")
            }
            other => panic!("expected `b.r` to be missing, got {other:?}"),
        }
        assert!(
            !project.tables.contains_key(&module("c.r")),
            "`c.r` is not loaded"
        );
        let project = Project::new(&[("c/r.cl", "(defn h [] 13)\n")]);
        assert_eq!(declared_edges_of(&project, source), vec![module("b.r")]);
    }

    /// Each `(owner, mount, target)` as a loaded owner's export mount: its
    /// table exists and its `Public` alias entry is written, as Pass 0 leaves
    /// them.
    fn install_loaded_mounts(project: &Project, mounts: &[(&str, &str, &str)]) {
        for (owner, mount, target) in mounts {
            cranelisp_types::ensure_module_exists(&project.tables, &module(owner));
            project.aliases.insert(
                cranelisp_types::module_alias_key(&module(owner), mount),
                cranelisp_types::ModuleAliasEntry::new(
                    module(target),
                    Visibility::Public,
                    Span::SYNTHETIC,
                ),
            );
        }
    }

    // spec: spec/08-modules.md §8.4.4, §8.5.4 edge 2 — with `p` mounting
    // `q.t` as `s` and `q` mounting `p.s` as `t`, both loaded and no file or
    // table for either path, `(import [p.s [h]])` terminates with a located
    // refusal naming the cycle rather than exhausting the stack.
    #[test]
    fn drive_refuses_a_mount_cycle_with_a_located_error() {
        let project = Project::new(&[
            ("p.cl", "(export [(q.t s) []])\n(defn f [] 1)\n"),
            ("q.cl", "(export [(p.s t) []])\n(defn g [] 2)\n"),
        ]);
        install_loaded_mounts(&project, &[("p", "s", "q.t"), ("q", "t", "p.s")]);
        match project.prologue("(import [p.s [h]])\n") {
            Err(CranelispError::ModuleError { message, location }) => {
                assert!(
                    message.contains("'p.s'") && message.contains("cycle"),
                    "{message}"
                );
                assert_ne!(location.span, Span::SYNTHETIC, "located: {message}");
            }
            other => panic!("expected a mount-cycle refusal, got {other:?}"),
        }
    }

    fn mounts(entries: &[(String, String, String)]) -> cranelisp_types::ModuleAliases {
        let aliases = cranelisp_types::ModuleAliases::default();
        for (owner, mount, target) in entries {
            aliases.insert(
                cranelisp_types::module_alias_key(&module(owner), mount),
                cranelisp_types::ModuleAliasEntry::new(
                    module(target),
                    Visibility::Public,
                    Span::SYNTHETIC,
                ),
            );
        }
        aliases
    }

    fn owned(entries: &[(&str, &str, &str)]) -> Vec<(String, String, String)> {
        entries
            .iter()
            .map(|(o, m, t)| (o.to_string(), m.to_string(), t.to_string()))
            .collect()
    }

    /// The walk of `dep` under `entries`, with `present` the paths a table or
    /// file holds. Run on its own thread, so a walk without a bound fails the
    /// row rather than hanging the suite.
    fn walk(entries: Vec<(String, String, String)>, dep: &str, present: Vec<String>) -> MountWalk {
        let dep = module(dep);
        let (answer, answered) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let aliases = mounts(&entries);
            let found = walk_mounts(
                &aliases,
                &dep,
                |path| present.iter().any(|p| p == path.as_ref()),
                cranelisp_types::CHAIN_FOLLOW_DEPTH_LIMIT,
            );
            let _ = answer.send(found);
        });
        answered
            .recv_timeout(std::time::Duration::from_secs(5))
            .expect("the walk answered within five seconds")
    }

    // spec: spec/08-modules.md §8.6.6 — row 1 of
    // `design/int/s130-src-defects.md` §4.2: a mount whose target extends its
    // own path grows the path at every hop; the walk is unsettled.
    #[test]
    fn a_self_extending_mount_walk_is_unsettled() {
        let MountWalk::Unsettled(hops) = walk(owned(&[("p", "s", "p.s.a")]), "p.s", vec![]) else {
            panic!("expected an unsettled walk");
        };
        let first: Vec<&str> = hops.iter().take(3).map(|hop| hop.as_ref()).collect();
        assert_eq!(first, ["p.s", "p.s.a", "p.s.a.a"]);
        assert_eq!(hops.len(), cranelisp_types::CHAIN_FOLLOW_DEPTH_LIMIT + 1);
    }

    // spec: spec/08-modules.md §8.6.6 — row 2, the boundary pair: a chain of
    // distinct mounts `mN.x` -> `mN+1.x` settles in exactly the limit's hops;
    // one hop more is unsettled.
    #[test]
    fn a_mount_walk_settles_within_the_limit_and_not_one_hop_past_it() {
        let limit = cranelisp_types::CHAIN_FOLLOW_DEPTH_LIMIT;
        let chain: Vec<(String, String, String)> = (0..=limit)
            .map(|n| (format!("m{n}"), "x".to_string(), format!("m{}.x", n + 1)))
            .collect();
        assert_eq!(
            walk(chain.clone(), "m0.x", vec![format!("m{limit}.x")]),
            MountWalk::Settled(Some(module(&format!("m{limit}.x"))))
        );
        assert!(matches!(
            walk(chain, "m0.x", vec![format!("m{}.x", limit + 1)]),
            MountWalk::Unsettled(_)
        ));
    }

    // spec: spec/08-modules.md §8.6.6 — row 3: growth across two modules'
    // mounts, which no one declaration sees, is unsettled.
    #[test]
    fn cross_module_mount_growth_is_unsettled() {
        let entries = owned(&[("p", "s", "q.t.x"), ("q", "t", "p.s.y")]);
        assert!(matches!(
            walk(entries, "p.s.z", vec![]),
            MountWalk::Unsettled(_)
        ));
    }

    // spec: spec/08-modules.md §8.6.6 — row 4, negative legs: a mount down
    // `p`'s subtree or to an unrelated path stops at once; an exact cycle
    // keeps the cycle answer; a self-led mount whose first hop is present
    // settles there.
    #[test]
    fn bounded_mount_walks_keep_their_own_answers() {
        assert_eq!(
            walk(owned(&[("p", "s", "p.k")]), "p.s", vec![]),
            MountWalk::Settled(Some(module("p.k")))
        );
        assert_eq!(
            walk(owned(&[("p", "s", "zz.a")]), "p.s", vec![]),
            MountWalk::Settled(Some(module("zz.a")))
        );
        assert!(matches!(
            walk(
                owned(&[("p", "s", "q.t"), ("q", "t", "p.s")]),
                "p.s",
                vec![]
            ),
            MountWalk::Cycle(_)
        ));
        assert_eq!(
            walk(
                owned(&[("p", "s", "p.s.a")]),
                "p.s",
                vec!["p.s.a".to_string()]
            ),
            MountWalk::Settled(Some(module("p.s.a")))
        );
    }

    // spec: spec/08-modules.md §8.6.6 — row 5: the drive refuses an import of
    // a self-extending mount at the import's span, and loads nothing.
    #[test]
    fn drive_refuses_a_self_extending_mount_at_the_import() {
        let project = Project::new(&[("p.cl", "(export [(p.s.a s) []])\n(defn f [] 1)\n")]);
        install_loaded_mounts(&project, &[("p", "s", "p.s.a")]);
        match project.prologue("(import [p.s [h]])\n") {
            Err(CranelispError::ModuleError { message, location }) => {
                assert!(
                    message.contains("module 'p.s' not found (imported by")
                        && message.contains("do not settle within 10 steps")
                        && message.contains("p.s -> p.s.a -> p.s.a.a -> …"),
                    "{message}"
                );
                assert_ne!(location.span, Span::SYNTHETIC, "located: {message}");
            }
            other => panic!("expected the unsettled-mount refusal, got {other:?}"),
        }
        assert!(
            !project
                .tables
                .iter()
                .any(|table| table.key().as_ref().starts_with("p.s")),
            "the walk loaded nothing"
        );
    }

    // spec: spec/08-modules.md §8.4.4 — control: a two-hop acyclic chain of
    // mounts, `p.s` → `q.t` → `z`, is driven to `z`.
    #[test]
    fn drive_follows_a_two_hop_mount_chain() {
        let project = Project::new(&[
            ("p.cl", "(export [(q.t s) []])\n"),
            ("q.cl", "(export [(z t) []])\n"),
            ("z.cl", "(defn h [] 3)\n"),
        ]);
        install_loaded_mounts(&project, &[("p", "s", "q.t"), ("q", "t", "z")]);
        assert_eq!(
            project.prologue("(import [p.s [h]])\n").unwrap(),
            Some(module("z"))
        );
    }

    // spec: spec/08-modules.md §8.3.8 — in a top-level module `u` beside a
    // top-level `super.cl`, `super/f` names no module: the begin-split
    // discovery, a failed attempt's dependencies and the static walk give no
    // module, edge or pending entry, and the drive refuses `super` and loads
    // nothing. In `a.b` each names `a` (int §6.9.8 row 9).
    #[test]
    fn super_in_a_top_level_module_names_no_module_to_the_walk_callers() {
        let project = Project::new(&[
            ("super.cl", "(defn f [] 42)\n"),
            ("a.cl", "(defn f [] 7)\n"),
        ]);
        let forms = cranelisp_frontend::parse("(super/f)").unwrap();
        let named = |referrer: &str| {
            let referrer = module(referrer);
            let references: Vec<ModuleFullPath> =
                qualified_references(&project.aliases, &referrer, &forms[0])
                    .into_iter()
                    .map(|(named, _)| named)
                    .collect();
            let modules: Vec<ModuleFullPath> =
                qualified_modules(&project.aliases, &referrer, &forms)
                    .into_iter()
                    .collect();
            let ctx = project.ctx(&referrer);
            let mut walk = WalkedQualifiers::new(&ctx);
            let mut edges = walk.visit(&referrer, &forms, &[]);
            edges.extend(walk.resolve_pending().into_iter().map(|(_, next)| next));
            (references, modules, edges)
        };
        let none: Vec<ModuleFullPath> = Vec::new();
        assert_eq!(named("u"), (none.clone(), none.clone(), none));
        let a = vec![module("a")];
        assert_eq!(named("a.b"), (a.clone(), a.clone(), a), "the negative leg");

        let u = module("u");
        cranelisp_types::ensure_module_exists(&project.tables, &u);
        let outcome = drive_through_mount(
            &mut project.ctx(&u),
            &u,
            &module("super"),
            Asker::Reference,
            Span::SYNTHETIC,
        );
        assert!(outcome.is_err(), "the drive refuses `super`");
        assert!(
            !project.tables.contains_key(&module("super")),
            "`super.cl` is not loaded"
        );
    }

    /// Root `q.cl` imports `a`; `a/q.cl` imports nothing.
    fn root_q_importing_a() -> Project {
        Project::new(&[
            ("a/q.cl", "(defn g [] 11)\n"),
            ("q.cl", "(import [a [h]])\n(defn g [] 99)\n"),
        ])
    }

    // spec: spec/08-modules.md §8.11.2.1 — beside `(mod q)`, the static
    // closure follows `q` to the top-level module, so the cycle through it
    // is found; the child's full path is the control with no cycle.
    #[test]
    fn static_closure_of_a_declared_childs_name_reaches_the_root_cycle() {
        match root_q_importing_a().prologue("(mod q)\n(import [q [g]])\n(defn h [] (g))\n") {
            Err(CranelispError::ModuleError { message, .. }) => assert!(
                message.contains("circular dependency detected: a -> q -> a"),
                "{message}"
            ),
            other => panic!("expected the root `q` cycle, got {other:?}"),
        }
        let outcome =
            root_q_importing_a().prologue("(mod q)\n(import [a.q [g]])\n(defn h [] (g))\n");
        assert_eq!(outcome.unwrap(), Some(module("a.q")));
    }

    #[test]
    fn static_closure_of_an_undeclared_name_reaches_the_root_cycle() {
        match root_q_importing_a().prologue("(import [q [g]])\n(defn h [] (g))\n") {
            Err(CranelispError::ModuleError { message, .. }) => assert!(
                message.contains("circular dependency detected: a -> q -> a"),
                "{message}"
            ),
            other => panic!("expected the root `q` cycle, got {other:?}"),
        }
    }

    // spec: design/int/repl-lifecycle.md §1.2.1 — the static import-closure
    // gate records the next module on the cycle the module closed.
    #[test]
    fn static_closure_cycle_records_the_next_module_as_failure_dependency() {
        let project = root_q_importing_a();
        project
            .scheduler
            .register_module(module("a"), std::sync::Arc::from(Vec::new()), false);
        assert!(
            project
                .prologue("(import [q [g]])\n(defn h [] (g))\n")
                .is_err()
        );
        assert_eq!(
            project.scheduler.failure_dependencies(&module("a")),
            BTreeSet::from([module("q")])
        );
    }

    fn cycle_message(
        outcome: Result<Option<crate::scheduler::ClosureOrder>, CranelispError>,
    ) -> String {
        match outcome {
            Err(CranelispError::ModuleError { message, .. }) => message,
            other => panic!("expected a cycle, got {other:?}"),
        }
    }

    /// A project whose prelude imports `x`, and a third module `c`; `x`
    /// carries the fallback bit unless it null-imports the prelude.
    fn prelude_importing_x(x_opted_out: bool) -> Project {
        let x = if x_opted_out {
            "(import [prelude []])\n(defn one [] 1)\n"
        } else {
            "(defn one [] 1)\n"
        };
        Project::new(&[
            ("prelude.cl", "(import [x [one]])\n"),
            ("x.cl", x),
            ("c.cl", "(defn c [] 1)\n"),
        ])
    }

    // spec: spec/08-modules.md §8.8.1, §8.10.2; design/int/s130-src-defects.md
    // §38, PR1i — a cycle of imports through the prelude is not the static
    // gate's, whichever module it starts from, so the module at fault is
    // refused and not the one that asks; a cycle without the prelude is
    // refused as ever, beside one through it too.
    #[test]
    fn static_closure_leaves_a_cycle_through_the_prelude() {
        for root in ["prelude", "x", "c"] {
            for opted_out in [false, true] {
                let closure = prelude_importing_x(opted_out).static_closure_of(root);
                assert!(closure.is_ok(), "{root} {opted_out}: {closure:?}");
            }
        }
        for prelude in ["(defn two [] 2)\n", "(import [a [one]])\n"] {
            let project = Project::new(&[
                ("prelude.cl", prelude),
                ("a.cl", "(import [b [two]])\n(defn one [] 1)\n"),
                ("b.cl", "(import [a [one]])\n(defn two [] 2)\n"),
            ]);
            let message = cycle_message(project.static_closure_of("a"));
            assert!(
                message.contains("circular dependency detected: a -> b -> a"),
                "{prelude}: {message}"
            );
        }
    }

    // spec: design/int/int.md §6.12 (The barrier does not wait on the edge) —
    // the signature barrier's members for a root with the bit on and no
    // imports exclude the prelude.
    #[test]
    fn static_closure_barrier_members_exclude_the_prelude() {
        let closure = prelude_importing_x(true).static_closure_of("c").unwrap();
        let members = closure.map(|closure| closure.order).unwrap_or_default();
        assert!(!members.contains(&module("prelude")), "{members:?}");
    }

    const X_FAILS_ON_P: &str = "(defn get [:P p] (P.n p))\n(defn one [] 3)\n";
    const P_UNKNOWN: &str = "unknown type `P`";

    // spec: spec/08-modules.md §8.5.4 item 6, §8.10.1; design/int/int.md §6.12
    // (cycle precedence) — `x`, with the bit on, failing on a prelude type
    // while the prelude reaches it through `export`, a qualified reference, or
    // another module's import, reports the cycle instead of its own error.
    #[test]
    fn failed_attempt_reached_by_the_prelude_reports_the_cycle() {
        for (prelude, extra, cycle) in [
            (
                "(export [x [one]])\n(deftype P [:Int n])\n",
                None,
                "x -> prelude -> x",
            ),
            (
                "(deftype P [:Int n])\n(defn pone [] (x/one))\n",
                None,
                "x -> prelude -> x",
            ),
            (
                "(export [a [f]])\n(deftype P [:Int n])\n",
                Some((
                    "a.cl",
                    "(import [prelude []])\n(import [x [one]])\n(defn f [] (one))\n",
                )),
                "x -> prelude -> a -> x",
            ),
        ] {
            let mut files = vec![("prelude.cl", prelude), ("x.cl", X_FAILS_ON_P)];
            files.extend(extra);
            let message = Project::new(&files).failed_attempt_error("x", P_UNKNOWN);
            assert!(
                message.contains(&format!("circular dependency detected: {cycle}")),
                "{prelude}: {message}"
            );
        }
    }

    // spec: spec/08-modules.md §8.5.4 item 6; design/int/int.md §6.12 (Aliases
    // come from the walked file) — `a` reaches `x` only as `y/one` through its
    // own `(import [(x y) []])`; with no alias in the session carrier, as before
    // `a`'s Pass 0 runs, the walk still reports the cycle through `a`.
    #[test]
    fn failed_attempt_reached_through_a_walked_file_s_own_alias_reports_the_cycle() {
        let project = Project::new(&[
            ("prelude.cl", "(export [a [f]])\n(deftype P [:Int n])\n"),
            (
                "a.cl",
                "(import [prelude []])\n(import [(x y) []])\n(defn f [] (y/one))\n",
            ),
            ("x.cl", X_FAILS_ON_P),
        ]);
        assert!(project.aliases.is_empty(), "precondition: no session alias");
        let message = project.failed_attempt_error("x", P_UNKNOWN);
        assert!(
            message.contains("circular dependency detected: x -> prelude -> a -> x"),
            "{message}"
        );
    }

    // spec: spec/08-modules.md §8.5.4 item 6, §8.4.4; design/int/int.md §6.12
    // (a qualifier through another module's mount resolves at the fixpoint) —
    // the prelude writes `p.s/one` before the walk visits `p`, whose name-less
    // `(export [(x s) []])` mounts `x` as `s`; the walk visits the prelude
    // first, so the qualifier resolves only once `p`'s aliases join the set.
    #[test]
    fn failed_attempt_reached_through_a_later_walked_mount_reports_the_cycle() {
        let project = Project::new(&[
            (
                "prelude.cl",
                "(import [p [f]])\n(deftype P [:Int n])\n(defn reach [] (p.s/one))\n",
            ),
            (
                "p.cl",
                "(import [prelude []])\n(export [(x s) []])\n(defn f [] 1)\n",
            ),
            ("x.cl", X_FAILS_ON_P),
        ]);
        let message = project.failed_attempt_error("x", P_UNKNOWN);
        assert!(
            message.contains("circular dependency detected: x -> prelude -> x"),
            "{message}"
        );
    }

    // spec: spec/08-modules.md §8.4.4 steps 2–3; design/int/int.md §6.12 — a
    // qualifier that names no module file is followed to its owner, the
    // longest proper prefix that does: the prelude writes `q.r.s/one` and
    // imports nothing, so only that edge reaches `q`, whose import reaches `x`.
    #[test]
    fn unresolved_qualifier_is_followed_to_its_owner_module() {
        let project = Project::new(&[
            (
                "prelude.cl",
                "(deftype P [:Int n])\n(defn reach [] (q.r.s/one))\n",
            ),
            ("q.cl", "(import [prelude []])\n(import [x [one]])\n"),
            ("x.cl", X_FAILS_ON_P),
        ]);
        let message = project.failed_attempt_error("x", P_UNKNOWN);
        assert!(
            message.contains("circular dependency detected: x -> prelude -> q -> x"),
            "{message}"
        );
    }

    // spec: design/int/int.md §6.12 (cycle precedence) — the precedence walk
    // over-reaches nowhere: `x` keeps its own error when it null-imports the
    // prelude, when the prelude names `x/one` only inside quoted data, and
    // when `x` is a declared child of a module the prelude exports.
    #[test]
    fn failed_attempt_not_reached_by_the_prelude_keeps_its_own_error() {
        let cases: [(&[(&str, &str)], &str); 3] = [
            (
                &[
                    ("prelude.cl", "(export [x [one]])\n(deftype P [:Int n])\n"),
                    ("x.cl", "(import [prelude []])\n(defn one [] (nope))\n"),
                ],
                "x",
            ),
            (
                &[
                    (
                        "prelude.cl",
                        "(deftype P [:Int n])\n(defmacro m [] `(x/one))\n(defn q [] (quote x/one))\n",
                    ),
                    ("x.cl", X_FAILS_ON_P),
                ],
                "x",
            ),
            (
                &[
                    ("prelude.cl", "(export [p [f]])\n(deftype P [:Int n])\n"),
                    ("p.cl", "(mod x)\n(defn f [] 1)\n"),
                    ("p/x.cl", X_FAILS_ON_P),
                ],
                "p.x",
            ),
        ];
        for (files, failing) in cases {
            let message = Project::new(files).failed_attempt_error(failing, P_UNKNOWN);
            assert!(
                message.contains(P_UNKNOWN) && !message.contains("circular"),
                "{files:?}: {message}"
            );
        }
    }

    // spec: design/int/repl-lifecycle.md §1.2.1 — the qualifier enumeration
    // shields reader-quoted data as the expander does: a `quote` subject and a
    // `quasiquote` template are data, an `unquote` inside the template is live.
    #[test]
    fn written_qualifiers_skip_quoted_data_and_read_live_unquotes() {
        let forms =
            cranelisp_frontend::parse("(f a/x (quote b/y) `(c/z ~(d/w)) :e/T (/ 1 2))").unwrap();
        let qualifiers: Vec<String> = written_qualifiers(&forms)
            .iter()
            .map(|(qualifier, _)| qualifier.to_string())
            .collect();
        assert_eq!(qualifiers, ["a", "d", "e"]);
    }

    /// What module `root` of `project`, rebuilt before `later`, waits for at
    /// the start of its pass, or its refusal.
    fn prelude_wait(
        project: &Project,
        root: &str,
        later: &[&str],
    ) -> Result<Option<String>, String> {
        let root = module(root);
        let sexps = parse_module_file(&project.ctx(&root), &root).unwrap();
        if !project.scheduler.is_registered(&root) {
            let empty = || std::sync::Arc::from(Vec::new());
            project
                .scheduler
                .register_module(root.clone(), empty(), false);
        }
        let later: BTreeSet<ModuleFullPath> = later.iter().map(|name| module(name)).collect();
        inject_prelude_if_needed(&mut project.ctx(&root), &root, &sexps, Some(&later))
            .map(|waited| waited.map(|dep| dep.to_string()))
            .map_err(|error| error.to_string())
    }

    /// Put the prelude in flight: its table is there and nothing has published.
    fn prelude_in_flight(files: &[(&str, &str)]) -> Project {
        let project = Project::new(files);
        let prelude = module("prelude");
        cranelisp_types::ensure_module_exists(&project.tables, &prelude);
        let empty = std::sync::Arc::from(Vec::new());
        project.scheduler.register_module(prelude, empty, false);
        project
    }

    // spec: spec/08-modules.md §8.8.1; design/int/s130-src-defects.md §38, PR1a
    // — a declared child of a module the prelude imports waits for a prelude in
    // flight, and no longer once its generation has published. One the prelude
    // is rebuilt after does not wait. A module that opts out never waits, and a
    // written import leaves the wait to the import.
    #[test]
    fn a_module_waits_for_a_prelude_in_flight() {
        let project = prelude_in_flight(&[
            ("prelude.cl", "(import [m [one]])\n(defn pp [] 6)\n"),
            ("m.cl", "(import [prelude []])\n(mod c)\n(defn one [] 1)\n"),
            ("m/c.cl", "(defn k [] (pp))\n"),
            ("w.cl", "(import [prelude [pp]])\n(defn k [] (pp))\n"),
        ]);
        assert_eq!(
            prelude_wait(&project, "m.c", &[]),
            Ok(Some("prelude".into()))
        );
        assert_eq!(prelude_wait(&project, "m.c", &["prelude"]), Ok(None));
        assert_eq!(prelude_wait(&project, "m", &[]), Ok(None));
        assert_eq!(prelude_wait(&project, "w", &[]), Ok(None));
        project
            .scheduler
            .mark_generation_published(&module("prelude"));
        assert_eq!(prelude_wait(&project, "m.c", &[]), Ok(None));
    }

    // spec: spec/08-modules.md §8.8.1, §8.10.2; design/int/s130-src-defects.md
    // §38, PR1b to PR1d — the one refused is the first module, in the order the
    // prelude loads what it reaches, that receives the prelude, by the implicit
    // import or a written one; every other waits. The text is one for both.
    #[test]
    fn the_first_module_the_prelude_reaches_that_receives_it_is_refused() {
        const OUT: &str = "(import [prelude []])\n";
        const ONE: &str = "(defn one [] 1)\n";
        /// The files, the module refused, its cycle and the modules that wait.
        type Case<'a> = (&'a [(&'a str, String)], &'a str, &'a str, &'a [&'a str]);
        let cases: [Case; 8] = [
            (
                &[
                    ("prelude.cl", "(export [x [one]])\n".into()),
                    ("x.cl", ONE.into()),
                    ("c.cl", ONE.into()),
                ],
                "x",
                "x -> prelude -> x",
                &["c"],
            ),
            (
                &[
                    ("prelude.cl", "(defn two [] (x/one))\n".into()),
                    ("x.cl", format!("(import [prelude [*]])\n{ONE}")),
                ],
                "x",
                "x -> prelude -> x",
                &[],
            ),
            // `y` before `x`, which `y` reaches.
            (
                &[
                    ("prelude.cl", "(export [y [one]])\n".into()),
                    ("y.cl", "(export [x [one]])\n".into()),
                    ("x.cl", ONE.into()),
                ],
                "y",
                "y -> prelude -> y",
                &["x"],
            ),
            // Depth first: `z`, below `a`, before `y`.
            (
                &[
                    (
                        "prelude.cl",
                        "(export [a [one]])\n(export [y [two]])\n".into(),
                    ),
                    ("a.cl", format!("{OUT}(export [z [one]])\n")),
                    ("y.cl", "(defn two [] 2)\n".into()),
                    ("z.cl", ONE.into()),
                ],
                "z",
                "z -> prelude -> a -> z",
                &["y"],
            ),
            // Qualified references after declarations, each in source order.
            (
                &[
                    (
                        "prelude.cl",
                        "(defn f [] (y/two))\n(export [z [one]])\n".into(),
                    ),
                    ("y.cl", "(defn two [] 2)\n".into()),
                    ("z.cl", ONE.into()),
                ],
                "z",
                "z -> prelude -> z",
                &["y"],
            ),
            (
                &[
                    (
                        "prelude.cl",
                        "(defn f [] (y/two))\n(defn g [] (b/two))\n".into(),
                    ),
                    ("y.cl", "(defn two [] 2)\n".into()),
                    ("b.cl", "(defn two [] 2)\n".into()),
                ],
                "y",
                "y -> prelude -> y",
                &["b"],
            ),
            // A written null import receives nothing; an export of it does.
            (
                &[
                    (
                        "prelude.cl",
                        "(export [x [one]])\n(export [y [pp]])\n".into(),
                    ),
                    ("x.cl", format!("{OUT}{ONE}")),
                    ("y.cl", "(export [prelude [pp]])\n".into()),
                ],
                "y",
                "y -> prelude -> y",
                &[],
            ),
            // A declared child is not reached by its parent's declaration.
            (
                &[
                    (
                        "prelude.cl",
                        "(export [m [one]])\n(export [y [two]])\n".into(),
                    ),
                    ("m.cl", format!("{OUT}(mod c)\n{ONE}")),
                    ("m/c.cl", ONE.into()),
                    ("y.cl", "(defn two [] 2)\n".into()),
                ],
                "y",
                "y -> prelude -> y",
                &["m.c"],
            ),
        ];
        for (files, offender, cycle, waiting) in cases {
            let files: Vec<(&str, &str)> = files.iter().map(|(p, s)| (*p, s.as_str())).collect();
            let project = prelude_in_flight(&files);
            let refusal = prelude_wait(&project, offender, &[]).unwrap_err();
            assert!(
                refusal.ends_with(&format!(": circular dependency detected: {cycle}")),
                "{files:?}: {refusal}"
            );
            // Refused also in a reload that rebuilds the prelude later.
            let later = prelude_wait(&project, offender, &["prelude"]);
            assert!(later.is_err(), "{files:?}");
            for module in waiting {
                assert_eq!(
                    prelude_wait(&project, module, &[]),
                    Ok(Some("prelude".into())),
                    "{module} in {files:?}"
                );
            }
        }
    }

    // spec: spec/08-modules.md §8.8.1, §8.8.3, §8.5.4 item 5;
    // design/int/s130-src-defects.md §38, PR1f — a prelude failed by its own
    // error refuses a module that receives it with that error, and the offender
    // with the cycle; with no prelude file nothing waits.
    #[test]
    fn a_failed_prelude_refuses_and_a_missing_one_asks_for_nothing() {
        let project = prelude_in_flight(&[
            ("prelude.cl", "(export [x [one]])\n(defn two [] (nope))\n"),
            ("x.cl", "(defn one [] 1)\n"),
            ("c.cl", "(defn k [] 1)\n"),
        ]);
        project.scheduler.notify_module_failed(
            &module("prelude"),
            CranelispError::ModuleError {
                message: "undefined variable: nope".to_string(),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            },
        );
        for (root, text) in [
            ("c", "undefined variable: nope"),
            ("x", "circular dependency detected: x -> prelude -> x"),
        ] {
            for later in [&[][..], &["prelude"]] {
                let refusal = prelude_wait(&project, root, later).unwrap_err();
                assert!(refusal.contains(text), "{root} {later:?}: {refusal}");
            }
        }
        let without = Project::new(&[("c.cl", "(defn k [] 1)\n")]);
        assert_eq!(prelude_wait(&without, "c", &[]), Ok(None));
    }

    const W_REFUSAL: &str = "circular dependency detected: w -> prelude -> w";

    /// A project whose `w` has a table defining `one`, standing `Failed` with
    /// [`W_REFUSAL`] or compiled; `a` is registered so it can record failure
    /// dependencies.
    /// Where `w`, whose table holds `one`, stands when `a`'s Pass 0 declares it.
    #[derive(Debug, Clone, Copy)]
    enum WStanding {
        Failed,
        Compiled,
        /// Registered with a seeded table, neither published nor terminal.
        InFlight,
        /// Its generation has published; it is still driving its children.
        Published,
    }

    fn project_with_w(standing: WStanding) -> Project {
        let project = Project::new(&[("w.cl", "(defn one [] 1)\n")]);
        let (a, w) = (module("a"), module("w"));
        cranelisp_types::ensure_module_exists(&project.tables, &a);
        let mut table = SessionSymbolTable::new_with_params(w.clone());
        let _ =
            crate::repl::test_support::install_userfn(&mut table, "one", None, Visibility::Public);
        project.tables.insert(w.clone(), table);
        let empty = || std::sync::Arc::from(Vec::new());
        project.scheduler.register_module(a, empty(), false);
        project.scheduler.register_module(w.clone(), empty(), false);
        match standing {
            WStanding::Failed => project.scheduler.notify_module_failed(
                &w,
                CranelispError::ModuleError {
                    message: W_REFUSAL.to_string(),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                },
            ),
            WStanding::Compiled => project.scheduler.notify_typecheck_done(&w),
            WStanding::InFlight => {}
            WStanding::Published => project.scheduler.mark_generation_published(&w),
        }
        if matches!(standing, WStanding::InFlight | WStanding::Published) {
            assert!(!project.scheduler.is_typechecked(&w), "{standing:?}");
        }
        project
    }

    impl Project {
        /// Run Pass 0 alone over `source` in module `a`.
        #[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
        fn pass0(&self, source: &str) -> Result<Option<ModuleFullPath>, CranelispError> {
            let a = module("a");
            let mut ctx = self.ctx(&a);
            let sexps = cranelisp_frontend::parse(source).unwrap();
            let declared = cluster_spec_resolver(&ctx, &a, &sexps);
            super::super::pass0_peel_structural(&mut ctx, &a, &sexps, &declared, None)
        }

        fn a_names(&self, name: &str) -> bool {
            self.tables.get(&module("a")).is_some_and(|table| {
                !table
                    .name_candidates(&cranelisp_types::Symbol::from(name))
                    .is_empty()
            })
        }
    }

    // spec: spec/08-modules.md §8.5.4 item 5, §8.10.3; design/int/int.md §6.11
    // (Pass-0 fail-fast) — an `import` or `export` of a module standing
    // `Failed` with a present table fails with that module's error, records
    // it as a failure dependency and resolves no name against its table,
    // whether or not the table holds the declared name.
    #[test]
    fn pass0_declaration_of_a_failed_module_fails_with_its_error() {
        let mut failures = Vec::new();
        for source in [
            "(export [w [one]])\n",
            "(export [w [two]])\n",
            "(import [w [one]])\n",
            "(import [w [two]])\n",
        ] {
            let project = project_with_w(WStanding::Failed);
            let outcome = project.pass0(source);
            let carries_w_error = matches!(
                &outcome,
                Err(CranelispError::ModuleError { message, .. }) if message.contains(W_REFUSAL)
            );
            let recorded = project.scheduler.failure_dependencies(&module("a"));
            if !carries_w_error
                || recorded != BTreeSet::from([module("w")])
                || project.a_names("one")
            {
                failures.push(format!("{source}{outcome:?}; recorded {recorded:?}"));
            }
        }
        assert!(failures.is_empty(), "{failures:#?}");
    }

    // spec: spec/08-modules.md §8.10.1; design/int/int.md §6.11 (an `export`
    // waits like an `import`) — a declaration of a registered module that has a
    // seeded table but no terminal typecheck blocks on it and installs nothing
    // from the incomplete table.
    #[test]
    fn pass0_declaration_of_an_in_flight_module_waits_on_it() {
        for source in ["(import [w [one]])\n", "(export [w [one]])\n"] {
            let in_flight = project_with_w(WStanding::InFlight);
            assert_eq!(
                in_flight.pass0(source).unwrap(),
                Some(module("w")),
                "{source}"
            );
            assert!(!in_flight.a_names("one"), "{source}");
        }
    }

    // spec: design/int/s130-src-defects.md §16 row 3 — a cluster whose second
    // of two imports blocks, then resumes from the top, holds each import once.
    #[test]
    fn pass0_resumed_after_a_blocking_import_records_each_import_once() {
        let project = project_with_w(WStanding::InFlight);
        let v = module("v");
        let mut table = SessionSymbolTable::new_with_params(v.clone());
        let _ =
            crate::repl::test_support::install_userfn(&mut table, "two", None, Visibility::Public);
        project.tables.insert(v.clone(), table);
        project
            .scheduler
            .register_module(v.clone(), std::sync::Arc::from(Vec::new()), false);
        project.scheduler.notify_typecheck_done(&v);
        let source = "(import [v [two]])\n(import [w [one]])\n";
        assert_eq!(project.pass0(source).unwrap(), Some(module("w")));
        project.scheduler.notify_typecheck_done(&module("w"));
        assert_eq!(project.pass0(source).unwrap(), None);
        let imports: Vec<String> = project
            .tables
            .get(&module("a"))
            .unwrap()
            .imports
            .iter()
            .map(|spec| format!("{:?}", spec.module))
            .collect();
        assert_eq!(imports.len(), 2, "{imports:?}");
    }

    /// `a`'s recorded import and export modules, in order.
    fn a_declarations(project: &Project) -> (Vec<String>, Vec<String>) {
        let table = project.tables.get(&module("a")).unwrap();
        (
            table
                .imports
                .iter()
                .map(|spec| format!("{:?}", spec.module))
                .collect(),
            table
                .exports
                .iter()
                .map(|spec| format!("{:?}", spec.module))
                .collect(),
        )
    }

    /// A [`project_with_w`] whose `v`, defining `two`, has compiled.
    fn project_with_v_and_w(standing: WStanding) -> Project {
        let project = project_with_w(standing);
        let v = module("v");
        let mut table = SessionSymbolTable::new_with_params(v.clone());
        let _ =
            crate::repl::test_support::install_userfn(&mut table, "two", None, Visibility::Public);
        project.tables.insert(v.clone(), table);
        project
            .scheduler
            .register_module(v.clone(), std::sync::Arc::from(Vec::new()), false);
        project.scheduler.notify_typecheck_done(&v);
        project
    }

    // spec: design/int/s130-src-defects.md §16 row 4 — Pass 0 records the
    // declarations it resolved when it returns without a block: a pass that
    // blocks records nothing, a pass refused at a later form records the
    // resolved prefix, and under the additive strategy a turn that blocks and
    // retries records each import once beside an earlier turn's equal import.
    #[test]
    fn pass0_records_its_declarations_only_when_it_returns_without_a_block() {
        let source = "(import [v [two]])\n(export [v [two]])\n(import [w [one]])\n";
        let blocked = project_with_v_and_w(WStanding::InFlight);
        assert_eq!(blocked.pass0(source).unwrap(), Some(module("w")));
        let (imports, exports) = a_declarations(&blocked);
        assert!(
            imports.is_empty() && exports.is_empty(),
            "{imports:?} {exports:?}"
        );

        let refused = project_with_v_and_w(WStanding::Failed);
        assert!(refused.pass0(source).is_err());
        let (imports, exports) = a_declarations(&refused);
        assert_eq!(
            (imports.len(), exports.len()),
            (1, 1),
            "{imports:?} {exports:?}"
        );

        let additive = project_with_v_and_w(WStanding::InFlight);
        let earlier = cranelisp_frontend::parse("(import [v [two]])").unwrap();
        let crate::process_form::FormKind::Import(specs) =
            crate::process_form::classify_form(&earlier[0], &module("a")).unwrap()
        else {
            panic!("an import form");
        };
        additive
            .tables
            .get_mut(&module("a"))
            .unwrap()
            .imports
            .extend(specs);
        let turn = "(import [v [two]])\n(import [w [one]])\n";
        assert_eq!(additive.pass0(turn).unwrap(), Some(module("w")));
        additive.scheduler.notify_typecheck_done(&module("w"));
        assert_eq!(additive.pass0(turn).unwrap(), None);
        let (imports, _) = a_declarations(&additive);
        assert_eq!(imports.len(), 3, "{imports:?}");
    }

    // spec: spec/08-modules.md §8.3.8, §8.5.4 item 7; design/int/int.md §6.11
    // (Declaration readiness) — a published, non-terminal module is ready: both
    // declarations install its names without waiting, and the qualified-reference
    // gate answers loaded.
    #[test]
    fn pass0_declaration_of_a_published_module_installs_its_names() {
        for source in ["(import [w [one]])\n", "(export [w [one]])\n"] {
            let published = project_with_w(WStanding::Published);
            assert_eq!(published.pass0(source).unwrap(), None, "{source}");
            assert!(published.a_names("one"), "{source}");
        }
        let published = project_with_w(WStanding::Published);
        assert!(fq_module_is_loaded(
            &published.ctx(&module("a")),
            &module("w")
        ));
        let in_flight = project_with_w(WStanding::InFlight);
        assert!(!fq_module_is_loaded(
            &in_flight.ctx(&module("a")),
            &module("w")
        ));
    }

    /// Fail `w`, unless it already stands failed, and reset it as a failed
    /// load's end does: its table goes, then its registration.
    fn fail_and_reset_w(project: &Project) {
        let w = module("w");
        if !project.scheduler.is_failed(&w) {
            project.scheduler.notify_module_failed(
                &w,
                CranelispError::ModuleError {
                    message: W_REFUSAL.to_string(),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                },
            );
        }
        project.tables.remove(&w);
        project
            .scheduler
            .reset_failed_modules(&std::collections::BTreeSet::new());
    }

    // spec: spec/08-modules.md §8.5.4 — design/int/s130-src-defects.md §20.7
    // row 17: a module that fails and is reset between the readiness
    // predicate's two reads is not loaded, and a declaration that asks is
    // refused because the module is not, never by a name missing from it.
    #[test]
    fn a_module_reset_inside_the_readiness_read_is_not_loaded() {
        use crate::session_v4::nice_worker::hooks;
        let reset_between_reads = |standing| {
            let project: &'static Project = Box::leak(Box::new(project_with_w(standing)));
            hooks::arm(&hooks::READINESS_READ, move |_| fail_and_reset_w(project));
            project
        };

        let failed = reset_between_reads(WStanding::Failed);
        assert!(!fq_module_is_loaded(
            &failed.ctx(&module("a")),
            &module("w")
        ));
        assert!(
            !failed.scheduler.is_registered(&module("w")),
            "precondition: the reset fell inside the read"
        );

        // The eval thread's pass waits on `w` rather than reading its names,
        // and the wait ends in the standing of `w`.
        for source in ["(import [w [one]])\n", "(export [w [one]])\n"] {
            let in_flight = reset_between_reads(WStanding::InFlight);
            assert_eq!(
                in_flight.pass0(source).unwrap(),
                Some(module("w")),
                "{source}"
            );
            let refusal = in_flight
                .scheduler
                .wait_module_declaration_ready_blocking(&module("w"))
                .expect_err(source)
                .to_string();
            assert!(refusal.contains("module 'w' is not loaded"), "{refusal}");
        }
    }

    // spec: design/int/int.md §6.11 (Pass-0 fail-fast) negative — with `w`
    // compiled, the same declarations install as before and record nothing.
    #[test]
    fn pass0_declaration_of_a_compiled_module_installs_its_names() {
        for source in ["(export [w [one]])\n", "(import [w [one]])\n"] {
            let project = project_with_w(WStanding::Compiled);
            assert_eq!(project.pass0(source).unwrap(), None, "{source}");
            assert!(project.a_names("one"), "{source}");
            assert!(
                project
                    .scheduler
                    .failure_dependencies(&module("a"))
                    .is_empty(),
                "{source}"
            );
        }
    }

    // ── Route independence (design/int/int.md §6.11, rules 1 and 2) ──────

    /// The ACT-1081 graph: `P` declares `c`, `c` imports `z`, `z` imports
    /// `P`; `y` imports `P` and lies on no cycle with `c`; `q` declares `d`,
    /// which imports `super` (row 1).
    fn declared_child_graph() -> Project {
        Project::new(&[
            ("P.cl", "(mod c)\n(defn x [] 1)\n"),
            ("P/c.cl", "(import [z [zf]])\n(defn cf [] (zf))\n"),
            ("z.cl", "(import [P [x]])\n(defn zf [] (x))\n"),
            ("y.cl", "(import [P [x]])\n(defn yf [] (x))\n"),
            ("q.cl", "(mod d)\n(defn x [] 1)\n"),
            ("q/d.cl", "(import [super [x]])\n(defn dx [] (x))\n"),
        ])
    }

    fn at_publication(project: &Project, root: &str) -> BTreeSet<ModuleFullPath> {
        project
            .static_closure_of(root)
            .unwrap()
            .map(|closure| closure.at_publication)
            .unwrap_or_default()
    }

    // spec: design/int/int.md §6.11 Route independence rule 2 — the gate's walk
    // reaches a declared child, so a member on a cycle of the completion graph
    // with the root is read at publication; a member on no such cycle is not.
    // Under today's error clause the cycle through the declaration is no error.
    #[test]
    fn completion_graph_marks_the_members_on_a_cycle_through_a_declaration() {
        let project = declared_child_graph();
        assert_eq!(at_publication(&project, "z"), BTreeSet::from([module("P")]));
        assert_eq!(
            at_publication(&project, "P.c"),
            BTreeSet::from([module("P"), module("z")])
        );
        assert_eq!(
            at_publication(&project, "q.d"),
            BTreeSet::from([module("q")])
        );
        assert!(at_publication(&project, "y").is_empty());
    }

    // spec: design/int/int.md §6.11 Route independence (the completion graph
    // carries qualified references and recorded edges) — `c` closes the cycle
    // back to `z` by a qualified reference only: through its own import alias,
    // through `m`'s mount, which the walk visits after `c`, or as an edge its
    // live table records. With no alias in the session carrier, as before `c`'s
    // Pass 0 runs, `P` still lies on a cycle with `z`; `y` still does not.
    #[test]
    fn completion_graph_reads_qualified_references_through_walked_aliases_and_recorded_edges() {
        let graph = |child: &str, extra: &[(&'static str, &'static str)]| {
            let mut files = vec![
                ("P.cl", "(mod c)\n(defn x [] 1)\n"),
                ("z.cl", "(import [P [x]])\n(defn zf [] (x))\n"),
                ("y.cl", "(import [P [x]])\n(defn yf [] (x))\n"),
            ];
            files.push(("P/c.cl", child));
            files.extend_from_slice(extra);
            Project::new(&files)
        };
        let alias = graph("(import [(z zz) []])\n(defn cf [] (zz/zf))\n", &[]);
        let mount = graph(
            "(defn cf [] (m.s/zf))\n",
            &[("m.cl", "(export [(z s) []])\n(defn mf [] 1)\n")],
        );
        let recorded = graph("(defn cf [] 1)\n", &[]);
        let c = module("P.c");
        cranelisp_types::ensure_module_exists(&recorded.tables, &c);
        recorded
            .tables
            .get_mut(&c)
            .unwrap()
            .record_lookup_dependency(module("z"));

        for (name, project) in [
            ("alias", &alias),
            ("mount", &mount),
            ("recorded", &recorded),
        ] {
            assert!(project.aliases.is_empty(), "{name}: precondition");
            assert_eq!(
                at_publication(project, "z"),
                BTreeSet::from([module("P")]),
                "{name}"
            );
            assert!(at_publication(project, "y").is_empty(), "{name}");
        }
    }

    /// `ctx` as a pool worker drives it.
    fn pool_ctx<'p>(project: &'p Project, module: &ModuleFullPath) -> ModuleCompiler<'p> {
        ModuleCompiler {
            eval_driven: false,
            ..project.ctx(module)
        }
    }

    /// Register `name` with the scheduler as a cluster in flight.
    fn in_flight(project: &Project, name: &str) -> ModuleFullPath {
        let path = module(name);
        project
            .scheduler
            .register_module(path.clone(), std::sync::Arc::from(Vec::new()), false);
        project.scheduler.force_typecheck_working_for_test(&path);
        path
    }

    // spec: design/int/int.md §6.11 Route independence rule 2 — `z`'s barrier on
    // `P` opens at `P`'s publication; `y`'s stays shut until `P` completes, and
    // row 1's child opens at its parent's publication with no name-based
    // ancestor exemption.
    #[test]
    fn barrier_opens_at_publication_only_for_a_member_on_a_cycle() {
        let project = declared_child_graph();
        for name in ["P", "q"] {
            let member = in_flight(&project, name);
            project.scheduler.mark_generation_published(&member);
        }
        for (root, expected) in [("z", None), ("q.d", None), ("y", Some(module("P")))] {
            let closure = project.static_closure_of(root).unwrap().unwrap();
            let waiter = in_flight(&project, root);
            let mut ctx = pool_ctx(&project, &waiter);
            assert_eq!(
                gate_body_on_signature_barrier(&mut ctx, &waiter, &closure).unwrap(),
                expected,
                "{root}"
            );
        }
    }

    // spec: design/int/int.md §6.11 Route independence rule 1 — a parent's drive
    // of a declared child already in flight waits on it, past the child's
    // publication, and the parent is finished only after the child.
    #[test]
    fn drive_of_an_in_flight_declared_child_waits_for_its_completion() {
        let project = declared_child_graph();
        let parent = in_flight(&project, "P");
        project.record_declaration(&parent, "c");
        let child = in_flight(&project, "P.c");
        cranelisp_types::ensure_module_exists(&project.tables, &child);

        let drive = || drive_submodules(&mut pool_ctx(&project, &parent), &parent, None).unwrap();
        assert_eq!(drive(), Some(child.clone()), "in flight");
        project.scheduler.mark_generation_published(&child);
        assert_eq!(drive(), Some(child.clone()), "published, not complete");
        project.scheduler.notify_typecheck_done(&child);
        assert_eq!(drive(), None, "complete");
    }

    // spec: design/int/int.md §6.11 Route independence rule 1 — the eval
    // thread's drive of an in-flight child waits inside the scheduler until
    // the child completes, then continues.
    #[test]
    fn eval_drive_of_an_in_flight_declared_child_returns_after_its_completion() {
        let project = declared_child_graph();
        let parent = module("P");
        project.record_declaration(&parent, "c");
        let child = in_flight(&project, "P.c");
        cranelisp_types::ensure_module_exists(&project.tables, &child);
        project.scheduler.mark_generation_published(&child);

        std::thread::scope(|scope| {
            let finisher = scope.spawn(|| {
                std::thread::sleep(std::time::Duration::from_millis(50));
                project.scheduler.notify_typecheck_done(&child);
            });
            assert_eq!(
                drive_submodules(&mut project.ctx(&parent), &parent, None).unwrap(),
                None
            );
            assert!(
                project.scheduler.is_typechecked(&child),
                "the drive returned only after the child completed"
            );
            finisher.join().unwrap();
        });
    }

    // spec: design/int/int.md §6.11 Declaration readiness (the qualified-
    // reference gate mirrors the import gate) — a qualified reference's drive
    // of a module in flight with a table waits on it through the dependency
    // edge; it does not take the table as satisfied and requeue the referrer,
    // which would retry against the unpublished table without end.
    #[test]
    fn qualified_drive_of_an_in_flight_module_waits_on_it() {
        let project = declared_child_graph();
        let dep = in_flight(&project, "z");
        cranelisp_types::ensure_module_exists(&project.tables, &dep);
        let referrer = in_flight(&project, "P.c");

        drive_module_dep(
            &mut pool_ctx(&project, &referrer),
            &referrer,
            &dep,
            Span::SYNTHETIC,
        )
        .unwrap();
        assert_eq!(
            project.scheduler.module_pool(&referrer),
            Some(crate::scheduler::ModulePool::TypecheckBlocked),
            "the referrer waits on the in-flight module"
        );
        project.scheduler.mark_generation_published(&dep);
        assert_ne!(
            project.scheduler.module_pool(&referrer),
            Some(crate::scheduler::ModulePool::TypecheckBlocked),
            "its publication releases the referrer"
        );
    }

    /// `p` mounts `q` at `s`, and `q` mounts `x` at `t` (REPRO-1079).
    fn mount_chain() -> Project {
        Project::new(&[
            ("p.cl", "(export [(q s) []])\n(defn f [] 1)\n"),
            ("q.cl", "(export [(x t) []])\n(defn g [] 5)\n"),
            ("x.cl", "(defn y [] 37)\n"),
        ])
    }

    // spec: spec/08-modules.md §8.5.4, §8.6.6 — a qualified path that names no
    // file loads its owner, whose mount the retry substitutes through; the
    // driver reports the owner, so the retry waits on it.
    #[test]
    fn driver_loads_the_owner_of_a_path_that_names_no_file() {
        let project = mount_chain();
        let app = module("app");
        let driven = drive_module_dep(
            &mut project.ctx(&app),
            &app,
            &module("p.s"),
            Span::SYNTHETIC,
        )
        .unwrap();
        assert_eq!(driven, module("p"));
        assert!(
            project.scheduler.is_registered(&module("p")),
            "the owner is loaded"
        );
        assert!(!project.scheduler.is_registered(&module("p.s")));
    }

    // spec: spec/08-modules.md §8.6.6 rule 2 — once the owner's mount is
    // installed the gap names the mount's target, which the driver loads.
    #[test]
    fn driver_loads_the_target_a_mount_names() {
        let project = mount_chain();
        let app = module("app");
        let driven =
            drive_module_dep(&mut project.ctx(&app), &app, &module("q"), Span::SYNTHETIC).unwrap();
        assert_eq!(driven, module("q"));
    }

    // spec: spec/08-modules.md §8.5.4 — when the owner is loaded and mounts
    // nothing at the next segment, the located "not found" stands: each retry
    // loads a module not loaded before, so the retry terminates.
    #[test]
    fn driver_refuses_a_path_whose_loaded_owner_mounts_nothing_there() {
        let project = mount_chain();
        let owner = module("q");
        cranelisp_types::ensure_module_exists(&project.tables, &owner);
        project
            .scheduler
            .register_module(owner.clone(), std::sync::Arc::from(Vec::new()), false);
        project.scheduler.force_typecheck_working_for_test(&owner);
        project.scheduler.notify_typecheck_done(&owner);
        let app = module("app");
        match drive_module_dep(
            &mut project.ctx(&app),
            &app,
            &module("q.absent"),
            Span::SYNTHETIC,
        ) {
            Err(CranelispError::ModuleError { message, .. }) => {
                assert!(message.contains("'q.absent'"), "{message}")
            }
            other => panic!("expected the path to be refused, got {other:?}"),
        }
    }

    // spec: spec/08-modules.md §8.2.5, §8.5.4 — a path whose owner is the
    // referring module, or one of its ancestors, has had that owner's mounts
    // installed already: it is refused as not found, never driven as a cycle
    // back to the referrer.
    #[test]
    fn driver_refuses_a_missing_path_owned_by_the_referrer_or_its_ancestor() {
        let project = Project::new(&[("main.cl", "(mod child)\n")]);
        for referrer in ["main", "main.other"] {
            let referrer = in_flight(&project, referrer);
            match drive_module_dep(
                &mut project.ctx(&referrer),
                &referrer,
                &module("main.child"),
                Span::SYNTHETIC,
            ) {
                Err(CranelispError::ModuleError { message, .. }) => {
                    assert!(message.contains("'main.child'"), "{message}")
                }
                other => panic!("expected `main.child` not found, got {other:?}"),
            }
        }
    }

    // spec: spec/08-modules.md §8.5.4, §8.6.6 — a path with no owner file is
    // refused as before.
    #[test]
    fn driver_refuses_a_path_with_no_owner_file() {
        let project = mount_chain();
        let app = module("app");
        assert!(matches!(
            drive_module_dep(
                &mut project.ctx(&app),
                &app,
                &module("w.s"),
                Span::SYNTHETIC
            ),
            Err(CranelispError::ModuleError { .. })
        ));
    }

    // spec: spec/08-modules.md §8.5.4 item 6 — the reach walk follows an owner
    // that a later substitution reveals (`p.s.t` becomes `q.t`, owned by `q`).
    #[test]
    fn walked_qualifiers_emit_an_owner_revealed_by_a_later_substitution() {
        let project = Project::new(&[
            ("app.cl", "(defn r [] (p.s.t/y))\n"),
            ("p.cl", "(export [(q s) []])\n(defn f [] 1)\n"),
            ("q.cl", "(export [(x t) []])\n(defn g [] 5)\n"),
            ("x.cl", "(defn y [] 37)\n"),
        ]);
        let app = module("app");
        let ctx = project.ctx(&app);
        let mut qualifiers = WalkedQualifiers::new(&ctx);
        let parse = |m: &ModuleFullPath| parse_module_file(&ctx, m).unwrap();
        let visit = |q: &mut WalkedQualifiers, m: &ModuleFullPath| {
            let parsed = parse(m);
            let submodules = mod_declarations(&parsed, m);
            q.visit(m, &parsed, &submodules)
        };
        assert_eq!(visit(&mut qualifiers, &app), vec![module("p")]);
        assert!(visit(&mut qualifiers, &module("p")).is_empty());
        assert!(
            qualifiers
                .resolve_pending()
                .contains(&(app.clone(), module("q"))),
            "the owner of `q.t` is emitted"
        );
    }

    /// The failure `P`'s drive of `c` ends in, when `c` fails before the drive
    /// enrols its wait (`before`) or after it, on the pool or the eval path:
    /// `P`'s error, and the dependency recorded as refusing `P`.
    fn parent_outcome_of_a_failed_child(
        before: bool,
        eval: bool,
    ) -> (bool, Option<ModuleFullPath>) {
        let project = declared_child_graph();
        let parent = in_flight(&project, "P");
        project.record_declaration(&parent, "c");
        let child = in_flight(&project, "P.c");
        cranelisp_types::ensure_module_exists(&project.tables, &child);
        let fail_child = || {
            project.scheduler.notify_module_failed(
                &child,
                CranelispError::TypeError {
                    message: "c fails".to_string(),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                },
            )
        };
        let ctx = || ModuleCompiler {
            eval_driven: eval,
            ..project.ctx(&parent)
        };
        if before {
            fail_child();
        }
        let failed = std::thread::scope(|scope| {
            if !before && eval {
                scope.spawn(|| {
                    std::thread::sleep(std::time::Duration::from_millis(50));
                    fail_child();
                });
            }
            let outcome = drive_submodules(&mut ctx(), &parent, None);
            if !before && !eval {
                assert_eq!(outcome.unwrap(), Some(child.clone()), "the drive waits");
                fail_child();
                return project.scheduler.is_failed(&parent);
            }
            outcome.is_err()
        });
        (failed, project.scheduler.refusing_dependency(&parent))
    }

    // spec: design/int/int.md §6.11 Route independence rule 1 — a parent's
    // completion includes its declared child, so a child that fails before the
    // parent's drive enrols its wait fails the parent as one that fails after
    // does, on the pool and the eval path, each refused by the child.
    #[test]
    fn a_declared_child_failed_before_the_drive_fails_the_parent_as_one_failed_after() {
        for eval in [false, true] {
            for before in [true, false] {
                assert_eq!(
                    parent_outcome_of_a_failed_child(before, eval),
                    (true, Some(module("P.c"))),
                    "eval={eval} before={before}"
                );
            }
        }
    }
}

#[cfg(test)]
mod module_head_tests {
    use super::*;
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

    // Publishing a module's head writes its leading comment block, stripped of
    // its markers and newline-joined, onto its table, and `None` when the
    // source has none.
    // spec: spec/08-modules.md §8.16.2 — stored representation
    #[test]
    fn a_published_module_head_holds_the_leading_comment_block() {
        for (source, preamble) in [
            (
                ";; Module docs line 1\n;; line 2\n(defn f [] 0)\n",
                Some("Module docs line 1\nline 2"),
            ),
            ("(defn f [] 0)\n", None),
        ] {
            let tables = dashmap::DashMap::new();
            let module = ModuleFullPath::from("user");
            let registered = crate::scheduler::CompileScheduler::new().hold_for_rebuild(&module);
            publish_module_head(&tables, &module, registered, source, &[]);
            let table = tables.get(&module).expect("table created");
            assert_eq!(table.module_preamble.as_deref(), preamble, "{source}");
        }
    }

    // design/int/s127-module-load-drive.md §2.1 (row SM-1, *complete on
    // sight*) — a reader that finds a loading module's table finds its whole
    // declaration list: a reader spinning beside repeated publications never
    // sees the table without its `mod`.
    #[test]
    fn a_published_module_head_is_complete_on_sight() {
        let tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> =
            dashmap::DashMap::new();
        let module = ModuleFullPath::from("p");
        let sexps = cranelisp_frontend::parse("(mod c)\n").unwrap();
        let registered = crate::scheduler::CompileScheduler::new().hold_for_rebuild(&module);
        let done = AtomicBool::new(false);
        let incomplete = AtomicUsize::new(0);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                while !done.load(Ordering::Relaxed) {
                    if tables
                        .get(&module)
                        .is_some_and(|table| table.submodules.is_empty())
                    {
                        incomplete.fetch_add(1, Ordering::Relaxed);
                    }
                }
            });
            for _ in 0..20_000 {
                tables.remove(&module);
                publish_module_head(&tables, &module, registered, "(mod c)\n", &sexps);
            }
            done.store(true, Ordering::Relaxed);
        });
        assert_eq!(incomplete.load(Ordering::Relaxed), 0);
    }
}
