//! Cluster / per-form processing — the gap-orchestration crossing point.
//!
//! Extracted from `worker.rs` (FIXME 0109 Wave C). This module hosts the
//! shared form-processing family: `process_cluster_once` (the structural
//! prologue, source-ordered macro checkpoints, and ordinary HM-cluster core
//! that `cluster::process_cluster` and the eval path drive) and
//! `process_regular_form` (per-form expand→build accumulation), plus their
//! family-private helpers — structural-form classification + handlers
//! (`classify_form`, `handle_import`/`handle_export`/`handle_mod`/
//! `handle_platform`), macro recognition + checkpoint compilation
//! (`SymbolTableMacroResolver`, `compile_macro_checkpoint`), source-ordered
//! expansion, dependency driving (`drive_module_dep`,
//! `register_dep`, cache-hit load), and module prep/cleanup
//! (`inject_prelude_if_needed`, `wrap_exprs_as_defns`).
//!
//! This is the sole crate-crossing where a `ResolutionGap` value becomes a
//! scheduler call (Principle 1, Principle 7). The codegen/cache subsystem and
//! the worker loops stay in `worker.rs` and call into this module across the
//! module boundary via `process_cluster_once` / `process_regular_form`.
//!
//! Shared infrastructure types (`ModuleCompiler`, `ClusterOnce`) and the
//! typecheck/commit helpers (`build_program_compat`, `check_program_compat*`,
//! `prepare_cluster_commit`) remain in `worker.rs`
//! (they are referenced by both this family and the codegen path / external
//! callers) and are reached here via `crate::worker::*`.

use cranelisp_types::{
    CranelispError, ErrorLocation, Expr, FQSymbol, MatchArm, ModuleAliases, ModuleFullPath,
    ModuleStrategy, Sexp, Span, TopLevel, TypeExpr, TypeRef,
};

use std::collections::BTreeSet;

use crate::scheduler::{OriginatedForm, SourceContinuation, SourceProvenance};
use crate::session_v4::{BuiltIdentity, ImplIdentities, definition_identity};
use crate::worker::{
    ClusterOnce, ModuleCompiler, build_program_compat, check_program_compat, leading_annotation_len,
};

// ---------------------------------------------------------------------------
// Submodules (S87 §1 decomposition). The parent file holds the cluster spine
// (`process_cluster_once` / `finalize_cluster` / `pass2_*` / `process_regular_form`)
// + re-exports of the externally-cited public items so `crate::process_form::X`
// paths stay stable (the compatibility membrane, S87 §5).
// ---------------------------------------------------------------------------

mod cache_restore;
mod dependency;
pub(crate) mod form_dispatch;
mod macro_clause;
mod macro_resolution;
mod platform;
mod type_query;

pub(crate) use self::dependency::drive_module_dep;
use self::dependency::{
    BlockAction, GapVerdict, drive_submodules, ensure_prelude_bit, fq_module_is_loaded,
    gap_verdict, handle_export, handle_import, handle_mod, inject_prelude_if_needed,
};
pub(crate) use self::macro_clause::cached_clauses_keep_the_abi;
use self::platform::handle_platform;
// `load_fresh` (the fresh dependency load) lives in `dependency`; `cache_restore`
// reaches it via `super::load_fresh`, so it must be in the parent's scope.
use self::dependency::load_fresh;
use self::form_dispatch::{
    AuthoredFacts, FormKind, classify_form, record_exports_on_symbol_table,
    record_macro_introspection, record_platform_on_symbol_table, wrap_exprs_as_defns,
};
use self::macro_resolution::{ExpandOutcome, compile_macro_if_needed, try_expand_sexp};

// Re-export externally-cited items so `crate::process_form::X` paths stay stable
// (the compatibility membrane, S87 §1.2 / §5).
use self::dependency::gap_member;
pub(crate) use self::dependency::{gap_target_module, unresolved_reference_message};
pub(crate) use self::form_dispatch::{
    record_imports_on_symbol_table, record_submodule_on_symbol_table,
};
// `check_private_submodule_import`/`splice_inline_mod_to_bare` are `pub(crate)` in
// `dependency`; their only callers are the sibling/worker test modules — re-export
// on the parent path (test-only, gated to avoid a lib-build unused-import warning).
#[cfg(test)]
pub(crate) use self::dependency::{
    check_private_submodule_import, splice_inline_mod_to_bare, write_inline_mod_to_disk,
};
// `LayoutHashGate`/`layout_hash_gate` are `pub(crate)` in `platform`; their only
// caller is the sibling `tests` module via `use super::*` — re-export on the
// parent path (test-only, gated to avoid a lib-build unused-import warning).
#[cfg(test)]
pub(crate) use self::platform::{LayoutHashGate, layout_hash_gate};
pub(crate) use self::type_query::type_of_expression;
// Private re-export of the resolver struct the sibling `tests` module constructs
// via `use super::*` (visible to descendants of the parent, not beyond — S87 §1.3).
#[cfg(test)]
use self::macro_resolution::SymbolTableMacroResolver;
// `CompileScheduler`/`FQSymbol`/`CheckState` are no longer used by the parent
// spine (their only callers moved into submodules), but the sibling `tests`
// module reaches them via `use super::*`; keep them in the parent's test-scope
// so those tests resolve.
#[cfg(test)]
use crate::scheduler::CompileScheduler;
#[cfg(test)]
use cranelisp_typecheck::CheckState;
#[cfg(test)]
use cranelisp_types::{Symbol, Visibility};
#[cfg(test)]
use std::path::Path;

// ---------------------------------------------------------------------------
// process_module_forms — source-ordered checkpoints + one ordinary HM cluster
// ---------------------------------------------------------------------------

/// Process one source continuation. A continuation starts at the top on its
/// first attempt and at the first unprocessed form after a committed macro on
/// later attempts.
///
/// Runs the structural prologue once, then walks `sexps` in source order while
/// accumulating ordinary forms on this call's stack frame:
///
/// - **Pass 0** — peel structural forms (`import`/`export`/`mod`/`platform`)
///   and the implicit prelude. A structural dep that is not yet loaded is
///   registered with the scheduler (its sexps ride the dep's work packet) and
///   blocked on (`block_for_typecheck`), then this function returns
///   `ClusterOnce::Gap` with the original source continuation.
/// - **Source walk** — expansion-produced and direct `defmacro` forms are
///   typechecked, compiled, and published immediately as complete checkpoints.
///   Ordinary forms on both sides remain accumulated for one final HM cluster.
///   A dependency gap carries only the already-expanded ordinary prefix and
///   unprocessed source suffix, so a committed macro is never replayed.
/// - **Finalize** — single `check_program_compat` (cluster-mode staging,
///   commit-on-Ok / discard-on-Err). A surviving FQ-auto-load gap is driven;
///   any other gap is a hard error.
///
/// On a `Gap` the worker stores the returned source continuation before it
/// parks, while the eval path carries it in its local retry loop. A gap before
/// the prologue completes retries the original source; a later gap resumes the
/// suffix without re-presenting an already-published macro.
///
/// On `Done` the cluster's expanded program is returned for codegen; the
/// cluster-level REPL/scheduler metadata and the staged per-symbol writes ride
/// on `ProcessedCluster` until the prepared publication commits them.
///
/// Every stage of an attempt fails through this one exit. A failed
/// whole-source attempt (the `Replace` strategy: a fresh load or a rebuild)
/// records its dependencies as the module's failure dependencies before the
/// error leaves, and reports a cycle through the implicit prelude in place of
/// its own error (`design/int/repl-lifecycle.md` §1.2.1,
/// `design/int/int.md` §6.12). An increment's failure records nothing.
pub fn process_cluster_once(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    continuation: &SourceContinuation,
    strategy: ModuleStrategy,
    generation_started: bool,
    turn_definitions: Option<&mut crate::session_v4::TurnDefinitions>,
) -> Result<ClusterOnce, CranelispError> {
    // Readiness is observed before the attempt reads any table, so a gap's
    // verdict can tell a module published since (`design/int/int.md` §6.3.2).
    let mut prefix = ExpandedPrefix::resuming(continuation, ctx.scheduler.readiness_observation());
    let outcome = attempt_cluster(
        ctx,
        module,
        continuation,
        strategy,
        generation_started,
        turn_definitions,
        &mut prefix,
    );
    match outcome {
        Err(error) if strategy == ModuleStrategy::Replace => Err(fail_whole_source_attempt(
            ctx,
            module,
            continuation.forms(),
            &prefix,
            error,
        )),
        outcome => outcome,
    }
}

/// The attempt failure exit of a whole-source attempt of `module`: record the
/// attempt's dependencies, then give a cycle through the implicit prelude
/// precedence over `error`, at its location.
fn fail_whole_source_attempt(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    forms: &[Sexp],
    prefix: &ExpandedPrefix,
    error: CranelispError,
) -> CranelispError {
    let dependencies = dependency::attempt_dependencies(
        ctx,
        module,
        forms,
        &prefix.expanded_forms(),
        &prefix.attempt.macro_lookup_dependencies,
    );
    ctx.scheduler
        .record_failure_dependencies(module, dependencies);
    if !ctx.prelude_fallback.get(module).is_some_and(|bit| *bit) {
        return error;
    }
    match dependency::prelude_reach_cycle(ctx, module) {
        Some(cycle) => {
            ctx.scheduler.record_cycle_failure(module);
            CranelispError::ModuleError {
                message: format!("circular dependency detected: {}", cycle.render()),
                location: error.location().clone(),
            }
        }
        None => error,
    }
}

/// One attempt of `process_cluster_once`, accumulating what it expands into
/// `prefix`.
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
fn attempt_cluster(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    continuation: &SourceContinuation,
    strategy: ModuleStrategy,
    generation_started: bool,
    mut turn_definitions: Option<&mut crate::session_v4::TurnDefinitions>,
    prefix: &mut ExpandedPrefix,
) -> Result<ClusterOnce, CranelispError> {
    // In-call-stack working state — rebuilt from the continuation every pass,
    // dropped on a gap. Never lands in a shared map (the S60–S62 heisenbug
    // substrate is gone). `expanded_program` accumulates within THIS pass only.
    let sexps = continuation.forms();
    let mut expanded_program = BuiltProgram::default();

    // §8.6.4 (FIXME 0514) — the definition-over-(import|export|prelude)
    // rejection is no longer mode-gated here: it moved to the shared typecheck
    // `check_forms` Pass-1 seam, where it fires identically in every mode (the
    // mode-parity MUST) and is the only place that also sees the prelude OUTER
    // scope. The former `additive` flag threaded into the two int-side reject
    // seams is retired; Pass-0 import/export install keeps only §8.6.5 ambiguity
    // detection (including the distinct-terminal prelude-overlap poison).

    // Prologue: strategy setup + static cycle gate + prelude fallback/inject +
    // Pass-0 structural peel + the signature barrier. Any of these can surface a
    // dependency gap; the in-progress frame is dropped (atomic discard, live
    // unchanged) and the caller drives the wait + retry-from-top.
    if !generation_started && let Some(dep) = run_cluster_prologue(ctx, module, sexps, strategy)? {
        return Ok(ClusterOnce::Gap {
            dep,
            continuation: continuation.clone(),
            generation_started: false,
        });
    }

    // --- Pass 2: per-sexp expand-then-check ---
    let pass2_result = pass2_check_bodies_with_expansion(
        ctx,
        module,
        continuation,
        &mut expanded_program,
        prefix,
        &mut turn_definitions,
    )?;

    let program = match strategy {
        ModuleStrategy::Replace => continuation.provenance().clone(),
        ModuleStrategy::Additive => SourceProvenance::Increment,
    };
    finish_pass2(
        ctx,
        module,
        sexps,
        expanded_program,
        prefix,
        pass2_result,
        program,
        &mut turn_definitions,
    )
}

/// The ordinary definitions one cluster attempt has built, each with its
/// staged authored-form record (`design/int/session-persistence.md` §2.4.1).
/// The records reach the live introspection map only through the cluster's
/// publication, which keys each `impl` record from its writer record; a gap or
/// error drops them with this attempt.
#[derive(Default)]
struct BuiltProgram {
    forms: Vec<TopLevel>,
    records: Vec<(BuiltIdentity, crate::session_v4::Introspection)>,
    /// The written origin of every built definition read from the module's
    /// file (`design/int/io-integration.md` §1.4); recorded into the table
    /// the generation publishes.
    origins: Vec<(BuiltIdentity, Span)>,
    /// The position each authored form of this attempt was given, by span, so
    /// every definition one form produces shares it.
    positions: Vec<(Span, crate::session_v4::AuthoredPosition)>,
}

impl BuiltProgram {
    /// The authorship position of `authored` (`design/int/s125-binary-clean.md`
    /// §4.2): a form the REPL entered takes the session's next entry
    /// sequence, after every file position; a form read from the module's
    /// file takes its byte offset there.
    fn position_of(
        &mut self,
        ctx: &ModuleCompiler,
        authored: &Sexp,
    ) -> crate::session_v4::AuthoredPosition {
        use crate::session_v4::AuthoredPosition;
        let span = authored.span();
        if let Some((_, position)) = self.positions.iter().find(|(seen, _)| *seen == span) {
            return *position;
        }
        let position = if ctx.eval_driven {
            let sequence = ctx.shared_state.map_or(0, |shared| {
                shared
                    .entered_forms
                    .fetch_add(1, std::sync::atomic::Ordering::Relaxed)
            });
            AuthoredPosition::entered(sequence)
        } else {
            AuthoredPosition::in_file(span.start)
        };
        self.positions.push((span, position));
        position
    }

    /// Give `authored` the position of the live entry it re-enters, before
    /// any of its definitions asks for one.
    fn inherit_position(&mut self, authored: &Sexp, position: crate::session_v4::AuthoredPosition) {
        let span = authored.span();
        self.positions.retain(|(seen, _)| *seen != span);
        self.positions.push((span, position));
    }

    /// Append `built`, staging one record per definition when the session
    /// keeps introspection. Every definition takes its authored entry's form.
    fn extend(&mut self, ctx: &ModuleCompiler, module: &ModuleFullPath, built: Built<'_>) {
        if let Some(origin) = written_origin(ctx, built.authored_origin) {
            self.origins.extend(
                built
                    .forms
                    .iter()
                    .filter_map(|top| definition_identity(module, top))
                    .map(|identity| (identity, origin)),
            );
        }
        if ctx.introspection.is_some() {
            let position = self.position_of(ctx, built.authored_origin);
            let source = verbatim_source_slice(ctx, module, built.authored_origin)
                .unwrap_or_else(|| crate::pretty::pretty_print_plain(built.authored_origin));
            for top in &built.forms {
                let Some(key) = definition_identity(module, top) else {
                    continue;
                };
                let ast = match top {
                    TopLevel::Defn(defn) => Some(defn.clone()),
                    _ => None,
                };
                self.records.push((
                    key,
                    crate::session_v4::Introspection {
                        source: Some(source.clone()),
                        sexp: Some(built.authored_origin.clone()),
                        expanded: built.expanded.cloned(),
                        ast,
                        position: Some(position),
                        origin: built.origin.clone(),
                        macros_used: built.macros_used.to_vec(),
                        entry_keys: built.entry_keys.to_vec(),
                        ..Default::default()
                    },
                ));
            }
        }
        self.forms.extend(built.forms);
    }
}

/// The written origin of `authored`: its span when the form was read from
/// the module's file, and none for a form the REPL entered, whose span is not
/// a position in the file (`design/int/io-integration.md` §1.4). The same
/// discriminator chooses an authored form's position
/// ([`BuiltProgram::position_of`]), so origin and position agree.
fn written_origin(ctx: &ModuleCompiler, authored: &Sexp) -> Option<Span> {
    (!ctx.eval_driven).then(|| authored.span())
}

/// Record a cluster's keyed written origins into the table its generation
/// publishes: the prepared turn's staging table, or the live table under its
/// write guard where the check committed directly
/// (`design/int/io-integration.md` §1.4). Every key lies in the cluster's
/// module; one outside it is an internal error (row WO-1's return condition).
fn record_written_origins(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    origins: Vec<(FQSymbol, Span)>,
    prepared: Option<&mut crate::worker::PreparedCommit>,
) -> Result<(), CranelispError> {
    if origins.is_empty() {
        return Ok(());
    }
    let mut keyed = Vec::with_capacity(origins.len());
    for (key, span) in origins {
        if key.module != *module {
            return Err(CranelispError::CodegenError {
                message: format!(
                    "internal: the written origin of `{key}` is keyed outside its cluster's module `{module}`"
                ),
                location: ErrorLocation::from_span(span),
            });
        }
        keyed.push((key.symbol, span));
    }
    match prepared {
        Some(prepared) => prepared.record_written_origins(keyed),
        None => {
            let mut table = ctx.symbol_tables.get_mut(module).ok_or_else(|| {
                CranelispError::CodegenError {
                    message: format!(
                        "internal: module `{module}` has no table to record its written origins in"
                    ),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                }
            })?;
            for (name, span) in keyed {
                table.record_written_origin(name, span);
            }
        }
    }
    Ok(())
}

/// A cluster attempt's staged per-definition records, keyed once the
/// generation's `impl` identities settle.
struct StagedRecords {
    records: Vec<(BuiltIdentity, crate::session_v4::Introspection)>,
    origins: Vec<(BuiltIdentity, Span)>,
}

/// One authored form's build: its top-level definitions, the expansion
/// they were built from, if any, and what the expander recognised.
struct Built<'a> {
    authored_origin: &'a Sexp,
    expanded: Option<&'a Sexp>,
    /// Whether the built forms are written, or a macro call's products.
    origin: crate::session_v4::DefinitionOrigin,
    /// For a macro call, every key its expansion defines.
    entry_keys: &'a [crate::session_v4::EntryKey],
    /// The form's own module's macros its expansion recognised.
    macros_used: &'a [FQSymbol],
    forms: Vec<TopLevel>,
}

/// What a cluster attempt has expanded so far: the ordinary forms, and the
/// facts each of its macro checkpoints reads. A resumed attempt starts from
/// the facts its continuation carried and re-walks the continuation's forms.
struct ExpandedPrefix {
    forms: Vec<OriginatedForm>,
    attempt: AttemptFacts,
}

/// What one cluster attempt carries into each macro checkpoint: the modules
/// whose qualified macro heads its expansion recognised
/// (`design/int/int.md` §7.6.2), and its provenance, whose later members the
/// checkpoint's publication cycle check skips (§6.11).
pub(super) struct AttemptFacts {
    pub(super) macro_lookup_dependencies: BTreeSet<ModuleFullPath>,
    provenance: SourceProvenance,
    /// Readiness at the attempt's start, which every gap verdict reads
    /// (`design/int/int.md` §6.3.2).
    readiness: crate::scheduler::ReadinessObservation,
}

impl AttemptFacts {
    /// Whether the attempt is a whole-file rebuild, which replaces the
    /// module's authored records rather than redefining them.
    pub(super) fn replaces_module_records(&self) -> bool {
        matches!(self.provenance, SourceProvenance::WholeSource { .. })
    }

    /// The members a whole-file rebuild's reload pass rebuilds after this
    /// module; `None` for any other attempt.
    pub(super) fn later_members(&self) -> Option<&BTreeSet<ModuleFullPath>> {
        match &self.provenance {
            SourceProvenance::WholeSource { later_members, .. } => Some(later_members),
            SourceProvenance::Increment => None,
        }
    }
}

impl ExpandedPrefix {
    fn resuming(
        continuation: &SourceContinuation,
        readiness: crate::scheduler::ReadinessObservation,
    ) -> Self {
        ExpandedPrefix {
            forms: Vec::new(),
            attempt: AttemptFacts {
                macro_lookup_dependencies: continuation.macro_lookup_dependencies().clone(),
                provenance: continuation.provenance().clone(),
                readiness,
            },
        }
    }

    fn expanded_forms(&self) -> Vec<Sexp> {
        self.forms
            .iter()
            .map(|expanded| expanded.form.clone())
            .collect()
    }

    /// The continuation of a gap: this prefix, then `rest`, not yet expanded.
    fn continuation_with(
        &self,
        rest: impl IntoIterator<Item = OriginatedForm>,
    ) -> SourceContinuation {
        let mut forms = self.forms.clone();
        forms.extend(rest);
        SourceContinuation::resumed(
            forms,
            self.attempt.macro_lookup_dependencies.clone(),
            self.attempt.provenance.clone(),
        )
    }
}

/// `forms`, all produced from the written form `origin`.
fn originated(forms: Vec<Sexp>, origin: &Sexp) -> impl Iterator<Item = OriginatedForm> + '_ {
    forms.into_iter().map(|form| OriginatedForm {
        form,
        authored: origin.clone(),
    })
}

/// Cluster prologue: strategy-specific setup (active module, static import
/// closure, GOT clear + prelude fallback/inject on `Replace`), the Pass-0
/// structural-form peel, and the signature barrier. Returns `Some(dep)` when any
/// step surfaces a dependency gap (the caller drops the frame and retries from
/// the top); `None` to proceed to Pass 1.
fn run_cluster_prologue(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    sexps: &[Sexp],
    strategy: ModuleStrategy,
) -> Result<Option<ModuleFullPath>, CranelispError> {
    // S93 signature/body pre-pass — the cluster's STATIC import closure
    // (`signature-body-prepass.md` §3.1/§4). Computed ONCE from this cluster's
    // Pass-0 `(import …)` decls; a cycle is a clean compile-time error (D0030
    // mutual-import disposition: NOT compiled), surfaced at the import site
    // instead of the H6/H7-era half-published `'sym' not found in module 'x'`.
    // The same `ClosureOrder` is reused by the body-boundary signature barrier
    // (Invariant PP) below. `None` when the cluster declares no imports.
    let closure;
    // The children this cluster's bare `import`/`export` names may reach,
    // settled once for the closure and Pass 0 (`design/int/int.md` §6.9).
    let declared = dependency::cluster_declared_children(ctx, module, sexps);

    if strategy == ModuleStrategy::Replace {
        ctx.set_current_module(module.clone());

        // Prelude fallback bit (§8.8.1) — single-sourced via `ensure_prelude_bit`
        // (FIXME 0516 fold-in), fresh-recompute discipline for the Replace path.
        // It is set before the static gate, which reads it as the root's
        // implicit prelude dependency (`design/int/int.md` §6.12).
        ensure_prelude_bit(ctx, module, sexps, true);

        // Static cycle gate — fast-exits when the cluster has no dependency.
        closure = dependency::static_import_closure(ctx, module, sexps, &declared)?;

        // Ensure prelude is LOADED so the fallback has a table to consult.
        if let Some(dep) = inject_prelude_if_needed(ctx, module, sexps)? {
            return Ok(Some(dep));
        }
    } else {
        // Additive (REPL eval): just set the active module. Module state
        // persists from previous evals — no clear, no re-injection.
        ctx.set_current_module(module.clone());

        // S78 §2.7 — the per-module prelude-fallback bit was set ON at the
        // entry module's startup compile and persists across REPL turns. If a
        // REPL form now explicitly references prelude (`(import [prelude []])`
        // refusal, or a selective `(import [prelude [...]])`), the implicit
        // fallback must turn OFF for this module (spec §8.8.1). Single-sourced
        // via `ensure_prelude_bit` (FIXME 0516 fold-in), incremental-delta
        // discipline for the Additive path — the SAME invariant the Replace arm
        // writes fresh, one helper.
        ensure_prelude_bit(ctx, module, sexps, false);

        // Static cycle gate for the eval path too (S93 Invariant PP). The eval
        // thread is the genuine barrier waiter; a REPL turn whose static
        // closure is cyclic, through an `(import …)` or the implicit prelude,
        // is rejected up front, and the closure is reused by the body-boundary
        // barrier below.
        closure = dependency::static_import_closure(ctx, module, sexps, &declared)?;
    }

    // --- Pass 0: structural-form peel (import/export/mod/platform) ---
    if let Some(dep) = pass0_peel_structural(ctx, module, sexps, &declared)? {
        return Ok(Some(dep));
    }

    // --- Signature barrier (S93 Invariant PP; BC §6 ruling B) ---
    // No body (Pass-1/Pass-2) is admitted until EVERY module in the static
    // import closure is ready: at its publication when it shares a cycle of the
    // completion graph with this module, otherwise at its terminal typecheck
    // pool (`design/int/int.md` §6.11, Route independence). This makes "a body never reads an
    // incompletely-published sibling" a structurally-verifiable property of
    // `process_cluster_once` (§3.3), rather than an invariant only emergent from
    // the per-dep Pass-0 convention — and it covers TRANSITIVE closure members
    // Pass-0's direct-import peel does not. The worker check-and-blocks ATOMICALLY
    // (single lock, no lost-wakeup gap) on the first unready member and frees its
    // thread back to the pool (Gap → requeue-when-ready, the requeue kernel); the
    // eval thread — the sole genuine waiter — blocks inside the scheduler and
    // proceeds when the barrier opens. A signature dependency therefore never
    // reaches the body as a half-published read.
    if let Some(ref c) = closure
        && let Some(member) = dependency::gate_body_on_signature_barrier(ctx, module, c)?
    {
        return Ok(Some(member));
    }
    Ok(None)
}

/// Pass 0 — peel structural forms (`import`/`export`/`mod`/`platform`).
/// Imported symbols must be in scope before Pass-1 checks trait-impl bodies. An
/// unloaded dep is registered + blocked on inside `handle_*` and returned here
/// as `Some(dep)` so the cluster retries from the top once it is live.
fn pass0_peel_structural(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    sexps: &[Sexp],
    declared: &crate::imports::DeclaredChildren,
) -> Result<Option<ModuleFullPath>, CranelispError> {
    for sexp in sexps.iter() {
        match classify_form(sexp, module)? {
            // FIXME 0548 — record the persistence entry only AFTER `handle_*`
            // resolves successfully (`BlockAction::Continue`). A structural form
            // that FAILS resolution errors via `?` before we reach the record,
            // so it leaves no trace on the persistence list `save.rs` re-emits —
            // a failed import/export/mod/platform is never written into the
            // regenerated backing `.cl`. (`Block` is not a failure: the dep must
            // load and the cluster retries from the top, where the successful
            // resume records it.) Applied uniformly across all four forms.
            FormKind::Import(specs) => match handle_import(ctx, module, specs.clone(), declared)? {
                BlockAction::Continue => {
                    record_imports_on_symbol_table(ctx, module, &specs);
                }
                BlockAction::Block { dep_module } => return Ok(Some(dep_module)),
            },
            FormKind::Export(specs) => match handle_export(ctx, module, &specs, declared)? {
                BlockAction::Continue => {
                    record_exports_on_symbol_table(ctx, module, &specs);
                }
                BlockAction::Block { dep_module } => return Ok(Some(dep_module)),
            },
            FormKind::Mod(decl) => match handle_mod(ctx, module, &decl)? {
                BlockAction::Continue => {
                    record_submodule_on_symbol_table(ctx, module, &decl);
                }
                BlockAction::Block { dep_module } => return Ok(Some(dep_module)),
            },
            FormKind::Platform(spec) => match handle_platform(ctx, module, &spec)? {
                BlockAction::Continue => {
                    record_platform_on_symbol_table(ctx, module, &spec);
                }
                BlockAction::Block { dep_module } => return Ok(Some(dep_module)),
            },
            _ => {} // Regular, Defmacro — handled in Pass 1 / Pass 2.
        }
    }
    Ok(None)
}

/// Finalize Pass 2: on `Complete`, run `finalize_cluster` then drive declared
/// submodules (FIXME 0342); on `BlockedOnFqModule`, drive the unloaded FQ
/// dependency and surface a gap for retry-from-top.
#[allow(clippy::too_many_arguments)]
fn finish_pass2(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    origin_sexps: &[Sexp],
    built: BuiltProgram,
    prefix: &ExpandedPrefix,
    pass2_result: Pass2Result,
    program: SourceProvenance,
    turn_definitions: &mut Option<&mut crate::session_v4::TurnDefinitions>,
) -> Result<ClusterOnce, CranelispError> {
    let BuiltProgram {
        forms: expanded_program,
        records,
        origins,
        positions: _,
    } = built;
    let expanded_program = expanded_program.as_slice();
    match pass2_result {
        Pass2Result::Complete => {
            // Finalize: single `check_program_compat` over the expanded
            // cluster. A surviving FQ-auto-load gap is driven (register +
            // block) and surfaces as `Gap`; any other gap is a hard error.
            let Finalized {
                mut outcome,
                impl_identities,
            } = finalize_cluster(
                ctx,
                module,
                origin_sexps,
                expanded_program,
                prefix,
                StagedRecords { records, origins },
                &program,
            )?;
            if let ClusterOnce::Done { processed, .. } = &mut outcome
                && let Some(shared) = ctx.shared_state
            {
                crate::worker::compile_and_publish_processed_without_notify(processed, shared)?;
            }
            if matches!(outcome, ClusterOnce::Done { .. })
                && let Some(definitions) = turn_definitions.as_deref_mut()
            {
                definitions.settle(&impl_identities)?;
                let published = expanded_program
                    .iter()
                    .filter_map(|top| definition_identity(module, top))
                    .map(|identity| impl_identities.key_of(&identity))
                    .collect::<Result<Vec<FQSymbol>, _>>()?;
                if !definitions.mark_published(&published) {
                    return Err(CranelispError::CodegenError {
                        message: "published definition was absent from the turn receipt"
                            .to_string(),
                        location: ErrorLocation::from_span(Span::SYNTHETIC),
                    });
                }
            }
            // FIXME 0342 — only AFTER the parent's symbols are committed to live
            // (finalize_cluster done) do we drive declared submodules. This is
            // the deferral that lets a submodule's `(import [super [helper]])`
            // resolve the now-live parent symbol. A submodule that needs loading
            // surfaces as a `Gap`; the cluster retries from the top (idempotent —
            // already-loaded submodules are skipped). Both the worker entry
            // (`cluster::process_cluster`) and the REPL entry
            // (`session_v4::process_single_form`) drive this same core.
            if matches!(outcome, ClusterOnce::Done { .. }) {
                // The generation has published: a retry carries no source and
                // only drives the declared submodules, so it is an increment.
                let published = SourceContinuation::source(Vec::new());
                store_pool_continuation(ctx, module, &published, true);
                ctx.scheduler.mark_generation_published(module);
                if let Some(dep) = drive_submodules(ctx, module)? {
                    return Ok(ClusterOnce::Gap {
                        dep,
                        continuation: published,
                        generation_started: true,
                    });
                }
            }
            Ok(outcome)
        }
        Pass2Result::BlockedOnFqModule {
            dep_module,
            continuation,
            ref_span: checkpoint_span,
        } => {
            // An FQ reference to an unloaded module surfaced during expansion
            // (Pass 2 macro recognition). Drive the dependency (register + block)
            // with import's file-resolution rules; the cluster retries from the
            // top once it is live (FIXME 0268). 0571 AL-3: attribute a
            // missing-module failure to the REFERENCE SITE (`dep_module/...` in
            // the cluster's forms), not the bogus module-head `0..0` span.
            let ref_span = expanded_program
                .iter()
                .find_map(|tl| match tl {
                    TopLevel::Expr(e) => find_module_qualified_ref_span(e, dep_module.as_ref()),
                    TopLevel::Defn(d) => d
                        .variants
                        .iter()
                        .find_map(|v| find_module_qualified_ref_span(&v.body, dep_module.as_ref())),
                    _ => None,
                })
                .unwrap_or(checkpoint_span);
            store_pool_continuation(ctx, module, &continuation, true);
            let driven = drive_module_dep(ctx, module, &dep_module, ref_span)?;
            Ok(ClusterOnce::Gap {
                dep: driven,
                continuation,
                generation_started: true,
            })
        }
    }
}

/// Wait on a covered-set member that has not yet published, through the one
/// dependency seam; the cluster retries from the top when it publishes
/// (`design/int/int.md` §7.6.4). The member is reached through another
/// module's edges, so the wait is located at the cluster's head.
fn await_unpublished_member(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    origin_sexps: &[Sexp],
    prefix: &ExpandedPrefix,
    member: ModuleFullPath,
) -> Result<Finalized, CranelispError> {
    let head = origin_sexps
        .first()
        .map_or(Span::SYNTHETIC, |sexp| sexp.span());
    let continuation = prefix.continuation_with([]);
    store_pool_continuation(ctx, module, &continuation, true);
    let driven = drive_module_dep(ctx, module, &member, head)?;
    Ok(Finalized::unpublished(ClusterOnce::Gap {
        dep: driven,
        continuation,
        generation_started: true,
    }))
}

/// Finalize a fully expanded cluster: single `check_program_compat` dispatch,
/// then build the `Done` outcome (S78 — replaces the legacy `finalize_module`).
///
/// Per Decision 44's 2026-05-13 third amendment, the typecheck dispatch is one
/// `check_forms` call over `expanded_program` plus the accumulated
/// default-method defns. The cluster-mode staging path inside
/// `check_program_compat` commits per-symbol entries to live on `Ok` / discards
/// on `Err`.
///
/// FQ auto-loading (spec §8.5.4 / §9.3.6, FIXME 0268): a recoverable gap naming
/// an unloaded module is driven to readiness here (register + block, same
/// file-resolution rules as `import`) and surfaces as `ClusterOnce::Gap` — the
/// cluster retries from the top once the dep is live. No speculative function
/// JIT push; the synchronous dependency typecheck-and-compile is the only
/// mechanism.
fn finalize_cluster(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    origin_sexps: &[Sexp],
    expanded_program: &[TopLevel],
    prefix: &ExpandedPrefix,
    staged: StagedRecords,
    program: &SourceProvenance,
) -> Result<Finalized, CranelispError> {
    let mut final_working = wrap_exprs_as_defns(expanded_program);

    // Automatic IO scheduling (spec §10.12; design/int/bind-chain-analysis.md
    // §5.1): the single mode-uniform seam, after expansion and before
    // typecheck. The pass resolves callees through the committed scope macro
    // recognition uses; the table guard is released before typecheck commits.
    // A module with no committed table is left unscheduled, which is sound.
    // `CRANELISP_NO_IO_SCHEDULE` (presence disables) is read once here (§5.5).
    if std::env::var("CRANELISP_NO_IO_SCHEDULE").is_err()
        && let Some(table) = crate::expander::committed_view(ctx.symbol_tables, module)
    {
        let view = cranelisp_types::View::single(&table);
        let prelude = ModuleFullPath::from(crate::expander::PRELUDE_MODULE);
        let scope = crate::expander::committed_scope(
            ctx.symbol_tables,
            ctx.module_aliases,
            ctx.prelude_fallback,
            module,
            &view,
            &prelude,
        );
        crate::session_setup::apply_bind_chain_analysis(&mut final_working, &scope, module);
    }

    // FIXME 0650 §2.1 (macro-diagnostic-reanchoring.md) — the finalize/typecheck
    // application site of the SAME re-anchor transform the W4 build path uses.
    // A `def`/`const` (stdlib macros) whose EXPANSION typechecks with an error
    // surfaces it here carrying the macro output's SYNTHETIC span (marshal
    // `Span::SYNTHETIC` / the macro result copy's ≥1M band), anchored at no
    // source byte with no `in expansion of …` provenance. Re-anchor a
    // synthetic-located finalize error to the origin form int holds. Keyed on
    // the SYNTHETIC-LOCATION predicate (outside EVERY origin form's real extent),
    // NEVER on error class — a native finalize error (its span within an origin
    // form) passes through unchanged.
    let mut prepared = None;
    let (maybe_gap, cluster_warnings, unresolved_dispatch) = if let Some(shared) = ctx.shared_state
    {
        match crate::worker::prepare_cluster_commit_with_demands(
            ctx.symbol_tables,
            ctx.module_aliases,
            ctx.prelude_fallback,
            module,
            &final_working,
            crate::worker::OwedFacts {
                lookup_dependencies: &prefix.attempt.macro_lookup_dependencies,
            },
            program,
            shared,
        ) {
            Ok(None) => (None, Vec::new(), Vec::new()),
            Ok(Some(Err(crate::worker::PlanningGap::Resolution(gap)))) => {
                (Some(gap), Vec::new(), Vec::new())
            }
            Ok(Some(Err(crate::worker::PlanningGap::Member(
                crate::worker::UnpublishedMember(member),
            )))) => {
                return await_unpublished_member(ctx, module, origin_sexps, prefix, member);
            }
            Ok(Some(Ok((mut turn, check)))) => {
                turn.unresolved_dispatch = check.unresolved_dispatch.clone();
                prepared = Some(turn);
                (None, check.warnings, check.unresolved_dispatch)
            }
            Err(error) => return Err(reanchor_finalize_error(error, &prefix.forms)),
        }
    } else {
        match check_program_compat(
            ctx.symbol_tables,
            ctx.module_aliases,
            ctx.prelude_fallback,
            module,
            &final_working,
            None,
        ) {
            Ok(result) => result,
            Err(error) => return Err(reanchor_finalize_error(error, &prefix.forms)),
        }
    };
    if let Some(gap) = maybe_gap {
        // 0571 (B4/B5 + AL-3): the qualified-reference gap now fires
        // unconditionally on a member-absent abs module (typecheck
        // `resolve_qualified`). INT owns the decision from the module's LIVE
        // state (Principle 3/17 — typecheck stays scheduler-free). The
        // reference-site span makes every diagnostic actionable (AL-3), replacing
        // the `Span::SYNTHETIC` module-head span the wrap reported at.
        //
        // Latent coupling (0609, shim removal): the deleted `phantom_member_diagnostic`
        // int shim once caught a current-module-relative CHILD gap
        // (`<current>.<qualifier>/<member>`) that typecheck's `checker::lookup`
        // synthesised BEFORE probing the absolute module — a member-absent loaded
        // module could survive as a phantom child gap. That shape is now
        // foreclosed: 0571 made member-absent gap unconditionally on the absolute
        // module, and Pass-1 macro recognition hard-errors on `PrivateInaccessible`
        // for a qualified non-macro atom (the de-facto privacy gate). The removal
        // relies on that hard-error path: `checker.rs` `lookup`'s `Err(_)` arm
        // swallows the absolute probe's privacy error into a phantom child gap, so
        // if recognition ever stops hard-erroring there, the honest cure is in
        // typecheck (surface the absolute probe's privacy error from `lookup`) —
        // NOT a re-grown int shim.
        if let Some(dep) = gap_target_module(&gap) {
            let member = gap_member(&gap);
            // Both decisions below report at this one reference site (int.md
            // §6.3.1); the typed gap alone chooses what to load.
            let ref_span = gap_reference_span(
                expanded_program,
                &GapReference {
                    module: &dep,
                    member: &member,
                    referring_module: module,
                    module_aliases: ctx.module_aliases,
                },
            );
            // Module loaded before this attempt read any table, and still
            // (`gap_verdict`) ⇒ its signatures were fully published when
            // typecheck read them, so the member GENUINELY does not exist ⇒
            // the honest "module X has no member Y" at the reference site
            // (§8.5.4, `design/int/int.md` §6.3.2). Authored via the single
            // `module_has_no_member_error` seam (I4, 0571.2). A module that
            // published since is retried once; the retry's observation sees it
            // ready, so a genuinely absent member is then refused.
            if gap_verdict(ctx, &prefix.attempt.readiness, &dep) == GapVerdict::Absent {
                return Err(module_has_no_member_error(&dep, &member, ref_span));
            }
            // Absent OR present-but-non-terminal ⇒ drive it (register + park): a
            // not-yet-loaded module loads then re-drives; a present-but-non-
            // terminal module parks via `drive_module_dep`'s already-loaded /
            // `block_dep` arm, whose `block_for_typecheck` acyclicity check
            // converts a genuine FQ cycle into the honest circular-dependency
            // error (B4/B5). A missing-module file surfaces `drive_module_dep`'s
            // "module not found" at the reference span (AL-3).
            let continuation = prefix.continuation_with([]);
            store_pool_continuation(ctx, module, &continuation, true);
            let driven = drive_module_dep(ctx, module, &dep, ref_span)?;
            return Ok(Finalized::unpublished(ClusterOnce::Gap {
                dep: driven,
                continuation,
                generation_started: true,
            }));
        }
        // Not an FQ-module gap we can act on — surface a hard error so the
        // failure is not silently swallowed.
        return Err(CranelispError::TypeError {
            message: unresolved_reference_message(&gap),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        });
    }

    // The expanded program travels back to the driver with the cluster.
    let program: Vec<TopLevel> = expanded_program.to_vec();

    // Each `impl` is keyed from the record its check wrote: the staging
    // table's, or the live table's when the check committed directly
    // (`design/int/int.md` §6.13, Live-turn timing).
    let impl_identities = match &prepared {
        Some(prepared) => ImplIdentities::settle(module, prepared.written_trait_impls(), &program)?,
        None => match ctx.symbol_tables.get(module) {
            Some(table) => ImplIdentities::settle(module, &table.written_trait_impls, &program)?,
            None => ImplIdentities::settle(module, &[], &program)?,
        },
    };
    let records = staged
        .records
        .into_iter()
        .map(|(identity, record)| Ok((impl_identities.key_of(&identity)?, record)))
        .collect::<Result<Vec<_>, CranelispError>>()?;
    let origins = staged
        .origins
        .into_iter()
        .map(|(identity, span)| Ok((impl_identities.key_of(&identity)?, span)))
        .collect::<Result<Vec<_>, CranelispError>>()?;
    for (key, record) in &records {
        let span = record.sexp.as_ref().map_or(Span::SYNTHETIC, Sexp::span);
        refuse_generated_redefinition(
            ctx.introspection,
            &prefix.attempt,
            key,
            &record.origin,
            span,
        )?;
    }
    record_written_origins(ctx, module, origins, prepared.as_mut())?;

    // Cluster-level metadata. The per-symbol staging entries already committed
    // to live inside `check_program_compat`; the typecheck warning channel
    // (FIXME 0365) flows back on the `Ok` path and is threaded onto
    // `ProcessedCluster.warnings` so the REPL driver renders each as a
    // `; warning: <message>` line. The staged authored-form records install
    // only when this cluster's generation publishes.
    let mut processed =
        crate::cluster::ProcessedCluster::from_parts(cluster_warnings, Vec::new(), records);
    // 0611 carrier — the return-poly dispatch sites still unresolved at
    // finalize (EMPTY for every valid program). The eval driver consults these
    // at the `__expr` eval-result boundary (class (b), Principle 19): a bare
    // `(zed)` reaching the eval path dies with the §3.11 ambiguity instead of
    // leaking the backend `__expr`-has-no-GOT-slot error.
    processed.set_unresolved_dispatch(unresolved_dispatch);
    if let Some(prepared) = prepared {
        processed.set_prepared(prepared);
    } else if ctx.shared_state.is_some() {
        processed.pending_codegen_notification = Some((module.clone(), Vec::new()));
    }

    Ok(Finalized {
        outcome: ClusterOnce::Done { processed, program },
        impl_identities,
    })
}

/// Refuse staging `key` with the `staged` origin when the live definition
/// under that key was generated by a macro call, unless the turn re-enters
/// that same call (`spec/09-macros.md` §9.6.1;
/// `design/int/s125-binary-clean.md` §4.4, §4.6 R2). Both publication points
/// ask it before anything for the key publishes: the macro checkpoint and the
/// cluster's finalisation. The refusal is located at the redefining form, so
/// the live definition and the backing file stand. A whole-file rebuild
/// replaces the module's records, so it redefines nothing.
fn refuse_generated_redefinition(
    introspection: Option<&dashmap::DashMap<FQSymbol, crate::session_v4::Introspection>>,
    attempt: &AttemptFacts,
    key: &FQSymbol,
    staged: &crate::session_v4::DefinitionOrigin,
    span: Span,
) -> Result<(), CranelispError> {
    if attempt.replaces_module_records() {
        return Ok(());
    }
    let Some(call) = introspection
        .and_then(|live| live.get(key))
        .and_then(|live| match &live.origin {
            crate::session_v4::DefinitionOrigin::Generated(call) => Some(call.clone()),
            crate::session_v4::DefinitionOrigin::Written => None,
        })
    else {
        return Ok(());
    };
    if staged.is_generated_by(&call) {
        return Ok(());
    }
    Err(generated_redefinition_error(key, &call, span))
}

/// The §9.6.1 refusal of a redefinition of `key`, which `call` generated.
fn generated_redefinition_error(
    key: &FQSymbol,
    call: &crate::session_v4::MacroCall,
    span: Span,
) -> CranelispError {
    CranelispError::TypeError {
        message: format!(
            "cannot redefine `{}`: it is a macro-generated definition of a call of `{}`; \
             only the same macro call may replace it (spec §9.6.1)",
            key.symbol,
            call.macro_name()
        ),
        location: ErrorLocation::from_span(span),
    }
}

/// A finalized cluster attempt: its outcome, and the identities its `impl`
/// forms were keyed by, which the turn receipt settles from.
struct Finalized {
    outcome: ClusterOnce,
    impl_identities: ImplIdentities,
}

impl Finalized {
    fn unpublished(outcome: ClusterOnce) -> Self {
        Finalized {
            outcome,
            impl_identities: ImplIdentities::default(),
        }
    }
}

/// The single author of the §8.5.4 "module X has no member Y" diagnostic (I4,
/// 0571.2). The FQ-gap decision arm (`finalize_cluster`, a member-absent
/// terminal module) is its sole caller, so the diagnostic has exactly one
/// authoring site — no display-envelope mirror (Principle 7). `span` is the
/// arm's [`gap_reference_span`].
fn module_has_no_member_error(module: &ModuleFullPath, member: &str, span: Span) -> CranelispError {
    CranelispError::ModuleError {
        message: format!("module '{module}' has no member '{member}'"),
        location: ErrorLocation::from_span_file(span, None),
    }
}

/// A gap's `module/member` identity together with the scope the cluster wrote
/// its reference in.
pub(crate) struct GapReference<'a> {
    pub(crate) module: &'a ModuleFullPath,
    pub(crate) member: &'a str,
    pub(crate) referring_module: &'a ModuleFullPath,
    pub(crate) module_aliases: &'a ModuleAliases,
}

impl GapReference<'_> {
    /// The gap's module is the qualifier as written (a member missing from a
    /// present module) or its alias substitution (an absent module, spec
    /// §8.6.6), and the gap does not say which, so either form matches.
    fn is_written_as(&self, written: WrittenRef<'_>) -> bool {
        written.qualified().is_some_and(|(qualifier, member)| {
            let qualifier = ModuleFullPath::from(qualifier);
            member == self.member
                && (qualifier == *self.module
                    || cranelisp_types::substitute_module_alias(
                        self.module_aliases,
                        self.referring_module,
                        &qualifier,
                    ) == *self.module)
        })
    }
}

/// A reference as the program wrote it, offered to a reference-site predicate.
#[derive(Clone, Copy)]
enum WrittenRef<'a> {
    /// A symbol spelling: an `Expr::Var` name or a trait-signature tail symbol.
    Spelled(&'a str),
    /// A type-position head with its as-written qualification.
    Type(&'a TypeRef),
}

impl<'a> WrittenRef<'a> {
    /// `(qualifier, member)` when the reference is qualified. A spelling splits
    /// at its first `/` with both halves non-empty, the value resolver's grammar
    /// (`cranelisp_types` `resolve::split_qualified`, Principle 16).
    fn qualified(self) -> Option<(&'a str, &'a str)> {
        match self {
            WrittenRef::Spelled(name) => name
                .split_once('/')
                .filter(|(qualifier, member)| !qualifier.is_empty() && !member.is_empty()),
            WrittenRef::Type(type_ref) => type_ref
                .module
                .as_ref()
                .map(|qualifier| (qualifier.as_ref(), type_ref.name.as_ref())),
        }
    }
}

/// The span of the first reference to `reference` in `program`, in value or
/// type position, or `Span::SYNTHETIC` when nothing matches (int.md §6.3.1).
pub(crate) fn gap_reference_span(program: &[TopLevel], reference: &GapReference<'_>) -> Span {
    let pred = |written: WrittenRef<'_>| reference.is_written_as(written);
    program
        .iter()
        .find_map(|tl| find_reference_span_in_toplevel(tl, &pred))
        .unwrap_or(Span::SYNTHETIC)
}

/// The first matching reference in a top-level form. A type reference carries
/// no span, so it reports its innermost spanned carrier. Trait references
/// (an impl's trait, bounds, constraints) raise no gap and are not searched.
fn find_reference_span_in_toplevel(
    tl: &TopLevel,
    pred: &impl Fn(WrittenRef<'_>) -> bool,
) -> Option<Span> {
    match tl {
        TopLevel::Expr(e) => find_reference_span(e, pred),
        TopLevel::Defn(d) => find_reference_span_in_defn(d, pred),
        TopLevel::TypeDef { constructors, .. } => constructors
            .iter()
            .flat_map(|ctor| &ctor.fields)
            .find(|field| type_expr_mentions(&field.type_expr, pred))
            .map(|field| field.span),
        TopLevel::TraitDecl(decl) => decl.methods.iter().find_map(|method| {
            if method
                .params
                .iter()
                .any(|(_, ty)| type_expr_mentions(ty, pred))
            {
                Some(method.span)
            } else {
                find_symbol_span(&method.tail, pred)
            }
        }),
        TopLevel::TraitImpl(impl_) => {
            if type_expr_mentions(&impl_.target, pred) {
                Some(impl_.span)
            } else {
                impl_
                    .methods
                    .iter()
                    .find_map(|method| find_reference_span_in_defn(method, pred))
            }
        }
    }
}

fn find_reference_span_in_defn(
    defn: &cranelisp_types::Defn,
    pred: &impl Fn(WrittenRef<'_>) -> bool,
) -> Option<Span> {
    defn.variants.iter().find_map(|variant| {
        if annotations_mention(&variant.params, pred) {
            Some(variant.span)
        } else {
            find_reference_span(&variant.body, pred)
        }
    })
}

fn annotations_mention(
    params: &[(cranelisp_types::Symbol, Option<TypeExpr>)],
    pred: &impl Fn(WrittenRef<'_>) -> bool,
) -> bool {
    params
        .iter()
        .filter_map(|(_, annotation)| annotation.as_ref())
        .any(|annotation| type_expr_mentions(annotation, pred))
}

fn type_expr_mentions(ty: &TypeExpr, pred: &impl Fn(WrittenRef<'_>) -> bool) -> bool {
    match ty {
        TypeExpr::Named(head) => pred(WrittenRef::Type(head)),
        TypeExpr::Applied(head, args) => {
            pred(WrittenRef::Type(head)) || args.iter().any(|arg| type_expr_mentions(arg, pred))
        }
        TypeExpr::FnType(params, ret) => {
            params.iter().any(|param| type_expr_mentions(param, pred))
                || type_expr_mentions(ret, pred)
        }
        TypeExpr::SelfType | TypeExpr::TypeVar(_) | TypeExpr::Bounds(_) => false,
    }
}

/// A trait method's still-unclassified tail: a matching symbol reports its own
/// span.
fn find_symbol_span(sexp: &Sexp, pred: &impl Fn(WrittenRef<'_>) -> bool) -> Option<Span> {
    match sexp {
        Sexp::Symbol(name, span) => pred(WrittenRef::Spelled(name)).then_some(*span),
        Sexp::List(items, _) | Sexp::Bracket(items, _) => {
            items.iter().find_map(|item| find_symbol_span(item, pred))
        }
        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => find_symbol_span(annotation, pred).or_else(|| find_symbol_span(subject, pred)),
        Sexp::Int(..) | Sexp::Float(..) | Sexp::Bool(..) | Sexp::Str(..) | Sexp::Comment(..) => {
            None
        }
    }
}

/// The span of the FIRST `Expr::Var` whose name is qualified by `module` (i.e.
/// `module/...`) — the reference-site span for a missing-module / member-absent
/// FQ diagnostic (0571 AL-3) when only the module (not the member) is known at
/// the seam (the expand-time `BlockedOnFqModule`).
fn find_module_qualified_ref_span(expr: &Expr, module: &str) -> Option<Span> {
    let prefix = format!("{module}/");
    find_reference_span(
        expr,
        &|written| matches!(written, WrittenRef::Spelled(name) if name.starts_with(&prefix)),
    )
}

/// The span of the first reference in `expr` that satisfies `pred`, in program
/// order. The single expression walk both the gap ([`gap_reference_span`]) and
/// module-prefix ([`find_module_qualified_ref_span`]) lookups share (P7). A
/// lambda-parameter or inline annotation reports the lambda or annotation.
fn find_reference_span(expr: &Expr, pred: &impl Fn(WrittenRef<'_>) -> bool) -> Option<Span> {
    let arm = |e: &Expr| find_reference_span(e, pred);
    match expr {
        Expr::Var { name, span, .. } => pred(WrittenRef::Spelled(name.as_ref())).then_some(*span),
        Expr::IntLit { .. }
        | Expr::FloatLit { .. }
        | Expr::BoolLit { .. }
        | Expr::StringLit { .. } => None,
        Expr::Lambda {
            params, body, span, ..
        } => {
            if annotations_mention(params, pred) {
                Some(*span)
            } else {
                arm(body)
            }
        }
        Expr::Annotate {
            annotation,
            expr: body,
            span,
            ..
        } => {
            if type_expr_mentions(annotation, pred) {
                Some(*span)
            } else {
                arm(body)
            }
        }
        Expr::Let { bindings, body, .. } | Expr::ParBind { bindings, body, .. } => bindings
            .iter()
            .find_map(|(_, e)| arm(e))
            .or_else(|| arm(body)),
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => arm(cond)
            .or_else(|| arm(then_branch))
            .or_else(|| arm(else_branch)),
        Expr::Trace { body, .. } => arm(body),
        Expr::Apply { callee, args, .. } => arm(callee).or_else(|| args.iter().find_map(&arm)),
        Expr::Match {
            scrutinee, arms, ..
        } => arm(scrutinee).or_else(|| arms.iter().find_map(|a: &MatchArm| arm(&a.body))),
        Expr::VecLit { elements, .. } => elements.iter().find_map(&arm),
        Expr::ConstrADT { fields, .. } => fields.iter().find_map(&arm),
        Expr::LaunchContinue {
            launched,
            continuation,
            ..
        } => arm(launched).or_else(|| arm(continuation)),
    }
}

/// Internal result from Pass 2 — either complete or blocked.
/// The expanded program is accumulated in the caller's mutable Vec.
enum Pass2Result {
    /// All forms processed. Expanded program is in the caller's Vec.
    Complete,
    // Note: Import/export/mod/platform blocking is now handled in Pass 0.
    /// An FQ macro reference (`mod/macro`) named a not-yet-loaded module during
    /// expansion. The caller drives the dependency and the cluster retries from
    /// the top once it is live (FIXME 0268, spec §9.3.6). S78: no `form_index`
    /// — the whole cluster re-runs (retry-from-top), so there is no Pass-2
    /// resume index to honour.
    BlockedOnFqModule {
        dep_module: ModuleFullPath,
        continuation: SourceContinuation,
        ref_span: Span,
    },
}

/// What processing one regular form left: the forms it expanded, or, when it
/// waits on a dependency, the forms to resume from. Each form carries the
/// authored entry it came from.
enum RegularFormResult {
    Complete(Vec<OriginatedForm>),
    Blocked {
        dep_module: ModuleFullPath,
        continuation: Vec<OriginatedForm>,
        ref_span: Span,
    },
}

enum DefinitionEmissionMarker {
    Ordinary,
    PublishedMacro(FQSymbol),
}

fn record_turn_definition(
    turn_definitions: &mut Option<&mut crate::session_v4::TurnDefinitions>,
    identity: BuiltIdentity,
    published: bool,
) {
    if let Some(definitions) = turn_definitions.as_deref_mut() {
        definitions.record(identity, published);
    }
}

/// Merge the typed ordinary forms and the already-published macro checkpoints
/// in their actual emitted order. `ordinary` markers correspond one-for-one
/// with the frontend-built top levels; macro markers already carry their
/// canonical identity from the checkpoint that published them.
fn record_definition_emissions(
    module: &ModuleFullPath,
    markers: &[DefinitionEmissionMarker],
    built: &[TopLevel],
    turn_definitions: &mut Option<&mut crate::session_v4::TurnDefinitions>,
) -> Result<(), CranelispError> {
    let mut ordinary = built.iter();
    for marker in markers {
        match marker {
            DefinitionEmissionMarker::Ordinary => {
                let Some(top) = ordinary.next() else {
                    return Err(CranelispError::CodegenError {
                        message: "definition emission order did not match the built program"
                            .to_string(),
                        location: ErrorLocation::from_span(Span::SYNTHETIC),
                    });
                };
                if let Some(identity) = definition_identity(module, top) {
                    record_turn_definition(turn_definitions, identity, false);
                }
            }
            DefinitionEmissionMarker::PublishedMacro(symbol) => {
                record_turn_definition(
                    turn_definitions,
                    BuiltIdentity::Keyed(symbol.clone()),
                    true,
                );
            }
        }
    }
    if ordinary.next().is_some() {
        return Err(CranelispError::CodegenError {
            message: "built program contained an untracked definition emission".to_string(),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        });
    }
    Ok(())
}

/// Pass 2: per-sexp expand-then-check, with inline macro compilation
/// and lazy dependency discovery (Step 5).
///
/// Iterates sexps from `start_form_index`. For each:
/// - Import: discover dep, register with scheduler, block if needed.
/// - Export: register export metadata.
/// - Mod: register submodule (write inline body to disk if present).
/// - Platform: load DLL and register type signatures.
/// - Defmacro: skip (already registered in Pass 1).
/// - Regular: try expand, build AST, typecheck body.
fn pass2_check_bodies_with_expansion(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    continuation: &SourceContinuation,
    expanded_program: &mut BuiltProgram,
    prefix: &mut ExpandedPrefix,
    turn_definitions: &mut Option<&mut crate::session_v4::TurnDefinitions>,
) -> Result<Pass2Result, CranelispError> {
    let sexps = continuation.forms();
    let mut idx = 0;
    while idx < sexps.len() {
        let sexp = &sexps[idx];

        match classify_form(sexp, module)? {
            // Import/export/mod/platform forms are processed in Pass 0
            // (before Pass 1). By the time Pass 2 runs, these have already
            // been handled. Skip them here — they are no-ops in Pass 2.
            FormKind::Import(_)
            | FormKind::Export(_)
            | FormKind::Mod(_)
            | FormKind::Platform(_) => {
                idx += 1;
            }
            FormKind::Defmacro => {
                let info = cranelisp_frontend::parse_defmacro(sexp)?;
                let origin = continuation.authored_origin(idx);
                let facts = AuthoredFacts::written(expanded_program.position_of(ctx, origin));
                if let Some(dep_module) =
                    publish_defmacro(ctx, module, &info, sexp, origin, facts, &prefix.attempt)?
                {
                    return Ok(Pass2Result::BlockedOnFqModule {
                        dep_module,
                        continuation: prefix.continuation_with(continuation.originated_from(idx)),
                        ref_span: sexp.span(),
                    });
                }
                record_turn_definition(
                    turn_definitions,
                    BuiltIdentity::Keyed(FQSymbol {
                        module: module.clone(),
                        symbol: info.name,
                    }),
                    true,
                );
                idx += 1;
            }
            FormKind::Regular => {
                // A leading `:Type` annotation binds the FOLLOWING form (BC §1
                // invariant 9). int groups the annotation prefix sexp(s) with
                // the bound form so the frontend's `build_forms` pairing fires;
                // only the bound form is macro-expanded (an annotation is never
                // a macro head). int decides the group boundary; the frontend
                // builds the `Expr::Annotate`. A trailing annotation with no
                // following form passes through as a one-sexp group so the
                // frontend surfaces `annotation missing expression`.
                let ann_len = leading_annotation_len(&sexps[idx..]);
                let (annotation_prefix, form_idx) = if ann_len > 0 && idx + ann_len < sexps.len() {
                    (&sexps[idx..idx + ann_len], idx + ann_len)
                } else {
                    (&sexps[idx..idx], idx)
                };
                let next = idx.max(form_idx) + 1;
                let origin = continuation.authored_origin(form_idx);
                match process_regular_form(
                    ctx,
                    module,
                    annotation_prefix,
                    &sexps[form_idx],
                    origin,
                    expanded_program,
                    &mut prefix.attempt,
                    turn_definitions,
                )? {
                    RegularFormResult::Complete(forms) => {
                        prefix.forms.extend(forms);
                    }
                    RegularFormResult::Blocked {
                        dep_module,
                        continuation: local,
                        ref_span,
                    } => {
                        let rest = local.into_iter().chain(continuation.originated_from(next));
                        return Ok(Pass2Result::BlockedOnFqModule {
                            dep_module,
                            continuation: prefix.continuation_with(rest),
                            ref_span,
                        });
                    }
                }
                idx = next;
            }
        }
    }
    Ok(Pass2Result::Complete)
}

pub(super) fn macro_checkpoint_gap_target(
    ctx: &ModuleCompiler,
    attempt: &AttemptFacts,
    gap: &cranelisp_types::ResolutionGap,
    span: Span,
) -> Result<ModuleFullPath, CranelispError> {
    let dep = gap_target_module(gap).ok_or_else(|| CranelispError::TypeError {
        message: unresolved_reference_message(gap),
        location: ErrorLocation::from_span(span),
    })?;
    if gap_verdict(ctx, &attempt.readiness, &dep) == GapVerdict::Absent {
        return Err(CranelispError::TypeError {
            message: unresolved_reference_message(gap),
            location: ErrorLocation::from_span(span),
        });
    }
    Ok(dep)
}

/// The point between an attempt's gap and its verdict, where a module test
/// publishes the gap's module (`design/int/int.md` §6.3.2, Evidence).
#[cfg(test)]
pub(super) mod gap_hooks {
    use cranelisp_types::ModuleFullPath;
    use std::sync::Mutex;

    type GapDecided = Box<dyn FnMut(&ModuleFullPath) + Send>;

    /// Run on whichever thread decides a gap, with the gap's module, after
    /// the attempt's typecheck returned the gap and before its verdict.
    pub(crate) static GAP_DECIDED: Mutex<Option<GapDecided>> = Mutex::new(None);

    pub(crate) fn gap_decided(dep: &ModuleFullPath) {
        let mut hook = GAP_DECIDED.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(action) = hook.as_mut() {
            action(dep);
        }
    }
}

fn store_pool_continuation(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    continuation: &SourceContinuation,
    generation_started: bool,
) {
    if !ctx.eval_driven {
        ctx.scheduler
            .set_source_continuation(module, continuation.clone(), generation_started);
    }
}

/// The verbatim authored text of `form`, sliced from the module's recorded
/// `source_text` by span and CONSISTENCY-GATED (S102 CS-D2, §15.4 rule 1,
/// §15.1) via the shared `save::verbatim_slice` gate (S102 W5R M-5 —
/// Principle 7): the slice must re-parse to exactly the recorded form
/// (reader-desugar-aware, so authored shorthand like `` `(… ~e) `` passes).
/// Returns `None` — callers fall back to `pretty_print` — when the module has
/// no `source_text`, the span is out of bounds / off a char boundary, or the
/// slice does not match (e.g. a REPL turn's fresh 0-based spans against the
/// module's load-time file text).
fn verbatim_source_slice(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    form: &Sexp,
) -> Option<String> {
    let tp = ctx.typecheck_products.get(module)?;
    let text = tp.source_text.as_ref()?;
    crate::save::verbatim_slice(form, text)
}

/// `true` iff `loc`'s byte range is OUTSIDE the origin form's real source extent
/// — the FIXME 0650 synthetic-location predicate (`macro-diagnostic-reanchoring.md`
/// §3). A synthetic span maps to no real source byte, so it is never a useful
/// diagnostic location; a real span WITHIN the origin form's extent passes the
/// predicate and is left untouched. Structural, NOT classificatory — it catches
/// BOTH synthetic flavours (`Span::SYNTHETIC` = `(0,0)`, and the
/// macro result copy's ≥1M band) without hard-coding the 1M constant: any
/// zero/negative-width span, or one starting before / ending after the origin's
/// `[start,end)`, is outside the extent.
fn location_outside_extent(loc: Span, origin: Span) -> bool {
    loc.end <= loc.start || loc.start < origin.start || loc.end > origin.end
}

/// Re-anchor a SYNTHETIC-located diagnostic from macro-expansion output to the
/// origin form's real span, appending expansion provenance (FIXME 0650,
/// `macro-diagnostic-reanchoring.md`). A diagnostic already located WITHIN the
/// origin extent (a native-form error) passes through UNCHANGED — the predicate
/// must not touch already-located diagnostics. int enriches the LOCATION and
/// APPENDS context; it never re-phrases the frontend message (Principle 7/19).
///
/// Pure `(error, origin_span, origin_form) → error` transform (Principle 5,
/// unit-testable with no session).
fn reanchor_expansion_diagnostic(
    err: CranelispError,
    origin: Span,
    origin_form: &Sexp,
) -> CranelispError {
    if !location_outside_extent(err.span(), origin) {
        return err; // already located within the origin form — leave verbatim
    }
    // Name the written form (the origin int holds), truncated so a large form
    // does not flood the diagnostic. Never the synthesized head — the origin.
    let mut head = origin_form.format_flat();
    if head.chars().count() > 48 {
        head = head.chars().take(45).collect::<String>() + "…";
    }
    let context = format!("\n  in expansion of `{head}`");
    let message = format!("{}{}", err.message(), context);
    // Re-anchor the location to the origin span; clear the stale synthetic
    // `line_col`/`context` so the formatter recomputes from the origin span.
    let mut location = err.location().clone();
    location.span = origin;
    location.line_col = None;
    location.context = None;
    rebuild_error_with(err, message, location)
}

/// Re-anchor a SYNTHETIC-located FINALIZE-path (typecheck) diagnostic to the
/// written form whose expansion produced it (FIXME 0650 §2.1, §2.2 of
/// `macro-diagnostic-reanchoring.md`). An error located WITHIN some written
/// form's extent is a native diagnostic and is returned unchanged.
///
/// Each synthetic start value is allocated once, so the form whose expansion
/// holds a node starting at the error's start is the one that produced it. An
/// error at a span allocated after expansion matches no node; it is anchored to
/// the first form that expanded, never to one that expanded nothing (the named
/// coarse residual of §2.2), and to the first form only when none expanded.
fn reanchor_finalize_error(err: CranelispError, forms: &[OriginatedForm]) -> CranelispError {
    let loc = err.span();
    if forms
        .iter()
        .any(|pair| !location_outside_extent(loc, pair.authored.span()))
    {
        return err;
    }
    let anchor = forms
        .iter()
        .find(|pair| has_node_starting_at(&pair.form, loc.start))
        .or_else(|| forms.iter().find(|pair| pair.form != pair.authored))
        .or_else(|| forms.first());
    match anchor {
        Some(pair) => reanchor_expansion_diagnostic(err, pair.authored.span(), &pair.authored),
        None => err,
    }
}

/// Whether `sexp` or any node inside it has a span starting at `start`.
fn has_node_starting_at(sexp: &Sexp, start: u32) -> bool {
    if sexp.span().start == start {
        return true;
    }
    match sexp {
        Sexp::List(children, _) | Sexp::Bracket(children, _) => children
            .iter()
            .any(|child| has_node_starting_at(child, start)),
        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => has_node_starting_at(annotation, start) || has_node_starting_at(subject, start),
        _ => false,
    }
}

/// Reconstruct `err` preserving its variant with a new message + location.
/// `Platform(p)` passes through unchanged (its coordinates are rewritten at the
/// loader seam, not here).
///
/// Every current variant is matched EXPLICITLY. `CranelispError` is
/// `#[non_exhaustive]` (it lives in `cranelisp-types`), so a wildcard arm is
/// mandatory — but it must not SILENTLY lose re-anchoring: a future message-
/// bearing variant reaching here trips a `debug_assert!` (so it is wired
/// explicitly) and still preserves the re-anchored diagnostic in release rather
/// than dropping the provenance (0667).
fn rebuild_error_with(
    err: CranelispError,
    message: String,
    location: ErrorLocation,
) -> CranelispError {
    match err {
        CranelispError::ParseError { .. } => CranelispError::ParseError { message, location },
        CranelispError::TypeError { .. } => CranelispError::TypeError { message, location },
        CranelispError::CodegenError { .. } => CranelispError::CodegenError { message, location },
        CranelispError::ModuleError { .. } => CranelispError::ModuleError { message, location },
        CranelispError::MacroError { .. } => CranelispError::MacroError { message, location },
        CranelispError::Platform(p) => CranelispError::Platform(p),
        _ => {
            debug_assert!(
                false,
                "rebuild_error_with: unhandled CranelispError variant — re-anchoring \
                 would be silently lost; add an explicit arm (0667)"
            );
            // Release: preserve the re-anchored diagnostic rather than drop it.
            CranelispError::ModuleError { message, location }
        }
    }
}

/// Process a regular (non-module-declaration) form in Pass 2.
///
/// Tries macro expansion via the SymbolTableMacroResolver, builds AST,
/// registers any new signatures (for begin-spliced defns), then typechecks
/// the body. New macros from expansion (e.g. const/def) are registered in
/// the symbol table and become visible to the resolver for subsequent forms.
///
/// `authored_origin` is the authored entry `sexp` came from, which every
/// definition it builds is attributed to. Returns `Blocked` when expansion
/// encountered an FQ macro head whose module is not loaded — the caller loads
/// `dep_module` and resumes this form (FIXME 0268).
#[allow(clippy::too_many_arguments)] // within the src/ eight-parameter budget
fn process_regular_form(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    annotation_prefix: &[Sexp],
    sexp: &Sexp,
    authored_origin: &Sexp,
    expanded_program: &mut BuiltProgram,
    attempt: &mut AttemptFacts,
    turn_definitions: &mut Option<&mut crate::session_v4::TurnDefinitions>,
) -> Result<RegularFormResult, CranelispError> {
    if annotation_prefix.is_empty() && cranelisp_frontend::is_begin(sexp) {
        return process_literal_begin(
            ctx,
            module,
            sexp,
            expanded_program,
            attempt,
            turn_definitions,
        );
    }

    // `deftype` and `deftrait` contain declaration binders and type syntax,
    // neither of which is an expression reference. Validate their raw shape
    // through the frontend before the recursive macro resolver sees any child.
    // This keeps the frontend's single qualified-binder diagnostic authority
    // while still allowing the ordinary expansion pass to visit genuine
    // expression positions in a valid declaration (for example, a default
    // trait-method body).
    if is_binder_rich_declaration(sexp) {
        build_program_compat(std::slice::from_ref(sexp))?;
    }

    // Try macro expansion on the bound form (the annotation prefix is never a
    // macro head — it is the `:Type` token that binds this form per BC §1
    // invariant 9, and is prepended below so the frontend's `build_forms`
    // performs the `Expr::Annotate` pairing).
    let (effective_sexp, call, macros_used) = match try_expand_sexp(ctx, module, sexp)? {
        ExpandOutcome::Expanded {
            sexp: expanded,
            macro_lookup_dependencies: recognised,
            call,
            same_module_macros,
        } => {
            attempt.macro_lookup_dependencies.extend(recognised);
            (expanded, call, same_module_macros)
        }
        ExpandOutcome::BlockedOnFqModule(dep) => {
            // Nothing has been appended to `expanded_program` for this form —
            // the caller will resume it after loading `dep`.
            return Ok(RegularFormResult::Blocked {
                dep_module: dep,
                continuation: originated(
                    annotation_prefix
                        .iter()
                        .cloned()
                        .chain(std::iter::once(sexp.clone()))
                        .collect(),
                    authored_origin,
                )
                .collect(),
                ref_span: sexp.span(),
            });
        }
    };

    let sexp_to_build = match &effective_sexp {
        Some(expanded) => expanded,
        None => sexp,
    };
    let entry_keys = match &call {
        Some(call) if ctx.introspection.is_some() => {
            let keys: Vec<crate::session_v4::EntryKey> =
                crate::save::entry_keys(sexp_to_build, module)
                    .into_iter()
                    .map(|(_, key)| key)
                    .collect();
            enter_macro_call(
                ctx,
                module,
                call,
                &keys,
                authored_origin,
                expanded_program,
                attempt,
            )?;
            keys
        }
        _ => Vec::new(),
    };
    let origin = match &call {
        Some(call) => crate::session_v4::DefinitionOrigin::Generated(call.clone()),
        None => crate::session_v4::DefinitionOrigin::Written,
    };

    let flattened = cranelisp_frontend::flatten_begin(sexp_to_build.clone());

    // Partition flattened forms: macro expansion (e.g. const, def) can produce
    // defmacro forms that must be routed through the macro pipeline, not the
    // AST builder which rejects them. A leading `:Type` annotation prefix is
    // carried through verbatim ahead of the (single) bound form so `build_forms`
    // pairs them; a prefix only ever accompanies a single non-`begin`,
    // non-`defmacro` bound form.
    let mut regular_sexps: Vec<Sexp> = annotation_prefix.to_vec();
    let mut emission_markers = Vec::new();
    for (form_index, form) in flattened.iter().enumerate() {
        if cranelisp_frontend::is_defmacro(form) {
            let info = cranelisp_frontend::parse_defmacro(form)?;
            // A defmacro reaching this loop is an expansion product, never
            // the whole top-level form (direct defmacros route through Pass
            // 2's `Defmacro` arm): it belongs to the macro-call entry, so its
            // record takes the authored call, as the sibling definitions do.
            let facts = AuthoredFacts {
                position: expanded_program.position_of(ctx, authored_origin),
                origin: origin.clone(),
                entry_keys: entry_keys.clone(),
            };
            if let Some(dep_module) =
                publish_defmacro(ctx, module, &info, form, authored_origin, facts, attempt)?
            {
                let built_prefix = if emission_markers
                    .iter()
                    .any(|marker| matches!(marker, DefinitionEmissionMarker::Ordinary))
                {
                    build_program_compat(&regular_sexps)?
                } else {
                    Vec::new()
                };
                record_definition_emissions(
                    module,
                    &emission_markers,
                    &built_prefix,
                    turn_definitions,
                )?;
                let mut continuation = regular_sexps.clone();
                continuation.extend_from_slice(&flattened[form_index..]);
                return Ok(RegularFormResult::Blocked {
                    dep_module,
                    continuation: originated(continuation, authored_origin).collect(),
                    ref_span: form.span(),
                });
            }
            emission_markers.push(DefinitionEmissionMarker::PublishedMacro(FQSymbol {
                module: module.clone(),
                symbol: info.name,
            }));
        } else {
            regular_sexps.push(form.clone());
            emission_markers.push(DefinitionEmissionMarker::Ordinary);
        }
    }

    // If only the annotation prefix remains (the bound form expanded entirely
    // into defmacros), there is nothing to build — but that is a degenerate
    // shape that cannot arise (an annotation binds an expression form, not a
    // defmacro). Guard against an orphan prefix reaching `build_forms`.
    if regular_sexps.len() == annotation_prefix.len() {
        return Ok(RegularFormResult::Complete(Vec::new()));
    }

    // FIXME 0650 (macro-diagnostic-reanchoring.md) — the int-side re-anchoring
    // seam. When this build is over MACRO-EXPANSION OUTPUT (`effective_sexp` is
    // `Some`), every sexp carries a SYNTHETIC span (marshal `Span::SYNTHETIC` +
    // the macro result copy's ≥1M band), so a frontend fold reject (e.g. the W3
    // qualified-binder-head reject on `(defn fmt/x-def …)`) surfaces a diagnostic
    // whose `location` maps to no source byte. Re-anchor it to the ORIGIN form's
    // real span (`sexp`, the pre-expansion form int holds) and APPEND expansion
    // context — never re-phrase the frontend message (Principle 7/19). Keyed on
    // the SYNTHETIC-LOCATION predicate ("outside the origin form's real source
    // extent"), NEVER on error class/message sniffing (a `/review` REJECT). A
    // native form (`effective_sexp == None`) keeps its real span untouched.
    let built = match build_program_compat(&regular_sexps) {
        Ok(built) => built,
        Err(e) if effective_sexp.is_some() => {
            return Err(reanchor_expansion_diagnostic(e, sexp.span(), sexp));
        }
        Err(e) => return Err(e),
    };
    record_definition_emissions(module, &emission_markers, &built, turn_definitions)?;
    expanded_program.extend(
        ctx,
        module,
        Built {
            authored_origin,
            expanded: effective_sexp.as_ref(),
            origin,
            entry_keys: &entry_keys,
            macros_used: &macros_used,
            forms: built,
        },
    );
    Ok(RegularFormResult::Complete(
        originated(regular_sexps, authored_origin).collect(),
    ))
}

/// Walk a literal top-level `begin` member by member. It is not an entry: it
/// dissolves into its members, recursively, and each member is its own
/// authored entry at its own position (`design/int/s125-binary-clean.md`
/// §4.2). The turn still compiles and publishes as one cluster. Each member is
/// also its own source-order checkpoint position: expanding the whole list
/// first would resolve later calls against the pre-`begin` table and miss a
/// `defmacro` an earlier member committed.
fn process_literal_begin(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    sexp: &Sexp,
    expanded_program: &mut BuiltProgram,
    attempt: &mut AttemptFacts,
    turn_definitions: &mut Option<&mut crate::session_v4::TurnDefinitions>,
) -> Result<RegularFormResult, CranelispError> {
    let members = cranelisp_frontend::flatten_begin(sexp.clone());
    let own_origins = |from: usize| {
        members[from..].iter().map(|member| OriginatedForm {
            form: member.clone(),
            authored: member.clone(),
        })
    };
    let mut done = Vec::new();
    for (index, member) in members.iter().enumerate() {
        if cranelisp_frontend::is_defmacro(member) {
            let info = cranelisp_frontend::parse_defmacro(member)?;
            let facts = AuthoredFacts::written(expanded_program.position_of(ctx, member));
            if let Some(dep_module) =
                publish_defmacro(ctx, module, &info, member, member, facts, attempt)?
            {
                done.extend(own_origins(index));
                return Ok(RegularFormResult::Blocked {
                    dep_module,
                    continuation: done,
                    ref_span: member.span(),
                });
            }
            record_turn_definition(
                turn_definitions,
                BuiltIdentity::Keyed(FQSymbol {
                    module: module.clone(),
                    symbol: info.name,
                }),
                true,
            );
            continue;
        }
        match process_regular_form(
            ctx,
            module,
            &[],
            member,
            member,
            expanded_program,
            attempt,
            turn_definitions,
        )? {
            RegularFormResult::Complete(forms) => done.extend(forms),
            RegularFormResult::Blocked {
                dep_module,
                continuation,
                ref_span,
            } => {
                done.extend(continuation);
                done.extend(own_origins(index + 1));
                return Ok(RegularFormResult::Blocked {
                    dep_module,
                    continuation: done,
                    ref_span,
                });
            }
        }
    }
    Ok(RegularFormResult::Complete(done))
}

/// Publish one `defmacro` checkpoint of the turn, refused first when it would
/// redefine a live macro-generated definition, and record it under `facts`.
/// `Some(dep)` when the checkpoint waits on a dependency; nothing is recorded
/// then.
fn publish_defmacro(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    info: &cranelisp_frontend::DefmacroInfo,
    form: &Sexp,
    authored: &Sexp,
    facts: AuthoredFacts,
    attempt: &AttemptFacts,
) -> Result<Option<ModuleFullPath>, CranelispError> {
    let origin = written_origin(ctx, authored);
    if let Some(dep_module) =
        compile_macro_if_needed(ctx, module, info, form, origin, &facts, attempt)?
    {
        return Ok(Some(dep_module));
    }
    let authored_source = verbatim_source_slice(ctx, module, authored);
    record_macro_introspection(
        ctx.introspection,
        module,
        &info.name,
        form,
        authored,
        authored_source,
        facts,
    );
    Ok(None)
}

/// Enter one macro call: when the call re-enters a live entry of the same
/// call, refuse it if its expansion no longer defines a key the entry owns,
/// and otherwise give it the entry's position, so the entry is replaced in
/// place (`design/int/s125-binary-clean.md` §4.2, §4.4). Runs once per entry,
/// before any of its definitions reaches a publication point. A whole-file
/// rebuild replaces the module's records, so it re-enters nothing.
fn enter_macro_call(
    ctx: &ModuleCompiler,
    module: &ModuleFullPath,
    call: &crate::session_v4::MacroCall,
    keys: &[crate::session_v4::EntryKey],
    authored: &Sexp,
    expanded_program: &mut BuiltProgram,
    attempt: &AttemptFacts,
) -> Result<(), CranelispError> {
    if attempt.replaces_module_records() {
        return Ok(());
    }
    let Some(entry) = live_macro_call_entry(ctx.introspection, module, call) else {
        return Ok(());
    };
    let dropped: Vec<String> = entry
        .keys
        .iter()
        .filter(|key| !keys.contains(key))
        .map(|key| format!("`{key}`"))
        .collect();
    if !dropped.is_empty() {
        return Err(CranelispError::TypeError {
            message: format!(
                "cannot re-enter this call of `{}`: its expansion no longer defines {}, \
                 which the call generated; only an expansion that keeps every generated \
                 definition may replace them (spec §9.6.1)",
                call.macro_name(),
                dropped.join(", ")
            ),
            location: ErrorLocation::from_span(authored.span()),
        });
    }
    if let Some(position) = entry.position {
        expanded_program.inherit_position(authored, position);
    }
    Ok(())
}

/// A live macro-call entry: where it stands and the keys it owns.
struct MacroCallEntry {
    position: Option<crate::session_v4::AuthoredPosition>,
    keys: Vec<crate::session_v4::EntryKey>,
}

/// The live entry `call` generated in `module`, if any. Every record of one
/// entry carries its call, its position and its keys.
fn live_macro_call_entry(
    introspection: Option<&dashmap::DashMap<FQSymbol, crate::session_v4::Introspection>>,
    module: &ModuleFullPath,
    call: &crate::session_v4::MacroCall,
) -> Option<MacroCallEntry> {
    introspection?.iter().find_map(|record| {
        (record.key().module == *module && record.origin.is_generated_by(call)).then(|| {
            MacroCallEntry {
                position: record.position,
                keys: record.entry_keys.clone(),
            }
        })
    })
}

/// Declaration forms whose binder/type slots must be validated before the
/// expression-oriented macro walk. Recognition is deliberately structural;
/// the frontend remains the sole authority for the declaration's grammar.
fn is_binder_rich_declaration(sexp: &Sexp) -> bool {
    let Sexp::List(items, _) = sexp else {
        return false;
    };
    matches!(
        items.first(),
        Some(Sexp::Symbol(head, _))
            if matches!(head.as_str(), "deftype" | "deftype-" | "deftrait" | "deftrait-")
    )
}

#[cfg(test)]
mod tests;
