// Worker functions for the v4 scheduler-driven pipeline (Steps 3-5).
//
// `process_module_forms` — drives two-pass typecheck for a single module,
//   with per-sexp macro expansion interleaved in Pass 2 (Step 4).
//   Lazily discovers dependencies (imports, prelude, platform) in Step 5.
// `inline_jit_codegen_for_module` — unified JIT codegen entry point that
//   calls `cranelisp_backend::compile_to_module` (Sprint 56 Wave 2).
// `priority_worker_loop_shared` — dispatches work items from the scheduler;
//   runs on each spawned persistent priority worker thread. Sprint 59
//   Workstream A collapsed the inline variant onto this one.

use std::path::{Path, PathBuf};

use cranelisp_types::{
    Binding, CallableOrigin, CallableTarget, CranelispError, Decl, ErrorLocation, InstanceLink,
    Life, ModuleFullPath, Realization, Sexp, Span, StagedPublicationDecision, Symbol, TopLevel,
};

use cranelisp_typecheck::CheckState;

use crate::cache::dependency_record::{Covered, CoveredBatch, UnpublishedPrelude};

pub(crate) struct PreparedCommit {
    module: ModuleFullPath,
    staging: crate::code::SessionSymbolTable,
    decisions: Vec<StagedPublicationDecision>,
    tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    /// The batch's targets and the covered set of each one's module of
    /// origin, derived from `tables` (`design/int/int.md` §7.6.4).
    batch: CoveredBatch,
    pub(crate) unresolved_dispatch: Vec<cranelisp_typecheck::UnresolvedDispatchSite>,
    /// The cluster's uncommitted impl shells: committed when this generation
    /// publishes, rolled back on every other end (row SH-1).
    shells: impl_shells::ImplShells,
    /// The registration of the pass that prepared this generation, if a pool
    /// pass did: it publishes only while that registration is current
    /// (`design/int/int.md` §7.1, *A pass completes only its own
    /// registration*, rule 4).
    registration: Option<crate::scheduler::Registration>,
}

impl PreparedCommit {
    /// Make this generation the owner of `shells`, after any it holds.
    pub(crate) fn adopt_shells(&mut self, shells: impl_shells::ImplShells) {
        self.shells.absorb(shells);
    }

    /// The implementation records this cluster's check wrote to its staging
    /// table: the records its `impl` forms are keyed from at publication.
    pub(crate) fn written_trait_impls(&self) -> &[cranelisp_types::WrittenTraitImpl] {
        &self.staging.written_trait_impls
    }

    /// Record lookup dependencies that int, not typecheck, observed for this
    /// publication (`design/int/int.md` §7.6.2). They reach the live table
    /// only if the prepared staging is published.
    pub(crate) fn record_lookup_dependencies<'a>(
        &mut self,
        modules: impl IntoIterator<Item = &'a ModuleFullPath>,
    ) {
        for module in modules {
            self.staging.record_lookup_dependency(module.clone());
        }
    }

    /// Record the written origins of this cluster's definitions, keyed by
    /// bare name in the cluster's module (`design/int/io-integration.md`
    /// §1.4). They reach the live table only if the prepared staging is
    /// published.
    pub(crate) fn record_written_origins(
        &mut self,
        origins: impl IntoIterator<Item = (Symbol, Span)>,
    ) {
        for (name, origin) in origins {
            self.staging.record_written_origin(name, origin);
        }
    }
}

/// A member of a prepared turn's covered set that has not yet published a
/// generation (`design/int/int.md` §7.6.4). Planning waits on it through the
/// one dependency seam, `drive_module_dep`, and retries when it publishes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct UnpublishedMember(pub(crate) ModuleFullPath);

/// Why a cluster attempt cannot yet be prepared: a name or type it resolves
/// is not yet available, or a module its covered set reaches has not yet
/// published.
#[derive(Debug)]
pub(crate) enum PlanningGap {
    Resolution(cranelisp_types::ResolutionGap),
    Member(UnpublishedMember),
}

/// What a cluster attempt owes the live table beyond its checkable entries
/// (`design/int/int.md` §7.6.2.1). A fact later added to what an attempt owes
/// joins this value; `is_empty` destructures it exhaustively, so the
/// publication decision cannot compile without accounting for the new fact.
pub(crate) struct OwedFacts<'a> {
    pub(crate) lookup_dependencies: &'a std::collections::BTreeSet<ModuleFullPath>,
    /// The registration of the pool pass that owes them, if one does: the
    /// publication's refusals record only for it (`design/int/int.md` §7.1).
    pub(crate) registration: Option<crate::scheduler::Registration>,
}

impl OwedFacts<'_> {
    fn is_empty(&self) -> bool {
        let Self {
            lookup_dependencies,
            registration: _,
        } = self;
        lookup_dependencies.is_empty()
    }
}

struct PreparedCompilation {
    jit: std::sync::Arc<cranelisp_backend::jit::Jit>,
    functions: std::collections::HashMap<CallableTarget, cranelisp_backend::FunctionArtifacts>,
    drop_glues: std::collections::HashMap<
        cranelisp_types::ConcreteType,
        cranelisp_backend::DropGlueArtifact,
    >,
}

#[derive(Clone)]
#[allow(dead_code)] // consumed by the Sprint-116 result-owner seam
pub(crate) struct FreshJitDropGlue {
    pub(crate) artifact: cranelisp_backend::DropGlueArtifact,
    pub(crate) owner: crate::code::Code,
}

pub(crate) struct PreparedCheck {
    pub(crate) staging: crate::code::SessionSymbolTable,
    result: cranelisp_typecheck::CheckResult,
    /// The check's uncommitted impl shells, taken from `staging` (row SH-1).
    shells: impl_shells::ImplShells,
}

/// The lives of a binding: of its one signature, or of every clause of a family
/// or a macro. Empty for a binding that is not called.
fn binding_lives(
    binding: &Binding<crate::code::Code>,
) -> impl Iterator<Item = &Life<crate::code::Code>> {
    let (one, family, clauses) = match &binding.declaration {
        Decl::Callable(callable) => (Some(&callable.arm.life), None, None),
        Decl::Overloaded(declaration) => (None, Some(&declaration.arms), None),
        Decl::Macro(declaration) => (None, None, Some(&declaration.clauses)),
        _ => (None, None, None),
    };
    one.into_iter()
        .chain(family.into_iter().flatten().map(|arm| &arm.callable.life))
        .chain(
            clauses
                .into_iter()
                .flatten()
                .map(|clause| &clause.callable.life),
        )
}

/// The first compiled slot of a binding. `None` when every life is a template.
pub(crate) fn binding_first_slot(binding: &Binding<crate::code::Code>) -> Option<usize> {
    binding_lives(binding).find_map(|life| match life {
        Life::Concrete { slot, .. } => Some(slot.index()),
        _ => None,
    })
}

/// Whether a body this session compiles stands in `binding` with no code.
pub(crate) fn binding_has_body_without_code(binding: &Binding<crate::code::Code>) -> bool {
    binding_lives(binding).any(|life| {
        matches!(
            life,
            Life::Concrete {
                realization: Realization::Body { code: None, .. },
                ..
            }
        )
    })
}

pub(crate) fn callable_target_owner(target: &CallableTarget) -> Option<&cranelisp_types::FQSymbol> {
    match target {
        CallableTarget::Binding(owner)
        | CallableTarget::OverloadArm { owner, .. }
        | CallableTarget::MacroClause { owner, .. } => Some(owner),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// Build-form + check-forms compatibility helpers (S66 Wave 3a-β)
// ---------------------------------------------------------------------------

/// Drop-in replacement for the retired `cranelisp_frontend::build_program`.
///
/// Flattens any `(begin …)` clusters (the orchestrator's contract — `build_form`
/// and `build_forms` both reject `begin`) then delegates the flattened form
/// slice to `cranelisp_frontend::build_forms`, which performs the per-form
/// dispatch AND the top-level `:Type`-pairing.
///
/// Annotation-pairing is frontend-owned in EVERY position (BC §1 invariant 9;
/// S81 ruling, FIXME 0329). int does NOT pair a leading `:Type` with the
/// following form in this loop — it flattens `begin` (its orchestration
/// contract) and hands the flattened slice to `build_forms`, which pairs a
/// leading `:Type` sexp with the form it precedes into a `TopLevel::Expr`
/// carrying an `Expr::Annotate`, and otherwise delegates per-sexp to
/// `build_form`/`build_expr`. This closes the prior split-across-two-crates
/// state where the pairing helper lived in frontend but the top-level driving
/// lived here per-sexp and never paired (Principle 7 — single source of truth).
///
/// Build is mode-agnostic. `(trace ...)` in `--link` standalone-binary mode
/// fails at link time via the architecture's natural missing-symbol detection
/// (the trace runtime is not bundled into the staticlib produced by
/// exe-bundle); no frontend pre-pass check is needed. See
/// spec/04-expressions.md §4.12.9.
pub(crate) fn build_program_compat(sexps: &[Sexp]) -> Result<Vec<TopLevel>, CranelispError> {
    // `(begin form₁ … formN)` clusters flatten into their inner forms — both
    // `build_form` and `build_forms` reject `begin` per their facade. This
    // preserves the pre-S66 `build_program` semantics where `flatten_begin`
    // ran before per-form dispatch. Flattening is int's orchestration contract;
    // the per-form dispatch + `:Type`-pairing it hands to `build_forms`.
    let mut flattened: Vec<Sexp> = Vec::with_capacity(sexps.len());
    for sexp in sexps {
        flattened.extend(cranelisp_frontend::flatten_begin(sexp.clone()));
    }
    cranelisp_frontend::build_forms(&flattened)
}

/// Legacy grouping query retained while the two callers keep their uniform
/// cluster loop. The reader now folds an annotation and its subject into one
/// `Sexp::Annotated`, so no annotation occupies a separate prefix in `sexps`.
pub(crate) fn leading_annotation_len(sexps: &[Sexp]) -> usize {
    let _ = sexps;
    0
}

/// Convert `Vec<TopLevel>` back into `Vec<ParsedEntry>` for handoff to
/// `cranelisp_typecheck::check_forms`. The worker pipeline still operates in
/// `TopLevel` shapes downstream of build_form for codegen + display info; we
/// transcode again here at the typecheck-dispatch boundary.
pub(crate) fn top_level_to_parsed_entries(
    program: &[TopLevel],
) -> Vec<cranelisp_types::ParsedEntry> {
    use cranelisp_types::ParsedEntry;

    let mut out = Vec::with_capacity(program.len());
    for tl in program {
        match tl {
            TopLevel::Defn(d) => out.push(ParsedEntry::Def {
                name: d.name.clone(),
                variants: d.variants.clone(),
                visibility: d.visibility,
                docstring: d.docstring.clone(),
                span: d.span,
            }),
            TopLevel::TypeDef {
                name,
                docstring,
                type_params,
                constructors,
                visibility,
                span,
            } => {
                // `ParsedEntry::TypeDef.type_params` is `Vec<Symbol>` (the
                // type-parameter binders, as written) — pass through directly.
                out.push(ParsedEntry::TypeDef {
                    name: name.clone(),
                    type_params: type_params.clone(),
                    constructors: constructors.clone(),
                    visibility: *visibility,
                    docstring: docstring.clone(),
                    span: *span,
                });
            }
            TopLevel::TraitDecl(decl) => out.push(ParsedEntry::TraitDecl { decl: decl.clone() }),
            TopLevel::TraitImpl(impl_) => out.push(ParsedEntry::TraitImpl {
                impl_: impl_.clone(),
            }),
            // Expression forms are wrapped by `wrap_exprs_as_defns` upstream;
            // any remaining `Expr` here would be a workflow bug, so skip silently
            // and let downstream catch the inconsistency. Note: `TopLevel` is
            // not `#[non_exhaustive]` to external callers — the four variants
            // above plus `Expr` are the full set; no wildcard arm required.
            TopLevel::Expr(_) => {}
        }
    }
    out
}

/// Single-call typecheck dispatch through `cranelisp_typecheck::check_forms`.
///
/// Replaces the retired pre-S66 multi-call sequence `check_form(Register)` +
/// `merge_form_result` + `check_form(CheckBody)` + `merge_form_result` +
/// `finalize_check_result`. Per Decision 44's 2026-05-13 third amendment,
/// `check_forms` performs both internal passes plus finalize on a single call
/// over a `Vec<ParsedEntry>`.
///
/// **Wave 3b-2c.3 — Cluster mode is the hot path.** FIXME 0179 (cluster-mode
/// read-union via `View::union(staging, live)`) has landed in typecheck.
/// `check_program_compat` now delegates unconditionally to
/// [`process_cluster_with_staging`], which builds
/// `ClusterContext::Cluster { staging, … }`, runs `check_forms`, and on
/// `Ok` drains staging into live atomically (commit) or on `Err` drops
/// staging (atomic discard, live unchanged).
pub(crate) fn check_program_compat(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &cranelisp_types::ModuleAliases,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    module: &ModuleFullPath,
    working_program: &[TopLevel],
    shared: Option<&crate::session_v4::SharedState>,
) -> Result<
    (
        Option<cranelisp_types::ResolutionGap>,
        Vec<cranelisp_types::Warning>,
        Vec<cranelisp_typecheck::UnresolvedDispatchSite>,
    ),
    CranelispError,
> {
    // Wave 3b-2c.3: FIXME 0179 (cluster-mode read-union via View::union) has
    // landed in typecheck. Cluster mode is now activated as the hot path —
    // writes flow to a fresh staging table, reads union staging-first with
    // live, and on Ok the staging entries commit to live atomically. On Err
    // staging drops and live is unchanged.
    //
    // Returns `Ok(Some(gap))` when typecheck surfaces a recoverable
    // `CheckError::Gap` — the FQ-auto-load orchestration (spec §8.5.4 / §9.3.6,
    // FIXME 0268) catches an unloaded-module gap here and loads-and-retries.
    //
    // `shared` carries the session retention pool for the commit gate's
    // ABI-epoch slot policy (design/int/session-transaction.md §7.1).
    process_cluster_with_staging(
        symbol_tables,
        module_aliases,
        prelude_fallback,
        module,
        working_program,
        shared,
    )
}

/// Process a cluster through `ClusterContext::Cluster` with a fresh staging
/// table and atomic commit/discard.
///
/// **Active path (Wave 3b-2c.3).** Per Decision 44 — `int` allocates the
/// staging `SymbolTable<Code, ()>` on the stack, hands it to `check_forms`
/// via `ClusterContext::Cluster`, and on `Ok` drains staging entries into
/// the live table atomically (per-symbol `DashMap::get_mut` write guard,
/// GOT slots re-allocated from live's allocator). On `Err`, the stack-drop
/// of `staging` discards it (atomic discard, live unchanged).
///
/// FIXME 0179 (cluster-mode read-union) is closed: typecheck reads in
/// cluster mode dispatch `View::union(staging, live)` staging-first, so
/// in-cluster forward references resolve through staging without leaking
/// writes to live.
pub(crate) fn process_cluster_with_staging(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &cranelisp_types::ModuleAliases,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    module: &ModuleFullPath,
    working_program: &[TopLevel],
    shared: Option<&crate::session_v4::SharedState>,
) -> Result<
    (
        Option<cranelisp_types::ResolutionGap>,
        Vec<cranelisp_types::Warning>,
        Vec<cranelisp_typecheck::UnresolvedDispatchSite>,
    ),
    CranelispError,
> {
    use cranelisp_typecheck::{CheckError, SymbolTableAccess, check_forms};

    let parsed = top_level_to_parsed_entries(working_program);
    if parsed.is_empty() {
        return Ok((None, Vec::new(), Vec::new()));
    }

    let mut staging: crate::code::SessionSymbolTable =
        cranelisp_types::SymbolTable::<crate::code::Code, ()>::new_with_params(module.clone());
    let mut ctx: SymbolTableAccess<'_, crate::code::Code, ()> =
        SymbolTableAccess::cluster(symbol_tables, &mut staging, module.clone());
    let result = check_forms(
        parsed,
        &mut ctx,
        symbol_tables,
        module_aliases,
        prelude_fallback,
    );
    drop(ctx);

    match result {
        // On Ok: commit staging entries to live, carrying the cluster's
        // non-fatal warnings (FIXME 0365 warning channel) back to the caller
        // so int can thread them onto `ProcessedCluster.warnings` and the
        // REPL can render them as `; warning: <message>` lines.
        Ok(check_result) => {
            let shells = impl_shells::ImplShells::take(&mut staging, shared);
            if let Err(error) = commit_staging_to_live(symbol_tables, module, staging, shared) {
                shells.discard_in(symbol_tables);
                return Err(error);
            }
            shells.commit();
            // 0611: persist THIS module's unresolved-return-poly-dispatch
            // carrier so `src/exe.rs::validate_main` can reject a `main` whose
            // body carries one (the `--run`/`--link` class-(b) leg, Principle
            // 19). EMPTY for every valid module; overwritten per re-check.
            if let Some(sh) = shared {
                sh.typecheck_products
                    .entry(module.clone())
                    .or_insert_with(|| crate::session_v4::TypecheckProduct {
                        file_path: None,
                        source_text: None,
                        unresolved_dispatch: Vec::new(),
                    })
                    .unresolved_dispatch = check_result.unresolved_dispatch.clone();
            }
            Ok((
                None,
                check_result.warnings,
                check_result.unresolved_dispatch,
            ))
        }
        // A recoverable resolution gap (e.g. an FQ reference to a module not
        // yet loaded). Staging drops here (atomic discard, live unchanged);
        // the gap is handed back to `finalize_module` for FQ-auto-load
        // orchestration (FIXME 0268). On retry a fresh staging frame runs.
        // No warnings on the gap path — the cluster re-runs from the top.
        Err(CheckError::Gap(gap)) => Ok((Some(gap), Vec::new(), Vec::new())),
        // A genuine type error — staging drops, live unchanged.
        Err(e) => Err(check_error_to_cranelisp_error(e)),
    }
}

/// Check a cluster into a fresh staging table and return it uncommitted; the
/// live table is unchanged whatever the outcome.
pub(crate) fn check_cluster_to_staging(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &cranelisp_types::ModuleAliases,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    module: &ModuleFullPath,
    working_program: &[TopLevel],
    session: Option<&crate::session_v4::SharedState>,
) -> Result<Option<Result<PreparedCheck, cranelisp_types::ResolutionGap>>, CranelispError> {
    use cranelisp_typecheck::{CheckError, SymbolTableAccess, check_forms};

    let parsed = top_level_to_parsed_entries(working_program);
    if parsed.is_empty() {
        return Ok(None);
    }
    let mut staging =
        cranelisp_types::SymbolTable::<crate::code::Code, ()>::new_with_params(module.clone());
    let mut access = SymbolTableAccess::cluster(symbol_tables, &mut staging, module.clone());
    let result = check_forms(
        parsed,
        &mut access,
        symbol_tables,
        module_aliases,
        prelude_fallback,
    );
    drop(access);
    match result {
        Ok(result) => {
            let shells = impl_shells::ImplShells::take(&mut staging, session);
            Ok(Some(Ok(PreparedCheck {
                staging,
                result,
                shells,
            })))
        }
        Err(CheckError::Gap(gap)) => Ok(Some(Err(gap))),
        Err(error) => Err(check_error_to_cranelisp_error(error)),
    }
}

#[allow(clippy::type_complexity)]
#[cfg(test)]
pub(crate) fn prepare_cluster_commit(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &cranelisp_types::ModuleAliases,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    module: &ModuleFullPath,
    working_program: &[TopLevel],
    shared: &crate::session_v4::SharedState,
) -> Result<
    Option<Result<(PreparedCommit, cranelisp_typecheck::CheckResult), PlanningGap>>,
    CranelispError,
> {
    prepare_cluster_commit_with_demands(
        symbol_tables,
        module_aliases,
        prelude_fallback,
        module,
        working_program,
        OwedFacts {
            lookup_dependencies: &std::collections::BTreeSet::new(),
            registration: None,
        },
        &crate::scheduler::SourceProvenance::Increment,
        shared,
    )
}

/// Check one cluster into a prepared publication. A whole-file rebuild's
/// `provenance` supplies its module's established reference, against which
/// the type pass compares staged types (`design/int/session-transaction.md`
/// §7.3.2); every other attempt compares against the live table. A cluster
/// whose publication would close a module cycle is refused
/// (`design/int/int.md` §6.11).
#[allow(clippy::type_complexity)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn prepare_cluster_commit_with_demands(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &cranelisp_types::ModuleAliases,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    module: &ModuleFullPath,
    working_program: &[TopLevel],
    owed: OwedFacts<'_>,
    provenance: &crate::scheduler::SourceProvenance,
    shared: &crate::session_v4::SharedState,
) -> Result<
    Option<Result<(PreparedCommit, cranelisp_typecheck::CheckResult), PlanningGap>>,
    CranelispError,
> {
    let checked = check_cluster_to_staging(
        symbol_tables,
        module_aliases,
        prelude_fallback,
        module,
        working_program,
        Some(shared),
    )?;
    let checked = match checked {
        Some(checked) => checked,
        None if owed.is_empty() => return Ok(None),
        None => Ok(PreparedCheck {
            staging: cranelisp_types::SymbolTable::<crate::code::Code, ()>::new_with_params(
                module.clone(),
            ),
            result: cranelisp_typecheck::CheckResult {
                warnings: Vec::new(),
                display: None,
                unresolved_dispatch: Vec::new(),
                undecided_value: None,
            },
            shells: impl_shells::ImplShells::none(),
        }),
    };
    let checked = match checked {
        Ok(checked) => checked,
        Err(gap) => return Ok(Some(Err(PlanningGap::Resolution(gap)))),
    };
    let (established_reference, later_members) = match provenance {
        crate::scheduler::SourceProvenance::WholeSource {
            reference,
            later_members,
        } => (Some(reference.as_ref()), Some(later_members.as_ref())),
        crate::scheduler::SourceProvenance::Increment => (None, None),
    };
    validate_guarded_staging(
        symbol_tables,
        module,
        &checked.staging,
        established_reference,
        Some(&shared.scheduler),
    )?;
    let prepared = finish_prepared_commit(
        symbol_tables,
        module_aliases,
        prelude_fallback,
        module,
        checked,
        PublicationCheck {
            lookup_dependencies: owed.lookup_dependencies,
            later_members,
            working: working_program,
            registration: owed.registration,
        },
        shared,
    )?;
    Ok(prepared.map(|prepared| {
        prepared.map(|(mut commit, check)| {
            commit.record_lookup_dependencies(owed.lookup_dependencies);
            (commit, check)
        })
    }))
}

/// What the publication cycle check of one prepared generation reads beside
/// its staged table (`design/int/int.md` §6.11): the lookup dependencies it
/// owes, the members its reload pass rebuilds later, and the checked program
/// that locates a refusal.
pub(crate) struct PublicationCheck<'a> {
    pub(crate) lookup_dependencies: &'a std::collections::BTreeSet<ModuleFullPath>,
    pub(crate) later_members: Option<&'a std::collections::BTreeSet<ModuleFullPath>>,
    pub(crate) working: &'a [TopLevel],
    /// The registration of the pool pass whose generation this checks.
    pub(crate) registration: Option<crate::scheduler::Registration>,
}

/// Refuse a whole-source generation of `module` that has an edge to a module
/// standing `Failed`, with that module's own error, recording it as
/// `module`'s failure dependency (`design/int/int.md` §6.11, Failed
/// dependency; ACT-1016 Face 1). Name resolution does not catch this: the
/// failed table keeps its attempt's declarations. Exempt are an increment,
/// whose earlier generations were checked when they published; a member the
/// pass rebuilds later, whose standing is pre-plan; and the prelude reached
/// only through the fallback bit, which the start of the pass answered for.
fn refuse_failed_dependency_target(
    shared: &crate::session_v4::SharedState,
    module: &ModuleFullPath,
    staging: &crate::code::SessionSymbolTable,
    check: &PublicationCheck<'_>,
) -> Result<(), CranelispError> {
    use crate::cache::dependency_record::reload_edges;
    let Some(later_members) = check.later_members else {
        return Ok(());
    };
    let mut targets = reload_edges(module, staging, false);
    targets.extend(check.lookup_dependencies.iter().cloned());
    if let Some(live) = shared.symbol_tables.get(module) {
        targets.extend(reload_edges(module, &live, false));
    }
    for target in targets
        .iter()
        .filter(|target| *target != module && !later_members.contains(*target))
    {
        let span = first_reference_span(shared, module, staging, check.working, target);
        shared
            .scheduler
            .refuse_failed_dependency_as(check.registration, module, target, span)?;
    }
    Ok(())
}

/// Where a refusal of `module`'s generation over its edge to `reached` is
/// located: the program's first reference to `reached`, else its head.
fn first_reference_span(
    shared: &crate::session_v4::SharedState,
    module: &ModuleFullPath,
    staging: &crate::code::SessionSymbolTable,
    working: &[TopLevel],
    reached: &ModuleFullPath,
) -> Span {
    staging
        .all_symbols()
        .flat_map(|(_, binding)| crate::callee_edges::binding_callees(binding))
        .find(|callee| callee.module == *reached)
        .map(|callee| {
            crate::process_form::gap_reference_span(
                working,
                &crate::process_form::GapReference {
                    module: reached,
                    member: callee.symbol.as_ref(),
                    referring_module: module,
                    module_aliases: &shared.module_aliases,
                },
            )
        })
        .filter(|span| *span != Span::SYNTHETIC)
        .or_else(|| {
            working.first().map(|head| match head {
                TopLevel::Defn(defn) => defn.span,
                TopLevel::TypeDef { span, .. } => *span,
                TopLevel::TraitDecl(decl) => decl.span,
                TopLevel::TraitImpl(impl_) => impl_.span,
                TopLevel::Expr(expr) => expr.span(),
            })
        })
        .unwrap_or(Span::SYNTHETIC)
}

/// Refuse a generation of `module` whose publication would close a module
/// cycle, recording the module it would reach first as `module`'s failure
/// dependency (`design/int/int.md` §6.11; `design/int/repl-lifecycle.md`
/// §1.2.1). The error is located at the program's first reference to that
/// module, else at its head.
fn refuse_publication_cycle(
    shared: &crate::session_v4::SharedState,
    module: &ModuleFullPath,
    staging: &crate::code::SessionSymbolTable,
    check: &PublicationCheck<'_>,
) -> Result<(), CranelispError> {
    let Some(cycle) = publication_cycle(
        &shared.symbol_tables,
        &shared.prelude_fallback,
        PublicationEdges {
            module,
            staging,
            lookup_dependencies: check.lookup_dependencies,
        },
        check.later_members,
    ) else {
        return Ok(());
    };
    let reached = &cycle.cycle[1];
    shared.scheduler.record_attempt_failure(
        check.registration,
        module,
        [reached.clone()],
        Some(cycle.cycle.clone()),
    );
    let span = first_reference_span(shared, module, staging, check.working, reached);
    Err(CranelispError::ModuleError {
        message: format!("circular dependency detected: {}", cycle.render()),
        location: ErrorLocation::from_span_file(span, None),
    })
}

/// The edges a prepared cluster of `module` would publish: its staged table's,
/// its owed lookup dependencies, and those `module`'s live table already holds.
pub(crate) struct PublicationEdges<'a> {
    pub(crate) module: &'a ModuleFullPath,
    pub(crate) staging: &'a crate::code::SessionSymbolTable,
    pub(crate) lookup_dependencies: &'a std::collections::BTreeSet<ModuleFullPath>,
}

/// The cycle through `module` that publishing `edges` would close, walking
/// every other module's live-table reload edges except those of
/// `later_members`, which have not yet settled (`design/int/int.md` §6.11).
/// A module's edges include the prelude when its fallback bit is on (§6.12).
pub(crate) fn publication_cycle(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    edges: PublicationEdges<'_>,
    later_members: Option<&std::collections::BTreeSet<ModuleFullPath>>,
) -> Option<crate::scheduler::CycleError> {
    use crate::cache::dependency_record::reload_edges;
    let module = edges.module;
    let fallback_of = |of: &ModuleFullPath| prelude_fallback.get(of).is_some_and(|bit| *bit);
    let live_edges = |of: &ModuleFullPath| {
        symbol_tables
            .get(of)
            .map(|table| reload_edges(of, &table, fallback_of(of)))
            .unwrap_or_default()
    };
    let mut targets = reload_edges(module, edges.staging, fallback_of(module));
    targets.extend(
        edges
            .lookup_dependencies
            .iter()
            .filter(|target| *target != module)
            .cloned(),
    );
    targets.extend(live_edges(module));

    // Breadth-first from every target; `reached_from` records the module each
    // visited module was first reached from, `None` for a target.
    let mut reached_from: std::collections::HashMap<ModuleFullPath, Option<ModuleFullPath>> =
        targets
            .iter()
            .map(|target| (target.clone(), None))
            .collect();
    let mut queue: std::collections::VecDeque<ModuleFullPath> = targets.into_iter().collect();
    while let Some(visiting) = queue.pop_front() {
        if later_members.is_some_and(|later| later.contains(&visiting)) {
            continue;
        }
        for next in live_edges(&visiting) {
            if next == *module {
                let mut path = vec![visiting.clone()];
                while let Some(Some(previous)) = reached_from.get(path.last()?) {
                    path.push(previous.clone());
                }
                path.push(module.clone());
                path.reverse();
                path.push(module.clone());
                return Some(crate::scheduler::CycleError { cycle: path });
            }
            if !reached_from.contains_key(&next) {
                reached_from.insert(next.clone(), Some(visiting.clone()));
                queue.push_back(next);
            }
        }
    }
    None
}

#[allow(clippy::type_complexity)]
fn finish_prepared_commit(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &cranelisp_types::ModuleAliases,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    module: &ModuleFullPath,
    mut checked: PreparedCheck,
    cycle_check: PublicationCheck<'_>,
    shared: &crate::session_v4::SharedState,
) -> Result<
    Option<Result<(PreparedCommit, cranelisp_typecheck::CheckResult), PlanningGap>>,
    CranelispError,
> {
    let demands = capture_affected_mono_demands(symbol_tables, module, &checked.staging)?;
    let demands = demands.as_slice();
    if let Err(gap) = instantiate_captured_demands(
        symbol_tables,
        module_aliases,
        prelude_fallback,
        module,
        &mut checked,
        demands,
    )? {
        return Ok(Some(Err(PlanningGap::Resolution(gap))));
    }
    let DemandPublicationPlan {
        decisions,
        guard_exempt_symbols,
    } = plan_demand_publication(symbol_tables, module, &checked.staging, demands)?;
    checked.shells.take_more(&mut checked.staging);
    let PreparedCheck {
        staging,
        result,
        shells,
    } = checked;
    let prepared = plan_staging_commit_inner(
        symbol_tables,
        module,
        staging,
        shared,
        &decisions,
        &guard_exempt_symbols,
        &cycle_check,
    )?;
    Ok(Some(match prepared {
        Ok(mut prepared) => {
            prepared.adopt_shells(shells);
            Ok((prepared, result))
        }
        Err(member) => Err(PlanningGap::Member(member)),
    }))
}

fn instantiate_captured_demands(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &cranelisp_types::ModuleAliases,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    module: &ModuleFullPath,
    checked: &mut PreparedCheck,
    demands: &[CapturedMonoDemand],
) -> Result<Result<(), cranelisp_types::ResolutionGap>, CranelispError> {
    let already_staged = demands_already_staged(&checked.staging, demands)?;
    let target_clean_tables = dashmap::DashMap::new();
    for row in symbol_tables.iter() {
        if row.key() == module {
            let mut target = row.value().clone();
            for demand in demands {
                target
                    .retire_abi_changing(&demand.prior_key)
                    .map_err(|error| CranelispError::ModuleError {
                        message: error.to_string(),
                        location: ErrorLocation::from_span(Span::SYNTHETIC),
                    })?;
            }
            target_clean_tables.insert(module.clone(), target);
        } else {
            target_clean_tables.insert(row.key().clone(), row.value().clone());
        }
    }
    let demand_result = {
        let mut access = cranelisp_typecheck::SymbolTableAccess::cluster(
            &target_clean_tables,
            &mut checked.staging,
            module.clone(),
        );
        cranelisp_typecheck::instantiate_demands(
            demands
                .iter()
                .filter(|captured| {
                    captured
                        .staged_key
                        .as_ref()
                        .is_none_or(|key| !already_staged.contains(key))
                })
                .filter_map(|captured| captured.demand.clone())
                .collect(),
            &mut access,
            &target_clean_tables,
            module_aliases,
            prelude_fallback,
        )
    };
    let demand_result = match demand_result {
        Ok(result) => result,
        Err(cranelisp_typecheck::CheckError::Gap(gap)) => return Ok(Err(gap)),
        Err(error) => return Err(check_error_to_cranelisp_error(error)),
    };
    checked.result.warnings.extend(demand_result.warnings);
    checked
        .result
        .warnings
        .extend(demands.iter().filter(|captured| captured.demand.is_none()).map(
            |captured| cranelisp_types::Warning {
                kind: cranelisp_types::WarningKind::Other,
                message: format!(
                    "declined stale monomorphisation demand for {:?} at ({}): replacement has no corresponding callable template",
                    captured.old_link.template,
                    captured
                        .old_link
                        .type_args
                        .iter()
                        .map(|arg| arg.to_type().to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                span: Span::SYNTHETIC,
            },
        ));
    Ok(Ok(()))
}

/// The demands whose instance the check has already staged, by key: typecheck's
/// `instantiate_demands` is not asked for them again.
///
/// A demand that names a concrete clause of a family is refused: such a clause
/// is called through its own slot, so no program makes an instance of it
/// (`design/int/s130-src-defects.md` §26). The refusal stands here because
/// `instantiate_demands` only warns when it finds no template, and a change of
/// type with no caller would then retire the instance unseen. Nothing is
/// published yet, so a refusal leaves the session as it was.
fn demands_already_staged(
    staging: &crate::code::SessionSymbolTable,
    demands: &[CapturedMonoDemand],
) -> Result<std::collections::HashSet<Symbol>, CranelispError> {
    let mut staged = std::collections::HashSet::new();
    for captured in demands {
        let (Some(demand), Some(staged_key)) = (&captured.demand, &captured.staged_key) else {
            continue;
        };
        let expected_link = demand.instance_link();
        if staging.get(staged_key.as_ref()).is_some_and(|binding| {
            matches!(
                binding.callable().map(|callable| &callable.arm.life),
                Some(Life::Concrete {
                    minted_from: Some(link),
                    ..
                }) if link == &expected_link
            )
        }) {
            staged.insert(staged_key.clone());
            continue;
        }
        let CallableTarget::OverloadArm { owner, arm } = &demand.template else {
            continue;
        };
        let Some(Decl::Overloaded(declaration)) = staging
            .get(owner.symbol.as_ref())
            .map(|family| &family.declaration)
        else {
            continue;
        };
        if declaration.arms.iter().any(|candidate| {
            candidate.id == *arm
                && matches!(
                    candidate.callable.life,
                    Life::Concrete {
                        minted_from: None,
                        ..
                    }
                )
        }) {
            return Err(CranelispError::ModuleError {
                message: format!(
                    "internal: the demand for instance `{staged_key}` names clause {} of \
                     `{owner}`, which is concrete and has no instances",
                    arm.ordinal()
                ),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            });
        }
    }
    Ok(staged)
}

struct CapturedMonoDemand {
    prior_key: Symbol,
    old_link: InstanceLink,
    demand: Option<cranelisp_types::MonoDemand>,
    staged_key: Option<Symbol>,
    policy: crate::redefine::InstanceRematerializationPolicy,
}

struct DemandPublicationPlan {
    decisions: Vec<StagedPublicationDecision>,
    guard_exempt_symbols: Vec<Symbol>,
}

fn plan_demand_publication(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    staging: &crate::code::SessionSymbolTable,
    demands: &[CapturedMonoDemand],
) -> Result<DemandPublicationPlan, CranelispError> {
    use crate::redefine::InstanceRematerializationPolicy::{
        CallerFreeLanguageTypeChange, SameLanguageType,
    };

    let mut decisions = Vec::new();
    let mut guard_exempt_symbols = Vec::new();
    let live = symbol_tables.get(module);
    for captured in demands {
        let realized = captured.demand.as_ref().and_then(|demand| {
            let expected_link = demand.instance_link();
            staging.codegen_targets().find_map(|(target, arm)| {
                let owner = callable_target_owner(&target)?;
                (Some(&owner.symbol) == captured.staged_key.as_ref()
                    && matches!(
                        &arm.life,
                        Life::Concrete {
                            minted_from: Some(link),
                            ..
                        } if link == &expected_link
                    ))
                .then_some(target)
            })
        });
        if let Some(target) = realized {
            let symbol = callable_target_owner(&target)
                .map(|owner| owner.symbol.clone())
                .ok_or_else(|| CranelispError::ModuleError {
                    message: format!("rematerialized target '{target:?}' has no callable owner"),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                })?;
            let prior = live
                .as_ref()
                .and_then(|table| table.get(captured.prior_key.as_ref()))
                .ok_or_else(|| rematerialization_error(captured, "prior instance disappeared"))?;
            let staged = staging
                .get(
                    captured
                        .staged_key
                        .as_ref()
                        .expect("realized demand has a staged key")
                        .as_ref(),
                )
                .ok_or_else(|| rematerialization_error(captured, "new instance disappeared"))?;
            let kind = crate::redefine::classify_redefinition(symbol.as_ref(), Some(prior), staged);
            let abi_compatible = kind != crate::redefine::RedefKind::AbiChanging;
            let decision = match captured.policy {
                SameLanguageType
                    if captured.staged_key.as_ref() == Some(&captured.prior_key)
                        && abi_compatible =>
                {
                    StagedPublicationDecision::PreserveAbi {
                        symbol: symbol.clone(),
                    }
                }
                SameLanguageType => {
                    return Err(rematerialization_error(
                        captured,
                        "same-language-type replacement changed the realization key or ABI",
                    ));
                }
                CallerFreeLanguageTypeChange
                    if captured.staged_key.as_ref() == Some(&captured.prior_key)
                        && abi_compatible =>
                {
                    StagedPublicationDecision::PreserveAbi {
                        symbol: symbol.clone(),
                    }
                }
                CallerFreeLanguageTypeChange => StagedPublicationDecision::ChangeAbi {
                    symbol: symbol.clone(),
                },
            };
            if captured.staged_key.as_ref() == Some(&captured.prior_key) {
                decisions.push(decision);
            }
            if captured.staged_key.as_ref() != Some(&captured.prior_key)
                && !decisions.iter().any(|decision| {
                    matches!(
                        decision,
                        StagedPublicationDecision::ChangeAbi { symbol }
                            if symbol == &captured.prior_key
                    )
                })
            {
                decisions.push(StagedPublicationDecision::ChangeAbi {
                    symbol: captured.prior_key.clone(),
                });
            }
            if !guard_exempt_symbols.contains(&symbol) {
                guard_exempt_symbols.push(symbol);
            }
        } else {
            match captured.policy {
                SameLanguageType => {
                    return Err(rematerialization_error(
                        captured,
                        "same-language-type replacement declined the prior realization",
                    ));
                }
                CallerFreeLanguageTypeChange => {
                    if !decisions.iter().any(|decision| {
                        matches!(
                            decision,
                            StagedPublicationDecision::ChangeAbi { symbol: prior }
                                if prior == &captured.prior_key
                        )
                    }) {
                        decisions.push(StagedPublicationDecision::ChangeAbi {
                            symbol: captured.prior_key.clone(),
                        });
                    }
                }
            }
        }
    }
    Ok(DemandPublicationPlan {
        decisions,
        guard_exempt_symbols,
    })
}

fn rematerialization_error(captured: &CapturedMonoDemand, reason: &str) -> CranelispError {
    CranelispError::TypeError {
        message: format!(
            "cannot rematerialize prior instance '{}' ({:?}) for replacement: {reason}",
            captured.prior_key, captured.old_link
        ),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    }
}

struct HistoricalMonoInstance {
    prior_key: Symbol,
    link: InstanceLink,
}

/// Capture the typed identity of every concrete instance owned by one live
/// module generation.
fn capture_mono_demands(table: &crate::code::SessionSymbolTable) -> Vec<HistoricalMonoInstance> {
    fn capture_life(
        prior_key: &Symbol,
        life: &Life<crate::code::Code>,
        instances: &mut Vec<HistoricalMonoInstance>,
    ) {
        if let Life::Concrete {
            minted_from: Some(link),
            ..
        } = life
            && !instances
                .iter()
                .any(|instance| instance.prior_key == *prior_key)
        {
            instances.push(HistoricalMonoInstance {
                prior_key: prior_key.clone(),
                link: link.clone(),
            });
        }
    }

    let mut instances = Vec::new();
    for (name, binding) in table.all_symbols() {
        match &binding.declaration {
            Decl::Callable(callable) => capture_life(name, &callable.arm.life, &mut instances),
            Decl::Overloaded(declaration) => {
                for arm in &declaration.arms {
                    capture_life(name, &arm.callable.life, &mut instances);
                }
            }
            Decl::Macro(declaration) => {
                for clause in &declaration.clauses {
                    capture_life(name, &clause.callable.life, &mut instances);
                }
            }
            _ => {}
        }
    }
    instances
}

fn capture_affected_mono_demands(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    staging: &crate::code::SessionSymbolTable,
) -> Result<Vec<CapturedMonoDemand>, CranelispError> {
    let Some(live) = symbol_tables.get(module).map(|table| table.clone()) else {
        return Ok(Vec::new());
    };
    let mut captured = Vec::new();
    let mut staged_keys = std::collections::HashMap::<Symbol, Symbol>::new();
    for historical in capture_mono_demands(&live) {
        let Some(owner) = callable_target_owner(&historical.link.template) else {
            continue;
        };
        if &owner.module != module {
            continue;
        }
        let Some(prior) = live.get(owner.symbol.as_ref()) else {
            continue;
        };
        let Some(replacement) = staging.get(owner.symbol.as_ref()) else {
            continue;
        };
        let Some(policy) = crate::redefine::instance_rematerialization_policy(
            symbol_tables,
            module,
            &owner.symbol,
            prior,
            replacement,
        ) else {
            continue;
        };
        let staged_template = match &historical.link.template {
            CallableTarget::Binding(owner) => Some(CallableTarget::Binding(owner.clone())),
            CallableTarget::OverloadArm { owner, arm } => {
                match crate::redefine::match_replacement_overload_arm(
                    owner,
                    prior,
                    replacement,
                    *arm,
                ) {
                    Ok(matched) => Some(CallableTarget::OverloadArm {
                        owner: owner.clone(),
                        arm: matched,
                    }),
                    Err(_)
                        if policy
                            == crate::redefine::InstanceRematerializationPolicy::CallerFreeLanguageTypeChange =>
                    {
                        None
                    }
                    Err(error) => return Err(error),
                }
            }
            CallableTarget::MacroClause { .. } => continue,
            _ => continue,
        };
        let (demand, staged_key) = if let Some(staged_template) = staged_template {
            let Some(staged_scheme) = staging
                .callable_target(&staged_template)
                .map(|arm| &arm.scheme)
            else {
                if policy
                    == crate::redefine::InstanceRematerializationPolicy::CallerFreeLanguageTypeChange
                {
                    captured.push(CapturedMonoDemand {
                        prior_key: historical.prior_key,
                        old_link: historical.link,
                        demand: None,
                        staged_key: None,
                        policy,
                    });
                    continue;
                }
                return Err(CranelispError::TypeError {
                    message: format!(
                        "cannot rematerialize prior instance '{}': matched staged template is absent",
                        historical.prior_key
                    ),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                });
            };
            let demand = cranelisp_types::MonoDemand::from_type_args(
                staged_template,
                historical.link.type_args.clone(),
                Span::SYNTHETIC,
            );
            let staged_key = match demand.instance_key(staged_scheme) {
                Ok(key) => Some(key),
                Err(_)
                    if policy
                        == crate::redefine::InstanceRematerializationPolicy::CallerFreeLanguageTypeChange =>
                {
                    None
                }
                Err(error) => {
                    return Err(CranelispError::TypeError {
                        message: format!(
                            "cannot rematerialize prior instance '{}': replacement key derivation failed: {error}",
                            historical.prior_key
                        ),
                        location: ErrorLocation::from_span(Span::SYNTHETIC),
                    });
                }
            };
            (Some(demand), staged_key)
        } else {
            (None, None)
        };
        if let Some(staged_key) = &staged_key {
            if let Some(other_prior) =
                staged_keys.insert(staged_key.clone(), historical.prior_key.clone())
                && other_prior != historical.prior_key
            {
                return Err(CranelispError::TypeError {
                    message: format!(
                        "cannot rematerialize prior instances '{}' and '{}': both map to staged key '{}'",
                        other_prior, historical.prior_key, staged_key
                    ),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                });
            }
        }
        captured.push(CapturedMonoDemand {
            prior_key: historical.prior_key,
            old_link: historical.link,
            demand,
            staged_key,
            policy,
        });
    }
    Ok(captured)
}

/// Plan the publication of a macro checkpoint's staged generation through
/// the commit-planning step a prepared cluster shares, so it too is refused
/// when it would close a module cycle (`design/int/int.md` §6.11).
pub(crate) fn plan_staging_commit(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    staging: crate::code::SessionSymbolTable,
    shared: &crate::session_v4::SharedState,
    cycle_check: &PublicationCheck<'_>,
) -> Result<Result<PreparedCommit, UnpublishedMember>, CranelispError> {
    plan_staging_commit_inner(
        symbol_tables,
        module,
        staging,
        shared,
        &[],
        &[],
        cycle_check,
    )
}

/// Plan the retirement of `symbol`, a macro a withdrawn checkpoint published
/// (`design/int/s130-src-defects.md` §11.3): an empty staging generation with
/// an absent-key `ChangeAbi` for its name, so its slots become tombstones and
/// its owners are displaced to the retention pool at publication.
pub(crate) fn plan_retirement(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    symbol: Symbol,
    shared: &crate::session_v4::SharedState,
) -> Result<Result<PreparedCommit, UnpublishedMember>, CranelispError> {
    let staging = crate::code::SessionSymbolTable::new_with_params(module.clone());
    plan_staging_commit_inner(
        symbol_tables,
        module,
        staging,
        shared,
        &[StagedPublicationDecision::ChangeAbi { symbol }],
        &[],
        &PublicationCheck {
            lookup_dependencies: &std::collections::BTreeSet::new(),
            later_members: None,
            working: &[],
            registration: None,
        },
    )
}

#[allow(clippy::too_many_arguments)] // within the src/ eight-parameter budget
fn plan_staging_commit_inner(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    staging: crate::code::SessionSymbolTable,
    shared: &crate::session_v4::SharedState,
    additional_decisions: &[StagedPublicationDecision],
    rematerialized_instances: &[Symbol],
    cycle_check: &PublicationCheck<'_>,
) -> Result<Result<PreparedCommit, UnpublishedMember>, CranelispError> {
    use crate::redefine::{RedefKind, classify_redefinition};

    validate_guarded_staging_except(
        symbol_tables,
        module,
        &staging,
        rematerialized_instances,
        None,
        Some(&shared.scheduler),
    )?;
    refuse_failed_dependency_target(shared, module, &staging, cycle_check)?;
    refuse_publication_cycle(shared, module, &staging, cycle_check)?;

    let unpublished = shared.scheduler.unpublished_snapshot();
    let tables = dashmap::DashMap::new();
    for row in symbol_tables.iter() {
        tables.insert(row.key().clone(), row.value().clone());
    }
    #[cfg(test)]
    run_after_planning_table_copy();
    let declared = shared.declared_exports.get(module).map(|d| d.clone());
    let Some(mut candidate) = tables.get_mut(module) else {
        return Err(CranelispError::ModuleError {
            message: format!("module '{module}' disappeared while preparing a turn"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        });
    };
    let mut decisions = additional_decisions.to_vec();
    for (name, exposure) in staging.all_name_candidates() {
        crate::imports::check_exposed_candidate_closure(
            module,
            name,
            &exposure.source,
            exposure.visibility,
            Span::SYNTHETIC,
            declared.as_ref(),
        )?;
    }
    refuse_staged_definitions_beside_exports(module, &candidate, &staging)?;
    for (name, binding) in staging.all_symbols() {
        let prior = candidate.get(name.as_ref());
        let prior_slot = prior.and_then(binding_first_slot);
        let staged_slot = binding_first_slot(binding);
        let kind = classify_redefinition(name.as_ref(), prior, binding);
        if prior_slot.is_some()
            && staged_slot.is_some()
            && !additional_decisions.iter().any(|decision| match decision {
                StagedPublicationDecision::PreserveAbi { symbol }
                | StagedPublicationDecision::ChangeAbi { symbol } => symbol == name,
            })
        {
            decisions.push(match kind {
                RedefKind::AbiChanging => StagedPublicationDecision::ChangeAbi {
                    symbol: name.clone(),
                },
                RedefKind::New | RedefKind::AbiPreserving => {
                    StagedPublicationDecision::PreserveAbi {
                        symbol: name.clone(),
                    }
                }
            });
        }
    }
    candidate
        .publish_staged(staging.clone(), &decisions)
        .map_err(publication_error)?;
    drop(candidate);
    let targets = derive_codegen_batch(&staging);
    let batch = match covered_batch(&tables, module, targets, &unpublished, shared) {
        Covered::Covered(batch) => batch,
        Covered::Unpublished(member) => return Ok(Err(UnpublishedMember(member))),
    };
    Ok(Ok(PreparedCommit {
        module: module.clone(),
        staging,
        decisions,
        tables,
        batch,
        unresolved_dispatch: Vec::new(),
        shells: impl_shells::ImplShells::none(),
        registration: None,
    }))
}

#[cfg(test)]
thread_local! {
    /// A test action run once on the planning thread just after the live
    /// tables are copied, to publish a member inside the planning window.
    pub(crate) static AFTER_PLANNING_TABLE_COPY: std::cell::RefCell<Option<Box<dyn FnOnce()>>> =
        const { std::cell::RefCell::new(None) };
}

/// A test action every priority worker runs with the module it is about to
/// typecheck, before the work starts, so a row can hold one module in flight.
/// Process-wide, because the work runs on a pool thread.
#[cfg(test)]
pub(crate) static BEFORE_TYPECHECK_WORK: std::sync::Mutex<
    Option<std::sync::Arc<dyn Fn(&ModuleFullPath) + Send + Sync>>,
> = std::sync::Mutex::new(None);

#[cfg(test)]
fn run_before_typecheck_work(module: &ModuleFullPath) {
    let action = BEFORE_TYPECHECK_WORK
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .clone();
    if let Some(action) = action {
        action(module);
    }
}

#[cfg(test)]
fn run_after_planning_table_copy() {
    if let Some(action) = AFTER_PLANNING_TABLE_COPY.with(|hook| hook.borrow_mut().take()) {
        action();
    }
}

/// The covered sets of `module`'s batch in a prepared view
/// (`design/int/int.md` §7.6.4). An unpublished prelude is read as it stands:
/// waiting on it here could deadlock. A member counts as published only if
/// it had published when `view` was copied (`unpublished`, taken first).
fn covered_batch(
    view: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    targets: Vec<CallableTarget>,
    unpublished: &crate::scheduler::UnpublishedSnapshot,
    shared: &crate::session_v4::SharedState,
) -> Covered<CoveredBatch> {
    CoveredBatch::derive(
        module,
        targets,
        view,
        &shared.prelude_fallback,
        UnpublishedPrelude::ReadAsItStands,
        |member| unpublished.has_published(&shared.scheduler, member),
    )
}

/// The agent Build-mode pre-flight validator (`design/int/agent.md §16.1`,
/// Cluster B, S89): a **typecheck-only dry-run** that stages the proposed
/// forms, runs `check_forms` over them, and **always discards** — it NEVER
/// commits to live (the §16.1 discard-arm-without-commit). Returns `Ok(())`
/// when the forms parse+typecheck cleanly, `Err(compiler_error)` on **any**
/// failure (a resolution gap is folded into `Err` too — the validator wants a
/// *self-contained* clean form, not one that needs FQ-autoload orchestration).
///
/// **R3/R4 (binding):** reuses the EXACT build-staging + `check_forms` body of
/// [`process_cluster_with_staging`] minus `commit_staging_to_live`; `pub(crate)`,
/// int-internal, no facade/`cranelisp-types` change, no cache bump (the dry-run
/// never persists). **§20.3 (binding):** takes NO `auto_accept` parameter and
/// has no read path to it — the `--yes` flag is structurally unreachable from
/// here, so it can skip CONSENT but never this VALIDATION floor.
#[cfg(feature = "agent")]
pub(crate) fn validate_forms_dry_run(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &cranelisp_types::ModuleAliases,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
    module: &ModuleFullPath,
    working_program: &[TopLevel],
) -> Result<(), CranelispError> {
    use cranelisp_typecheck::{CheckError, SymbolTableAccess};

    let parsed = top_level_to_parsed_entries(working_program);
    if parsed.is_empty() {
        // No checkable forms (e.g. a bare expression that built to nothing) —
        // treat as "nothing to validate", a clean pass. The submit path's own
        // `process_commands`→`eval` will still run for real on confirm.
        return Ok(());
    }

    let mut staging: crate::code::SessionSymbolTable =
        cranelisp_types::SymbolTable::<crate::code::Code, ()>::new_with_params(module.clone());
    let mut ctx: SymbolTableAccess<'_, crate::code::Code, ()> =
        SymbolTableAccess::cluster(symbol_tables, &mut staging, module.clone());
    // §11.3(b) / §24 (CF.1) — the agent-robustness floor. `check_forms` runs on
    // the EVAL thread here, over model-proposed (uncontrolled) source. A
    // typechecker `debug_assert!`/`unreachable!`/`panic!` over arbitrary input
    // would otherwise unwind the eval thread and CRASH the REPL (the pool-worker
    // loop at `worker.rs:1483` already guards its `check_forms`; this eval-thread
    // seam did not). `checked_check_forms` mirrors that pool-worker `catch_unwind`
    // shape (reusing `panic_message`): a caught panic becomes a clean
    // `CheckError::TypeError`, which the discard arm below folds into the
    // validator's normal `Err` ("could not validate") → the agent's silent-repair
    // loop handles it (U5). The user NEVER sees a crash.
    let result = checked_check_forms(
        parsed,
        &mut ctx,
        symbol_tables,
        module_aliases,
        prelude_fallback,
    );
    drop(ctx);
    // `staging` is dropped at function end on EVERY path — never committed
    // (the §16.1 discard arm). A failed validation leaves live untouched; a
    // *clean* validation also discards (it is a dry run — the real commit
    // happens later through `process_commands`→`eval`, §15.3).
    match result {
        Ok(_check) => {
            impl_shells::ImplShells::take(&mut staging, None).discard_in(symbol_tables);
            Ok(())
        }
        // A resolution gap is a not-yet-clean form for the validator's purpose;
        // surface it as an error so the repair loop re-prompts (U5 — no
        // error-classification; any non-Ok triggers repair).
        Err(CheckError::Gap(gap)) => Err(CranelispError::TypeError {
            message: crate::process_form::unresolved_reference_message(&gap),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        }),
        Err(e) => Err(check_error_to_cranelisp_error(e)),
    }
}

/// Spec §8.6.4's definition/export restriction at publication (condition 48;
/// `design/int/s127-module-load-drive.md` §3.1): each staged definition
/// against `module`'s live and staged public exposures under its name. The
/// export installer asks the same predicate, so whichever form comes second
/// is refused, at the definition's written form when the file holds one.
fn refuse_staged_definitions_beside_exports(
    module: &ModuleFullPath,
    live: &crate::code::SessionSymbolTable,
    staging: &crate::code::SessionSymbolTable,
) -> Result<(), CranelispError> {
    for (name, _) in staging.all_symbols() {
        let exposed: Vec<cranelisp_types::FQSymbol> = live
            .name_candidates(name)
            .into_iter()
            .chain(staging.name_candidates(name))
            .filter(|candidate| candidate.visibility == cranelisp_types::Visibility::Public)
            .map(|candidate| candidate.source)
            .collect();
        let span = staging
            .written_origin(name)
            .or_else(|| live.written_origin(name))
            .unwrap_or(Span::SYNTHETIC);
        crate::imports::check_definition_export(module, name, true, &exposed, span)?;
    }
    Ok(())
}

/// Drain `staging.symbols` into the live `SymbolTable` for `module` under a
/// single `DashMap::get_mut` write guard. Entries land per-symbol; the drain
/// is committed before this function returns. GOT slot indices on `ModuleEntry::Def` entries are re-pointed
/// to live slots (staging's GOT is about to be dropped when `staging` falls
/// out of scope at the caller).
///
/// **This is the S101 commit gate — the single slot-policy authority**
/// (`design/int/session-transaction.md` §2/§7.1). Every staged callable `Def`
/// classifies against the prior live entry via the `AbiSurface` summary diff:
///
/// | Kind | Slot | Prior `Code` |
/// |---|---|---|
/// | `New` | fresh `allocate_got_slot` (exhaustion-guarded) | — |
/// | `AbiPreserving` | reuse prior slot; codegen patches in place | carried |
/// | `AbiChanging` | fresh slot; the old slot is never written again | pushed to `SharedState.retained_code` BEFORE `live.insert` |
///
/// A staged entry with NO callable slot displacing a slotted prior `Def`
/// with compiled code (concrete fn redefined as a polymorphic/overloaded
/// template — FIXME 0479) takes the complementary displacement arm: the
/// prior `Code` is retained in the pool (frozen supersession) so compiled
/// callers keep dispatching the frozen old chain through the still-populated
/// slot instead of a use-after-free.
///
/// When `shared` is `None` (no session — unit tests, dry-run shapes) there is
/// no retention pool to freeze into, so the gate degrades to the
/// reuse-and-patch policy for every redefinition.
fn commit_staging_to_live(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    staging: crate::code::SessionSymbolTable,
    shared: Option<&crate::session_v4::SharedState>,
) -> Result<(), CranelispError> {
    let declared = shared.and_then(|s| s.declared_exports.get(module).map(|d| d.clone()));
    for (name, exposure) in staging.all_name_candidates() {
        crate::imports::check_exposed_candidate_closure(
            module,
            name,
            &exposure.source,
            exposure.visibility,
            Span::SYNTHETIC,
            declared.as_ref(),
        )?;
    }
    validate_guarded_staging(
        symbol_tables,
        module,
        &staging,
        None,
        shared.map(|shared| &shared.scheduler),
    )?;
    let Some(mut live) = symbol_tables.get_mut(module) else {
        return Ok(());
    };
    refuse_staged_definitions_beside_exports(module, &live, &staging)?;
    let decisions = publication_decisions(&live, &staging);
    let records = live
        .publish_staged(staging, &decisions)
        .map_err(publication_error)?;
    for record in records {
        if let Some(shared) = shared {
            let mut retained = shared
                .retained_code
                .lock()
                .unwrap_or_else(|error| error.into_inner());
            for body in record
                .bodies
                .iter()
                .filter(|body| body.displaced_owner.is_some())
            {
                retained.push(crate::redefine::RetainedCode::frozen(
                    module,
                    &record.symbol,
                    body.prior_slot.map(|slot| slot.index()),
                    body.displaced_owner
                        .clone()
                        .expect("owner presence was filtered"),
                ));
            }
        }
    }
    Ok(())
}

fn validate_guarded_staging(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    staging: &crate::code::SessionSymbolTable,
    type_comparand: Option<&crate::code::SessionSymbolTable>,
    scheduler: Option<&crate::scheduler::CompileScheduler>,
) -> Result<(), CranelispError> {
    validate_guarded_staging_except(
        symbol_tables,
        module,
        staging,
        &[],
        type_comparand,
        scheduler,
    )
}

/// The redefinition guard over a staged table. The type pass runs first, so a
/// structural type refusal is reported (and recorded for a failed reload to
/// read) ahead of any per-key refusal in the same cluster. It compares against
/// `type_comparand` when one is given (a whole-file rebuild's established
/// reference, `design/int/session-transaction.md` §2.6) and otherwise against
/// the live table; the per-key guard always reads the live table.
fn validate_guarded_staging_except(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    staging: &crate::code::SessionSymbolTable,
    rematerialized_instances: &[Symbol],
    type_comparand: Option<&crate::code::SessionSymbolTable>,
    scheduler: Option<&crate::scheduler::CompileScheduler>,
) -> Result<(), CranelispError> {
    let Some(live) = symbol_tables.get(module).map(|table| table.clone()) else {
        return Ok(());
    };
    let comparand = type_comparand.unwrap_or(&live);
    let structural_change = staging
        .all_symbols()
        .find_map(|(name, _)| crate::redefine::structural_type_change(comparand, staging, name));
    if let Some(change) = structural_change {
        let error = change.to_error();
        if let Some(scheduler) = scheduler {
            scheduler.record_structural_type_refusal(module, change);
        }
        return Err(error);
    }
    for (name, staged) in staging.all_symbols() {
        if rematerialized_instances.contains(name) {
            continue;
        }
        crate::redefine::validate_guarded_redefinition(
            symbol_tables,
            module,
            name,
            &live,
            staging,
            live.get(name.as_ref()),
            staged,
        )?;
    }
    Ok(())
}

fn publication_decisions(
    live: &crate::code::SessionSymbolTable,
    staging: &crate::code::SessionSymbolTable,
) -> Vec<StagedPublicationDecision> {
    use crate::redefine::{RedefKind, classify_redefinition};

    let mut decisions = Vec::new();
    for (name, binding) in staging.all_symbols() {
        let prior = live.get(name.as_ref());
        if prior.and_then(binding_first_slot).is_some() && binding_first_slot(binding).is_some() {
            decisions.push(match classify_redefinition(name.as_ref(), prior, binding) {
                RedefKind::AbiChanging => StagedPublicationDecision::ChangeAbi {
                    symbol: name.clone(),
                },
                RedefKind::New | RedefKind::AbiPreserving => {
                    StagedPublicationDecision::PreserveAbi {
                        symbol: name.clone(),
                    }
                }
            });
        }
    }
    decisions
}

/// Translate `CheckError` to the legacy `CranelispError` shape used by
/// the worker's error sites.
pub(crate) fn check_error_to_cranelisp_error(
    err: cranelisp_typecheck::CheckError,
) -> CranelispError {
    use cranelisp_typecheck::CheckError;
    match err {
        CheckError::TypeError { message, location } => {
            CranelispError::TypeError { message, location }
        }
        CheckError::Gap(gap) => CranelispError::TypeError {
            message: crate::process_form::unresolved_reference_message(&gap),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        },
        CheckError::ModuleCapacity(exhausted) => module_capacity_error(exhausted),
        // `CheckError` is `#[non_exhaustive]` per the typecheck facade —
        // future variants surface uniformly as a generic type error.
        _ => CranelispError::TypeError {
            message: "unknown CheckError variant".into(),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        },
    }
}

/// The capacity refusal of a failed slot mint, unlocated: the attempt that
/// raised it places it (`design/int/s130-src-defects.md` §5.2, §5.3). The one
/// constructor of [`CranelispError::ModuleCapacity`] in the binary.
pub(crate) fn module_capacity_error(exhausted: cranelisp_types::GotExhausted) -> CranelispError {
    CranelispError::ModuleCapacity {
        exhausted,
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    }
}

/// A refused staging publication: a failed slot mint keeps its exhaustion;
/// every other refusal is the module's own error, as before.
pub(crate) fn publication_error(error: cranelisp_types::LifecycleError) -> CranelispError {
    match error {
        cranelisp_types::LifecycleError::SlotMint(cranelisp_types::SlotMintError::Exhausted(
            exhausted,
        )) => module_capacity_error(exhausted),
        other => CranelispError::ModuleError {
            message: other.to_string(),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        },
    }
}

/// A real exhaustion of `module`'s table at `definition`, for module tests:
/// `GotExhausted` is minted only by a failed slot mint.
#[cfg(test)]
pub(crate) fn exhaustion_for_test(module: &str, definition: &str) -> cranelisp_types::GotExhausted {
    let scheme = cranelisp_types::Scheme {
        type_vars: vec![],
        constraints: std::collections::HashMap::new(),
        ty: cranelisp_types::Type::Int,
    };
    let mut table = crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from(module));
    let mut install = |name: String| {
        table.install_extern(
            Symbol::from(name),
            scheme.clone(),
            vec![],
            None,
            0,
            None,
            cranelisp_types::Visibility::Private,
        )
    };
    for index in 0..cranelisp_types::GOT_TABLE_SIZE {
        install(format!("filler{index}")).expect("within the table");
    }
    match install(definition.to_string()) {
        Err(cranelisp_types::LifecycleError::SlotMint(
            cranelisp_types::SlotMintError::Exhausted(exhausted),
        )) => exhausted,
        other => unreachable!("invariant: a full table refuses a mint, got {other:?}"),
    }
}

use crate::scheduler::{CachedLoadClaim, CompileScheduler, PriorityWork};

// ---------------------------------------------------------------------------
// ModuleCompiler — bundled worker parameters (G-1)
// ---------------------------------------------------------------------------

/// Shared context for the priority worker loop and process_module_forms.
///
/// TypeChecker state (symbol_tables, next_type_id) lives on SharedState.
/// Workers create `TypeCheckEnv` on the stack from these references.
/// Sprint 57 Wave 3 G8: `platform_registry` is deleted. Platform function
/// pointers live in the per-module GOT, indexed by each entry's
/// `ModuleEntry::Def.got_slot`; DLL handles are retained in
/// `SharedState::kept_dlls` (Sprint 66 Wave 0 amendment — the prior
/// `ModuleEntry::Def.fn_ptr` field was redundant with the GOT and has been
/// removed).
pub struct ModuleCompiler<'a> {
    pub symbol_tables: &'a dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    pub next_type_id: &'a std::sync::atomic::AtomicU32,
    /// Session-level module-path alias table (int plan §1.4). The import
    /// installer writes `(import [(target alias) …])` aliases here; typecheck
    /// reads it read-only. Lives on `SharedState.module_aliases`.
    pub module_aliases: &'a cranelisp_types::ModuleAliases,
    /// Per-module prelude-outer-scope fallback flags (S78 §2.7). int's
    /// `inject_prelude_if_needed` sets `(module, true)` when a module gets
    /// the implicit prelude; typecheck reads it read-only at its bare-name
    /// resolution chokepoints. Lives on `SharedState.prelude_fallback`.
    pub prelude_fallback: &'a cranelisp_typecheck::PreludeFallback,
    /// Per-invocation typecheck state. For REPL: extracted from
    /// `CompilerSession.repl_check_state` (S77 W-SharedState — relocated off
    /// SharedState since it is initiator-only). For batch workers: created
    /// fresh per module.
    pub check_state: CheckState,
    /// Current module path. Mirrors check_state.current_module (which is pub(crate)).
    /// Updated alongside check_state by set_current_module().
    pub current_module: ModuleFullPath,
    pub scheduler: &'a CompileScheduler,
    /// Per-module typecheck products (GOT tables).
    pub typecheck_products:
        &'a dashmap::DashMap<ModuleFullPath, crate::session_v4::TypecheckProduct>,
    /// Per-symbol introspection data (REPL slash commands). None in batch mode.
    pub introspection:
        Option<&'a dashmap::DashMap<cranelisp_types::FQSymbol, crate::session_v4::Introspection>>,
    pub lib_dirs: &'a [PathBuf],
    pub platform_dirs: &'a [PathBuf],
    pub project_root: &'a Path,
    /// Optional reference to v4 shared state for cache-hit loading and
    /// codegen input stashing for nice workers.
    /// None for REPL contexts where caching is not used.
    pub shared_state: Option<&'a crate::session_v4::SharedState>,
    /// **Eval-thread orchestration mode (S93, Invariant SW).** `true` ONLY on
    /// the REPL eval thread driving its own entry module (the Additive path in
    /// `eval.rs`). When set, a dependency gap records a *cycle-check* edge via
    /// `register_dep_edge_for_cycle_check` and leaves the orchestrated module in
    /// its terminal pool — the eval thread is the sole orchestrator and waits on
    /// the dependency itself (`register_dep_for_eval`), so the module must NEVER
    /// be moved to `TypecheckBlocked` (which would make it pool-reclaimable —
    /// the B1 dual-orchestration the retired `eval_owned` flag patched). `false`
    /// for every pool-orchestrated context (`--run`/`--link`, dependency
    /// modules, watcher reload), where `block_for_typecheck` + scheduler requeue
    /// is the correct discipline.
    pub eval_driven: bool,
    /// The registration a pool pass completes (`design/int/int.md` §7.1, *A
    /// pass completes only its own registration*): every scheduler report
    /// the pass makes about its own module carries it. `None` for a context
    /// that is not a pool pass of its module.
    pub registration: Option<crate::scheduler::Registration>,
}

/// Assert that `module`, which is about to be compiled, has a table. Only its
/// load, its rebuild or the session's construction makes one; a compile that
/// made one would leave it with no registration, and every later import of the
/// module would be refused (`design/int/s130-src-defects.md` §20.7).
pub(crate) fn debug_assert_has_table(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
) {
    debug_assert!(
        symbol_tables.contains_key(module),
        "module '{module}' is compiled before it has a table"
    );
}

impl<'a> ModuleCompiler<'a> {
    /// Set the current module on both the check_state and the mirror field.
    ///
    /// If the caller already holds a CheckState for this module (REPL
    /// Additive path where the same state is reused across form
    /// evaluations), the state is preserved unchanged — carrying
    /// overloads / resolved_overloads / substitution across evaluations.
    /// If the CheckState is for a different module, it is replaced with a
    /// fresh state so per-module state (overloads, pending resolutions)
    /// does not leak across module boundaries.
    ///
    /// The module has a table: its load or rebuild made one.
    pub fn set_current_module(&mut self, module: ModuleFullPath) {
        debug_assert_has_table(self.symbol_tables, &module);
        if self.check_state.current_module() != &module {
            self.check_state = CheckState::new(module.clone());
        }
        self.current_module = module;
    }
}

// ---------------------------------------------------------------------------
// ProcessResult — suspension-aware return type
// ---------------------------------------------------------------------------

/// Result of one whole-cluster pass through `process_cluster_once`
/// (S78 in-call-stack restructure).
///
/// Either the cluster fully typechecked in this pass (`Done`), or it hit a
/// dependency gap (`Gap`). On `Gap` the dependency has ALREADY been registered
/// with the scheduler and the gapping module blocked on it
/// (`block_for_typecheck`) — the register-edge is recorded. The caller then
/// drives the wait: the worker wrapper frees back to the pool (the scheduler
/// requeues the gapping module when the dep completes), and the eval wrapper
/// blocks on `wait_module_inmem_complete_blocking(dep)` then retries. Either
/// way the next pass re-runs the cluster from the top with no saved state —
/// the gap does not recur for `dep` because `dep` is now in live.
///
/// There is no saved suspend state, no resume index, no parking map: the
/// in-progress cluster state (parsed forms, staging table, expand position)
/// lived only on this call's stack frame and was dropped when `Gap` returned.
#[allow(clippy::large_enum_variant)]
pub enum ClusterOnce {
    /// Cluster fully typechecked. `program` is the expanded `Vec<TopLevel>`
    /// the caller feeds to codegen (`inline_jit_codegen_for_module`); the
    /// `ProcessedCluster` carries the cluster-level REPL/scheduler metadata
    /// the prepared publication commits.
    Done {
        processed: crate::cluster::ProcessedCluster,
        program: Vec<TopLevel>,
    },
    /// Hit a dependency gap. `dep` is the module that was registered + blocked
    /// on; the caller drives the wait + retry. (`dep` may already be loaded in
    /// the cache-hit / already-imported case — the block-then-unblock was
    /// issued so the scheduler requeues this module.)
    Gap {
        dep: ModuleFullPath,
        continuation: crate::scheduler::SourceContinuation,
        generation_started: bool,
    },
}

/// Ensure a `TypecheckProduct` entry exists for a module, creating an empty
/// one if needed.
///
/// Sprint 56 Wave 0 (§9.8 G7 pull-forward): the per-module GOT moved onto
/// `SymbolTable.got` — created by `SymbolTable::new` when the typechecker
/// registers the module. Callers that previously relied on this function
/// to seed a fresh GOT must now go through the typecheck module registration
/// path (which constructs `SymbolTable::new`).
pub(crate) fn ensure_typecheck_product(
    typecheck_products: &dashmap::DashMap<ModuleFullPath, crate::session_v4::TypecheckProduct>,
    module: &ModuleFullPath,
) {
    typecheck_products.entry(module.clone()).or_insert_with(|| {
        crate::session_v4::TypecheckProduct {
            file_path: None,
            source_text: None,
            unresolved_dispatch: Vec::new(),
        }
    });
}

// ---------------------------------------------------------------------------
// inline_jit_codegen_for_module — unified JIT codegen entry (Sprint 56 Wave 2)
// ---------------------------------------------------------------------------

// `collect_jit_setup` + `collect_jit_setup_public` — DELETED S76 W-Collapse.
// The hand-assembled platform-symbol + GOT-data-base collection is now done
// internally by `Jit::new(symbol_tables)` (backend, BC §3). int assembles no
// JIT symbols by hand.

/// The codegen batch of a prepared turn: every concrete body the turn staged,
/// and nothing else (`design/int/session-transaction.md` §2.5).
///
/// Publication attaches the batch's code owner to exactly the staged
/// `Concrete`/`Body` key set (`SymbolTable::publish_compiled_staged`). A
/// compiled live sibling outside staging would have its slot patched with
/// code nothing owns, freed when the turn ends (Principle 22). A re-impl
/// whose method reverts to its trait default re-stages the synthesised
/// default body, so selecting from staging still recompiles it.
#[doc(hidden)]
pub fn derive_codegen_batch(
    staging: &crate::code::SessionSymbolTable,
) -> Vec<cranelisp_types::CallableTarget> {
    let mut targets: Vec<_> = staging
        .codegen_targets()
        .map(|(target, _)| target)
        .collect();
    targets.sort();
    targets
}

/// Refuse, before codegen, a batch member that is not a staged concrete body:
/// publication could not own its compiled code (§2.5).
fn refuse_unstaged_codegen_targets(
    staging: &crate::code::SessionSymbolTable,
    targets: &[CallableTarget],
) -> Result<(), CranelispError> {
    let staged: std::collections::HashSet<_> = staging
        .codegen_targets()
        .map(|(target, _)| target)
        .collect();
    match targets.iter().find(|target| !staged.contains(*target)) {
        None => Ok(()),
        Some(target) => Err(CranelispError::ModuleError {
            message: format!(
                "invariant: prepared codegen target '{target:?}' is not a staged concrete body"
            ),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        }),
    }
}

/// Compile the defined symbols of a module through the unified
/// `compile_to_module` entry point.
///
/// Sprint 56 Wave 2 replacement for `codegen_module_symbols`. Per
/// `design/int/int.md` §4.2 (worker-side per-symbol `Code` write, no merge
/// step) and §6.2 (worker dispatch), plus `pipeline-v4.md` §9.3, the worker:
///
/// 1. Derives `names` — a compilation batch — from `program`'s `TopLevel::Defn`
///    entries plus any mangled multi-sig variants that belong to those base
///    names. This preserves the REPL's incremental model: a new eval compiles
///    only what's new, not the entire module's symbol table.
/// 2. Builds a fresh `Jit` with intrinsic + platform symbols pre-registered
///    and defines `__cranelisp_got_{m}` literal-pool entries for every module.
/// 3. Calls `cranelisp_backend::compile_to_module` — the sole backend entry
///    point. No env, no mode discriminator.
/// 4. Finalizes the JIT inside `compile_to_module` (via the `CodeFinalizer`
///    trait). `compile_to_module` writes `code: Some(_)` onto each
///    `ModuleEntry::Def`. This function mirrors the finalised pointer into
///    the GOT slot and retains the `Arc<Jit>` on `SharedState.kept_jits`.
/// 5. Records each installed target's `FunctionArtifacts` through the one
///    code-facts writer (`design/int/int.md` §4.3.1).
/// 6. Notifies the scheduler per compiled symbol.
///
/// The JIT is wrapped in `Arc<Jit>` so a single compile call producing N
/// functions can store N `Code` entries sharing one JIT (see
/// `src/session_v4.rs` `Code` doc — /arch Phase 3a §3).
/// Compile an explicit list of already-registered symbols through the unified
/// `compile_to_module` entry point.
///
/// This is the shared core of `inline_jit_codegen_for_module`: it takes a
/// pre-computed `names` batch (each name must already live on the module's
/// symbol table with `ast: Some(_)` and `got_slot: Some(_)` — Wave 0
/// invariant) and performs steps 2–7 of the compile flow. It does NOT notify
/// the scheduler — the caller is responsible for that.
///
/// Used by:
/// - `inline_jit_codegen_for_module` (primary caller, derives `names` via
///   `derive_codegen_batch`, notifies after)
/// - Macro clause compilation (`compile_macro_clause_with_state`,
///   `compile_macro_clause_inline`) — passes a single-element `names` for the
///   synthesised clause. Macro-clause callers
///   notify the scheduler themselves in their outer loop.
#[cfg(test)]
pub fn inline_jit_codegen_for_names(
    module: &ModuleFullPath,
    targets: &[CallableTarget],
    tc_modules: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    introspection: Option<
        &dashmap::DashMap<cranelisp_types::FQSymbol, crate::session_v4::Introspection>,
    >,
    shared_state: Option<&crate::session_v4::SharedState>,
) -> Result<(), CranelispError> {
    if targets.is_empty() {
        return Ok(());
    }
    // The unified `Jit::new(symbol_tables)` derives the entire JIT symbol set —
    // intrinsics (incl. trace + the 2 parked test intrinsics are folded in
    // below), per-module GOT data symbols, platform-effect jit-names — so int
    // assembles nothing by hand; `shared_state` is threaded for future use by
    // this seam but not read here.
    let _ = shared_state;

    // 3. Build the JIT — the whole symbol set derives from `symbol_tables`
    //    (BC §3 / D41). The host-promised `discover-tests` extern
    //    (`DefKind::PrimitiveExtern`) is registered via `Jit::define_symbol`
    //    inside `build_session_jit`. (FIXME 0271)
    let mut jit = build_session_jit(tc_modules)?;

    // 4. Unified codegen entry — S75 5-arg shape (BC §3 invariant 3).
    //    `compile_to_module` writes the GOT slot internally for each compiled
    //    name (D41 #2) and finalises definitions via the `CodeFinalizer`
    //    trait. It returns each target's own `FunctionArtifacts`.
    // FIXME 0325: capture the CLIF-IR text only when introspection is live.
    // The presence of the introspection map IS the mode discriminator (REPL /
    // trace → Some; `--run`/`--link` batch → None — pipeline-v4 §1, Decision
    // 38). In batch the rendered CLIF would be dropped unread, so backend skips
    // the `func.display()` allocation entirely.
    let capture_clif = introspection.is_some();
    // A trace form in a fixture covers the fixture's own module.
    let covered = std::collections::BTreeSet::from([module.clone()]);
    let codegen_targets: Vec<_> = targets
        .iter()
        .map(|target| cranelisp_backend::CodegenTarget::new(target, &covered))
        .collect();
    let result = cranelisp_backend::compile_to_module(
        module.clone(),
        &codegen_targets,
        tc_modules,
        jit.jit_module(),
        capture_clif,
    )?;

    // 5. Decision 41 #1 / Decision 31 Scenario 2: int composes `Code::Jit`
    //    from its owned `Arc<Jit>` (backend only borrows `&mut M`, never owns
    //    the Arc). The per-entry `Arc::clone` is the lifetime root: when a
    //    REPL redefinition replaces an entry, the prior `Code::Jit` clone
    //    drops; when the last clone in the tables drops, `Jit::drop` reclaims
    //    the mmap'd pages.
    #[allow(clippy::arc_with_non_send_sync)]
    let jit_arc = std::sync::Arc::new(jit);

    // 6. For each compiled name: write `Code::Jit(Arc<Jit>)` onto the entry.
    //    The GOT slot is already populated by `compile_to_module` (backend's
    //    own write); int's only job is lifecycle-owner installation +
    //    redefinition observability.
    let mut installed = Vec::with_capacity(targets.len());
    for target in targets {
        let prior_ptr: Option<*const u8> = read_got_addr(tc_modules, module, target);

        let Some(mut st) = tc_modules.get_mut(module) else {
            return Err(CranelispError::ModuleError {
                message: format!(
                    "fresh-build codegen invariant violation: symbol table \
                     for module '{module}' disappeared during codegen while \
                     writing Code::Jit for '{target:?}'."
                ),
                location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
            });
        };
        let Some(slot) = st.callable_target(target).and_then(|arm| match &arm.life {
            Life::Concrete { slot, .. } => Some(slot.index()),
            _ => None,
        }) else {
            // Not every name in the batch is a Def on this module (e.g. an
            // Import alias); backend handles its own resolution. Skip
            // lifecycle installation for non-local names.
            continue;
        };
        st.publish_compiled_owner(
            target,
            crate::code::Code::jit(std::sync::Arc::clone(&jit_arc)),
        )
        .map_err(|rejection| {
            let (reason, _owner) = rejection.into_parts();
            CranelispError::ModuleError {
                message: reason.to_string(),
                location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
            }
        })?;
        installed.push(crate::code_facts::BodyMovement::in_place(target));
        if let Some(prior) = prior_ptr {
            let new_ptr = st.got.load_slot(slot);
            drop(st);
            if let Some(owner) = callable_target_owner(target) {
                crate::got_trace::emit_redefinition(module, &owner.symbol, slot, new_ptr, prior);
            }
        }
    }

    // 7. Record each installed target's own piece (REPL-only).
    crate::code_facts::record_installed_code(introspection, installed, result.functions);

    Ok(())
}

fn compile_and_publish_prepared(
    processed: &mut crate::cluster::ProcessedCluster,
    shared: &crate::session_v4::SharedState,
    capture_clif: bool,
) -> Result<(), CranelispError> {
    compile_and_publish_prepared_with(
        processed,
        shared,
        capture_clif,
        |prepared, jit, capture_clif| {
            cranelisp_backend::compile_to_module(
                prepared.module.clone(),
                &prepared.batch.codegen_targets(),
                &prepared.tables,
                jit.jit_module(),
                capture_clif,
            )
            .map_err(Into::into)
        },
    )
}

/// Publish the cluster's prepared generation, then install its staged
/// authored-form records. A cluster with nothing to compile publishes too; an
/// `Err` exit installs no record (`design/int/session-persistence.md` §2.4.1).
fn compile_and_publish_prepared_with<Compile>(
    processed: &mut crate::cluster::ProcessedCluster,
    shared: &crate::session_v4::SharedState,
    capture_clif: bool,
    compile: Compile,
) -> Result<(), CranelispError>
where
    Compile: FnOnce(
        &PreparedCommit,
        &mut cranelisp_backend::jit::Jit,
        bool,
    ) -> Result<cranelisp_backend::CompilationArtifacts, CranelispError>,
{
    publish_prepared_generation_with(processed, shared, capture_clif, compile)?;
    processed.install_published_records(shared.introspection.as_ref());
    Ok(())
}

/// Publish the cluster's prepared generation (`design/int/s125-binary-clean.md`
/// §6.3). The target module's write guard is held from the slot snapshot
/// until the canonical slab returns to the live table; steps 1 to 3 run under
/// it and step 4 after it is released.
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
fn publish_prepared_generation_with<Compile>(
    processed: &mut crate::cluster::ProcessedCluster,
    shared: &crate::session_v4::SharedState,
    capture_clif: bool,
    compile: Compile,
) -> Result<(), CranelispError>
where
    Compile: FnOnce(
        &PreparedCommit,
        &mut cranelisp_backend::jit::Jit,
        bool,
    ) -> Result<cranelisp_backend::CompilationArtifacts, CranelispError>,
{
    let Some(prepared) = processed.prepared.take() else {
        return Ok(());
    };
    let mut prepared = *prepared;
    // Taken before the target's write guard, so every exit below that drops
    // it unpublished does so with no guard held; the guarded exits release
    // the guard and discard explicitly (row SH-1).
    let shells = std::mem::replace(&mut prepared.shells, impl_shells::ImplShells::none());
    refuse_unstaged_codegen_targets(&prepared.staging, prepared.batch.targets())?;

    // Construct the JIT from the live tables before taking the target write
    // guard. Its GOT data symbols therefore name the canonical session slabs,
    // including dependency-module slabs. The target slab itself is moved into
    // the prepared target table below without changing its base address.
    let jit = if prepared.batch.targets().is_empty() {
        None
    } else {
        Some(build_session_jit(&shared.symbol_tables)?)
    };

    // The publication's bracket (`design/int/int.md` §7.7, step 2): its
    // generation opens before the write guard and closes after it is
    // released, so no object pass is claimed against a table mid-change. A
    // publication that ends unpublished leaves the table as it found it, and
    // restores the bracket it found.
    let open = shared.scheduler.open_object_generation(&prepared.module);
    #[cfg(test)]
    crate::session_v4::nice_worker::hooks::reach(
        &crate::session_v4::nice_worker::hooks::PUBLICATION_OPENED,
        &prepared.module,
    );
    let published = publish_under_guard(
        processed,
        shared,
        &open,
        prepared,
        shells,
        jit,
        capture_clif,
        compile,
    );
    if published.is_ok() {
        open.close(&shared.scheduler);
    } else {
        open.restore(&shared.scheduler);
    }
    published
}

/// Steps 1 to 4 of [`publish_prepared_generation_with`], from the target's
/// write guard on.
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
#[allow(clippy::too_many_arguments)] // the prepared generation's parts, by value
fn publish_under_guard<Compile>(
    processed: &mut crate::cluster::ProcessedCluster,
    shared: &crate::session_v4::SharedState,
    open: &crate::scheduler::OpenGeneration,
    prepared: PreparedCommit,
    shells: impl_shells::ImplShells,
    jit: Option<cranelisp_backend::jit::Jit>,
    capture_clif: bool,
    compile: Compile,
) -> Result<(), CranelispError>
where
    Compile: FnOnce(
        &PreparedCommit,
        &mut cranelisp_backend::jit::Jit,
        bool,
    ) -> Result<cranelisp_backend::CompilationArtifacts, CranelispError>,
{
    debug_assert_eq!(open.module(), &prepared.module);
    let Some(mut live) = shared.symbol_tables.get_mut(open.module()) else {
        return Err(CranelispError::ModuleError {
            message: format!(
                "prepared module '{}' disappeared before publication",
                prepared.module
            ),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        });
    };
    // A stale pass publishes nothing (`design/int/int.md` §7.1, rule 4):
    // checked under the target's write guard.
    if let Some(error) = superseded_registration(shared, open.module(), prepared.registration) {
        return discard_unpublished(live, shells, error);
    }
    // Only the current registration's publication mutates, so the assert
    // follows the rejection: a stale arrival after a fresh publication closed
    // the generation is refused, not asserted.
    debug_assert!(
        shared.scheduler.holds(open),
        "a publication under a closed generation"
    );
    let snapshots = match snapshot_prepared_slots(&prepared, &live) {
        Ok(snapshots) => snapshots,
        Err(error) => return discard_unpublished(live, shells, error),
    };
    let compiled = match compile_under_swapped_slab(
        &prepared,
        &mut live,
        &snapshots,
        jit,
        capture_clif,
        compile,
    ) {
        Ok(compiled) => compiled,
        Err(error) => return discard_unpublished(live, shells, error),
    };
    let PreparedCommit {
        module,
        staging,
        decisions,
        tables,
        batch,
        unresolved_dispatch,
        shells: _,
        registration: _,
    } = prepared;
    let slot_words = match publish_and_retain(
        shared,
        &mut live,
        PublicationInputs {
            module: &module,
            staging,
            decisions: &decisions,
            tables: &tables,
        },
        &snapshots,
        compiled.as_ref(),
    ) {
        Ok(slot_words) => slot_words,
        Err(error) => return discard_unpublished(live, shells, error),
    };
    drop(live);
    shells.commit();

    #[cfg(test)]
    let published_module = module.clone();
    record_publication(
        shared,
        processed,
        PublishedGeneration {
            module,
            tables,
            batch,
            unresolved_dispatch,
            compiled,
            slot_words,
        },
    );
    #[cfg(test)]
    crate::session_v4::nice_worker::hooks::reach(
        &crate::session_v4::nice_worker::hooks::PUBLICATION_OPEN,
        &published_module,
    );
    Ok(())
}

/// End a generation that did not publish: release the target's write guard,
/// then roll its impl shells back (row SH-1). The publication error leads.
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
/// The error a stale pass's publication ends with, if `registration` is not
/// `module`'s current one: a re-registration either precedes the check,
/// made under the target's write guard, or follows the whole publication.
/// The pass's failure report is stale too, so the scheduler discards it.
fn superseded_registration(
    shared: &crate::session_v4::SharedState,
    module: &ModuleFullPath,
    registration: Option<crate::scheduler::Registration>,
) -> Option<CranelispError> {
    let registration = registration?;
    if shared
        .scheduler
        .is_current_registration(module, registration)
    {
        return None;
    }
    Some(CranelispError::ModuleError {
        message: format!(
            "module '{module}' was re-registered while this pass ran; \
             its prepared generation is not published"
        ),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    })
}

fn discard_unpublished(
    live: dashmap::mapref::one::RefMut<'_, ModuleFullPath, crate::code::SessionSymbolTable>,
    shells: impl_shells::ImplShells,
    error: CranelispError,
) -> Result<(), CranelispError> {
    drop(live);
    drop(shells);
    Err(error)
}

/// Step 1's snapshots: the compensation set for a failed or refused
/// publication, and each staged target's prior slot word for GOT tracing.
struct PreparedSlotSnapshots {
    /// Each batch target's concrete body slot and its current GOT word.
    got: Vec<(CallableTarget, usize, usize)>,
    /// Each staged target's slot and the word it held before publication.
    prior: std::collections::HashMap<CallableTarget, (usize, *const u8)>,
}

/// Step 1: snapshot the slots. Every backend member is resolved to its final
/// prepared slot before codegen, and that cell is read from the canonical
/// slab: a reused cell carries the old pointer, a fresh one is null. Every
/// batch target must be a concrete body.
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
fn snapshot_prepared_slots(
    prepared: &PreparedCommit,
    live: &crate::code::SessionSymbolTable,
) -> Result<PreparedSlotSnapshots, CranelispError> {
    let table = prepared
        .tables
        .get(&prepared.module)
        .ok_or_else(|| prepared_module_disappeared(&prepared.module))?;
    let mut got = Vec::new();
    for target in prepared.batch.targets() {
        let Some(arm) = table.callable_target(target) else {
            return Err(CranelispError::ModuleError {
                message: format!("prepared target '{target:?}' is missing or not executable"),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            });
        };
        let Life::Concrete {
            slot,
            realization: Realization::Body { .. },
            ..
        } = &arm.life
        else {
            return Err(CranelispError::ModuleError {
                message: format!("prepared target '{target:?}' has no concrete body slot"),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            });
        };
        got.push((
            target.clone(),
            slot.index(),
            live.got.load_slot(slot.index()) as usize,
        ));
    }
    drop(table);

    let prior = prepared
        .staging
        .codegen_targets()
        .filter_map(|(target, arm)| {
            let slot = match &arm.life {
                Life::Concrete { slot, .. } => slot.index(),
                _ => return None,
            };
            let ptr = got
                .iter()
                .find(|(snapshot_target, snapshot_slot, _)| {
                    snapshot_target == &target && *snapshot_slot == slot
                })
                .map(|(_, _, ptr)| *ptr as *const u8)
                .unwrap_or_else(|| live.got.load_slot(slot));
            Some((target, (slot, ptr)))
        })
        .collect();
    Ok(PreparedSlotSnapshots { got, prior })
}

/// Step 2: compile under the swapped slab. The canonical slab moves into the
/// prepared table and `compile` runs on `jit`; a compile failure restores
/// every snapshotted slot and returns the slab before it returns. `None` is
/// an empty batch.
///
/// Backend patches the canonical slab only after it has finalized the
/// complete batch, while the caller's write guard prevents a macro reader
/// from pairing the old binding and owner with a new reused-slot pointer.
/// Moving the slab preserves its base address, so code emitted by `jit`
/// continues to name the same cells after it moves back into `live`.
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
fn compile_under_swapped_slab<Compile>(
    prepared: &PreparedCommit,
    live: &mut crate::code::SessionSymbolTable,
    snapshots: &PreparedSlotSnapshots,
    jit: Option<cranelisp_backend::jit::Jit>,
    capture_clif: bool,
    compile: Compile,
) -> Result<Option<PreparedCompilation>, CranelispError>
where
    Compile: FnOnce(
        &PreparedCommit,
        &mut cranelisp_backend::jit::Jit,
        bool,
    ) -> Result<cranelisp_backend::CompilationArtifacts, CranelispError>,
{
    let Some(mut jit) = jit else {
        return Ok(None);
    };
    {
        let mut table = prepared
            .tables
            .get_mut(&prepared.module)
            .ok_or_else(|| prepared_module_disappeared(&prepared.module))?;
        std::mem::swap(&mut live.got, &mut table.got);
    }
    let artifacts = match compile(prepared, &mut jit, capture_clif) {
        Ok(artifacts) => artifacts,
        Err(error) => {
            restore_prepared_got(&prepared.module, &prepared.tables, live, &snapshots.got)?;
            return Err(error);
        }
    };
    #[allow(clippy::arc_with_non_send_sync)]
    let jit = std::sync::Arc::new(jit);
    Ok(Some(PreparedCompilation {
        jit,
        functions: artifacts.functions,
        drop_glues: artifacts.drop_glues,
    }))
}

/// What step 3 consumes from the prepared commit.
struct PublicationInputs<'p> {
    module: &'p ModuleFullPath,
    staging: crate::code::SessionSymbolTable,
    decisions: &'p [StagedPublicationDecision],
    tables: &'p dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
}

/// One published body's slot words, read under the write guard for GOT
/// tracing after it is released.
struct PublishedSlotWords {
    symbol: Symbol,
    /// The targets this body movement displaced and installed.
    movement: crate::code_facts::BodyMovement,
    /// The slot and word the body's prior target held before publication.
    prior: Option<(usize, *const u8)>,
    /// The slot the body published to and the word it holds now.
    published: Option<(usize, *const u8)>,
}

/// Step 3: publish and retain. On refusal the compiled owners are retained
/// and the slots restored; on success every displaced owner enters the
/// retention pool. Either way the canonical slab is back in the live table
/// before the caller releases the guard, and no displaced owner is dropped.
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
fn publish_and_retain(
    shared: &crate::session_v4::SharedState,
    live: &mut crate::code::SessionSymbolTable,
    inputs: PublicationInputs<'_>,
    snapshots: &PreparedSlotSnapshots,
    compiled: Option<&PreparedCompilation>,
) -> Result<Vec<PublishedSlotWords>, CranelispError> {
    let PublicationInputs {
        module,
        staging,
        decisions,
        tables,
    } = inputs;
    let compiled_owners = compiled
        .map(|compiled| {
            staging
                .codegen_targets()
                .map(|(target, _)| {
                    (
                        target,
                        crate::code::Code::jit(std::sync::Arc::clone(&compiled.jit)),
                    )
                })
                .collect()
        })
        .unwrap_or_default();

    let mut records = match live.publish_compiled_staged(staging, decisions, compiled_owners) {
        Ok(records) => records,
        Err(rejection) => {
            let (reason, owners) = rejection.into_parts();
            retain_and_restore_rejected_compilation(
                shared,
                module,
                owners,
                &snapshots.got,
                &tables
                    .get(module)
                    .ok_or_else(|| prepared_module_disappeared(module))?
                    .got,
            );
            if compiled.is_some() {
                restore_prepared_got(module, tables, live, &[])?;
            }
            return Err(match reason {
                cranelisp_types::LifecycleError::SlotMint(
                    cranelisp_types::SlotMintError::Exhausted(exhausted),
                ) => module_capacity_error(exhausted),
                reason => CranelispError::ModuleError {
                    message: format!("compiled publication refused: {reason}"),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                },
            });
        }
    };
    let mut retained = shared
        .retained_code
        .lock()
        .unwrap_or_else(|error| error.into_inner());
    for record in &mut records {
        for body in &mut record.bodies {
            if let Some(owner) = body.displaced_owner.take() {
                retained.push(crate::redefine::RetainedCode::frozen(
                    module,
                    &record.symbol,
                    body.prior_slot.map(|slot| slot.index()),
                    owner,
                ));
            }
        }
    }
    drop(retained);
    if compiled.is_some() {
        // The canonical slab returns to the now-published live table before the
        // write guard is released. The prepared table receives the temporary
        // empty slab and can be dropped without invalidating emitted GOT bases.
        restore_prepared_got(module, tables, live, &[])?;
    }
    Ok(records
        .iter()
        .flat_map(|record| {
            record.bodies.iter().map(|body| PublishedSlotWords {
                symbol: record.symbol.clone(),
                movement: crate::code_facts::BodyMovement {
                    displaced: body.prior_target.clone(),
                    installed: body.published_target.clone(),
                },
                prior: body
                    .prior_target
                    .as_ref()
                    .and_then(|target| snapshots.prior.get(target))
                    .copied(),
                published: body
                    .published_slot
                    .map(|slot| (slot.index(), live.got.load_slot(slot.index()))),
            })
        })
        .collect())
}

/// What step 4 records, handed on once the write guard is released.
struct PublishedGeneration {
    module: ModuleFullPath,
    tables: dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    batch: CoveredBatch,
    unresolved_dispatch: Vec<cranelisp_typecheck::UnresolvedDispatchSite>,
    compiled: Option<PreparedCompilation>,
    slot_words: Vec<PublishedSlotWords>,
}

/// Step 4: record what was published, after the write guard is released:
/// GOT trace events, the fresh-JIT drop-glue rows, each owner's compiled
/// pieces (`design/int/int.md` §4.3.1),
/// unresolved dispatch, the owed trace targets (§6.2 item 2) and the
/// codegen notification.
fn record_publication(
    shared: &crate::session_v4::SharedState,
    processed: &mut crate::cluster::ProcessedCluster,
    generation: PublishedGeneration,
) {
    let PublishedGeneration {
        module,
        tables,
        batch,
        unresolved_dispatch,
        compiled,
        slot_words,
    } = generation;
    trace_published_slots(&module, &slot_words);
    let movements = slot_words.into_iter().map(|words| words.movement).collect();
    let names: std::collections::BTreeSet<Symbol> = batch
        .targets()
        .iter()
        .filter_map(callable_target_owner)
        .map(|owner| owner.symbol.clone())
        .collect();
    let functions = compiled
        .map(|compiled| record_drop_glues(shared, &module, compiled))
        .unwrap_or_default();
    crate::code_facts::record_installed_code(shared.introspection.as_ref(), movements, functions);
    shared
        .typecheck_products
        .entry(module.clone())
        .or_insert_with(|| crate::session_v4::TypecheckProduct {
            file_path: None,
            source_text: None,
            unresolved_dispatch: Vec::new(),
        })
        .unresolved_dispatch = unresolved_dispatch;
    // The batch and the prepared tables are unchanged by publication, so the
    // owed targets read here are those the batch published.
    let owed = crate::trace_recompile::owed_targets(&module, &batch, &tables);
    shared
        .owed_trace_recompiles
        .settle(&module, batch.targets(), owed);
    processed.pending_codegen_notification = Some((module, names.into_iter().collect()));
}

fn trace_published_slots(module: &ModuleFullPath, slot_words: &[PublishedSlotWords]) {
    for PublishedSlotWords {
        symbol,
        prior,
        published,
        ..
    } in slot_words
    {
        let (prior, published) = (*prior, *published);
        if let (Some((old_slot, _)), Some((new_slot, _))) = (prior, published)
            && old_slot != new_slot
        {
            crate::got_trace::emit_slot_freeze(module, symbol, old_slot, new_slot);
        }
        if let (Some((old_slot, prior_ptr)), Some((_, new_ptr))) = (prior, published)
            && !prior_ptr.is_null()
        {
            crate::got_trace::emit_redefinition(module, symbol, old_slot, new_ptr, prior_ptr);
        }
    }
}

/// Insert one `{artifact, owner}` drop-glue row per type, returning the
/// compile's per-target artifacts.
fn record_drop_glues(
    shared: &crate::session_v4::SharedState,
    module: &ModuleFullPath,
    compiled: PreparedCompilation,
) -> std::collections::HashMap<CallableTarget, cranelisp_backend::FunctionArtifacts> {
    let owner = crate::code::Code::jit(std::sync::Arc::clone(&compiled.jit));
    for (ty, artifact) in compiled.drop_glues {
        shared.fresh_jit_drop_glues.insert(
            (module.clone(), ty),
            FreshJitDropGlue {
                artifact,
                owner: owner.clone(),
            },
        );
    }
    compiled.functions
}

fn prepared_module_disappeared(module: &ModuleFullPath) -> CranelispError {
    CranelispError::ModuleError {
        message: format!("prepared module '{module}' disappeared"),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    }
}

/// Write each of `snapshots`' words into `module`'s slab in `tables`, then
/// swap that slab back into `live`: the canonical slab returns, and `tables`
/// keeps the empty one it lent.
pub(crate) fn restore_prepared_got(
    module: &ModuleFullPath,
    tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    live: &mut crate::code::SessionSymbolTable,
    snapshots: &[(CallableTarget, usize, usize)],
) -> Result<(), CranelispError> {
    let mut table = tables
        .get_mut(module)
        .ok_or_else(|| CranelispError::ModuleError {
            message: format!("prepared module '{module}' disappeared"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;
    for (_, slot, ptr) in snapshots {
        table.got.store_slot(*slot, *ptr as *const u8);
    }
    std::mem::swap(&mut live.got, &mut table.got);
    Ok(())
}

fn retain_and_restore_rejected_compilation(
    shared: &crate::session_v4::SharedState,
    module: &ModuleFullPath,
    owners: std::collections::HashMap<CallableTarget, crate::code::Code>,
    snapshots: &[(CallableTarget, usize, usize)],
    got: &cranelisp_types::GotTable,
) {
    // The recovered owner map stays in this frame while every cell is restored;
    // only after no canonical cell can name the rejected code do the owners
    // move into session retention.
    for (_, slot, ptr) in snapshots {
        got.store_slot(*slot, *ptr as *const u8);
    }
    let mut retained = shared
        .retained_code
        .lock()
        .unwrap_or_else(|error| error.into_inner());
    for (target, owner) in owners {
        let slot = snapshots
            .iter()
            .find(|(snapshot_target, _, _)| snapshot_target == &target)
            .map(|(_, slot, _)| *slot);
        let name = callable_target_owner(&target)
            .map(|owner| owner.symbol.clone())
            .unwrap_or_else(|| Symbol::from("<unknown-callable-target>"));
        retained.push(crate::redefine::RetainedCode::frozen(
            module, &name, slot, owner,
        ));
    }
}

/// Publish the cluster's prepared generation, stamped with the
/// `registration` of the pool pass that prepared it (`None` outside a pool
/// pass), without the scheduler's readiness report.
pub(crate) fn compile_and_publish_processed_without_notify(
    processed: &mut crate::cluster::ProcessedCluster,
    shared: &crate::session_v4::SharedState,
    registration: Option<crate::scheduler::Registration>,
) -> Result<(), CranelispError> {
    // Traits §7.0.9, design/int/s130-src-defects.md §43: an evaluated call
    // whose value finalize left undecided is the §3.11 ambiguity, refused at
    // the call. Every compile of a processed cluster enters here, so an
    // undecided wrapper is never compiled.
    if let Some(span) = processed.undecided_value {
        return Err(CranelispError::TypeError {
            message: "ambiguous type; add a `:Type` annotation to pin the type of this \
                      expression (spec §3.11)"
                .to_string(),
            location: ErrorLocation::from_span(span),
        });
    }
    if let Some(prepared) = processed.prepared.as_mut() {
        prepared.registration = registration;
    }
    compile_and_publish_prepared(processed, shared, shared.introspection.is_some())
}

pub(crate) fn compile_and_publish_processed(
    processed: &mut crate::cluster::ProcessedCluster,
    shared: &crate::session_v4::SharedState,
) -> Result<(), CranelispError> {
    compile_and_publish_processed_without_notify(processed, shared, None)?;
    notify_processed_codegen(processed, shared);
    Ok(())
}

pub(crate) fn notify_processed_codegen(
    processed: &mut crate::cluster::ProcessedCluster,
    shared: &crate::session_v4::SharedState,
) {
    if let Some((module, names)) = processed.pending_codegen_notification.take() {
        for name in &names {
            shared
                .scheduler
                .notify_inmem_codegen_complete(&module, name);
        }
    }
}

/// Publish a source module's complete scheduler readiness: in-memory
/// completion and `TypecheckDone` in one scheduler transition
/// (`design/int/int.md` §6.1.2).
fn notify_processed_ready(
    processed: &mut crate::cluster::ProcessedCluster,
    shared: &crate::session_v4::SharedState,
    module: &ModuleFullPath,
    registration: crate::scheduler::Registration,
) {
    let names = processed
        .pending_codegen_notification
        .take()
        .map(|(_, names)| names)
        .unwrap_or_default();
    shared
        .scheduler
        .notify_source_pass_ready_as(Some(registration), module, &names);
}

/// The ABI names of the `DefKind::PrimitiveExtern` symbols whose bodies are
/// **host-promised only in a live session** — int hands them to the JIT via
/// `Jit::define_symbol` (below), so they resolve in REPL / `--run` but have NO
/// AOT symbol under `--link` (the standalone executable has no live session to
/// scan). This is the single source of truth shared by two sites:
///
///   1. `dev_session_extern_body` — supplies each one's body to
///      `host_extern_addresses`, which promises it to the live-session JIT and
///      to the cache-restore `Linker`.
///   2. `crate::exe::refuse_dev_session_externs` — refuses a `--run`, `--link`
///      or `--test` program that references any of them (REPL §16.6).
///
/// The list is the structural discriminator the friendly-rejection gate keys on
/// (test-discovery.md §4.5): a `PrimitiveExtern` named here is dev-session-only;
/// other `PrimitiveExtern`s (`bind`, the intrinsic-type
/// accessors) resolve in `--link` from binary-exported / intrinsics-catalog
/// symbols and are NOT rejected. Prefer extending this list over a name match
/// elsewhere so any future REPL-only extern inherits both the promise and the
/// rejection from one edit.
pub(crate) const DEV_SESSION_ONLY_EXTERNS: &[&str] = &["discover-tests"];

/// True when `name` is an internal compiler artifact that MUST NOT appear in a
/// user-facing symbol listing NOR in the persisted backing source — a
/// `$`-mangled overload/mono/specialisation name (these ride the `.meta`/`.o`
/// compiled-state channel, never source), the synthetic top-level-expression
/// wrapper (`cranelisp_types::EXPRESSION_WRAPPER`), or a macro clause's name
/// (`cranelisp_types::is_macro_clause_name`), none of which a program can write
/// as a name. Shared by the `/search` index,
/// `/list`, `/exports`, the agent harvest, and `save::generate_definitions`
/// (FIXME 0549) so the exclusion is uniform (one predicate, not four drifting
/// copies).
pub(crate) fn is_internal_listing_name(name: &str) -> bool {
    name.contains('$')
        || name == cranelisp_types::EXPRESSION_WRAPPER
        || cranelisp_types::is_macro_clause_name(name)
}

/// Classify generated callable rows using lifecycle provenance as well as the
/// legacy private spelling. Canonical instance keys no longer contain `$`, but
/// a concrete `minted_from` backlink still distinguishes them from authored
/// declarations without parsing their readable key.
pub(crate) fn is_internal_listing_entry<C: cranelisp_types::CodeStore>(
    name: &str,
    entry: &Binding<C>,
) -> bool {
    is_internal_listing_name(name)
        || entry.callable().is_some_and(|callable| {
            matches!(
                callable.arm.life,
                Life::Concrete {
                    minted_from: Some(_),
                    ..
                }
            )
        })
}

/// The single user-facing category of a symbol-table entry — the ONE
/// `ModuleEntry`/`DefKind` → category mapping shared by every int
/// listing/introspection surface (`/list`, `/exports`,
/// `list_user_definitions`). Returns `None` for entries
/// that are never surfaced as a user definition (`Import`, `Ambiguous`,
/// `TraitImpl`).
///
/// Before FIXME 0440 each of those four sites transcribed this match
/// independently; a new `DefKind` variant or a "should constructors appear
/// in listing X" change was an N-site drift waiting to happen — the same
/// shape that produced the S91 `(expression)` filter bug, one level up from the
/// `is_internal_listing_name` filter (Principle 7, single source of truth).
/// The callers keep ONLY their presentation concerns: `/list` drops the
/// `Constructor` category, `/exports` folds it into `Type`, and
/// `list_user_definitions` skips `SpecialForm`.
pub(crate) fn classify_listing_entry(
    entry: &Binding<crate::code::Code>,
) -> Option<crate::session_v4::SymbolCategory> {
    use crate::session_v4::SymbolCategory;
    Some(match &entry.declaration {
        Decl::Macro(_) => SymbolCategory::Macro,
        Decl::Overloaded(_) => SymbolCategory::Fn,
        Decl::Callable(callable) => match callable.origin {
            CallableOrigin::Ctor { .. } => SymbolCategory::Constructor,
            _ => SymbolCategory::Fn,
        },
        Decl::Type(_) => SymbolCategory::Type,
        Decl::Trait(_) => SymbolCategory::Trait,
        Decl::SpecialForm(_) => SymbolCategory::SpecialForm,
        Decl::TraitMethod(_) | Decl::ImplShell(_) => return None,
    })
}

/// Build the session JIT from the symbol tables (the unified `Jit::new`
/// boundary, BC §3), then promise it every host-promised extern through
/// `host_extern_addresses`, the resolver the cache-restore `Linker` shares.
///
/// `Jit::new` registers the full intrinsics catalog (incl. trace) + per-module
/// GOT data symbols + platform-effect jit-names. A host-promised extern's body
/// lives outside the backend's view: `discover-tests` reads the live typed
/// session state (`cranelisp-intrinsics` cannot name `Code`, Principle 18), and
/// `sconcat`/`quote-sexp` are host-binary exports. int promises each via the
/// additive `Jit::define_symbol` escape hatch (test-discovery.md §6).
pub(crate) fn build_session_jit(
    tc_modules: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
) -> Result<cranelisp_backend::jit::Jit, CranelispError> {
    let jit = cranelisp_backend::jit::Jit::new(tc_modules)?;
    for (name, address) in host_extern_addresses(tc_modules) {
        jit.define_symbol(name.as_ref(), address);
    }
    Ok(jit)
}

/// Read the runtime GOT address for `name` in `module`, following Import
/// chains, or `None` if no slot / address is assigned. Used to capture the
/// prior pointer for redefinition observability.
#[cfg(test)]
fn read_got_addr(
    tc_modules: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    target: &CallableTarget,
) -> Option<*const u8> {
    let st = tc_modules.get(module)?;
    let slot = st.callable_target(target).and_then(|arm| match &arm.life {
        Life::Concrete { slot, .. } => Some(slot.index()),
        _ => None,
    })?;
    let ptr = st.got.load_slot(slot);
    if ptr.is_null() { None } else { Some(ptr) }
}

/// Follow a written binding name through candidate chains to its terminal
/// callable slot. Retained for the integration-level GOT routing tests; the
/// typed compilation path above does not use written names.
#[cfg(test)]
fn lookup_got_slot(
    tc_modules: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module: &ModuleFullPath,
    name: &Symbol,
) -> Option<usize> {
    cranelisp_types::resolve_terminal_entry_and_home(tc_modules, module, name.as_ref())
        .and_then(|(binding, _)| binding.callable_got_slot())
}

// ---------------------------------------------------------------------------
// Linker-based loading for cached modules (Step 13 — cache-hit inmem codegen)
// ---------------------------------------------------------------------------

/// The address of every host-promised extern the host can supply, by ABI
/// name. This is the one resolver behind the session JIT
/// (`Jit::define_symbol`) and the cache-restore `Linker`
/// (`Linker::register_symbol`), so fresh and restored code bind each by-name
/// host extern to the same body. A dev-session-only extern takes its
/// live-session body; every other takes the host binary's exported symbol. A
/// name the host cannot supply is absent for both, so a reference to it fails
/// at finalization or relocation.
pub(crate) fn host_extern_addresses(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
) -> std::collections::BTreeMap<Symbol, *const u8> {
    let mut addresses = std::collections::BTreeMap::new();
    for table in symbol_tables.iter() {
        for (name, entry) in table.value().all_symbols() {
            if addresses.contains_key(name) {
                continue;
            }
            if let Some(address) = host_extern_address(name, entry) {
                addresses.insert(name.clone(), address);
            }
        }
    }
    addresses
}

/// The address the host supplies for `entry` when it is a host-promised
/// extern: its live-session body, else the host binary's exported symbol.
/// `None` for any other entry, or for a name the host cannot supply.
fn host_extern_address(name: &Symbol, entry: &Binding<crate::code::Code>) -> Option<*const u8> {
    let host_promised = entry.callable().is_some_and(|callable| {
        matches!(callable.origin, CallableOrigin::RustPrimitive)
            && matches!(callable.arm.life, Life::HostPromised)
    });
    if !host_promised {
        return None;
    }
    dev_session_extern_body(name.as_ref()).or_else(|| dlsym_host_symbol(name.as_ref()))
}

/// The live-session body of a `DEV_SESSION_ONLY_EXTERNS` name.
fn dev_session_extern_body(name: &str) -> Option<*const u8> {
    match name {
        "discover-tests" => Some(crate::session_v4::discover_tests_extern as *const u8),
        _ => None,
    }
}

/// Resolve a symbol exported by the host binary itself (RTLD_DEFAULT). Returns
/// `None` when the symbol is not exported. Used to register binary-exported
/// primitive externs with the cache-restore `Linker` (FIXME 0299).
pub(crate) fn dlsym_host_symbol(name: &str) -> Option<*const u8> {
    let c_name = std::ffi::CString::new(name).ok()?;
    // SAFETY: `dlsym(RTLD_DEFAULT, …)` searches the global symbol scope of the
    // running process for `name`. The returned pointer (when non-null) is the
    // address of a `'static` `extern "C"` fn statically linked into the host
    // (`cranelisp-primitives`), valid for the process lifetime.
    let ptr = unsafe { libc::dlsym(libc::RTLD_DEFAULT, c_name.as_ptr()) };
    if ptr.is_null() {
        None
    } else {
        Some(ptr as *const u8)
    }
}

/// Load a cached module's `.o` file via Linker, wiring code pointers into
/// the per-module GOT. This is the inmem codegen fast-path for cache-hit
/// modules: one mmap + relocation pass loads all symbols at once.
///
/// Returns the list of symbol names that were loaded, for scheduler notification.
fn load_cached_module_via_linker(
    module: &ModuleFullPath,
    shared_state: &crate::session_v4::SharedState,
) -> Result<Vec<Symbol>, CranelispError> {
    let cached = read_cached_artefact(module, shared_state)?;
    let linker = session_linker(&shared_state.symbol_tables)?;
    let module_got = shared_state
        .symbol_tables
        .get(module)
        .ok_or_else(|| cached_load_error(format!("no symbol table for cached module '{module}'")))?
        .got
        .clone();
    let loaded = load_and_wire_slots(module, linker, &cached, &module_got)?;
    let targets = publish_linker_owners(module, &shared_state.symbol_tables, loaded)?;
    Ok(record_restored_object(shared_state, &cached, &targets))
}

fn cached_load_error(message: String) -> CranelispError {
    CranelispError::ModuleError {
        message,
        location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
    }
}

/// Step 1: the module's cached metadata, which must record an object file.
fn read_cached_artefact(
    module: &ModuleFullPath,
    shared_state: &crate::session_v4::SharedState,
) -> Result<cranelisp_backend::cache::CachedModule, CranelispError> {
    let cache_dir = shared_state.cache.cache_dir().ok_or_else(|| {
        cached_load_error(format!(
            "no cache directory for cache-hit loading of '{module}'"
        ))
    })?;
    let cached =
        cranelisp_backend::cache::try_load_cached_module(&cache_dir, module)?.ok_or_else(|| {
            cached_load_error(format!("cache metadata missing for module '{module}'"))
        })?;
    if !cached.has_object {
        return Err(cached_load_error(format!(
            "cached .o file missing for module '{module}'"
        )));
    }
    Ok(cached)
}

/// Step 2: a `Linker` holding every symbol the session can supply to a
/// restored object, read in one walk of the tables: the intrinsics catalog,
/// the host-promised externs (the rule `host_extern_addresses` shares with the
/// session JIT), platform-effect and compiled-body slot pointers, and each
/// module's GOT data symbol. A null slot is skipped. The groups register in
/// that order, so a later group wins a shared name.
fn session_linker(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
) -> Result<cranelisp_backend::cache::linker::Linker, CranelispError> {
    let mut host_externs = std::collections::BTreeMap::new();
    let mut platform_effects = Vec::new();
    let mut compiled_bodies = Vec::new();
    let mut got_data = Vec::new();
    for table in symbol_tables.iter() {
        let st = table.value();
        got_data.push((st.got_data_symbol(), st.got.base_ptr()));
        for (name, entry) in st.all_symbols() {
            if !host_externs.contains_key(name)
                && let Some(address) = host_extern_address(name, entry)
            {
                host_externs.insert(name.clone(), address);
            }
            let Some(callable) = entry.callable() else {
                continue;
            };
            let Some(slot) = entry.callable_got_slot() else {
                continue;
            };
            let group = if matches!(callable.origin, CallableOrigin::PlatformEffect { .. }) {
                &mut platform_effects
            } else if matches!(
                callable.arm.life,
                Life::Concrete {
                    realization: Realization::Body { code: Some(_), .. },
                    ..
                }
            ) {
                &mut compiled_bodies
            } else {
                continue;
            };
            let ptr = st.got.load_slot(slot);
            if !ptr.is_null() {
                group.push((name.clone(), ptr));
            }
        }
    }

    let mut linker = cranelisp_backend::cache::linker::Linker::new()?;
    for entry in cranelisp_intrinsics::intrinsics_table() {
        linker.register_symbol(entry.name, entry.ptr);
    }
    for (name, ptr) in host_externs
        .into_iter()
        .chain(platform_effects)
        .chain(compiled_bodies)
    {
        linker.register_symbol(name.as_ref(), ptr);
    }
    for (name, ptr) in got_data {
        linker.register_symbol(name.as_ref(), ptr);
    }
    Ok(linker)
}

/// A relocated cached object: the linker that owns its mapped pages and the
/// targets whose GOT slots now point into them.
struct LoadedObject {
    linker: cranelisp_backend::cache::linker::Linker,
    targets: Vec<CallableTarget>,
}

/// Step 3: relocate the cached object and point each codegen target's GOT
/// slot at its linked address.
fn load_and_wire_slots(
    module: &ModuleFullPath,
    mut linker: cranelisp_backend::cache::linker::Linker,
    cached: &cranelisp_backend::cache::CachedModule,
    module_got: &cranelisp_types::GotTable,
) -> Result<LoadedObject, CranelispError> {
    let fn_addrs = cranelisp_backend::cache::load_cached_object(&mut linker, cached)?;
    let wanted = cached
        .symbol_table()
        .codegen_targets()
        .filter_map(|(target, arm)| match &arm.life {
            Life::Concrete { slot, .. } => Some((target, slot.index())),
            _ => None,
        })
        .collect();
    let targets = wire_slots(module, wanted, &fn_addrs, module_got)?;
    Ok(LoadedObject { linker, targets })
}

/// Store each wanted target's linked address in its slot. A target the object
/// did not define is a hard error (Decision 37), raised before any slot is
/// written, so a failed restore leaves no slot half-wired and none null.
fn wire_slots(
    module: &ModuleFullPath,
    wanted: Vec<(CallableTarget, usize)>,
    fn_addrs: &std::collections::HashMap<CallableTarget, *const u8>,
    module_got: &cranelisp_types::GotTable,
) -> Result<Vec<CallableTarget>, CranelispError> {
    let mut resolved = Vec::with_capacity(wanted.len());
    for (target, slot) in wanted {
        let Some(ptr) = fn_addrs.get(&target).copied() else {
            return Err(cached_load_error(format!(
                "cache-hit symbol resolution failed for target '{target:?}' in '{module}': \
                 `.o` linker did not define its expected emitted symbol. \
                 This indicates a cache inconsistency — the cached `.meta.json` \
                 records a callable body whose code is missing from the `.o`."
            )));
        };
        resolved.push((target, slot, ptr));
    }
    Ok(resolved
        .into_iter()
        .map(|(target, slot, ptr)| {
            module_got.store_slot(slot, ptr);
            target
        })
        .collect())
}

/// Step 4: publish one `Code::Linker` owner per loaded target, all sharing one
/// `Arc` of the linker, which is the retention root of the mapped pages
/// (`design/int/int.md` §7.4). Displaced owners drop after the loop.
fn publish_linker_owners(
    module: &ModuleFullPath,
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    loaded: LoadedObject,
) -> Result<Vec<CallableTarget>, CranelispError> {
    let linker = std::sync::Arc::new(loaded.linker);
    if let Some(mut live_table) = symbol_tables.get_mut(module) {
        let mut displaced_owners = Vec::new();
        for target in &loaded.targets {
            let owner = crate::code::Code::linker(std::sync::Arc::clone(&linker));
            match live_table.publish_compiled_owner(target, owner) {
                Ok(Some(displaced)) => displaced_owners.push(displaced),
                Ok(None) => {}
                Err(rejection) => {
                    return Err(cached_load_error(format!(
                        "cache-hit owner publication failed for '{target:?}' in '{module}': {}",
                        rejection.reason()
                    )));
                }
            }
        }
        drop(displaced_owners);
    }
    Ok(loaded.targets)
}

/// Step 5: add the restored object to the `--link` set, so a module restored
/// from cache links like a fresh one (S86 D5b), and return the loaded owners'
/// symbols.
fn record_restored_object(
    shared_state: &crate::session_v4::SharedState,
    cached: &cranelisp_backend::cache::CachedModule,
    targets: &[CallableTarget],
) -> Vec<Symbol> {
    shared_state.cache.append_o_path(cached.object_path.clone());
    targets
        .iter()
        .filter_map(callable_target_owner)
        .map(|owner| owner.symbol.clone())
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect()
}

/// Load a cache-restored module's object under the scheduler's claim
/// (`design/int/int.md` §7.1, *one load entry*) and end the claim as loaded
/// or failed. A panic drops the claim, which fails the module.
pub(crate) fn handle_cached_codegen(
    claim: CachedLoadClaim<'_>,
    shared: &crate::session_v4::SharedState,
) {
    let module = claim.module().clone();
    match load_cached_module_via_linker(&module, shared) {
        Ok(symbols) => claim.complete_loaded(&symbols),
        Err(e) => {
            claim.complete_failed(e);
            // E3 failure-edge hook (FIXME 0562): complete the `/search` burn-down
            // for a module that fails at cache-hit `.o` loading after the index
            // was armed (armed-gated no-op otherwise).
            crate::session_v4::index_worker::on_module_failed(shared, &module);
        }
    }
}

// ---------------------------------------------------------------------------
// priority_worker_loop — dispatch scheduler work items
// ---------------------------------------------------------------------------

// `ModuleSuspendState` — deleted in the S78 in-call-stack restructure. The
// per-module half-finished state (accumulator, expanded program, pass1-done
// flag) that used to be saved across a thread-hopping resume is gone: in the
// retry-from-top model the whole cluster re-runs from its packet sexps against
// now-larger live state, so there is nothing to save. All in-progress state
// lives on `process_cluster_once`'s stack frame and is dropped on a gap.

// `priority_worker_loop` — deleted Sprint 59 Workstream A §7 Step 5.
//
// This was the inline-variant worker loop used exclusively by
// `CompilerSession::compile_dep_inline` to run a session-side parallel
// orchestrator on the REPL eval thread. Its only caller is gone, so the
// function itself retires — `priority_worker_loop_shared` below is the
// single worker loop for every persistence entry point now.
//
// The header doc comment at the top of this file has been updated to
// reflect the single-worker-loop shape.

// ---------------------------------------------------------------------------
// Persistent priority worker loop (Sprint 57 Wave 4 G9)
// ---------------------------------------------------------------------------
//
// Per `design/int/persistent-workers.md` §4.2, priority workers are now
// session-persistent: spawned in `CompilerSession::new`, parked on the
// scheduler's `priority_work_available` condvar until work arrives or
// shutdown is signalled. This replaces the scoped-thread + `PriorityWorkerRefs`
// pattern of Wave 3.
//
// `module_sexps` and `suspend_states` now live on `SharedState` so that any
// worker can resume a blocked module (§5.3). `lib_dirs`, `platform_dirs`,
// and `project_root` are also on `SharedState` for direct worker access —
// the old borrowed-reference refs struct is gone.

/// Main loop for a spawned persistent priority worker thread.
///
/// Parks on `scheduler.take_priority_work_blocking()` (condvar) when no work
/// is available, and exits only when shutdown is signalled or all inmem
/// work is exhausted and no more modules could arrive. Workers process work
/// items for the full session lifetime.
///
/// Sprint 57 Wave 4 G9 per `persistent-workers.md` §4.1.
pub fn priority_worker_loop_shared(shared: &crate::session_v4::SharedState) {
    use std::panic::AssertUnwindSafe;
    loop {
        let work = shared.scheduler.take_priority_work_blocking();
        match work {
            Some(PriorityWork::Typecheck {
                module,
                continuation,
                generation_started,
                registration,
            }) => {
                // FIXME 0285 defect 2 — worker-panic→park robustness. A panic
                // inside the work handler (e.g. an unresolved-symbol panic from
                // the JIT at finalize, or any `unreachable!`) would otherwise
                // unwind this worker thread WITHOUT marking the module Failed —
                // the main thread then parks on the completion condvar forever
                // (no notification ever fires) → a hang, not an error+exit.
                // Catch the unwind, convert it to a module failure, and notify
                // so `wait_inmem_complete_blocking` returns `ModuleFailed`.
                #[cfg(test)]
                run_before_typecheck_work(&module);
                let result = std::panic::catch_unwind(AssertUnwindSafe(|| {
                    handle_typecheck_work_shared(
                        shared,
                        &module,
                        &continuation,
                        generation_started,
                        registration,
                    )
                }));
                match result {
                    Ok(Ok(())) => {}
                    Ok(Err(e)) => {
                        shared
                            .scheduler
                            .notify_module_failed_as(Some(registration), &module, e);
                        // E3 failure-edge hook (FIXME 0562): the symmetric peer of
                        // the `on_module_published` Done-arm call — a module popped
                        // in-flight and left pending by index branch (a) that then
                        // FAILS typecheck is marked skipped so the `/search`
                        // burn-down completes (armed-gated no-op otherwise).
                        crate::session_v4::index_worker::on_module_failed(shared, &module);
                    }
                    Err(panic) => {
                        let msg = panic_message(&panic);
                        shared.scheduler.notify_module_failed_as(
                            Some(registration),
                            &module,
                            CranelispError::CodegenError {
                                message: format!(
                                    "worker thread panicked while compiling module \
                                     '{module}': {msg}"
                                ),
                                location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
                            },
                        );
                        crate::session_v4::index_worker::on_module_failed(shared, &module);
                    }
                }
                // However the pass ended, its end report: a superseded pass's
                // newer version starts only now (`design/int/int.md` §7.1,
                // rule 6).
                shared.scheduler.end_pass(&module, registration);
            }
            Some(PriorityWork::JitCodegen(claim)) => {
                // Cache-hit module: load its whole object. A panic unwinds
                // through the claim, which fails the module; the guard only
                // keeps this worker alive (FIXME 0285 defect 2).
                let module = claim.module().clone();
                let result = std::panic::catch_unwind(AssertUnwindSafe(|| {
                    handle_cached_codegen(claim, shared)
                }));
                if result.is_err() {
                    // E3 failure-edge hook (FIXME 0562) — armed-gated no-op in batch.
                    crate::session_v4::index_worker::on_module_failed(shared, &module);
                }
            }
            None => break, // Shutdown or all work done.
        }
    }
    // Observability: publish this worker thread's scheduler-trace ring
    // buffer so main-thread `flush_to_stderr` can merge-sort worker
    // events into the dump (design/int/observability.md §7). No-op when
    // the filter is disabled.
    crate::observability::publish_thread_buffer();
    // GOT trace events (FIXME 0099) — same pattern; worker threads emit
    // `JitWrite` from backend's `compile_to_module` so their thread-local
    // ring buffer must be published before the worker exits.
    crate::got_trace::publish_thread_buffer();
}

// Thread-local "the panic on THIS thread is an expected, caught validator
// panic — suppress the stderr banner" flag (S90 4R Important — replaces the
// former process-global panic-hook swap).
//
// The CF.1 catch-region in `checked_check_forms` runs `check_forms` over
// uncontrolled (model-proposed) source under `catch_unwind`; a typechecker
// panic there is converted to a clean `Err`, so the default unwinder's
// "thread … panicked at …" banner MUST NOT reach the transcript (§16.2 SILENT
// contract). The PRIOR implementation swapped a no-op into the process-global
// `std::panic::set_hook` slot around the catch — but the priority/nice worker
// threads (`priority_worker_loop_shared`, `worker.rs:1483`) run concurrently and
// CAN panic into their own `catch_unwind`; during the swap window they would (a)
// hit the no-op hook instead of the startup CHAINED hook → lost trace flushes,
// and (b) race on the global hook slot. This thread-local replaces that: it is
// set only on the eval thread for the duration of the catch, and the startup
// `io_trace::install_panic_hook` chain (the int-owned hook whose `previous` is
// the default banner-printer) checks it for the current thread. A
// concurrently-panicking WORKER thread sees the flag `false` on its own thread,
// so it flushes AND prints its banner normally — no global state is mutated, no
// race, no lost worker banner/flush.
#[cfg(feature = "agent")]
thread_local! {
    pub(crate) static SUPPRESS_PANIC_BANNER: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
}

/// RAII guard: sets [`SUPPRESS_PANIC_BANNER`] true for the current thread for
/// the lifetime of the guard, restoring the prior value on drop (so the scope
/// is exception-safe — the flag clears even if the guarded body unwinds past
/// the guard, which it does not here because the panic is caught inside).
#[cfg(feature = "agent")]
struct SuppressPanicBannerGuard {
    previous: bool,
}

#[cfg(feature = "agent")]
impl SuppressPanicBannerGuard {
    fn new() -> Self {
        let previous = SUPPRESS_PANIC_BANNER.with(|c| c.replace(true));
        Self { previous }
    }
}

#[cfg(feature = "agent")]
impl Drop for SuppressPanicBannerGuard {
    fn drop(&mut self) {
        let previous = self.previous;
        SUPPRESS_PANIC_BANNER.with(|c| c.set(previous));
    }
}

/// `catch_unwind`-floored `check_forms` — the §11.3(b) / §24 (CF.1)
/// agent-robustness floor (`design/int/agent.md §24.2`). Both
/// [`validate_forms_dry_run`] (the eval-thread S89 Build validator, today) and the
/// future Pillar-3 importable-symbol indexer (§25, next sprint) call THIS instead
/// of `check_forms` directly, so there is ONE catch site, not two divergent ones.
///
/// A typechecker panic (`debug_assert!`/`unreachable!`/`panic!`) over uncontrolled
/// (model-proposed or arbitrary-library) source would otherwise unwind the calling
/// thread. This wraps the `check_forms` call in
/// `catch_unwind(AssertUnwindSafe(..))` — **exactly** the pool-worker shape at
/// [`priority_worker_loop_shared`] (`worker.rs:1483`), reusing [`panic_message`]
/// — and converts a caught unwind into a clean `Err(CheckError::TypeError)`. The
/// callers fold any `Err` into their own graceful path (the validator's
/// silent-repair re-prompt; the indexer's "could not index" note), so a panicking
/// typecheck NEVER crashes the process.
///
/// **Test-only panic-injection seam (§24.3).** When the env lever
/// `CRANELISP_AGENT_FORCE_VALIDATOR_PANIC` is set, this forces a `panic!` in place
/// of the real `check_forms` call — so CF.1 (`tests/agent.rs`) durably exercises
/// the catch independent of whether any specific form (0432 or otherwise)
/// currently panics. The seam is `#[cfg(any(test, feature = "agent"))]`-gated and
/// env-driven (it must cross the e2e subprocess boundary); env-unset ⇒ normal
/// validation. It is INERT in a production / feature-off build.
#[cfg(feature = "agent")]
fn checked_check_forms(
    parsed: Vec<cranelisp_types::ParsedEntry>,
    ctx: &mut cranelisp_typecheck::SymbolTableAccess<'_, crate::code::Code, ()>,
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &cranelisp_types::ModuleAliases,
    prelude_fallback: &cranelisp_typecheck::PreludeFallback,
) -> Result<cranelisp_typecheck::CheckResult, cranelisp_typecheck::CheckError> {
    use std::panic::AssertUnwindSafe;
    // §16.2 SILENT contract: a caught validator panic is converted to a clean
    // `Err`, so the default panic hook's stderr banner ("thread … panicked at …",
    // the backtrace note) MUST NOT reach the transcript — the user sees a graceful
    // validation outcome, never an internal-crash banner. We set a THREAD-LOCAL
    // suppression flag for the duration of the catch (RAII guard) and the startup
    // `io_trace::install_panic_hook` chain honours it for THIS thread, skipping the
    // banner while still flushing all traces. This replaces the former
    // process-global `set_hook`/`take_hook` swap, which raced with the concurrently
    // panic-capable priority/nice worker threads (`worker.rs:1483`) — they would
    // hit the no-op hook (losing their trace flushes) during the swap window (S90
    // 4R Important). The flag is thread-local, so a concurrent worker panic prints
    // and flushes normally; only this eval-thread's expected panic is silenced.
    let _suppress_guard = SuppressPanicBannerGuard::new();
    let result = std::panic::catch_unwind(AssertUnwindSafe(|| {
        // §24.3 test-only injection seam — forces the catch to fire so CF.1 is
        // not a vacuous-after-root-fix guard. OFF (env unset) ⇒ real validation;
        // gated out of production entirely.
        #[cfg(any(test, feature = "agent"))]
        if std::env::var_os("CRANELISP_AGENT_FORCE_VALIDATOR_PANIC").is_some() {
            panic!(
                "CRANELISP_AGENT_FORCE_VALIDATOR_PANIC — forced eval-thread \
                 validator panic (test-only injection seam, §24.3)"
            );
        }
        cranelisp_typecheck::check_forms(
            parsed,
            ctx,
            symbol_tables,
            module_aliases,
            prelude_fallback,
        )
    }));
    // The thread-local suppression flag is cleared by `_suppress_guard`'s Drop
    // (no global hook to restore — the chain is untouched).
    match result {
        // The inner `check_forms` ran to completion — propagate its own result.
        Ok(r) => r,
        // A panic unwound out of `check_forms` (or the injection seam). Mirror the
        // pool-worker conversion: a clean `CheckError::TypeError` carrying the
        // panic payload. The caller's discard arm folds this into its graceful
        // path; the thread (and REPL) survives.
        Err(panic) => {
            let msg = panic_message(&panic);
            Err(cranelisp_typecheck::CheckError::TypeError {
                message: format!(
                    "module/form failed to typecheck (compiler internal error): {msg}"
                ),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            })
        }
    }
}

/// Extract a human-readable message from a caught panic payload (FIXME 0285
/// defect 2). `catch_unwind` yields `Box<dyn Any>`; the common payloads are
/// `&str` (from `panic!("…")`) and `String` (from formatted panics).
pub(crate) fn panic_message(panic: &Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = panic.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = panic.downcast_ref::<String>() {
        s.clone()
    } else {
        "unknown panic (non-string payload)".to_string()
    }
}

/// Handle a Typecheck work item on a persistent priority worker (S78
/// in-call-stack restructure).
///
/// The source continuation arrives ON the work packet, not from a shared
/// `module_sexps` map. Drives the single live orchestration
/// (`cluster::process_cluster`) and:
///
/// - on `Done` — compiles and publishes the prepared cluster (which commits
///   its entries and records), then calls `notify_typecheck_done`;
/// - on `Gap` — does NOTHING further. The dependency has already been
///   registered + blocked on inside `process_cluster`; this worker returns and
///   frees back to the pool. When `dep` completes,
///   `notify_typecheck_done(dep)` → `try_unblock_locked(module)` requeues this
///   module (its sexps persist on its `ModuleState`), and a worker re-runs the
///   cluster from the top against now-larger live state. No saved suspend
///   state, no parking map.
fn handle_typecheck_work_shared(
    shared: &crate::session_v4::SharedState,
    module: &ModuleFullPath,
    continuation: &crate::scheduler::SourceContinuation,
    generation_started: bool,
    registration: crate::scheduler::Registration,
) -> Result<(), CranelispError> {
    match crate::cluster::process_cluster(
        shared,
        continuation,
        module,
        generation_started,
        registration,
    )? {
        crate::cluster::ClusterOutcome::Done {
            mut processed,
            program: _,
        } => {
            // Unified JIT codegen via compile_to_module (Sprint 56 Wave 2).
            // D1b: the introspection store is REPL-only (`None` in batch).
            // `.as_ref()` threads its existence straight to the step-7 sink
            // guard (`inline_jit_codegen_for_names`); in batch the sink is
            // `None`, so no `Introspection` record is allocated and no CLIF is
            // retained — this is the core batch-leak fix.
            compile_and_publish_processed_without_notify(
                &mut processed,
                shared,
                Some(registration),
            )?;

            // Sprint 58 Step 5b: nice workers walk
            // `symbol_tables[module].defined_symbols()` directly. The
            // `program` is consumed only by the inline JIT codegen above.
            // A dependency may invoke an imported helper immediately after the
            // TypecheckDone transition. The shared helper makes the required
            // post-publish InMemDone → TypecheckDone order one cadence.
            notify_processed_ready(&mut processed, shared, module, registration);

            // Release the cluster; its entries and records were committed by
            // the prepared publication above, so this installs nothing.
            crate::cluster::insert_cluster(shared, processed, module)?;

            // E3 publication-edge hook (`resolve-home-enumeration.md` §4): the
            // terminal typecheck transition is the signature-publication edge, so
            // a module that reaches terminal AFTER the importable index was armed
            // (late `/import`, watcher reload, or an in-flight-at-arm dep) feeds
            // its live-table public symbols into the `/search` index now. No-op
            // when the index is not armed (batch modes / pre-arm startup).
            crate::session_v4::index_worker::on_module_published(shared, module);
        }
        crate::cluster::ClusterOutcome::Gap {
            dep,
            continuation,
            generation_started,
        } => {
            // The dependency was registered + blocked on inside the cluster
            // pass; this worker frees back to the pool. The scheduler requeues
            // `module` (sexps persist on its ModuleState) when `dep` completes.
            shared.scheduler.set_source_continuation_as(
                Some(registration),
                module,
                continuation,
                generation_started,
            );
            let _ = dep;
        }
    }

    Ok(())
}

// ---------------------------------------------------------------------------
// Unit tests — priority-worker codegen path (Sprint 56 Wave 2)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests;

mod impl_shells;
pub(crate) use impl_shells::{drain_at_teardown, drain_pending_rollbacks};
#[cfg(test)]
mod impl_shell_tests;
#[cfg(test)]
mod method_instances_tests;
