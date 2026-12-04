//! The owed trace recompiles of defect 1087
//! (`design/int/s125-binary-clean.md` §6.2).
//!
//! Commit planning reads an unpublished prelude as it stands, without its
//! edges, because waiting on it could deadlock. A batch planned that way
//! whose targets hold a `trace` form compiled them against a covered set that
//! misses what the prelude reaches. Its module is owed: before compiled code
//! next runs, once the prelude has published or failed, codegen alone re-runs
//! for those targets against a fresh set, and each recompiled body replaces
//! its owner in place. The slot, binding and ABI are unchanged, no typecheck
//! runs, and nothing reaches the cache or the scheduler: objects are already
//! correct through the object pass's own wait.

use std::collections::{BTreeMap, HashMap};
use std::sync::Mutex;

use cranelisp_types::{
    CallableTarget, CranelispError, ErrorLocation, Life, ModuleFullPath, MonoDefnVariant, MonoExpr,
    Realization, Span,
};

use crate::cache::dependency_record::{Covered, CoveredBatch, UnpublishedPrelude};
use crate::session_v4::SharedState;

const PRELUDE: &str = "prelude";

/// The modules owed a trace recompile, each with its trace-bearing targets.
#[derive(Debug, Default)]
pub(crate) struct OwedTraceRecompiles {
    owed: Mutex<OwedSet>,
    /// Serializes drains, so a drain that returns has seen every entry
    /// another drain had read.
    draining: Mutex<()>,
}

#[derive(Debug, Default)]
struct OwedSet {
    modules: BTreeMap<ModuleFullPath, OwedModule>,
    /// Counts settlements, so each entry names the one that last wrote it.
    settlements: u64,
}

/// One module's owed targets, and the settlement that last wrote them.
#[derive(Debug, Clone)]
struct OwedModule {
    targets: Vec<CallableTarget>,
    settlement: u64,
}

impl OwedTraceRecompiles {
    /// Settle `published`, the targets one publication of `module` published:
    /// each is owed exactly when it is in `owed` (`design/int/s125-binary-clean.md`
    /// §6.2 item 2, settling rule). Called after the batch published, so the
    /// set never names a target that has not.
    pub(crate) fn settle(
        &self,
        module: &ModuleFullPath,
        published: &[CallableTarget],
        owed: Vec<CallableTarget>,
    ) {
        let mut set = self.owed.lock().unwrap_or_else(|e| e.into_inner());
        let Some(mut entry) = set.modules.remove(module).or_else(|| {
            (!owed.is_empty()).then_some(OwedModule {
                targets: Vec::new(),
                settlement: 0,
            })
        }) else {
            return;
        };
        entry.targets.retain(|target| !published.contains(target));
        for target in owed {
            if !entry.targets.contains(&target) {
                entry.targets.push(target);
            }
        }
        if entry.targets.is_empty() {
            return;
        }
        set.settlements += 1;
        entry.settlement = set.settlements;
        set.modules.insert(module.clone(), entry);
    }

    /// The owed entries as they stand, in drain order.
    fn snapshot(&self) -> Vec<(ModuleFullPath, OwedModule)> {
        let set = self.owed.lock().unwrap_or_else(|e| e.into_inner());
        set.modules
            .iter()
            .map(|(module, entry)| (module.clone(), entry.clone()))
            .collect()
    }

    /// Clear `module` after a drain recompiled `drained`, unless a
    /// publication has settled it since: that settlement stands.
    fn finish(&self, module: &ModuleFullPath, drained: &OwedModule) {
        let mut set = self.owed.lock().unwrap_or_else(|e| e.into_inner());
        if set
            .modules
            .get(module)
            .is_some_and(|entry| entry.settlement == drained.settlement)
        {
            set.modules.remove(module);
        }
    }

    fn is_empty(&self) -> bool {
        self.owed
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .modules
            .is_empty()
    }

    #[cfg(test)]
    pub(crate) fn owed_targets_of(&self, module: &ModuleFullPath) -> Vec<CallableTarget> {
        self.owed
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .modules
            .get(module)
            .map(|entry| entry.targets.clone())
            .unwrap_or_default()
    }

    #[cfg(test)]
    pub(crate) fn owed_modules(&self) -> Vec<ModuleFullPath> {
        self.owed
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .modules
            .keys()
            .cloned()
            .collect()
    }
}

/// The targets of `batch` that a fresh covered set could change: none unless
/// planning read an unpublished prelude, and then those whose body in
/// `tables` holds a `trace` form.
pub(crate) fn owed_targets(
    module: &ModuleFullPath,
    batch: &CoveredBatch,
    tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
) -> Vec<CallableTarget> {
    if !batch.read_an_unpublished_prelude() {
        return Vec::new();
    }
    let Some(table) = tables.get(module) else {
        return Vec::new();
    };
    batch
        .targets()
        .iter()
        .filter(|target| body_of(&table, target).is_some_and(|(_, view)| holds_trace(&view.body)))
        .cloned()
        .collect()
}

/// Whether `expr` contains a `trace` form.
pub(crate) fn holds_trace(expr: &MonoExpr) -> bool {
    match expr {
        MonoExpr::Trace { .. } => true,
        MonoExpr::IntLit { .. }
        | MonoExpr::FloatLit { .. }
        | MonoExpr::BoolLit { .. }
        | MonoExpr::StringLit { .. }
        | MonoExpr::Var { .. } => false,
        MonoExpr::Let { bindings, body, .. } | MonoExpr::ParBind { bindings, body, .. } => {
            bindings.iter().any(|(_, bound)| holds_trace(bound)) || holds_trace(body)
        }
        MonoExpr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => holds_trace(cond) || holds_trace(then_branch) || holds_trace(else_branch),
        MonoExpr::Lambda { body, .. } => holds_trace(body),
        MonoExpr::Apply { callee, args, .. } => holds_trace(callee) || args.iter().any(holds_trace),
        MonoExpr::Match {
            scrutinee, arms, ..
        } => holds_trace(scrutinee) || arms.iter().any(|arm| holds_trace(&arm.body)),
        MonoExpr::VecLit { elements, .. } => elements.iter().any(holds_trace),
        MonoExpr::ConstrADT { fields, .. } => fields.iter().any(holds_trace),
        MonoExpr::LaunchContinue {
            launched,
            continuation,
            ..
        } => holds_trace(launched) || holds_trace(continuation),
    }
}

/// Settle every owed trace recompile before compiled code runs: wait for
/// the prelude to publish or fail, then recompile each owed module's targets.
/// A module whose fresh set still reaches an unpublished member stays owed
/// for the next run. A failed recompile leaves its module and every module
/// not yet finished owed, and its error refuses the run
/// (`design/int/s125-binary-clean.md` §6.2 item 3, failure semantics). The
/// caller holds no symbol-table guard.
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
pub(crate) fn drain(shared: &SharedState) -> Result<(), CranelispError> {
    if shared.owed_trace_recompiles.is_empty() {
        return Ok(());
    }
    let _draining = shared
        .owed_trace_recompiles
        .draining
        .lock()
        .unwrap_or_else(|e| e.into_inner());
    // A failed or absent prelude stands as it is; either way it is settled.
    let _ = shared
        .scheduler
        .wait_module_declaration_ready_blocking(&ModuleFullPath::from(PRELUDE));
    for (module, entry) in shared.owed_trace_recompiles.snapshot() {
        if recompile(shared, &module, &entry.targets)? == Recompile::Done {
            shared.owed_trace_recompiles.finish(&module, &entry);
        }
    }
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
enum Recompile {
    Done,
    /// The fresh covered set still reaches a member that has not published.
    Pending,
}

/// Recompile `module`'s still-live concrete `targets` against a fresh covered
/// set and install each new owner in place, retaining the displaced one.
/// Codegen and installation run under the module's write guard, and only
/// for the generation read before it (`design/int/s125-binary-clean.md`
/// §6.2 item 3, generation binding): a publication since then leaves the
/// module `Pending`, and its own settlement decides whether it stays owed.
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
fn recompile(
    shared: &SharedState,
    module: &ModuleFullPath,
    targets: &[CallableTarget],
) -> Result<Recompile, CranelispError> {
    // Taken before any table is copied (§6.1).
    let unpublished = shared.scheduler.unpublished_snapshot();
    let Some(Generation { tokens: read, row }) = read_generation(shared, module, targets) else {
        return Ok(Recompile::Done);
    };
    let token_words: Vec<(CallableTarget, usize, usize)> = targets
        .iter()
        .zip(&read)
        .filter_map(|(target, token)| token.map(|token| (target.clone(), token.slot, token.word)))
        .collect();
    if token_words.is_empty() {
        return Ok(Recompile::Done);
    }
    let view = view_with_row(shared, module, row);
    let batch = match CoveredBatch::derive(
        module,
        token_words
            .iter()
            .map(|(target, _, _)| target.clone())
            .collect(),
        &view,
        &shared.prelude_fallback,
        UnpublishedPrelude::ReadAsItStands,
        |member| unpublished.has_published(&shared.scheduler, member),
    ) {
        Covered::Covered(batch) if !batch.read_an_unpublished_prelude() => batch,
        _ => return Ok(Recompile::Pending),
    };
    let mut jit = crate::worker::build_session_jit(&shared.symbol_tables)?;
    #[cfg(test)]
    run_before_drain_guard();

    let Some(mut live) = shared.symbol_tables.get_mut(module) else {
        return Err(owed_error(module, "the module disappeared".to_string()));
    };
    if tokens(&live, targets) != read {
        return Ok(Recompile::Pending);
    }
    let capture_clif = shared.introspection.is_some();
    let artifacts = compile_from_view(
        CompileInputs {
            module,
            batch: &batch,
            view: &view,
            token_words: &token_words,
            capture_clif,
        },
        &mut live,
        &mut jit,
    )?;
    #[allow(clippy::arc_with_non_send_sync)]
    let jit = std::sync::Arc::new(jit);
    let (installed, refusal) = install(module, &mut live, batch.targets(), &jit, &token_words);
    drop(live);

    let movements = installed.movements();
    installed.retain(shared, module);
    crate::code_facts::record_installed_code(shared.introspection.as_ref(), movements, artifacts);
    match refusal {
        Some(error) => Err(error),
        None => Ok(Recompile::Done),
    }
}

/// One owed target's generation: its concrete body slot and the word that
/// slot holds. Every publication of a body installs newly emitted code, a
/// retired or moved target changes its slot or loses its body, and the
/// retention pool keeps displaced code mapped so no new body reuses an old
/// address: the pair changes on every republication, in place or not.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Token {
    slot: usize,
    word: usize,
}

/// Each of `targets`' tokens in `table`, `None` where it is no longer a
/// concrete body.
fn tokens(
    table: &crate::code::SessionSymbolTable,
    targets: &[CallableTarget],
) -> Vec<Option<Token>> {
    targets
        .iter()
        .map(|target| {
            body_of(table, target).map(|(slot, _)| Token {
                slot,
                word: table.got.load_slot(slot) as usize,
            })
        })
        .collect()
}

/// The generation a drain compiles from: the owed targets' tokens and a copy
/// of the module's row, read under one read guard.
struct Generation {
    tokens: Vec<Option<Token>>,
    row: crate::code::SessionSymbolTable,
}

fn read_generation(
    shared: &SharedState,
    module: &ModuleFullPath,
    targets: &[CallableTarget],
) -> Option<Generation> {
    let table = shared.symbol_tables.get(module)?;
    Some(Generation {
        tokens: tokens(&table, targets),
        row: table.clone(),
    })
}

/// A copy of the live tables with `module`'s row replaced by `row`.
fn view_with_row(
    shared: &SharedState,
    module: &ModuleFullPath,
    row: crate::code::SessionSymbolTable,
) -> dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable> {
    let view = dashmap::DashMap::new();
    for live in shared.symbol_tables.iter() {
        if live.key() != module {
            view.insert(live.key().clone(), live.value().clone());
        }
    }
    view.insert(module.clone(), row);
    view
}

/// What a drain's codegen reads.
struct CompileInputs<'a> {
    module: &'a ModuleFullPath,
    batch: &'a CoveredBatch,
    view: &'a dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    token_words: &'a [(CallableTarget, usize, usize)],
    /// Whether the backend renders CLIF: exactly when the session populates
    /// introspection, as publication does.
    capture_clif: bool,
}

/// Run codegen for `batch` against `view`, whose row of `module` holds the
/// canonical slab for the duration, as publication's swapped table does.
/// The slab returns to `live` either way; a failure first restores the
/// token words. Returns the compile's per-target artifacts.
#[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
fn compile_from_view(
    inputs: CompileInputs<'_>,
    live: &mut crate::code::SessionSymbolTable,
    jit: &mut cranelisp_backend::jit::Jit,
) -> Result<HashMap<CallableTarget, cranelisp_backend::FunctionArtifacts>, CranelispError> {
    let CompileInputs {
        module,
        batch,
        view,
        token_words,
        capture_clif,
    } = inputs;
    {
        let Some(mut row) = view.get_mut(module) else {
            unreachable!("invariant: the drain's view holds the module's row")
        };
        std::mem::swap(&mut live.got, &mut row.got);
    }
    // Codegen writes each target's slot in the canonical slab once the batch
    // finalizes.
    let compiled = cranelisp_backend::compile_to_module(
        module.clone(),
        &batch.codegen_targets(),
        view,
        jit.jit_module(),
        capture_clif,
    );
    let restored = if compiled.is_ok() {
        &[][..]
    } else {
        token_words
    };
    crate::worker::restore_prepared_got(module, view, live, restored)?;
    compiled
        .map(|artifacts| artifacts.functions)
        .map_err(Into::into)
}

/// Install one owner of `jit` on each of `targets`. A refusal stops there:
/// the refused target and those after it return to their token words, and
/// its error is returned beside the owners to retain.
fn install(
    module: &ModuleFullPath,
    live: &mut crate::code::SessionSymbolTable,
    targets: &[CallableTarget],
    jit: &std::sync::Arc<cranelisp_backend::jit::Jit>,
    token_words: &[(CallableTarget, usize, usize)],
) -> (Installed, Option<CranelispError>) {
    let mut installed = Installed::default();
    for (index, target) in targets.iter().enumerate() {
        let owner = crate::code::Code::jit(std::sync::Arc::clone(jit));
        match publish_owner(live, target, owner) {
            Ok(prior) => installed.push(target, body_of(live, target), prior),
            Err((reason, owner)) => {
                // The refused target and those after it keep their installed
                // owners, so their slots return to the code those owners keep.
                let unfinished = &targets[index..];
                for (target, slot, word) in token_words {
                    if unfinished.contains(target) {
                        live.got.store_slot(*slot, *word as *const u8);
                    }
                }
                installed.refused(target, owner);
                let error = owed_error(module, format!("'{target:?}': {reason}"));
                return (installed, Some(error));
            }
        }
    }
    (installed, None)
}

/// The owners a recompile displaced, and the new owner a refusal handed
/// back: each enters the retention pool, failure or not (`src/AGENTS.md`:
/// dropping a displaced owner is a use-after-free through its GOT slot).
#[derive(Default)]
struct Installed {
    /// Each target whose new owner was installed, in install order.
    targets: Vec<CallableTarget>,
    retained: Vec<(CallableTarget, Option<usize>, crate::code::Code)>,
}

impl Installed {
    fn push(
        &mut self,
        target: &CallableTarget,
        body: Option<(usize, &MonoDefnVariant)>,
        prior: Option<crate::code::Code>,
    ) {
        self.targets.push(target.clone());
        if let Some(prior) = prior {
            self.retained
                .push((target.clone(), body.map(|(slot, _)| slot), prior));
        }
    }

    fn refused(&mut self, target: &CallableTarget, owner: crate::code::Code) {
        self.retained.push((target.clone(), None, owner));
    }

    /// One in-place movement per installed target; a refused target and
    /// those after it keep their old code and so their old pieces.
    fn movements(&self) -> Vec<crate::code_facts::BodyMovement> {
        self.targets
            .iter()
            .map(crate::code_facts::BodyMovement::in_place)
            .collect()
    }

    fn retain(self, shared: &SharedState, module: &ModuleFullPath) {
        let mut retained = shared
            .retained_code
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        for (target, slot, code) in self.retained {
            // Retained whatever the target's shape: dropping it is the hazard.
            let name = crate::worker::callable_target_owner(&target)
                .map(|owner| owner.symbol.clone())
                .unwrap_or_else(|| cranelisp_types::Symbol::from("<unknown-callable-target>"));
            retained.push(crate::redefine::RetainedCode::frozen(
                module, &name, slot, code,
            ));
        }
    }
}

/// Install `owner` on `target`, returning the owner it displaced, or the
/// refusal with the owner handed back.
fn publish_owner(
    live: &mut crate::code::SessionSymbolTable,
    target: &CallableTarget,
    owner: crate::code::Code,
) -> Result<Option<crate::code::Code>, (String, crate::code::Code)> {
    #[cfg(test)]
    if refused_for_test(target) {
        return Err(("refused by the test hook".to_string(), owner));
    }
    live.publish_compiled_owner(target, owner)
        .map_err(|rejection| {
            let (reason, owner) = rejection.into_parts();
            (reason.to_string(), owner)
        })
}

fn owed_error(module: &ModuleFullPath, detail: String) -> CranelispError {
    CranelispError::ModuleError {
        message: format!("owed trace recompile in '{module}': {detail}"),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    }
}

/// The slot and codegen view of `target` when it is a concrete backend body.
fn body_of<'t>(
    table: &'t crate::code::SessionSymbolTable,
    target: &CallableTarget,
) -> Option<(usize, &'t MonoDefnVariant)> {
    table
        .callable_target(target)
        .and_then(|arm| match &arm.life {
            Life::Concrete {
                slot,
                realization: Realization::Body { view, .. },
                ..
            } => Some((slot.index(), view)),
            _ => None,
        })
}

#[cfg(test)]
thread_local! {
    /// A target whose recompiled owner the drain refuses, to fail a recompile
    /// partway through its module.
    pub(crate) static REFUSE_RECOMPILED_OWNER: std::cell::RefCell<Option<CallableTarget>> =
        const { std::cell::RefCell::new(None) };
}

#[cfg(test)]
thread_local! {
    /// A test action run once on the draining thread between the drain's
    /// generation read and its write guard, to republish an owed target
    /// inside that window.
    pub(crate) static BEFORE_DRAIN_GUARD: std::cell::RefCell<Option<Box<dyn FnOnce()>>> =
        const { std::cell::RefCell::new(None) };
}

#[cfg(test)]
fn run_before_drain_guard() {
    if let Some(action) = BEFORE_DRAIN_GUARD.with(|hook| hook.borrow_mut().take()) {
        action();
    }
}

#[cfg(test)]
fn refused_for_test(target: &CallableTarget) -> bool {
    REFUSE_RECOMPILED_OWNER.with(|refused| refused.borrow().as_ref() == Some(target))
}
