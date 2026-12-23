// REPL eval — the form-chain wrapper (FIXME 0109 Wave D).
//
// Extracted from `session_v4.rs` per `design/int/int.md` §3.3. Hosts the REPL
// eval entry (`eval`) + the per-cluster trampoline + the eval-thread dep-retry
// loop (`process_form_cluster` / `process_single_form`) + codegen-and-execute
// + the bare-symbol introspection gate. These are `impl CompilerSession`
// methods reaching the (now `pub(crate)`) session fields; they call the shared
// gap-orchestration core `process_form::process_cluster_once` exactly as the
// worker path does. Pure relocation — no behavioural change.

use cranelisp_types::{
    Binding, CallableOrigin, CranelispError, Decl, ErrorLocation, FQSymbol, ModuleFullPath,
    ModuleStrategy, Sexp, Span, Symbol, TopLevel, Type, Warning,
};

use cranelisp_typecheck::{CheckResult, CheckState};

use crate::code::Code;
use crate::repl::SpecialFormTail;
use crate::session_v4::{
    CompilerSession, EvalResult, Introspection, intrinsic_type_from_name, is_comment_only,
    set_test_runner_state,
};
use crate::source_text::SourceText;
use crate::worker::ModuleCompiler;
use std::collections::BTreeSet;

/// How a part of a turn was refused: at its save, before its unit ran, or by
/// its unit.
enum Refused {
    Save(CranelispError),
    Unit(CranelispError),
}

impl Refused {
    fn error(self) -> CranelispError {
        match self {
            Refused::Save(error) | Refused::Unit(error) => error,
        }
    }
}

/// A dependency load that failed: its error and the modules the failure reset
/// (`design/int/repl-lifecycle.md` §1.3.1, A failed load's record).
pub(crate) struct FailedLoad {
    pub(crate) error: CranelispError,
    pub(crate) reset: Vec<crate::scheduler::ResetModule>,
}

/// A code turn reports the load's error and discards the reset modules: an
/// increment's failure changes nothing and locks nothing.
impl From<FailedLoad> for CranelispError {
    fn from(failed: FailedLoad) -> Self {
        failed.error
    }
}

/// Record each definition the turn `installed` with its own text out of the
/// turn's input `src`, whatever the turn answered: a value, an error after it,
/// or a definition (`design/int/s130-src-defects.md` §22.3, *The typed text
/// must be recorded on every answer*). A lookup installs nothing, so it never
/// touches a record (FIXME 0486).
///
/// A member of a `begin` records its own slice of the turn, not the whole
/// `begin` (`design/int/s125-binary-clean.md` §4.2). `turn_start` is the
/// offset of `src` in the input its forms' spans count from. A record whose
/// form does not slice consistently out of `src` keeps no text, so a save
/// renders its form and never takes it for typed.
///
/// `introspection` is `Some` only under `RunMode::Repl` (D1b ctor gate) —
/// `None` in batch, no second discriminator to drift.
pub(crate) fn record_defining_turn_source(
    introspection: Option<&dashmap::DashMap<FQSymbol, Introspection>>,
    installed: &[FQSymbol],
    src: &str,
    turn_start: u32,
) {
    if let Some(m) = introspection {
        for symbol in installed {
            let Some(mut record) = m.get_mut(symbol) else {
                continue;
            };
            let own = record
                .sexp
                .as_ref()
                .and_then(|form| entry_text(form, src, turn_start));
            record.source = own;
        }
    }
}

/// `form`'s own text out of the turn `src`, which starts at `turn_start`,
/// when the slice re-parses to exactly `form`.
fn entry_text(form: &Sexp, src: &str, turn_start: u32) -> Option<String> {
    let span = form.span();
    let start = span.start.checked_sub(turn_start)? as usize;
    let end = span.end.checked_sub(turn_start)? as usize;
    let slice = src.get(start..end)?;
    crate::save::sexp_matches_source(form, slice).then(|| slice.to_string())
}

/// How far the eval thread waits on a dependency it drove.
#[derive(Debug, Clone, Copy)]
pub(crate) enum DependencyReadiness {
    /// Until a turn's declaration of, or qualified reference to, the
    /// dependency may read its table: its generation published
    /// (`design/int/int.md` §6.11, Declaration readiness).
    Declaration,
    /// Until its in-memory code is complete: the session then works in it.
    InMemory,
}

impl CompilerSession {
    /// Block the REPL-eval thread on the persistent worker pool driving a
    /// dependency (and its transitive deps) to `inmem_done`, then return so the
    /// eval retry loop re-runs the cluster from the top (S78 in-call-stack
    /// restructure).
    ///
    /// The dep has ALREADY been registered with the scheduler (its sexps ride
    /// the dep's work packet) and blocked on (`block_for_typecheck`) inside
    /// `process_cluster_once`. This function does NOT re-register, re-publish,
    /// or republish caller sexps — the cross-thread `module_sexps` map that
    /// those steps fed is deleted, and the caller's cluster state lives on the
    /// eval thread's own stack frame (no worker reads it). Its sole job is the
    /// scoped wait.
    ///
    /// When the load fails, the modules it left `Failed` are reset — every one
    /// outside `held`, the modules that stood `Failed` before it — and their
    /// never-compiled tables purged (`design/int/repl-lifecycle.md` §1.3.1, A
    /// failed load's record). A code turn discards the reset modules; `/mod`
    /// records them.
    pub(crate) fn register_dep_for_eval(
        &self,
        dep_module: &ModuleFullPath,
        held: &BTreeSet<ModuleFullPath>,
        until: DependencyReadiness,
    ) -> Result<(), FailedLoad> {
        // S78 Step 3 (OQ-3): the `eval_in_flight` guard is GONE. The
        // in-call-stack model keeps the caller's cluster state on the eval
        // thread's own stack frame — no worker reads it — so there is no race
        // for the guard to suppress. The H5-replay gate confirms the parity
        // outcome stays deterministic under stress after this deletion.

        // No table is created here: a table exists only for a registered
        // module, and the load that claims `dep_module` creates it
        // (`design/int/int.md` §7.1, *One claim per load*).

        // Block on the persistent worker pool driving THIS dep (and every
        // transitive dep it blocks on) to `until`. Decision 37 §3.1 — the
        // single synchronisation primitive, scoped to the target dep. We cannot
        // use `wait_inmem_complete_blocking` (whole-world wait) here: the
        // caller's module stays in its terminal pool while the eval thread
        // drives it (Invariant SW), and its in-memory completion need not be
        // set, so a whole-world wait could wait on the turn's own module, and
        // it would report any module standing failed as this load's failure.
        let scheduler = &self.shared.scheduler;
        let result = match until {
            DependencyReadiness::Declaration => {
                scheduler.wait_module_declaration_ready_blocking(dep_module)
            }
            DependencyReadiness::InMemory => {
                scheduler.wait_module_inmem_complete_blocking(dep_module)
            }
        };

        // S93 Invariant SW: the eval thread recorded a `current → dep`
        // cycle-check edge (`register_dep_edge_for_cycle_check`, via `block_dep`)
        // but never moved its entry to `TypecheckBlocked`. The wait is over —
        // clear the forward edge so the terminal entry carries no stale
        // `blocked_on` into the next REPL form (which could otherwise mislead a
        // future reverse-direction cycle check).
        self.shared
            .scheduler
            .clear_dep_edge(&self.current_module_path());

        result.map_err(|e| self.reset_failed_load(held, CranelispError::from(e)))
    }

    /// Wait until no load is in flight, then reset what a failed load left
    /// `Failed` — every `Failed` module outside `held` — and purge each reset
    /// table that never compiled (`design/int/repl-lifecycle.md` §1.3.1, A
    /// failed load's record, steps 1 and 4). The load can fail while other
    /// workers still compile what it reached: their passes end before anything
    /// is removed, and what they registered is there for the caller to discard
    /// (`design/int/s130-src-defects.md` §40). `error`, the first failure,
    /// stays the one that is shown. A dependency can fail before the wait, when its file cannot be
    /// read or parsed, so every failed load runs this, not only a failed wait.
    pub(crate) fn reset_failed_load(
        &self,
        held: &BTreeSet<ModuleFullPath>,
        error: CranelispError,
    ) -> FailedLoad {
        #[cfg(test)]
        crate::session_v4::nice_worker::hooks::reach(
            &crate::session_v4::nice_worker::hooks::FAILED_LOAD_WAITS,
            &self.current_module_path(),
        );
        self.shared.scheduler.wait_no_load_in_flight();
        let (reset, dropped) = self.reset_failed(held, None);
        let error = dropped.err().unwrap_or(error);
        FailedLoad { error, reset }
    }

    /// A code turn's failed attempt: run the failed load's reset, and when the
    /// attempt left a module newly failed, discard every module the turn
    /// registered (`design/int/s127-module-load-drive.md` §2.3). A failure
    /// that loaded nothing failing keeps what earlier forms installed.
    fn refuse_turn_load(
        &mut self,
        held: &BTreeSet<ModuleFullPath>,
        loaded_before: &std::collections::HashSet<ModuleFullPath>,
        error: CranelispError,
    ) -> CranelispError {
        let failed = self.reset_failed_load(held, error);
        // Read from what the reset took, so a module that failed only while it
        // waited counts (`design/int/s130-src-defects.md` §40).
        if !failed.reset.is_empty() {
            self.discard_turn_loads(loaded_before);
        }
        failed.into()
    }

    /// Run `drive` with the eval thread's [`ModuleCompiler`] for `module`, the
    /// one construction the REPL eval path and `/mod`'s load share
    /// (`design/int/int.md` §8.5.1). The REPL check state is lent to the
    /// compiler and restored afterwards.
    pub(crate) fn with_eval_compiler<R>(
        &self,
        module: &ModuleFullPath,
        drive: impl FnOnce(&mut ModuleCompiler<'_>) -> R,
    ) -> R {
        self.eval_compiler_parts().drive(module, drive)
    }

    /// What the eval thread's [`ModuleCompiler`] borrows, without the session:
    /// every part is shareable, so a compile thread can build the compiler.
    pub(crate) fn eval_compiler_parts(&self) -> EvalCompilerParts<'_> {
        EvalCompilerParts {
            shared: &self.shared,
            repl_check_state: &self.repl_check_state,
            lib_dirs: self.lib_dirs(),
            platform_dirs: self.platform_dirs(),
        }
    }

    /// Evaluate source text in the current REPL module.
    ///
    /// Parses source into sexps, processes each form through the v4 worker
    /// path with Additive strategy, and returns the result for display.
    /// On error, the TypeChecker is restored to its pre-input snapshot.
    pub fn eval(&mut self, source: &str) -> Result<Option<EvalResult>, CranelispError> {
        debug_assert_eq!(
            self.save_error, None,
            "internal: a save error was not shown after its turn"
        );
        // A typed `mod` with a body, or that changes a visibility, is a save at
        // its place in the turn: the forms before it are entered and saved,
        // then it, then the rest (§35, Order within a mixed turn).
        let module = self.current_module_path();
        match self.split_at_save(&module, source) {
            Some(parts) => self.eval_parts(parts),
            None => self.eval_part(source).map_err(Refused::error),
        }
    }

    fn split_at_save(&self, module: &ModuleFullPath, text: &str) -> Option<[String; 3]> {
        let changes = |form: &Sexp| self.visibility_changed_by(form).is_some();
        crate::inline_mod::split_at_save(module, text, &changes)
    }

    /// Enter `source`, a turn or a part of one with no form that is a save
    /// beside other forms.
    fn eval_part(&mut self, source: &str) -> Result<Option<EvalResult>, Refused> {
        self.turn_record = crate::session_v4::TurnRecord::default();
        self.typed_children.clear();
        // A typed form admitted while locked is a save of its children's
        // files: the module's table need not be its file's text.
        let locked = self.is_locked();
        let typed = SourceText::of_input(source);
        let saved = self
            .save_typed_inline_mods(source)
            .map_err(|error| Refused::Save(typed.located(error)))?;
        let input = match &saved {
            Some(text) => SourceText::of_input(text),
            None => typed,
        };
        self.turn_text = std::sync::Arc::clone(&input);
        // The file's forms the turn may replace are recorded first, so the
        // form it replaces is known to the save (§22.3, *The superseded form*).
        self.record_file_forms(&self.current_module_path());
        let answer = self.eval_turn(&input).map_err(|error| input.located(error));
        record_defining_turn_source(
            self.shared.introspection.as_ref(),
            self.turn_record.installed(),
            input.as_str(),
            0,
        );
        // The turn has published or been refused, and this thread holds no
        // table guard: a rollback deferred during it, or before it, takes
        // its table now (row SH-1; s117 §2.4.1, drain site 3).
        crate::worker::drain_pending_rollbacks(&self.shared);
        // The session decides persistence once, from what the turn installed,
        // whatever its answer (`design/int/session-persistence.md` §1.1).
        // A re-entry refused by §9.6.1 writes nothing, and the records the
        // turn changed are the file's again (§22.4, rule 3).
        if locked && saved.is_some() {
            self.declare_typed_children();
        } else if answer
            .as_ref()
            .is_err_and(crate::process_form::is_reentry_refusal)
        {
            let module = self.current_module_path();
            self.refill_file_forms(&module, self.turn_record.installed());
        } else if self.turn_record.installed_anything() {
            self.owe_turn();
        }
        // What is owed to a file is written after every turn (§32).
        self.settle_files();
        // A new child that failed is recorded once its parent's file is
        // saved (evidence §13.153 PP3).
        let mut failed = std::mem::take(&mut self.typed_failed_loads);
        if !failed.is_empty() {
            let notices = self.stand_failed_load(&mut failed);
            self.turn_notices.extend(notices);
        }
        // After the unit, which may declare the child, and its save.
        let askers = self.typed_children_askers();
        if !askers.is_empty() {
            let notices = self.reload_roots(askers);
            self.turn_notices.extend(notices);
        }
        answer.map_err(Refused::Unit)
    }

    /// Enter `parts` of one turn in order, as one turn (§35, One turn): each
    /// part's save error is kept, and the definitions of every part are
    /// confirmed before the turn's value. A child's file that cannot be written
    /// refuses its form alone (cell p8). Any other error abandons the rest of
    /// the turn, whose files are not written (REPL §17.1); from a form that
    /// locks the session, each later form is named once with the lock's
    /// refusal (row 6d). Answers the first refusal, else the last value.
    fn eval_parts(&mut self, parts: [String; 3]) -> Result<Option<EvalResult>, CranelispError> {
        let module = self.current_module_path();
        let mut parts: std::collections::VecDeque<String> = parts.into();
        let mut answer: Result<Option<EvalResult>, CranelispError> = Ok(None);
        let mut record = crate::session_v4::TurnRecord::default();
        let (mut warnings, mut save_errors, mut refused) = (Vec::new(), Vec::new(), Vec::new());
        let (mut ended, mut lock) = (false, None);
        while let Some(part) = parts.pop_front() {
            if let Some(pieces) = self.split_at_save(&module, &part) {
                pieces
                    .into_iter()
                    .rev()
                    .for_each(|piece| parts.push_front(piece));
                continue;
            }
            if part.trim().is_empty() || ended {
                refused.extend(lock.is_some().then(|| crate::inline_mod::form_names(&part)));
                continue;
            }
            let next = match self.eval_part(&part) {
                Ok(Some(EvalResult::Definitions { warnings: more, .. })) => {
                    warnings.extend(more);
                    None
                }
                Ok(result) => result.map(Ok),
                Err(Refused::Save(error)) => Some(Err(error)),
                Err(Refused::Unit(error)) => {
                    ended = true;
                    Some(Err(error))
                }
            };
            save_errors.extend(self.take_save_error());
            record.merge(std::mem::take(&mut self.turn_record));
            match (&mut answer, next) {
                (_, None) | (Err(_), Some(Err(_))) => {}
                (Err(_), Some(Ok(mut result))) => result.release_program_result(),
                (Ok(previous), Some(next)) => {
                    if let Some(previous) = previous {
                        previous.release_program_result();
                    }
                    answer = next.map(Some);
                }
            }
            if self.is_locked() && lock.is_none() {
                (ended, lock) = (true, self.session_lock_refusal());
            }
        }
        if let (false, Some(lock)) = (refused.is_empty(), lock) {
            let names = refused.concat().join(", ");
            self.turn_notices
                .push(format!("Not entered: {names}. {lock}"));
        }
        self.save_error = (!save_errors.is_empty()).then(|| save_errors.join("\n"));
        self.turn_record = record;
        let symbols = self.turn_record.installed().to_vec();
        match answer {
            Ok(None) if !symbols.is_empty() => {
                Ok(Some(EvalResult::Definitions { symbols, warnings }))
            }
            answer => answer,
        }
    }

    /// A typed inline `mod` is a save of its child's file
    /// (`design/int/s130-src-defects.md` §35, *A typed form*; Q-0087): each
    /// child's file at every depth is written with its body, whatever it held,
    /// and the loaded ones are reloaded with their dependents now. A form that
    /// changes a child's visibility, with a body or without, is a save of the
    /// parent's file too, and the child is reloaded whatever its text. Answers
    /// the turn's text with each body cut out, or `None` when it saves nothing.
    fn save_typed_inline_mods(&mut self, source: &str) -> Result<Option<String>, CranelispError> {
        if !source.contains("mod") {
            return Ok(None);
        }
        let module = self.current_module_path();
        let extracted = match crate::inline_mod::extract_inline(&module, source) {
            Ok(extracted) => extracted,
            Err(duplicate) => return Err(duplicate.error(None)),
        };
        let change = self.changed_visibility(source)?;
        if extracted.is_none() && change.is_none() {
            return Ok(None);
        }
        let file = self.backing_file_path_for(&module);
        let parent = change.as_ref().and_then(|change| change.parent.as_ref());
        let settled =
            self.shared
                .settle_typed_inline_mods(&module, &file, source.to_string(), parent)?;
        let children = extracted.into_iter().flat_map(|e| e.children);
        self.typed_children = children.map(|(child, _)| child).collect();
        let mut roots = settled.loaded;
        // Before the reload, which compiles the dependents against it.
        if let Some(change) = change {
            roots.extend(self.record_visibility(change));
        }
        let notices = self.reload_roots(roots);
        self.turn_notices.extend(notices);
        Ok(Some(settled.text))
    }

    fn eval_turn(
        &mut self,
        input: &std::sync::Arc<SourceText>,
    ) -> Result<Option<EvalResult>, CranelispError> {
        let source = input.as_str();
        let trimmed = source.trim();
        if trimmed.is_empty() || is_comment_only(trimmed) {
            return Ok(None);
        }

        let read = std::sync::Arc::clone(input).read()?;
        let sexps = read.forms();
        if sexps.is_empty() {
            return Ok(None);
        }

        let mut last_result: Option<EvalResult> = None;
        let mut all_warnings = Vec::new();

        // A top-level `:Type` annotation binds the FOLLOWING form (BC §1
        // invariant 9; FIXME 0329). int groups the annotation sexp(s) with the
        // form they precede into a single cluster; the frontend's `build_forms`
        // (reached via `process_form_cluster` → `build_program_compat`) performs
        // the actual `Expr::Annotate` pairing. int does NOT pair here — it only
        // decides the cluster boundary. A trailing annotation with no following
        // form falls through as a one-sexp cluster, surfacing the frontend's
        // `annotation missing expression` parse error.
        let mut i = 0;
        while i < sexps.len() {
            let ann_len = crate::worker::leading_annotation_len(&sexps[i..]);
            let cluster_end = if ann_len > 0 && i + ann_len < sexps.len() {
                // annotation sexp(s) + the single form they bind
                i + ann_len + 1
            } else {
                i + 1
            };
            let cluster = &sexps[i..cluster_end];
            i = cluster_end;

            let outcome = if cluster.len() == 1 {
                self.eval_one_form(&cluster[0])
            } else {
                self.process_form_cluster(cluster)
            };
            match outcome {
                Ok(Some(result)) => {
                    all_warnings.extend(result.warnings().iter().cloned());
                    last_result = Some(result);
                }
                Ok(None) => {}
                Err(e) => {
                    // §17.1 sequential-eval-abandon (no-agent path): a REPL line
                    // that reaches `eval` — a single form, or (with no active
                    // agent) a multi-form line — is evaluated form-by-form and
                    // ABANDONS on the FIRST error, surfacing it as a real
                    // `Error:` result (E7 fix, USER RULING 2026-07-12). Return the
                    // error directly: do NOT continue to later forms, and do NOT
                    // synthesize a fake `Val{0}` carrying the error as a warning
                    // that the trailing `warnings_mut` assignment would clobber
                    // (the swallow that surfaced a silent `:Int 0`).
                    return Err(e);
                }
            }
        }

        if let Some(ref mut r) = last_result {
            *r.warnings_mut() = all_warnings;
        }
        Ok(last_result)
    }

    /// Evaluate a single sexp.
    ///
    /// W-Macro (S76, fire B): the no-op `tc_snapshot`/`tc_restore` carrier is
    /// deleted. The cluster-atomic staging model (Decision 44) is the rollback
    /// mechanism — a failed form discards its staging table, leaving live
    /// byte-identical (the snapshot/restore primitives it replaced were already
    /// no-ops). Errors propagate directly.
    pub(crate) fn eval_one_form(
        &mut self,
        sexp: &Sexp,
    ) -> Result<Option<EvalResult>, CranelispError> {
        // Bare symbol introspection (macros, special forms).
        if let Some(result) = self.check_bare_symbol_introspection(sexp) {
            return Ok(Some(result));
        }
        self.process_single_form(sexp)
    }

    /// Process a single REPL sexp as a one-form cluster (Additive), then
    /// codegen (S78 in-call-stack restructure).
    ///
    /// The eval-path retry-from-top loop: each pass runs the shared
    /// `worker::process_cluster_once` core over `[sexp]` with a fresh
    /// expansion against now-larger live state. On a dependency gap the dep has
    /// already been registered + blocked on inside the core; this thread waits
    /// for the pool to bring it to inmem-done (`register_dep_for_eval`) then
    /// loops. No saved suspend state — the gap does not recur for that dep
    /// because it is now live.
    pub(crate) fn process_single_form(
        &mut self,
        sexp: &Sexp,
    ) -> Result<Option<EvalResult>, CranelispError> {
        self.process_form_cluster(std::slice::from_ref(sexp))
    }

    /// Process a REPL sexp cluster (one or more sexps) as a single Additive
    /// cluster, then codegen. A cluster is normally a single sexp, but a
    /// leading `:Type` annotation sexp groups with the following form sexp so
    /// the frontend's `build_forms` pairing (`Expr::Annotate`) fires — int
    /// orchestrates the cluster boundary; the frontend decides what one form is
    /// (BC §1 invariant 9; FIXME 0329). Definition results are collected from
    /// the typed/emitted forms rather than reconstructed from this entered
    /// cluster's spelling.
    pub(crate) fn process_form_cluster(
        &mut self,
        cluster: &[Sexp],
    ) -> Result<Option<EvalResult>, CranelispError> {
        if let [sexp] = cluster
            && cranelisp_frontend::is_begin(sexp)
        {
            let members = crate::process_form::begin_members(sexp)?;
            if !members.is_empty() {
                return self.process_begin(members);
            }
        }
        self.process_cluster_unit(
            crate::scheduler::SourceContinuation::source(cluster.to_vec()),
            crate::session_v4::TurnDefinitions::default(),
        )
    }

    /// A literal `begin` (`design/int/s127-module-load-drive.md` §2.3): one
    /// expansion pass over its members in source order, then its definitions
    /// as one cluster, then each expression as its own unit. A member refused
    /// while it expands ends the `begin`: when it is an expression or a call,
    /// what the members before it produced publishes and runs first; when it
    /// is a definition, no non-macro definition publishes and no expression
    /// runs. The answer is the last expression's.
    fn process_begin(&mut self, members: Vec<Sexp>) -> Result<Option<EvalResult>, CranelispError> {
        let mut definitions = crate::session_v4::TurnDefinitions::default();
        let expansion = self.walk_begin(&members, &mut definitions);
        let checkpoints = definitions.take_checkpoints();
        let expansion = match expansion {
            Ok(expansion) => expansion,
            Err(error) => {
                self.turn_record.absorb(&definitions);
                return Err(error);
            }
        };
        let mut forms = expansion.forms;
        // A walk refusal of either rule stands at the end of the kept forms
        // and takes part in the one stop (§11.2).
        let walk_stop = expansion
            .refused
            .map(|(kind, error)| crate::process_form::BeginStop {
                position: forms.len(),
                kind,
                error,
            });
        // One stop, decided before anything non-macro publishes
        // (`design/int/s130-src-defects.md` §11.2): a refusal found by
        // preparing is earlier than the walk's.
        let prepared = self.prepare_begin(&forms)?;
        // A stop found by preparing discards every load made from its
        // member's entry on, once what precedes it has committed (§11.8).
        let discard_to = prepared
            .as_ref()
            .and_then(|stop| expansion.entries.at(stop.member_entry(&forms)))
            .cloned();
        let refusal =
            match crate::process_form::BeginStop::first(prepared.into_iter().chain(walk_stop)) {
                None => None,
                Some(stop) => {
                    // Each checkpoint after the stop is withdrawn before
                    // anything commits or unloads (§11.3, §11.8 step 1).
                    let failure = self.withdraw_after(stop.position, checkpoints, &mut definitions);
                    let standing = stop.standing(&forms);
                    let error = reported_after(&self.turn_text, stop.error, failure);
                    if stop.kind == crate::process_form::RefusalKind::Cluster {
                        self.turn_record.absorb(&definitions);
                        if let Some(reference) = &discard_to {
                            self.discard_turn_loads(reference);
                        }
                        return Err(error);
                    }
                    forms.truncate(standing);
                    Some(error)
                }
            };
        let partition = crate::process_form::partition_expanded(forms);
        let unit = |forms: Vec<crate::scheduler::OriginatedForm>| {
            // Each form carries its own macro-head modules (§2.3 item 2).
            crate::scheduler::SourceContinuation::resumed(
                forms,
                Vec::new(),
                None,
                BTreeSet::new(),
                crate::scheduler::SourceProvenance::Increment,
            )
        };
        let committed = self.commit_begin(partition, definitions, unit);
        // The discard runs whatever the commit answered (§11.8).
        if let Some(reference) = &discard_to {
            self.discard_turn_loads(reference);
        }
        match (refusal, committed) {
            // The stop's error first, then the prefix's refusal (§11.2).
            (Some(error), Err(refused)) => {
                Err(reported_after(&self.turn_text, error, Some(refused)))
            }
            (Some(error), Ok(_)) => Err(error),
            (None, committed) => committed,
        }
    }

    /// Commit what stands of a `begin`: its definitions as one cluster, then
    /// each expression in source order. A refusal ends the commit.
    fn commit_begin(
        &mut self,
        partition: crate::process_form::BeginPartition,
        definitions: crate::session_v4::TurnDefinitions,
        unit: impl Fn(Vec<crate::scheduler::OriginatedForm>) -> crate::scheduler::SourceContinuation,
    ) -> Result<Option<EvalResult>, CranelispError> {
        let mut last = if partition.definitions.is_empty() {
            self.turn_record.absorb(&definitions);
            let symbols = definitions.published_symbols();
            (!symbols.is_empty()).then_some(EvalResult::Definitions {
                symbols,
                warnings: Vec::new(),
            })
        } else {
            self.process_cluster_unit(unit(partition.definitions), definitions)?
        };
        for expression in partition.expressions {
            last = self.process_cluster_unit(
                unit(vec![expression]),
                crate::session_v4::TurnDefinitions::default(),
            )?;
        }
        Ok(last)
    }

    /// Prepare a `begin`'s kept `forms` without publishing them: the cluster
    /// of every definition, then each expression with that cluster, in
    /// source order. Answers the first refusal, located among `forms`
    /// (`design/int/s130-src-defects.md` §11.2).
    fn prepare_begin(
        &mut self,
        forms: &[crate::scheduler::OriginatedForm],
    ) -> Result<Option<crate::process_form::BeginStop>, CranelispError> {
        use crate::process_form::{BeginStop, RefusalKind};
        let (definitions, expressions) = crate::process_form::definition_positions(forms);
        let cluster: Vec<_> = definitions.iter().map(|&at| forms[at].clone()).collect();
        if !cluster.is_empty()
            && let Err(error) = self.prepare_unit(cluster.clone())?
        {
            let position = crate::process_form::locate_cluster_refusal(forms, &definitions, &error);
            return Ok(Some(BeginStop {
                position,
                kind: RefusalKind::Cluster,
                error,
            }));
        }
        for position in expressions {
            let mut unit = cluster.clone();
            unit.push(forms[position].clone());
            if let Err(error) = self.prepare_unit(unit)? {
                return Ok(Some(BeginStop {
                    position,
                    kind: RefusalKind::Member,
                    error,
                }));
            }
        }
        Ok(None)
    }

    /// Prepare `forms` as one unit of the turn, publishing nothing: answers
    /// the unit's refusal.
    fn prepare_unit(
        &mut self,
        forms: Vec<crate::scheduler::OriginatedForm>,
    ) -> Result<Result<(), CranelispError>, CranelispError> {
        let pending = crate::scheduler::SourceContinuation::resumed(
            forms,
            Vec::new(),
            None,
            BTreeSet::new(),
            crate::scheduler::SourceProvenance::Increment,
        );
        let module = self.current_module_path();
        let parts = self.eval_compiler_parts();
        on_compile_thread(|| {
            parts.drive(&module, |ctx| {
                crate::process_form::prepare_cluster(ctx, &module, &pending)
            })
        })
    }

    /// A `begin`'s walk (`design/int/s127-module-load-drive.md` §2.3, *The
    /// walk*) on the compile thread, which waits in place for each load; a
    /// refusal is recorded here, as a failed wait is, and discards what was
    /// registered since the walk's last passing settle.
    fn walk_begin(
        &mut self,
        members: &[Sexp],
        definitions: &mut crate::session_v4::TurnDefinitions,
    ) -> Result<ExpandedBegin, CranelispError> {
        let held = self.shared.scheduler.failed_modules();
        let module = self.current_module_path();
        crate::worker::debug_assert_has_table(&self.shared.symbol_tables, &module);
        let loaded_before = self.loaded_modules();
        let parts = self.eval_compiler_parts();
        let outcome = on_compile_thread(|| {
            parts.drive(&module, |ctx| {
                crate::process_form::walk_begin(
                    ctx,
                    &module,
                    members,
                    (&held, loaded_before),
                    &mut *definitions,
                )
            })
        })?;
        let refused = outcome.refused.map(|refused| {
            let error = match refused.stop {
                crate::process_form::WalkStop::Load(dep) => {
                    match self
                        .register_dep_for_eval(&dep, &held, DependencyReadiness::Declaration)
                        .and_then(|()| self.settle_loads(&held))
                    {
                        Err(failed) => {
                            self.discard_turn_loads(&outcome.loaded_before);
                            failed.into()
                        }
                        Ok(()) => CranelispError::ModuleError {
                            message: format!("the load of '{dep}' was refused"),
                            location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
                        },
                    }
                }
                crate::process_form::WalkStop::Error(error) => {
                    self.refuse_turn_load(&held, &outcome.loaded_before, error)
                }
            };
            (refused.kind, error)
        });
        Ok(ExpandedBegin {
            forms: outcome.forms,
            refused,
            entries: outcome.entries,
        })
    }

    /// One unit of a REPL turn: `pending` processed as one additive cluster,
    /// then compiled and run. `turn_definitions` carries what an earlier pass
    /// of the same turn recorded.
    fn process_cluster_unit(
        &mut self,
        pending: crate::scheduler::SourceContinuation,
        mut turn_definitions: crate::session_v4::TurnDefinitions,
    ) -> Result<Option<EvalResult>, CranelispError> {
        let answer = self.process_cluster_unit_recording(pending, &mut turn_definitions);
        // A unit whose walk completed and whose check refused withdraws each
        // checkpoint after the refused form (`design/int/s130-src-defects.md`
        // §11.4), as a `begin` does.
        let checkpoints = turn_definitions.take_checkpoints();
        let answer = match (answer, turn_definitions.check_refused_at()) {
            (Err(error), Some(stop)) => {
                let failure = self.withdraw_after(stop, checkpoints, &mut turn_definitions);
                Err(reported_after(&self.turn_text, error, failure))
            }
            (answer, _) => answer,
        };
        // A refused form leaves the declarations as they were before it (§33).
        let answer = answer.inspect_err(|_| {
            crate::process_form::withdraw_refused_children(
                &self.shared.symbol_tables,
                &self.current_module_path(),
                turn_definitions.take_refused_children(),
            );
        });
        // Whatever the unit answered, what it published belongs to the turn.
        self.turn_record.absorb(&turn_definitions);
        answer
    }

    /// Withdraw each of `checkpoints` published after kept position `stop`
    /// (`design/int/s130-src-defects.md` §11.3), in reverse publication
    /// order, and drop its row from `definitions`: the turn did not install
    /// it. Answers a withdrawal that failed.
    fn withdraw_after(
        &mut self,
        stop: usize,
        checkpoints: Vec<crate::process_form::RecordedCheckpoint>,
        definitions: &mut crate::session_v4::TurnDefinitions,
    ) -> Option<CranelispError> {
        let plan = crate::process_form::withdrawal_plan(checkpoints, stop);
        if plan.is_empty() {
            return None;
        }
        let module = self.current_module_path();
        let parts = self.eval_compiler_parts();
        let outcome = on_compile_thread(|| {
            parts.drive(&module, |ctx| {
                crate::process_form::withdraw_checkpoints(ctx, plan)
            })
        });
        match outcome {
            // Only what was withdrawn leaves the record; a macro whose
            // withdrawal failed stays installed (§11.3, Principle 26).
            Ok(outcome) => {
                for name in &outcome.withdrawn {
                    definitions.forget(name);
                }
                outcome.failure
            }
            Err(error) => Some(error),
        }
    }

    fn process_cluster_unit_recording(
        &mut self,
        mut pending: crate::scheduler::SourceContinuation,
        turn_definitions: &mut crate::session_v4::TurnDefinitions,
    ) -> Result<Option<EvalResult>, CranelispError> {
        use crate::process_form;
        use crate::worker::ClusterOnce;

        const MAX_DEP_RETRIES: usize = 100;

        // For an annotation pair the meaningful input form is the final sexp,
        // not the leading `:Type`. It is used only for the display-only
        // polymorphic-value check below; definition identities come from the
        // stack-owned emitted-definition receipt.
        let Some(last) = pending.forms().len().checked_sub(1) else {
            return Ok(None);
        };
        let head_sexp = pending.authored_origin(last).clone();
        let head_sexp = &head_sexp;
        let mut generation_started = false;
        let held = self.shared.scheduler.failed_modules();
        // The turn's start is its first reference point, and each passing
        // settle the next (`design/int/s127-module-load-drive.md` §2.3): a
        // refusal discards every module registered since the last.
        let mut loaded_before = self.loaded_modules();
        // A child the turn wrote that its save left failed is declared.
        for child in &self.typed_children {
            if self.failed_modules.contains_key(child) {
                turn_definitions.accept_failed_child(child.clone());
            }
        }

        for retry in 0..MAX_DEP_RETRIES {
            // 0571 D2: a bare QUALIFIED symbol (`mathx/gcount`) is introspectable
            // only once its module is live — which happens on the FQ-autoload
            // RETRY (`eval_one_form`'s pre-pass ran while the module was still
            // absent ⇒ `None`). Re-check each pass so the bare FQ display takes
            // the introspection path (no codegen) the moment the module loads,
            // instead of compiling a value-position FQ ref to a codegen leak.
            if let [form] = pending.forms()
                && let Some(result) = self.check_bare_symbol_introspection(form)
            {
                return Ok(Some(result));
            }

            let module = self.current_module_path();

            crate::worker::debug_assert_has_table(&self.shared.symbol_tables, &module);
            let parts = self.eval_compiler_parts();
            let result = on_compile_thread(|| {
                parts.drive(&module, |wctx| {
                    process_form::process_cluster_once(
                        wctx,
                        &module,
                        &pending,
                        ModuleStrategy::Additive,
                        generation_started,
                        Some(&mut *turn_definitions),
                    )
                })
            })
            .and_then(|result| result)
            .map_err(|error| self.refuse_turn_load(&held, &loaded_before, error))?;

            match result {
                ClusterOnce::Done {
                    mut processed,
                    program,
                } => {
                    let shared = &self.shared;
                    on_compile_thread(|| {
                        crate::worker::compile_and_publish_processed(&mut processed, shared)
                    })??;
                    // S83 W2 (FIXME 0363): carry the cluster's accumulated
                    // typecheck warnings out to the `EvalResult`. They are
                    // committed onto `ProcessedCluster.warnings` by the
                    // cluster driver (e.g. the §5.2.6 accessor/binding
                    // `ShadowedName` collision); previously this site dropped
                    // them with a hardcoded empty `Vec`, so they never reached
                    // `format_eval_result`.
                    let cluster_warnings = processed.warnings().to_vec();
                    let definition_symbols = turn_definitions.published_symbols();
                    // If program is empty, the form was handled during expansion
                    // (defmacro, import, platform, mod). Return every definition
                    // actually published by this turn; structural forms remain
                    // silent.
                    if program.is_empty() {
                        return if definition_symbols.is_empty() {
                            // import/platform/mod — no visible result.
                            Ok(None)
                        } else {
                            Ok(Some(EvalResult::Definitions {
                                symbols: definition_symbols,
                                warnings: cluster_warnings,
                            }))
                        };
                    }
                    let check = CheckResult {
                        warnings: cluster_warnings,
                        display: None,
                        // 0611 carrier — the eval driver consults these at the
                        // `(expression)` eval-result boundary (class (b)) so a bare
                        // `(zed)` dies with the §3.11 ambiguity instead of
                        // leaking the backend `(expression)`-has-no-GOT-slot error.
                        unresolved_dispatch: processed.unresolved_dispatch().to_vec(),
                        undecided_value: processed.undecided_value,
                    };
                    // §3.11.2 / REPL §1.5.1: a bare polymorphic value is a
                    // display-only result. Publication correctly leaves its
                    // synthetic `(expression)` as a slot-less Template; carry the
                    // authored value form and inferred result type to the
                    // formatter instead of pretending that a runtime word was
                    // produced. Keep this deliberately narrow: calls (including
                    // unresolved return-directed dispatch) and annotations do
                    // not qualify.
                    if check.unresolved_dispatch.is_empty()
                        && let Some(display) = self.display_only_polymorphic_value(
                            &module,
                            head_sexp,
                            check.warnings.clone(),
                        )
                    {
                        return Ok(Some(display));
                    }
                    let eval_result =
                        self.codegen_and_execute(&module, &program, &definition_symbols, &check)?;
                    return Ok(Some(eval_result));
                }
                ClusterOnce::Gap {
                    dep,
                    continuation,
                    generation_started: started,
                } => {
                    // The dep has already been registered + blocked on inside
                    // `process_cluster_once`; block on the persistent worker
                    // pool driving it to completion, then retry from the top.
                    // The settle at the turn's dependency wait (§2.3): a
                    // module the wait or an ancestor load left failed refuses
                    // the turn as that input only.
                    if let Err(mut failed) = self
                        .register_dep_for_eval(&dep, &held, DependencyReadiness::Declaration)
                        .and_then(|()| self.settle_loads(&held))
                    {
                        if !self.typed_children.contains(&dep) {
                            self.discard_turn_loads(&loaded_before);
                            return Err(failed.into());
                        }
                        // A new child the turn wrote fails as its save would.
                        self.typed_failed_loads.append(&mut failed.reset);
                        turn_definitions.accept_failed_child(dep.clone());
                    }
                    loaded_before = self.loaded_modules();
                    pending = continuation;
                    generation_started = started;
                    if retry == MAX_DEP_RETRIES - 1 {
                        return Err(CranelispError::ModuleError {
                            message: format!(
                                "dependency chain too deep (>{} retries) while resolving '{}'",
                                MAX_DEP_RETRIES, dep,
                            ),
                            location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
                        });
                    }
                }
            }
        }

        Err(CranelispError::ModuleError {
            message: "dependency retry limit exhausted".to_string(),
            location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
        })
    }

    /// Build the non-runtime carrier for the two bare polymorphic value forms
    /// governed by §3.11.2 / REPL §1.5.1. The lifecycle check is authoritative:
    /// a concrete `(expression)` must execute normally, while a template has neither
    /// a GOT slot nor a runtime value to own.
    fn display_only_polymorphic_value(
        &self,
        module: &ModuleFullPath,
        form: &Sexp,
        warnings: Vec<Warning>,
    ) -> Option<EvalResult> {
        match form {
            Sexp::Symbol(_, _, _) => {}
            Sexp::Bracket(items, _) if items.is_empty() => {}
            _ => return None,
        }

        let table = self.shared.symbol_tables.get(module)?;
        let callable = table.get(cranelisp_types::EXPRESSION_WRAPPER)?.callable()?;
        if !matches!(callable.arm.life, cranelisp_types::Life::Template { .. }) {
            return None;
        }
        let Type::Fn(params, result) = &callable.arm.scheme.ty else {
            return None;
        };
        if !params.is_empty() || result.is_concrete() {
            return None;
        }

        Some(EvalResult::DisplayValue {
            ty: result.as_ref().clone(),
            form: form.clone(),
            warnings,
        })
    }

    /// Run codegen for definitions, then execute if there is a trailing expression.
    pub(crate) fn codegen_and_execute(
        &mut self,
        module: &ModuleFullPath,
        program: &[TopLevel],
        definition_symbols: &[FQSymbol],
        check: &CheckResult,
    ) -> Result<EvalResult, CranelispError> {
        // Ensure typecheck product exists for this module.
        crate::worker::ensure_typecheck_product(&self.shared.typecheck_products, module);

        // 0611 class-(b) leg (Principle 19): typecheck records the
        // unresolved-return-poly-dispatch signal but never rejects the synthetic
        // `(expression)` eval wrapper (which may legitimately hold a poly VALUE for
        // introspection display, §3.11.2). When the REPL must EVALUATE `(expression)`
        // to produce a value and its body carries an unresolved return dispatch
        // (`(zed)`, `:Zeroable (zed)`), that is the §3.11 ambiguity — emit it
        // here, BEFORE codegen, instead of leaking `the compiled expression has no GOT
        // slot`. Filtered to `(expression)`'s own body span (a sibling poly defn in
        // the same program is legitimate and untouched).
        if !check.unresolved_dispatch.is_empty()
            && let Some(eval_body_span) = program.iter().find_map(|t| match t {
                // The evaluated top-level expression — a bare `TopLevel::Expr`
                // OR the synthetic `(expression)` wrapper defn (whichever form the
                // upstream peel produced).
                TopLevel::Expr(e) => Some(e.span()),
                TopLevel::Defn(d) if d.name.as_ref() == cranelisp_types::EXPRESSION_WRAPPER => {
                    d.variants.first().map(|v| v.body.span())
                }
                _ => None,
            })
            && let Some(site) =
                crate::exe::first_dispatch_within(&check.unresolved_dispatch, eval_body_span)
        {
            return Err(crate::exe::unresolved_dispatch_error(site));
        }

        // The host-promised `discover-tests` extern dereferences
        // `TestRunnerState` at call time; its allocation lives on
        // `SharedState`, and the thread-local pointer is set just before
        // compiled code runs.
        set_test_runner_state(&self.shared.test_runner_state);

        let has_expr = program.iter().any(|tl| matches!(tl, TopLevel::Expr(_)));

        if has_expr {
            // S76 W-Collapse: REPL expression eval flows through the SAME
            // unified `compile_to_module` path as every other defn —
            // `inline_jit_codegen_for_module` (called above) already compiled
            // the synthetic `(expression)` defn into the module's symbol table with
            // a populated GOT slot + `Code::Jit` lifecycle owner. We read the
            // GOT address and call it directly; no second hand-rolled JIT.
            // (`pipeline::compile_and_execute_expr` + its trace twin are
            // deleted.) The `Arc<Jit>` retention lives on the `(expression)` entry's
            // `Code::Jit`, so the code stays mapped for the duration of the
            // call + the IO trampoline below.
            // The turn runs only once no load is in flight, so no priority
            // worker runs a macro clause during the driver call; a failed
            // cached load refuses it (`design/int/int.md` §7.1, *No load in
            // flight*).
            let shared = &self.shared;
            on_compile_thread(|| crate::trace_recompile::drain(shared))??;
            let ready = self.shared.ready_to_execute()?;
            let result = crate::pipeline::execute_compiled_expr(
                check.display.as_ref(),
                &self.shared,
                module,
                ready,
            )?;
            Ok(EvalResult::Val {
                result,
                warnings: check.warnings.clone(),
            })
        } else {
            if definition_symbols.is_empty() {
                return Err(CranelispError::CodegenError {
                    message: "definition-only program produced no definition result".to_string(),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                });
            }
            Ok(EvalResult::Definitions {
                symbols: definition_symbols.to_vec(),
                warnings: check.warnings.clone(),
            })
        }
    }

    // `build_traced_fns` — DELETED S76 (FIXME 0256, trace ruling 2026-06-04).
    // Trace-target discovery is now backend-internal
    // (`trace_codegen::discover_traced_fns_from_tables`); int no longer
    // populates a `traced_fns` list nor threads it into the eval path.

    // `compile_dep_inline` — deleted Sprint 59 Workstream A (the dual-path
    // persistence collapse; its design record is retired, recoverable with
    // `git show 7f834bf6:design/int/dual-path-persistence-collapse.md`).
    //
    // The session-side second orchestrator (an inline `priority_worker_loop`
    // running on the eval thread in parallel with the persistent priority
    // worker pool) has been replaced by `register_dep_for_eval` above: the
    // persistent worker pool is now the single orchestrator for every
    // dep, and the eval thread blocks on `wait_module_inmem_complete_blocking`
    // scoped to the dep. See `design/int/int.md` §6.1 (the single
    // `register_module` recursion and its dep-registration sites, including
    // `register_dep_for_eval`) and §7.1 (Decision 37 — cache-hit-or-fresh is a
    // branch inside that recursion, not a parallel orchestrator).

    /// The candidate listing an entered spelling displays instead of
    /// evaluating — `None` when the turn is not an introspection turn and must
    /// fall through to the value/eval path.
    ///
    /// The set is the shared candidate query, so the prompt and `/sig` answer
    /// from ONE resolution (§3.8) and a spelling denoting several declarations
    /// lists them all (§4.1.11) instead of showing a tier winner or falling
    /// through to the §8.6.5 use-site rejection. Every result is display-only:
    /// a bare lookup is never recorded as a symbol's source (FIXME 0486).
    ///
    /// A turn lists only when EVERY candidate is listable, and SET SIZE decides
    /// a value-path member (`design/int/int.md` §3.3). Alone, a
    /// result-only-polymorphic nullary constructor takes the turn to the §1.5.1
    /// value display; among several it is listed by its own §4.1.2 constructor
    /// line, since that display is the sole-candidate disposition and routing a
    /// listed member through it would re-resolve the spelling tier-first inside
    /// the listing. A zero-argument macro takes the turn to expansion (§4.1.6)
    /// at any set size (`describes_at_lookup` / `lists_at_lookup`).
    ///
    /// 0571 D2: a QUALIFIED spelling (`mathx/gcount`) takes this same path —
    /// mode+name-uniform, NO codegen, since a value-position FQ ref would
    /// otherwise reach the backend slot-less as the `undefined variable`
    /// codegen leak. Its module is present on the FQ-autoload RETRY (the first
    /// pass gaps → `drive_module_dep` loads it → re-runs this gate), and the
    /// §8.7.3 visibility gate a `--run` reference hits is the resolver's, so an
    /// inaccessible member falls through to the same mode-uniform error.
    pub(crate) fn check_bare_symbol_introspection(&self, sexp: &Sexp) -> Option<EvalResult> {
        let name = match sexp {
            Sexp::Symbol(name, _, _) => name.as_str(),
            _ => return None,
        };

        // Must be a single bare identifier (no parens, no spaces, no brackets).
        if name
            .contains(|c: char| c.is_whitespace() || c == '(' || c == ')' || c == '[' || c == ']')
        {
            return None;
        }

        // Primitive type names — Int, Bool, Float, String (spec §4.1.3) —
        // have no symbol-table declaration to describe.
        if intrinsic_type_from_name(name).is_some() {
            return Some(EvalResult::Candidates {
                symbols: vec![FQSymbol {
                    module: ModuleFullPath::from("primitives"),
                    symbol: Symbol::from(name),
                }],
                warnings: Vec::new(),
            });
        }

        // `SpecialFormTail::Skipped` keeps the two-tier reach: a bare
        // special-form name is not a value, so it falls through here and
        // reaches the §4.1.9 feedback path — only the introspection COMMANDS
        // consult the root table.
        let symbols = self.resolve_candidates(name, SpecialFormTail::Skipped);
        if symbols.is_empty()
            || !symbols.iter().all(|symbol| {
                self.entry_at(symbol)
                    .is_some_and(|entry| lists_at_lookup(&entry, symbols.len()))
            })
        {
            return None;
        }
        Some(EvalResult::Candidates {
            symbols,
            warnings: Vec::new(),
        })
    }
}

/// Whether a declaration answers a lookup with an introspection line
/// (spec §4.1) rather than belonging to the value/eval path.
fn describes_at_lookup(entry: &Binding<Code>) -> bool {
    match &entry.declaration {
        // A zero-arg macro is expanded, not described.
        Decl::Macro(declaration) => !declaration
            .clauses
            .iter()
            .any(|clause| clause.params.is_empty() && clause.rest_param.is_none()),
        // An overload with no arm has no signature to show.
        Decl::Overloaded(declaration) => !declaration.arms.is_empty(),
        // D2 (S108): a concrete nullary constructor (user `Red : user/Color`)
        // describes through `format_def_entry`'s Constructor arm as the §4.1.2
        // line `:user/Color user/Color.Red ; deftype`; a result-only-polymorphic
        // one alone takes the §1.5.1 value display instead. Non-nullary ctors,
        // primitives and user functions display per §4.1.1, §4.1.2.
        Decl::Callable(_) => !is_polymorphic_nullary_ctor(entry),
        Decl::TraitMethod(_) | Decl::SpecialForm(_) | Decl::Type(_) | Decl::Trait(_) => true,
        Decl::ImplShell(_) => false,
    }
}

/// A nullary constructor whose result type is not concrete — bare
/// `None : ∀a. (Option a)`, as against the concrete `Red : user/Color`.
///
/// `Type::is_concrete` is the single-source concreteness predicate (D2, S108);
/// false for every other declaration, including non-nullary constructors.
fn is_polymorphic_nullary_ctor(entry: &Binding<Code>) -> bool {
    entry.callable().is_some_and(|callable| {
        matches!(
            &callable.origin,
            CallableOrigin::Ctor { field_count: 0, .. }
        ) && !callable.arm.scheme.ty.is_concrete()
    })
}

/// Whether a declaration can be LISTED at a bare lookup denoting `candidates`
/// declarations.
///
/// One candidate is `describes_at_lookup`'s disposition unchanged. Several make
/// the turn a §4.1.11 listing, where a result-only-polymorphic nullary
/// constructor is rendered by its own §4.1.2 constructor line — the §1.5.1
/// value display it takes alone is keyed on nothing canonical, so listing
/// through it would reintroduce a tier-first read inside the listing
/// (`design/int/int.md` §3.3). A zero-argument macro remains unlistable: the
/// turn is an expansion (§4.1.6), not a display.
fn lists_at_lookup(entry: &Binding<Code>, candidates: usize) -> bool {
    describes_at_lookup(entry) || (candidates > 1 && is_polymorphic_nullary_ctor(entry))
}

// ---------------------------------------------------------------------------
// Unit tests — the Matrix E recording rule at the writer seam (FIXME 0486)
// ---------------------------------------------------------------------------

/// The stop's `error`, with a withdrawal that failed reported after it
/// (`design/int/s130-src-defects.md` §11.3, *A restore that fails*).
/// Both are of the turn whose input is `turn`, so each is fixed against it
/// before they are joined. The joined error's location states the first's
/// position, and the text states the second's.
fn reported_after(
    turn: &SourceText,
    error: CranelispError,
    failure: Option<CranelispError>,
) -> CranelispError {
    let Some(failure) = failure else {
        return error;
    };
    let (error, failure) = (turn.located(error), turn.located(failure));
    CranelispError::ModuleError {
        message: format!("{}\n{failure}", crate::scheduler::wrapped_message(&error)),
        location: error.location().clone(),
    }
}

#[cfg(test)]
mod execution_wait_tests;

#[cfg(test)]
mod undecided_value_tests;

#[cfg(test)]
mod tests {
    use super::*;

    // design/int/s130-src-defects.md §11.5 item 6 — a prepared unit is dropped
    // unpublished: the live table is as before, so its definition is
    // undefined afterwards and the same definition then publishes as new;
    // a refused unit answers its refusal.
    #[test]
    fn a_prepared_unit_publishes_nothing() {
        use crate::session_v4::{CodegenBehaviour, RunMode, SessionSettings};
        let root = tempfile::tempdir().unwrap();
        let mut s = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: true,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 0,
                run_mode: RunMode::Repl,
            },
            root.path().to_path_buf(),
            "user",
        )
        .expect("test session bootstrap");
        s.set_lib_dirs(Vec::new());
        let unit = |source: &str| {
            cranelisp_frontend::parse(source)
                .unwrap()
                .into_iter()
                .map(|form| crate::scheduler::OriginatedForm {
                    authored: form.clone(),
                    form,
                    expansion: None,
                })
                .collect::<Vec<_>>()
        };
        let table = |s: &CompilerSession| {
            s.shared
                .symbol_tables
                .get(&ModuleFullPath::from("user"))
                .map(|table| format!("{table:?}"))
        };
        let before = table(&s);
        assert!(s.prepare_unit(unit("(defn pz [] 1)")).unwrap().is_ok());
        assert_eq!(table(&s), before, "preparing changed the live table");
        assert!(s.eval("(pz)").is_err(), "a prepared definition is live");
        assert!(
            s.prepare_unit(unit("(defn bad [] (primitives/add-i64 true 1))"))
                .unwrap()
                .is_err()
        );
        assert!(matches!(
            s.eval("(defn pz [] 2)"),
            Ok(Some(EvalResult::Definitions { .. }))
        ));
        s.shutdown();
    }
    use crate::session_v4::Introspection;

    fn repl_session(root: &std::path::Path) -> CompilerSession {
        use crate::session_v4::{CodegenBehaviour, RunMode, SessionSettings};
        let mut s = CompilerSession::new(
            SessionSettings {
                no_color: true,
                no_cache: true,
                codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
                priority_workers: 1,
                nice_workers: 0,
                run_mode: RunMode::Repl,
            },
            root.to_path_buf(),
            "user",
        )
        .expect("test session bootstrap");
        s.set_lib_dirs(Vec::new());
        s
    }

    fn answer(s: &mut CompilerSession, source: &str) -> Option<i64> {
        match s.eval(source) {
            Ok(Some(result @ EvalResult::Val { .. })) => Some(result.value()),
            _ => None,
        }
    }

    fn binding_text(s: &CompilerSession, name: &str) -> Option<String> {
        s.shared
            .symbol_tables
            .get(&ModuleFullPath::from("user"))
            .and_then(|table| table.get(name).map(|binding| format!("{binding:?}")))
    }

    // design/int/s130-src-defects.md §11.5 item 4 — retiring a macro the turn
    // published: no binding, written origin or introspection entry at its
    // name, its slots tombstoned, its owners in the retention pool, and the
    // turn's row dropped. Every other binding, a `defn` and a macro, is
    // unchanged and still answers.
    #[test]
    fn a_retired_checkpoint_leaves_nothing_at_its_name() {
        let root = tempfile::tempdir().unwrap();
        let mut s = repl_session(root.path());
        let user = ModuleFullPath::from("user");
        let gone = fq("user", "gone");
        for source in [
            "(defn other [] 3)",
            "(defmacro keep [] (macros/SexpInt 1))",
            "(defmacro gone [] (macros/SexpInt 2))",
        ] {
            assert!(s.eval(source).is_ok(), "{source}");
        }
        let introspected = |s: &CompilerSession| {
            s.shared
                .introspection
                .as_ref()
                .is_some_and(|map| map.contains_key(&gone))
        };
        let retired = |s: &CompilerSession| {
            s.shared
                .symbol_tables
                .get(&user)
                .unwrap()
                .retired_slots()
                .len()
        };
        let retained = |s: &CompilerSession| s.shared.retained_code.lock().unwrap().len();
        assert!(introspected(&s), "the fixture's macro has an entry");
        let (keep, other) = (binding_text(&s, "keep"), binding_text(&s, "other"));
        let (retired_before, retained_before) = (retired(&s), retained(&s));
        let mut definitions = crate::session_v4::TurnDefinitions::default();
        definitions.record(crate::session_v4::BuiltIdentity::Keyed(gone.clone()), true);
        let checkpoint = crate::process_form::RecordedCheckpoint::new(
            1,
            gone.clone(),
            crate::process_form::PriorMacro::Absent,
        );
        let failure = s.withdraw_after(0, vec![checkpoint], &mut definitions);
        assert!(failure.is_none(), "{failure:?}");
        assert_eq!(binding_text(&s, "gone"), None);
        assert_eq!(
            s.shared
                .symbol_tables
                .get(&user)
                .unwrap()
                .written_origin(&gone.symbol),
            None
        );
        assert!(!introspected(&s), "the introspection entry stays");
        assert!(retired(&s) > retired_before, "no slot was tombstoned");
        assert!(retained(&s) > retained_before, "no owner was retained");
        assert!(definitions.published_symbols().is_empty());
        assert_eq!(binding_text(&s, "keep"), keep);
        assert_eq!(binding_text(&s, "other"), other);
        assert_eq!(answer(&mut s, "(keep)"), Some(1));
        assert_eq!(answer(&mut s, "(other)"), Some(3));
        assert_eq!(answer(&mut s, "(gone)"), None);
        s.shutdown();
    }

    // design/int/s130-src-defects.md §11.5 item 5 — restoring a redefined
    // macro: its form, clause count, declaration order and introspection
    // entry equal the prior's, and it expands as the prior did.
    #[test]
    fn a_restored_checkpoint_equals_its_prior() {
        let root = tempfile::tempdir().unwrap();
        let mut s = repl_session(root.path());
        let user = ModuleFullPath::from("user");
        let m = fq("user", "m");
        assert!(s.eval("(defmacro m [] (macros/SexpInt 1))").is_ok());
        assert!(s.eval("(defn later [] 4)").is_ok());
        let state = |s: &CompilerSession| {
            let table = s.shared.symbol_tables.get(&user).unwrap();
            let Some(cranelisp_types::Decl::Macro(declaration)) =
                table.get("m").map(|binding| &binding.declaration)
            else {
                panic!("m is not a macro");
            };
            (
                declaration.macro_sexp.format_flat(),
                declaration.clauses.len(),
                declaration.seq,
                s.shared
                    .introspection
                    .as_ref()
                    .and_then(|map| map.get(&m).map(|entry| format!("{:?}", *entry))),
            )
        };
        let before = state(&s);
        let prior = s
            .eval_compiler_parts()
            .drive(&user, |ctx| crate::process_form::PriorMacro::of(ctx, &m));
        assert!(s.eval("(defmacro m [] (macros/SexpInt 2))").is_ok());
        assert_ne!(state(&s), before, "the redefinition changed nothing");
        assert_eq!(answer(&mut s, "(m)"), Some(2));
        let mut definitions = crate::session_v4::TurnDefinitions::default();
        let checkpoint = crate::process_form::RecordedCheckpoint::new(1, m.clone(), prior);
        let failure = s.withdraw_after(0, vec![checkpoint], &mut definitions);
        assert!(failure.is_none(), "{failure:?}");
        assert_eq!(state(&s), before);
        assert_eq!(answer(&mut s, "(m)"), Some(1));
        s.shutdown();
    }

    // design/int/s130-src-defects.md §11.2 — a walk's cluster refusal takes
    // part in the one stop: an expression refused by preparing before it is
    // the stop, so a checkpoint between them is withdrawn.
    #[test]
    fn a_walk_cluster_refusal_yields_to_an_earlier_prepared_stop() {
        let root = tempfile::tempdir().unwrap();
        let mut s = repl_session(root.path());
        let error = s
            .eval(
                "(begin (primitives/add-i64 true 1) (defmacro m [] (macros/SexpInt 2)) \
                 (defmacro bad [] (primitives/add-i64 true 1)))",
            )
            .err()
            .expect("the begin stops");
        assert!(error.to_string().contains("Bool"), "{error}");
        assert_eq!(answer(&mut s, "(m)"), None, "m follows the stop");
        s.shutdown();
    }

    // design/int/s130-src-defects.md §11.2, §11.8 — when the prefix cluster
    // is refused, the stop's error is reported first and the loads made from
    // the stopped member on are still discarded.
    #[test]
    fn a_refused_prefix_reports_the_stop_first_and_discards_later_loads() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(root.path().join("extra.cl"), "(defn value [] 5)\n").unwrap();
        let mut s = repl_session(root.path());
        let extra = ModuleFullPath::from("extra");
        let error = s
            .eval(
                "(begin (defn f [] (g)) (primitives/add-i64 true 1) (defn g [] 1) \
                 (extra/value))",
            )
            .err()
            .expect("the begin stops");
        let text = error.to_string();
        let stop = text.find("Bool").expect("the stop's error is reported");
        if let Some(prefix) = text.find("undefined") {
            assert!(stop < prefix, "the stop's error comes first: {text}");
        }
        assert!(
            !s.loaded_modules().contains(&extra),
            "a module loaded after the stop stays loaded: {text}"
        );
        s.shutdown();
    }

    // spec: repl/spec/05-error-presentation.md §5.1 — two errors of one turn
    // joined in one report each show their own scalars of the turn's input, once
    // (`design/int/s130-src-defects.md` §17.3, §17.9 row 3).
    #[test]
    fn joined_errors_of_one_turn_each_show_scalars() {
        let turn = SourceText::of_input("(begin \"é\" (one) (two))");
        let at = |start, end, message: &str| CranelispError::TypeError {
            message: message.to_string(),
            location: ErrorLocation::from_span(Span::new(start, end)),
        };
        let joined = reported_after(&turn, at(12, 17, "first"), Some(at(18, 23, "second")));
        assert_eq!(
            joined.to_string(),
            "module error at 11..16: type error: first\ntype error at 17..22: second"
        );
    }

    // design/int/s130-src-defects.md §11.3, *A restore that fails* — the new
    // macro stays, and the turn still records it as installed.
    #[test]
    fn a_failed_restore_keeps_the_new_macro_recorded() {
        let root = tempfile::tempdir().unwrap();
        let mut s = repl_session(root.path());
        let m = fq("user", "m");
        assert!(s.eval("(defmacro m [] (macros/SexpInt 2))").is_ok());
        let mut definitions = crate::session_v4::TurnDefinitions::default();
        definitions.record(crate::session_v4::BuiltIdentity::Keyed(m.clone()), true);
        let prior =
            crate::process_form::PriorMacro::Bound(Box::new(crate::process_form::BoundMacro {
                form: cranelisp_frontend::parse("(defmacro m [] (no-such-fn))")
                    .unwrap()
                    .remove(0),
                written_origin: None,
                seq: 0,
                introspection: None,
            }));
        let checkpoint = crate::process_form::RecordedCheckpoint::new(1, m.clone(), prior);
        let failure = s.withdraw_after(0, vec![checkpoint], &mut definitions);
        assert!(failure.is_some(), "the restore compiled");
        assert_eq!(definitions.published_symbols(), [m]);
        assert_eq!(answer(&mut s, "(m)"), Some(2));
        s.shutdown();
    }

    /// Releases a table holder's guard, and waits for it, when dropped.
    struct HeldTable {
        release: Option<std::sync::mpsc::Sender<()>>,
        holder: Option<std::thread::JoinHandle<()>>,
    }

    impl Drop for HeldTable {
        fn drop(&mut self) {
            if let Some(release) = self.release.take() {
                let _ = release.send(());
            }
            if let Some(holder) = self.holder.take() {
                holder.join().unwrap();
            }
        }
    }

    /// Hold `module`'s table, and so its shard, on another thread.
    fn hold_table(
        shared: std::sync::Arc<crate::session_v4::SharedState>,
        module: ModuleFullPath,
    ) -> HeldTable {
        let (held_tx, held_rx) = std::sync::mpsc::channel();
        let (release_tx, release_rx) = std::sync::mpsc::channel::<()>();
        let holder = std::thread::spawn(move || {
            let guard = shared.symbol_tables.get_mut(&module).unwrap();
            held_tx.send(()).unwrap();
            let _ = release_rx.recv();
            drop(guard);
        });
        held_rx.recv().unwrap();
        HeldTable {
            release: Some(release_tx),
            holder: Some(holder),
        }
    }

    // spec: design/int/s117-conformance-recovery.md §2.4.1 (row SH-2, the
    // begin-stop row); design/int/s130-src-defects.md §11.2 — a `begin`
    // prepares its definitions and drops that preparation while another
    // thread holds the trait home's shard; the home is released before the
    // units are prepared. The `begin` publishes its `impl`, the home holds
    // one shell for the key, and no refusal is reported.
    #[test]
    fn a_begin_restages_an_impl_whose_prepared_rollback_was_parked() {
        let root = tempfile::tempdir().unwrap();
        std::fs::write(
            root.path().join("h.cl"),
            "(deftrait Size (size [self] primitives/Int))\n",
        )
        .unwrap();
        let mut s = repl_session(root.path());
        let h = ModuleFullPath::from("h");
        assert!(s.eval("(import [h [Size]])").is_ok());
        assert!(s.shared.symbol_tables.contains_key(&h), "h is loaded");
        let held = with_holder(&s, &h);
        let answer = s.eval("(begin (deftype B MkB) (impl Size B (defn size [x] 4)) (h/size MkB))");
        assert!(
            held.load(std::sync::atomic::Ordering::SeqCst),
            "the hold ran"
        );
        let answer = match answer {
            Ok(Some(result)) => result.value(),
            Ok(None) => panic!("the begin answered nothing"),
            Err(error) => panic!("the begin was refused: {error}"),
        };
        assert_eq!(answer, 4);
        let shells = s
            .shared
            .symbol_tables
            .get(&h)
            .unwrap()
            .all_symbols()
            .filter(|(_, binding)| {
                matches!(binding.declaration, cranelisp_types::Decl::ImplShell(_))
            })
            .count();
        assert_eq!(shells, 1, "one shell for the key");
        s.shutdown();
    }

    /// Arm the one-shot hold of `module`'s table around the next prepared
    /// generation's drop; the flag records that it ran.
    fn with_holder(
        s: &CompilerSession,
        module: &ModuleFullPath,
    ) -> std::sync::Arc<std::sync::atomic::AtomicBool> {
        let ran = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let (shared, module, flag) = (
            std::sync::Arc::clone(&s.shared),
            module.clone(),
            std::sync::Arc::clone(&ran),
        );
        *crate::process_form::PREPARED_DROP_HOLD.lock().unwrap() = Some(Box::new(move || {
            flag.store(true, std::sync::atomic::Ordering::SeqCst);
            Box::new(hold_table(shared, module)) as Box<dyn std::any::Any>
        }));
        ran
    }

    fn fq(module: &str, name: &str) -> FQSymbol {
        FQSymbol {
            module: ModuleFullPath::from(module),
            symbol: Symbol::from(name),
        }
    }

    /// A store whose record of `name` holds the form of `text`.
    fn store_with_form(name: &str, text: &str) -> dashmap::DashMap<FQSymbol, Introspection> {
        let m: dashmap::DashMap<FQSymbol, Introspection> = dashmap::DashMap::new();
        m.entry(fq("user", name)).or_default().sexp =
            Some(cranelisp_frontend::parse(text).unwrap().remove(0));
        m
    }

    // spec: repl/spec.md §3.6 (FIXME 0486); design/int/s130-src-defects.md
    // §22.3 — a definition the turn installed records its own text out of the
    // turn, and a redefinition replaces it.
    #[test]
    fn defining_turn_creates_and_updates_source_record() {
        let solo = fq("user", "solo");
        for text in [
            "(defn solo [x] (mul-i64 x 3))",
            "(defn solo [x]\n  ; why\n  (mul-i64 x 4))",
        ] {
            let m = store_with_form("solo", text);
            record_defining_turn_source(Some(&m), std::slice::from_ref(&solo), text, 0);
            assert_eq!(m.get(&solo).unwrap().source.as_deref(), Some(text));
        }
    }

    // spec: repl/spec/15-session-persistence.md §15.4 rule 1;
    // design/int/s125-binary-clean.md §4.2 — a `begin` turn's members each keep
    // their own slice of the turn, wherever the turn starts in its input; a
    // record whose form does not slice out of the turn keeps no text.
    #[test]
    fn a_begin_turn_records_each_members_own_text() {
        let input = "  (begin (defn f [] 1)  (defn g [] 10))";
        let begin = cranelisp_frontend::parse(input).unwrap().remove(0);
        let members = cranelisp_frontend::flatten_begin(begin.clone());
        let m: dashmap::DashMap<FQSymbol, Introspection> = dashmap::DashMap::new();
        m.entry(fq("user", "f")).or_default().sexp = Some(members[0].clone());
        m.entry(fq("user", "g")).or_default().sexp = Some(members[1].clone());
        let mut h = m.entry(fq("user", "h")).or_default();
        h.sexp = Some(
            cranelisp_frontend::parse("(defn h [] 3)")
                .unwrap()
                .remove(0),
        );
        h.source = Some("(defn h [] 3)".to_string());
        drop(h);
        let installed = [fq("user", "f"), fq("user", "g"), fq("user", "h")];
        let start = begin.span().start;
        let src = &input[start as usize..];
        record_defining_turn_source(Some(&m), &installed, src, start);
        let source = |name: &str| m.get(&fq("user", name)).unwrap().source.clone();
        assert_eq!(source("f").as_deref(), Some("(defn f [] 1)"));
        assert_eq!(source("g").as_deref(), Some("(defn g [] 10)"));
        assert_eq!(source("h"), None, "no consistent slice");
    }

    // spec: repl/spec.md §3.6 + §18.4 (FIXME 0486) — Matrix E negative cells:
    // a turn that installed nothing, a lookup or an expression, touches no
    // record and creates none; batch mode (no store) is a no-op.
    #[test]
    fn bare_lookup_neg_never_touches_or_creates_source_record() {
        let solo = fq("user", "solo");
        let m = store_with_form("solo", "(defn solo [x] (mul-i64 x 3))");
        m.get_mut(&solo).unwrap().source = Some("(defn solo [x] (mul-i64 x 3))".to_string());
        record_defining_turn_source(Some(&m), &[], "solo", 0);
        assert_eq!(
            m.get(&solo).unwrap().source.as_deref(),
            Some("(defn solo [x] (mul-i64 x 3))"),
            "a lookup turn must NOT overwrite the authored source"
        );
        // A symbol with no record gets none.
        record_defining_turn_source(Some(&m), &[fq("primitives", "add-i64")], "add-i64", 0);
        assert!(
            !m.contains_key(&fq("primitives", "add-i64")),
            "no record is created"
        );
        assert_eq!(m.len(), 1);
        record_defining_turn_source(None, std::slice::from_ref(&solo), "(defn solo [x] x)", 0);
    }

    // -----------------------------------------------------------------------
    // D2 (S108) — the concreteness discriminator in the bare-symbol gate.
    // A nullary ctor routes to introspection ONLY when its scheme is concrete
    // (spec §4.1.2, e.g. user `Red`); a non-concrete nullary ctor (result-only-
    // polymorphic, e.g. `None`) returns `None` and falls through to the §1.5.1
    // value display. Non-nullary ctors always introspect.
    // -----------------------------------------------------------------------

    use crate::code::SessionSymbolTable;
    use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
    use cranelisp_types::{
        CallableOrigin, CodegenBehaviour, DefnVariant, FQTypeName, Realization, Scheme, SynthSpec,
        TemplateBody, TemplateKind, TypeName, Visibility,
    };
    use std::collections::HashMap as StdHashMap;

    fn d2_session() -> CompilerSession {
        let tmp = tempfile::tempdir().unwrap();
        let settings = SessionSettings {
            no_color: true,
            no_cache: true,
            codegen_behaviour: CodegenBehaviour::InMemoryAndObject,
            priority_workers: 1,
            nice_workers: 1,
            run_mode: RunMode::Repl,
        };
        CompilerSession::new(settings, tmp.keep(), "user").expect("test session bootstrap")
    }

    /// Build a nullary `DefKind::Constructor` Def whose scheme type is the ADT
    /// `type_name` applied to `args` — `args` empty ⇒ concrete, a `Var` arg ⇒
    /// non-concrete.
    fn install_in_user(s: &CompilerSession, name: &str, type_name: &str, args: Vec<Type>) {
        let user = s.current_module_path();
        let fqtn = FQTypeName::new(ModuleFullPath::from("user"), TypeName::from(type_name));
        let scheme = Scheme {
            type_vars: if args.iter().any(|arg| matches!(arg, Type::Var(0))) {
                vec![0]
            } else {
                Vec::new()
            },
            constraints: StdHashMap::new(),
            ty: Type::ADT(fqtn.clone(), args),
        };
        let origin = CallableOrigin::Ctor {
            type_name: fqtn,
            tag: 0,
            field_count: 0,
            type_def: None,
        };
        let variant = DefnVariant {
            params: Vec::new(),
            body: cranelisp_types::Expr::IntLit {
                value: 0,
                span: Span::SYNTHETIC,
                inferred_type: None,
            },
            span: Span::SYNTHETIC,
        };
        let install = |table: &mut SessionSymbolTable| {
            if scheme.ty.is_concrete() {
                let view = cranelisp_types::MonoDefnVariant {
                    name: Symbol::from(name),
                    params: Vec::new(),
                    body: cranelisp_types::test_support::lenient_from_expr(
                        &variant.body,
                        &Default::default(),
                        &Default::default(),
                        &Default::default(),
                    ),
                    span: Span::SYNTHETIC,
                    mode_summary: None,
                };
                table
                    .install_concrete(
                        Symbol::from(name),
                        scheme.clone(),
                        Vec::new(),
                        None,
                        0,
                        origin.clone(),
                        Realization::Body { view, code: None },
                        Some(variant.clone()),
                        Vec::new(),
                        Visibility::Public,
                    )
                    .map(|_| ())
            } else {
                table.install_template(
                    Symbol::from(name),
                    scheme.clone(),
                    Vec::new(),
                    None,
                    0,
                    origin.clone(),
                    TemplateBody::Synth(SynthSpec::new(variant.clone())),
                    TemplateKind::Parametric,
                    Vec::new(),
                    Visibility::Public,
                )
            }
        };
        if let Some(mut table) = s.shared.symbol_tables.get_mut(&user) {
            install(&mut table).expect("constructor fixture installs");
        } else {
            let mut table = SessionSymbolTable::new_with_params(user.clone());
            install(&mut table).expect("constructor fixture installs");
            s.shared.symbol_tables.insert(user, table);
        }
    }

    // A CONCRETE nullary ctor (`Red : user/Color`, no type args) routes to the
    // introspection path — one candidate, never a defining turn — so the caller
    // formats the §4.1.2 definition line `:user/Color user/Color.Red ; deftype`.
    #[test]
    fn concrete_nullary_ctor_routes_to_introspection() {
        let s = d2_session();
        install_in_user(&s, "Red", "Color", Vec::new());
        let out = s.check_bare_symbol_introspection(&Sexp::Symbol(
            "Red".into(),
            Span::SYNTHETIC,
            cranelisp_types::ReferenceScope::Enclosing,
        ));
        match out {
            Some(EvalResult::Candidates { symbols, .. }) => {
                assert_eq!(
                    symbols.iter().map(FQSymbol::to_string).collect::<Vec<_>>(),
                    vec!["user/Red".to_string()],
                    "the concrete nullary ctor lists under its canonical identity"
                );
            }
            Some(_) => panic!("concrete nullary ctor `Red` must introspect, not evaluate"),
            None => {
                panic!("concrete nullary ctor `Red` MUST introspect, not fall to the value path")
            }
        }
    }

    // A NON-CONCRETE nullary ctor (`Nada : ∀a. (user/Opt a)`) is NOT
    // introspected — the gate returns `None`, so the caller falls through to
    // the §1.5.1 polymorphic value display (preserving bare `None`'s behaviour).
    #[test]
    fn non_concrete_nullary_ctor_falls_through_to_value_path() {
        let s = d2_session();
        install_in_user(&s, "Nada", "Opt", vec![Type::Var(0)]);
        let out = s.check_bare_symbol_introspection(&Sexp::Symbol(
            "Nada".into(),
            Span::SYNTHETIC,
            cranelisp_types::ReferenceScope::Enclosing,
        ));
        assert!(
            out.is_none(),
            "non-concrete nullary ctor `Nada` MUST NOT introspect (falls to §1.5.1 \
             value display)"
        );
    }

    // spec: repl/spec/04-self-documentation.md §4.1.11 — SET SIZE decides a
    // value-path member. The same non-concrete nullary ctor that takes the
    // value path alone is LISTED once the spelling denotes several
    // declarations, so a mixed set never reaches the §8.6.5 use-site ambiguity
    // (`design/int/int.md` §3.3). Both legs run over one fixture, so the cell
    // discriminates the set-size condition itself, not two unrelated setups.
    #[test]
    fn polymorphic_nullary_ctor_lists_among_several_candidates() {
        let s = d2_session();
        install_in_user(&s, "Nada", "Opt", vec![Type::Var(0)]);
        assert!(
            s.check_bare_symbol_introspection(&Sexp::Symbol(
                "Nada".into(),
                Span::SYNTHETIC,
                cranelisp_types::ReferenceScope::Enclosing
            ))
            .is_none(),
            "sole candidate: the non-concrete nullary ctor still takes the value path"
        );

        // A second declaration under the same spelling, imported from `n`.
        let n = ModuleFullPath::from("n");
        let mut table = SessionSymbolTable::new_with_params(n.clone());
        let _ = crate::repl::test_support::install_userfn(
            &mut table,
            "Nada",
            Some("function candidate for Nada"),
            Visibility::Public,
        );
        s.shared.symbol_tables.insert(n, table);
        crate::repl::test_support::expose_import(&s, "Nada", "n", "Nada");

        match s.check_bare_symbol_introspection(&Sexp::Symbol(
            "Nada".into(),
            Span::SYNTHETIC,
            cranelisp_types::ReferenceScope::Enclosing,
        )) {
            Some(EvalResult::Candidates { symbols, .. }) => assert_eq!(
                symbols.iter().map(FQSymbol::to_string).collect::<Vec<_>>(),
                vec!["n/Nada".to_string(), "user/Nada".to_string()],
                "every candidate lists, the ctor under its own canonical identity"
            ),
            _ => panic!(
                "a several-candidate set including a non-concrete nullary ctor MUST list \
                 (§4.1.11), not fall through to the §8.6.5 use-site ambiguity"
            ),
        }
    }

    // -----------------------------------------------------------------------
    // E7 (S108) — §17.1 sequential-eval-abandon on the no-agent multi-form
    // path. A multi-form REPL line reaching `eval` (the no-agent path — the
    // classifier routes multi-form to the agent when one is active) is
    // evaluated form-by-form and ABANDONS on the FIRST error, surfacing it as
    // a real `Err` — NOT a fake `Val{0}` whose error-carrying warning the
    // trailing `warnings_mut` assignment then clobbers (the swallow that
    // produced a silent `:Int 0`). An all-green multi-form line evaluates
    // without error.
    // -----------------------------------------------------------------------

    // spec: repl/spec.md §17.1 — a multi-form line whose FIRST form errors
    // returns that form's error directly (not a swallowed value), and abandons
    // before the later form.
    #[test]
    fn multi_form_error_in_first_form_returns_that_error_not_fake_val() {
        let mut s = d2_session();
        match s.eval("foo bar") {
            Err(e) => {
                let msg = e.to_string();
                assert!(
                    msg.contains("undefined variable: foo"),
                    "form-1 error MUST surface `undefined variable: foo`; got: {msg}"
                );
                assert!(
                    !msg.contains("bar"),
                    "abandon-on-first: the later form `bar` MUST NOT be reached/reported; \
                     got: {msg}"
                );
            }
            Ok(_) => panic!(
                "a multi-form line with an error in form 1 MUST return the form-1 error \
                 (Err), not swallow it into a fake `Val{{0}}`"
            ),
        }
    }

    // spec: repl/spec.md §17.1 — abandon-on-FIRST when a GREEN form precedes
    // the error: `2 foo` evaluates `2`, then the undefined-`foo` error MUST
    // still surface as a real `Err` (not a fabricated trailing value line).
    #[test]
    fn multi_form_error_in_second_form_after_green_returns_that_error() {
        let mut s = d2_session();
        match s.eval("2 foo") {
            Err(e) => {
                let msg = e.to_string();
                assert!(
                    msg.contains("undefined variable: foo"),
                    "the form-2 error MUST surface even though a green form precedes it; \
                     got: {msg}"
                );
            }
            Ok(_) => panic!(
                "`2 foo` MUST return the form-2 error (Err), not a swallowed \
                 fake `Val{{0}}` after the green `2`"
            ),
        }
    }

    // spec: repl/spec.md §17.1 — all-green multi-form control: `1 2 3`
    // evaluates without error (the display shape is NOT pinned by §17.1; this
    // asserts only that no error is raised — Wave C must not change the green
    // path).
    #[test]
    fn multi_form_all_green_returns_no_error() {
        let mut s = d2_session();
        assert!(
            s.eval("1 2 3").is_ok(),
            "an all-green multi-form line `1 2 3` MUST evaluate without error"
        );
    }
}

/// What a `begin`'s expansion pass produced: its expanded forms, each with
/// its member, and the member it was refused at, if any.
struct ExpandedBegin {
    forms: Vec<crate::scheduler::OriginatedForm>,
    refused: Option<(crate::process_form::RefusalKind, CranelispError)>,
    entries: crate::process_form::FormEntries,
}

/// Run `work`, a REPL turn's compile walk, on a scoped compile thread of
/// 64 MiB (`COMPILE_STACK_BYTES`) and wait for it
/// (`design/int/concurrency-architecture.md` §2.11, row NL-1). The main thread
/// keeps the session and every program-driver call; only the compile work up
/// to the point the turn is ready to execute moves, so the program's stack is
/// the same in every mode.
pub(crate) fn on_compile_thread<R: Send>(
    work: impl FnOnce() -> R + Send,
) -> Result<R, CranelispError> {
    let failed = |what: String| CranelispError::ModuleError {
        message: what,
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    };
    #[cfg(test)]
    let carried = crate::source_file::hook::Carried::from_here();
    #[cfg(test)]
    let work = || carried.over(work);
    std::thread::scope(|scope| {
        crate::session_v4::compile_thread("repl-turn-compile".to_string())
            .spawn_scoped(scope, work)
            .map_err(|error| failed(format!("cannot start the turn's compile thread: {error}")))?
            .join()
            .map_err(|panic| {
                failed(format!(
                    "the turn's compile thread panicked: {}",
                    crate::worker::panic_message(&panic)
                ))
            })
    })
}

/// The session state the eval thread's [`ModuleCompiler`] is built from
/// ([`CompilerSession::with_eval_compiler`]).
pub(crate) struct EvalCompilerParts<'s> {
    shared: &'s crate::session_v4::SharedState,
    repl_check_state: &'s std::sync::Mutex<Option<CheckState>>,
    lib_dirs: Vec<std::path::PathBuf>,
    platform_dirs: Vec<std::path::PathBuf>,
}

impl EvalCompilerParts<'_> {
    /// Run `drive` with the eval compiler for `module`, the one construction
    /// the REPL eval path and `/mod`'s load share (`design/int/int.md`
    /// §8.5.1). The REPL check state is lent to the compiler and restored
    /// afterwards.
    pub(crate) fn drive<R>(
        &self,
        module: &ModuleFullPath,
        drive: impl FnOnce(&mut ModuleCompiler<'_>) -> R,
    ) -> R {
        let shared = self.shared;
        let repl_cs = self
            .repl_check_state
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .take()
            .unwrap_or_else(|| CheckState::new(module.clone()));
        let mut wctx = ModuleCompiler {
            symbol_tables: &shared.symbol_tables,
            next_type_id: &shared.next_type_id,
            module_aliases: &shared.module_aliases,
            prelude_fallback: &shared.prelude_fallback,
            check_state: repl_cs,
            current_module: module.clone(),
            scheduler: &shared.scheduler,
            typecheck_products: &shared.typecheck_products,
            // D1/D1b: introspection is REPL-only. The store is `Some` only
            // under `RunMode::Repl` (D1b ctor gate), so `.as_ref()` is the
            // single adaptor — `None` in batch, no second discriminator to
            // drift.
            introspection: shared.introspection.as_ref(),
            lib_dirs: &self.lib_dirs,
            platform_dirs: &self.platform_dirs,
            project_root: &shared.project_root,
            shared_state: Some(shared),
            // S93 Invariant SW: the REPL eval thread is the sole orchestrator
            // of its entry module — a dependency gap must NOT move the entry to
            // TypecheckBlocked (the eval thread waits on the dep itself and
            // re-runs from the top).
            eval_driven: true,
            registration: None,
        };
        let result = drive(&mut wctx);
        *self
            .repl_check_state
            .lock()
            .unwrap_or_else(|e| e.into_inner()) = Some(wctx.check_state);
        result
    }
}
