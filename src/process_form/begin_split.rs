//! A REPL `begin`'s walk and the partition of what it expanded
//! (`design/int/s127-module-load-drive.md` §2.3, *A `begin` is refused per
//! form*). The members take the one walk of §2.7 under the in-place policy:
//! the compile thread drives a module, waits and settles where the walk
//! stands, so no state is lost and no call is invoked again. The eval driver
//! then publishes the definitions as one cluster and runs each expression as
//! its own unit.

use std::collections::{BTreeSet, HashSet};

use cranelisp_types::{
    CranelispError, Decl, ErrorLocation, FQSymbol, ModuleFullPath, Sexp, Span, TopLevel,
};

use super::dependency::{Asker, Drive};
use super::form_walk::{FormWalk, GapPolicy, Halt, Met, WalkTarget};
use super::{
    BuiltProgram, ExpandedPrefix, ModuleCompiler, ModuleStrategy, drive_module_dep,
    run_cluster_prologue,
};
use crate::scheduler::{OriginatedForm, SourceContinuation};
use crate::session_v4::TurnDefinitions;

/// What the walk of a `begin` left: the forms of the members it completed,
/// each with its origin, the refusal that ended it, and the modules loaded at
/// its last passing settle, the point a refusal discards back to.
pub(crate) struct WalkOutcome {
    pub(crate) forms: Vec<OriginatedForm>,
    pub(crate) refused: Option<WalkRefusal>,
    pub(crate) loaded_before: HashSet<ModuleFullPath>,
    /// The reference point at which the walk entered each written form.
    pub(crate) entries: FormEntries,
}

/// The modules loaded as the walk entered each written form, by the position
/// its first kept form takes (`design/int/s130-src-defects.md` §11.8): a stop
/// discards back to its member's entry.
#[derive(Default)]
pub(crate) struct FormEntries(Vec<(usize, HashSet<ModuleFullPath>)>);

impl FormEntries {
    fn enter(&mut self, kept: usize, loaded: &HashSet<ModuleFullPath>) {
        self.0.push((kept, loaded.clone()));
    }

    /// The reference point of the member whose first kept form is at
    /// `start`: the last written form entered there, since every member
    /// entered before it at the same position kept nothing.
    pub(crate) fn at(&self, start: usize) -> Option<&HashSet<ModuleFullPath>> {
        self.0
            .iter()
            .rev()
            .find(|(kept, _)| *kept == start)
            .map(|(_, loaded)| loaded)
    }
}

/// The refusal that ended a walk, and the rule it takes.
pub(crate) struct WalkRefusal {
    pub(crate) kind: RefusalKind,
    pub(crate) stop: WalkStop,
}

/// Which rule a refusal takes (§2.3, *A refusal*).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum RefusalKind {
    /// A definition, written or emitted at any depth, or a checkpoint: no
    /// non-macro definition of the `begin` publishes.
    Cluster,
    /// An expression, or a call refused before it produced output: its
    /// member is refused whole, and the members before it stand.
    Member,
}

/// What stopped the walk: a load its wait or settle refused, which the eval
/// thread records, or an error.
pub(crate) enum WalkStop {
    Load(ModuleFullPath),
    Error(CranelispError),
}

/// Walk `members`, the flattened members of a `begin` entered in `module`,
/// waiting in place for each load. `held` is the failed set at the turn's
/// start; `loaded_before` the modules loaded then. A refused member's forms
/// are dropped; the members before it stand.
pub(crate) fn walk_begin(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    members: &[Sexp],
    reference: (&BTreeSet<ModuleFullPath>, HashSet<ModuleFullPath>),
    definitions: &mut TurnDefinitions,
) -> WalkOutcome {
    let (held, loaded_before) = reference;
    let empty = SourceContinuation::source(Vec::new());
    let mut attempt =
        ExpandedPrefix::resuming(&empty, ctx.scheduler.readiness_observation()).attempt;
    let mut policy = InPlace {
        module: module.clone(),
        held,
        loaded_before,
        stop: None,
        entries: FormEntries::default(),
    };
    let mut built = BuiltProgram::default();
    let mut forms = Vec::new();
    let refused = match policy.prologue(ctx, members, definitions) {
        Err(refusal) => Some(refusal),
        Ok(()) => {
            let mut walk = FormWalk::of_written(members);
            let mut definitions = Some(definitions);
            let mut target = WalkTarget {
                module,
                built: &mut built,
                attempt: &mut attempt,
                definitions: &mut definitions,
                kept: &mut forms,
            };
            let walked = walk.run(ctx, &mut target, &mut policy);
            match walked {
                Ok(()) => None,
                Err(Halt::Refused(kind, error)) => {
                    forms.truncate(walk.written_start());
                    Some((kind, error))
                }
                Err(Halt::Yield { dep, span }) => {
                    Some((RefusalKind::Cluster, yielded_in_place(&dep, span)))
                }
            }
        }
    };
    let refused = refused.map(|(kind, error)| WalkRefusal {
        kind,
        stop: policy.stop.take().unwrap_or(WalkStop::Error(error)),
    });
    WalkOutcome {
        forms,
        refused,
        loaded_before: policy.loaded_before,
        entries: policy.entries,
    }
}

/// A refusal met before the walk: its rule and the error, which stands in
/// for the walk's `stop` when one was recorded.
type Refused = (RefusalKind, CranelispError);

/// The in-place policy: the compile thread drives each gap's module, waits
/// and settles, and the walk continues where it stands.
struct InPlace<'h> {
    module: ModuleFullPath,
    held: &'h BTreeSet<ModuleFullPath>,
    loaded_before: HashSet<ModuleFullPath>,
    stop: Option<WalkStop>,
    entries: FormEntries,
}

impl GapPolicy for InPlace<'_> {
    fn enter(&mut self, kept: usize) {
        self.entries.enter(kept, &self.loaded_before);
    }

    fn meet(
        &mut self,
        ctx: &mut ModuleCompiler<'_>,
        dep: &ModuleFullPath,
        span: Span,
    ) -> Result<(), Met> {
        self.wait(ctx, dep, span).map_err(Met::Stopped)
    }

    /// Drive, wait for and settle every module a fully expanded form's
    /// qualified symbols name, in any position (§2.3, *The walk*, step 2).
    fn discover(
        &mut self,
        ctx: &mut ModuleCompiler<'_>,
        form: &Sexp,
    ) -> Result<(), CranelispError> {
        let references =
            super::dependency::qualified_references(ctx.module_aliases, &self.module, form);
        let mut seen = BTreeSet::new();
        for (dep, span) in references {
            if dep == self.module
                || crate::cache::dependency_record::is_compiler_owned(&dep)
                || ctx.symbol_tables.contains_key(&dep)
                || !seen.insert(dep.clone())
            {
                continue;
            }
            self.wait_resolved(ctx, &dep, span)?;
        }
        Ok(())
    }
}

impl InPlace<'_> {
    /// Wait in place for `dep`: drive it, then wait for the module the
    /// drive names and settle.
    fn wait(
        &mut self,
        ctx: &mut ModuleCompiler,
        dep: &ModuleFullPath,
        span: Span,
    ) -> Result<(), CranelispError> {
        let driven = match drive_module_dep(ctx, &self.module, dep, span) {
            Ok(driven) => driven,
            Err(error) => {
                self.stop = Some(WalkStop::Error(error));
                return Err(stopped());
            }
        };
        self.block_on(ctx, &driven)
    }

    /// Wait for `driven` and settle. A passing settle is the next reference
    /// point; a refusal is recorded as the walk's stop.
    fn block_on(
        &mut self,
        ctx: &mut ModuleCompiler,
        driven: &ModuleFullPath,
    ) -> Result<(), CranelispError> {
        let Some(shared) = ctx.shared_state else {
            return Err(stopped());
        };
        let waited = shared
            .scheduler
            .wait_module_declaration_ready_blocking(driven);
        shared.scheduler.clear_dep_edge(&self.module);
        shared.scheduler.wait_no_load_in_flight();
        if waited.is_err() || !shared.scheduler.failed_modules().is_subset(self.held) {
            self.stop = Some(WalkStop::Load(driven.clone()));
            return Err(stopped());
        }
        self.loaded_before = crate::session_v4::loaded_snapshot(shared);
        Ok(())
    }

    /// Drive `dep` until it resolves, waiting in place for each module the
    /// drive names: a mount's owner first, then the reference itself, which
    /// the owner may not provide (spec §8.4.4). A module named twice ends
    /// the retry, leaving the reference to the form's check.
    fn wait_resolved(
        &mut self,
        ctx: &mut ModuleCompiler,
        dep: &ModuleFullPath,
        span: Span,
    ) -> Result<(), CranelispError> {
        let mut waited = BTreeSet::new();
        loop {
            let driven =
                match super::dependency::drive_load(ctx, &self.module, dep, Asker::Reference, span)
                {
                    Ok(Drive::Ready(_)) => return Ok(()),
                    Ok(Drive::Wait(driven)) => driven,
                    Err(error) => {
                        self.stop = Some(WalkStop::Error(error));
                        return Err(stopped());
                    }
                };
            if !waited.insert(driven.clone()) {
                return Ok(());
            }
            self.block_on(ctx, &driven)?;
        }
    }

    /// The turn's prologue, waiting in place for what it loads.
    fn prologue(
        &mut self,
        ctx: &mut ModuleCompiler,
        members: &[Sexp],
        definitions: &mut TurnDefinitions,
    ) -> Result<(), Refused> {
        loop {
            match run_cluster_prologue(
                ctx,
                &self.module,
                (members, None),
                (ModuleStrategy::Additive, None),
                Some(&mut *definitions),
            ) {
                Ok(None) => return Ok(()),
                Ok(Some(dep)) => self
                    .wait(ctx, &dep, Span::SYNTHETIC)
                    .map_err(|error| (RefusalKind::Cluster, error))?,
                Err(error) => return Err((RefusalKind::Cluster, error)),
            }
        }
    }
}

/// The in-place policy never yields; a yield reaching here is internal.
fn yielded_in_place(dep: &ModuleFullPath, span: Span) -> CranelispError {
    CranelispError::ModuleError {
        message: format!("internal: the in-place walk yielded on '{dep}'"),
        location: ErrorLocation::from_span(span),
    }
}

/// The error a recorded stop stands behind.
fn stopped() -> CranelispError {
    CranelispError::ModuleError {
        message: "the walk stopped at a refused load".to_string(),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    }
}

/// A form's rule before it is expanded: a written definition's or an
/// expression's.
pub(super) fn kind_of_written(form: &Sexp) -> RefusalKind {
    if is_written_definition(form) {
        RefusalKind::Cluster
    } else {
        RefusalKind::Member
    }
}

/// What a `begin`'s expanded forms split into: the definitions, published as
/// one cluster, and the expressions, each its own unit, in source order.
pub(crate) struct BeginPartition {
    pub(crate) definitions: Vec<OriginatedForm>,
    pub(crate) expressions: Vec<OriginatedForm>,
}

/// Partition `forms` without expanding them again. The reader folds an
/// annotation into the form it binds, so each form is one unit.
pub(crate) fn partition_expanded(forms: Vec<OriginatedForm>) -> BeginPartition {
    let mut partition = BeginPartition {
        definitions: Vec::new(),
        expressions: Vec::new(),
    };
    for form in forms {
        if is_definition(&form.form) {
            partition.definitions.push(form);
        } else {
            partition.expressions.push(form);
        }
    }
    partition
}

/// Where a `begin` stops (`design/int/s130-src-defects.md` §11.2): its first
/// refused form in walk order, by position among the kept forms, with the
/// rule and error of that refusal. A walk refusal stands at the end of the
/// kept forms, since the walk kept only the forms before it.
pub(crate) struct BeginStop {
    pub(crate) position: usize,
    pub(crate) kind: RefusalKind,
    pub(crate) error: CranelispError,
}

impl BeginStop {
    /// The stop among `refusals`: the earliest.
    pub(crate) fn first(refusals: impl IntoIterator<Item = BeginStop>) -> Option<BeginStop> {
        refusals.into_iter().min_by_key(|stop| stop.position)
    }

    /// The position of the first form of the stopped member, whose entry is
    /// the reference point its discard returns to.
    pub(crate) fn member_entry(&self, forms: &[OriginatedForm]) -> usize {
        member_start(forms, self.position)
    }

    /// The forms that stand when the `begin` stops here: none for a cluster
    /// stop, whose refusal publishes no definition and runs no expression,
    /// and for a member stop, those of the members before the stopped one,
    /// which is refused whole.
    pub(crate) fn standing(&self, forms: &[OriginatedForm]) -> usize {
        match self.kind {
            RefusalKind::Cluster => 0,
            RefusalKind::Member => member_start(forms, self.position),
        }
    }
}

/// One macro checkpoint a turn's walk published: its position among the
/// kept forms when it published, the macro's name and the macro's state just
/// before (`design/int/s130-src-defects.md` §11.3, *What the walk records*).
pub(crate) struct RecordedCheckpoint {
    position: usize,
    name: FQSymbol,
    prior: PriorMacro,
}

impl RecordedCheckpoint {
    pub(crate) fn new(position: usize, name: FQSymbol, prior: PriorMacro) -> Self {
        RecordedCheckpoint {
            position,
            name,
            prior,
        }
    }

    pub(crate) fn name(&self) -> &FQSymbol {
        &self.name
    }
}

/// A checkpoint inside a group, not yet recorded for the turn: it is recorded
/// at the group's release, among the held forms, after the `held_before`
/// forms held before it (`design/int/expansion-qualification-scope.md` §5.7
/// step 4). It rides a continuation with the open entry.
#[derive(Debug, Clone)]
pub(crate) struct PendingCheckpoint {
    pub(crate) held_before: usize,
    pub(crate) name: FQSymbol,
    pub(crate) prior: Option<PriorMacro>,
}

/// A macro's state just before a checkpoint published it: absent, or bound
/// by a prior declaration.
#[derive(Debug, Clone)]
pub(crate) enum PriorMacro {
    Absent,
    Bound(Box<BoundMacro>),
}

/// A prior macro declaration, as its restore needs it: its `defmacro` form,
/// written origin and declaration order, and its introspection entry.
#[derive(Debug, Clone)]
pub(crate) struct BoundMacro {
    pub(crate) form: Sexp,
    pub(crate) written_origin: Option<Span>,
    pub(crate) seq: u64,
    pub(crate) introspection: Option<crate::session_v4::Introspection>,
}

impl PriorMacro {
    /// The state of `name` in the live tables now.
    pub(crate) fn of(ctx: &ModuleCompiler<'_>, name: &FQSymbol) -> PriorMacro {
        let Some(table) = ctx.symbol_tables.get(&name.module) else {
            return PriorMacro::Absent;
        };
        let Some(Decl::Macro(declaration)) = table
            .get(name.symbol.as_ref())
            .map(|binding| &binding.declaration)
        else {
            return PriorMacro::Absent;
        };
        PriorMacro::Bound(Box::new(BoundMacro {
            form: declaration.macro_sexp.clone(),
            written_origin: table.written_origin(&name.symbol),
            seq: declaration.seq,
            introspection: ctx
                .introspection
                .and_then(|map| map.get(name).map(|entry| entry.clone())),
        }))
    }
}

/// How one checkpoint is withdrawn: a macro that was absent is retired, one
/// that was bound is restored.
pub(crate) enum Withdrawal {
    Retire(FQSymbol),
    Restore(FQSymbol, Box<BoundMacro>),
}

impl Withdrawal {
    pub(crate) fn name(&self) -> &FQSymbol {
        match self {
            Withdrawal::Retire(name) | Withdrawal::Restore(name, _) => name,
        }
    }
}

/// The withdrawals a stop at kept position `stop` takes (§11.3): every
/// checkpoint after it, in reverse publication order, so each sees the macro
/// layer as it stood when its checkpoint published. A checkpoint at or
/// before the stop stays.
pub(crate) fn withdrawal_plan(
    checkpoints: Vec<RecordedCheckpoint>,
    stop: usize,
) -> Vec<Withdrawal> {
    checkpoints
        .into_iter()
        .rev()
        .filter(|checkpoint| checkpoint.position > stop)
        .map(|checkpoint| match checkpoint.prior {
            PriorMacro::Absent => Withdrawal::Retire(checkpoint.name),
            PriorMacro::Bound(prior) => Withdrawal::Restore(checkpoint.name, prior),
        })
        .collect()
}

/// Where a unit's check refused among its kept `forms`, when every form is
/// one unit (§11.4): the form whose authored span holds the error, else the
/// first.
pub(crate) fn locate_unit_refusal(forms: &[OriginatedForm], error: &CranelispError) -> usize {
    let every: Vec<usize> = (0..forms.len()).collect();
    locate_cluster_refusal(forms, &every, error)
}

/// The definitions and expressions of `forms`, by position.
pub(crate) fn definition_positions(forms: &[OriginatedForm]) -> (Vec<usize>, Vec<usize>) {
    (0..forms.len()).partition(|&position| is_definition(&forms[position].form))
}

/// The kept form a cluster's refusal belongs to: the first definition whose
/// authored form holds the error's location, so an emitted form's error,
/// re-anchored to its member's call, takes the first form of that member. An
/// error with no location, or none held, takes the first definition.
pub(crate) fn locate_cluster_refusal(
    forms: &[OriginatedForm],
    definitions: &[usize],
    error: &CranelispError,
) -> usize {
    let at = error.location().span;
    let held = |position: &&usize| {
        let authored = forms[**position].authored.span();
        at != Span::SYNTHETIC && authored.start <= at.start && at.end <= authored.end
    };
    definitions
        .iter()
        .find(held)
        .or(definitions.first())
        .copied()
        .unwrap_or(0)
}

/// The position of the first form of the member that produced the form at
/// `position`: every form one member produces shares its authored form.
fn member_start(forms: &[OriginatedForm], position: usize) -> usize {
    let Some(stopped) = forms.get(position) else {
        return position.min(forms.len());
    };
    let mut start = position;
    while start > 0 && forms[start - 1].authored == stopped.authored {
        start -= 1;
    }
    start
}

/// Whether an expanded form builds as a definition: the frontend decides.
fn is_definition(form: &Sexp) -> bool {
    crate::worker::build_program_compat(std::slice::from_ref(form))
        .is_ok_and(|built| built.iter().any(|top| !matches!(top, TopLevel::Expr(_))))
}

/// Whether a written member is written as a definition, before it expands.
fn is_written_definition(member: &Sexp) -> bool {
    let Sexp::List(items, _) = member else {
        return false;
    };
    matches!(
        items.first(),
        Some(Sexp::Symbol(head, _, _)) if matches!(
            head.as_str(),
            "defn" | "defn-" | "defmacro" | "defmacro-" | "deftype" | "deftype-"
                | "deftrait" | "deftrait-" | "impl"
        )
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn written(src: &str) -> Vec<OriginatedForm> {
        cranelisp_frontend::parse(src)
            .unwrap()
            .into_iter()
            .map(|form| OriginatedForm {
                authored: form.clone(),
                form,
                expansion: None,
            })
            .collect()
    }

    // design/int/s127-module-load-drive.md §2.3 item 3 — the definitions
    // form one cluster and each expression is its own unit, in source order.
    #[test]
    fn a_partition_keeps_expressions_in_order_and_gathers_definitions() {
        let partition =
            partition_expanded(written("(f 1) (defn h [] 1) (deftype T [:Int n]) (g 2)"));
        let texts = |forms: &[OriginatedForm]| {
            forms
                .iter()
                .map(|form| form.form.format_flat())
                .collect::<Vec<_>>()
        };
        assert_eq!(
            texts(&partition.definitions),
            vec!["(defn h [] 1)", "(deftype T [:Int n])"]
        );
        assert_eq!(texts(&partition.expressions), vec!["(f 1)", "(g 2)"]);
    }

    // design/int/s127-module-load-drive.md §2.3, *A refusal* — before it
    // expands, a written definition or `defmacro` takes the cluster's rule
    // and anything else, a call included, its member's.
    #[test]
    fn a_written_forms_rule_is_its_head() {
        let forms = written("(defn h [] 1) (defmacro m [] 1) (p.c/f) (make-g) 1");
        let kinds: Vec<RefusalKind> = forms
            .iter()
            .map(|form| kind_of_written(&form.form))
            .collect();
        assert_eq!(
            kinds,
            [
                RefusalKind::Cluster,
                RefusalKind::Cluster,
                RefusalKind::Member,
                RefusalKind::Member,
                RefusalKind::Member
            ]
        );
    }

    fn stop(position: usize, kind: RefusalKind) -> BeginStop {
        BeginStop {
            position,
            kind,
            error: CranelispError::ModuleError {
                message: format!("refused at {position}"),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            },
        }
    }

    // design/int/s130-src-defects.md §11.5 item 1 — no refusal gives no stop;
    // each refusal alone gives it; a preparation refusal before the walk's
    // wins; the rule is the refused form's.
    #[test]
    fn a_begins_stop_is_its_first_refusal() {
        assert!(BeginStop::first(Vec::new()).is_none());
        let walk = || stop(4, RefusalKind::Member);
        let alone = BeginStop::first([walk()]).unwrap();
        assert_eq!((alone.position, alone.kind), (4, RefusalKind::Member));
        let first = BeginStop::first([walk(), stop(1, RefusalKind::Cluster)]).unwrap();
        assert_eq!((first.position, first.kind), (1, RefusalKind::Cluster));
        let first = BeginStop::first([stop(2, RefusalKind::Member), walk()]).unwrap();
        assert_eq!((first.position, first.kind), (2, RefusalKind::Member));
    }

    // design/int/s130-src-defects.md §11.2 — a member stop keeps the forms of
    // the members before it and refuses its member whole; a cluster stop
    // keeps nothing. Negative: an expression's stop never keeps its own
    // member's earlier forms.
    #[test]
    fn a_stop_keeps_the_members_before_it() {
        let mut forms = written("(defn a [] 1) (f)");
        let member = written("(make-two)").remove(0).authored;
        for form in written("(defn b [] 2) (g)") {
            forms.push(OriginatedForm {
                authored: member.clone(),
                ..form
            });
        }
        assert_eq!(stop(3, RefusalKind::Member).standing(&forms), 2);
        assert_eq!(stop(1, RefusalKind::Member).standing(&forms), 1);
        assert_eq!(stop(4, RefusalKind::Member).standing(&forms), 4);
        assert_eq!(stop(2, RefusalKind::Cluster).standing(&forms), 0);
    }

    // design/int/s130-src-defects.md §11.5 item 2 — a written definition's
    // error locates its form; an emitted form's re-anchored error the first
    // form of its member; an unlocated error the first definition.
    #[test]
    fn a_cluster_refusal_locates_its_form() {
        let mut forms = written("(defn a [] 1) (defn b [] true)");
        let call = written("      (make-two)").remove(0).authored;
        for form in written("(defn c [] 3) (defn d [] 4)") {
            forms.push(OriginatedForm {
                authored: call.clone(),
                ..form
            });
        }
        let (definitions, expressions) = definition_positions(&forms);
        assert_eq!(definitions, [0, 1, 2, 3]);
        assert!(expressions.is_empty());
        let at = |span: Span| CranelispError::TypeError {
            message: "refused".to_string(),
            location: ErrorLocation::from_span(span),
        };
        let b = forms[1].authored.span();
        assert_eq!(locate_cluster_refusal(&forms, &definitions, &at(b)), 1);
        assert_eq!(
            locate_cluster_refusal(&forms, &definitions, &at(call.span())),
            2
        );
        assert_eq!(
            locate_cluster_refusal(&forms, &definitions, &at(Span::SYNTHETIC)),
            0
        );
    }

    // design/int/s130-src-defects.md §11.5 item 3 — the withdrawal plan: the
    // checkpoints after the stop, in reverse publication order, each retired
    // or restored by its prior state. Negative: none at or before the stop.
    #[test]
    fn a_withdrawal_plan_takes_the_checkpoints_after_the_stop_in_reverse() {
        let name = |symbol: &str| FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: cranelisp_types::Symbol::from(symbol),
        };
        let bound = |seq: u64| {
            PriorMacro::Bound(Box::new(BoundMacro {
                form: written("(defmacro m [] 1)").remove(0).form,
                written_origin: None,
                seq,
                introspection: None,
            }))
        };
        let checkpoints = || {
            vec![
                RecordedCheckpoint::new(0, name("a"), PriorMacro::Absent),
                RecordedCheckpoint::new(1, name("b"), bound(4)),
                RecordedCheckpoint::new(2, name("c"), PriorMacro::Absent),
                RecordedCheckpoint::new(2, name("d"), bound(7)),
            ]
        };
        let planned = |stop: usize| -> Vec<(String, Option<u64>)> {
            withdrawal_plan(checkpoints(), stop)
                .into_iter()
                .map(|withdrawal| match withdrawal {
                    Withdrawal::Retire(name) => (name.symbol.to_string(), None),
                    Withdrawal::Restore(name, prior) => (name.symbol.to_string(), Some(prior.seq)),
                })
                .collect()
        };
        assert_eq!(
            planned(0),
            [
                ("d".to_string(), Some(7)),
                ("c".to_string(), None),
                ("b".to_string(), Some(4)),
            ]
        );
        assert_eq!(
            planned(1),
            [("d".to_string(), Some(7)), ("c".to_string(), None)]
        );
        assert!(planned(2).is_empty(), "a checkpoint at the stop stays");
        assert!(planned(5).is_empty());
    }

    // design/int/s130-src-defects.md §11.4 — a single-form unit's refusal is
    // located among all its kept forms: the form holding the error, else the
    // first, whatever its kind.
    #[test]
    fn a_unit_refusal_locates_among_every_kept_form() {
        let forms = written("(f) (defn a [] 1) (g true)");
        let at = |span: Span| CranelispError::TypeError {
            message: "refused".to_string(),
            location: ErrorLocation::from_span(span),
        };
        assert_eq!(
            locate_unit_refusal(&forms, &at(forms[2].authored.span())),
            2
        );
        assert_eq!(locate_unit_refusal(&forms, &at(Span::SYNTHETIC)), 0);
        assert_eq!(locate_unit_refusal(&[], &at(Span::SYNTHETIC)), 0);
    }

    // design/int/s130-src-defects.md §11.8 — the reference point is the one at
    // the stopped member's entry: a module first loaded by a form after it is
    // in the discard set, one loaded before it is not.
    #[test]
    fn a_stop_discards_back_to_its_members_entry() {
        let loaded = |names: &[&str]| -> HashSet<ModuleFullPath> {
            names
                .iter()
                .map(|name| ModuleFullPath::from(*name))
                .collect()
        };
        let mut entries = FormEntries::default();
        entries.enter(0, &loaded(&[]));
        entries.enter(1, &loaded(&["early"]));
        // A `defmacro` member keeps nothing; the next member enters at the
        // same position, after its load.
        entries.enter(1, &loaded(&["early", "macro-dep"]));
        entries.enter(2, &loaded(&["early", "macro-dep", "late"]));
        let reference = entries.at(1).expect("the stopped member was entered");
        assert!(reference.contains(&ModuleFullPath::from("macro-dep")));
        assert!(!reference.contains(&ModuleFullPath::from("late")));
        assert_eq!(entries.at(0), Some(&loaded(&[])));
        assert!(entries.at(3).is_none());
    }
}
