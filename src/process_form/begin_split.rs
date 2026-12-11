//! A REPL `begin`'s walk and the partition of what it expanded
//! (`design/int/s127-module-load-drive.md` §2.3, *A `begin` is refused per
//! form*). The members take the one walk of §2.7 under the in-place policy:
//! the compile thread drives a module, waits and settles where the walk
//! stands, so no state is lost and no call is invoked again. The eval driver
//! then publishes the definitions as one cluster and runs each expression as
//! its own unit.

use std::collections::{BTreeSet, HashSet};

use cranelisp_types::{CranelispError, ErrorLocation, ModuleFullPath, Sexp, Span, TopLevel};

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
    };
    let mut built = BuiltProgram::default();
    let mut forms = Vec::new();
    let refused = match policy.prologue(ctx, members) {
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
}

impl GapPolicy for InPlace<'_> {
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
    fn prologue(&mut self, ctx: &mut ModuleCompiler, members: &[Sexp]) -> Result<(), Refused> {
        loop {
            match run_cluster_prologue(ctx, &self.module, members, ModuleStrategy::Additive) {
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
        Some(Sexp::Symbol(head, _)) if matches!(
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
}
