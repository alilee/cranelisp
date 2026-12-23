//! One walk of a form and its calls' output
//! (`design/int/s127-module-load-drive.md` §2.7), for every mode: a file's
//! top-level forms under `--run`, `--link`, a load or a rebuild; a REPL
//! turn's bare forms; and a `begin`'s members.
//!
//! The walk state is a work list. The walk takes the front item: a form
//! takes §2.3's steps, expand, discover and checkpoint. Expanding a call at a
//! top-level position replaces it by its output: the output's forms go back
//! on the front of the list, followed by the entry end of a written call, so
//! a `defmacro` it emits is checkpointed before the forms after it expand
//! (spec §9.3.4, §9.6). Successive and nested splices are iterative: nothing
//! clones the rest of the list and no frame stays on the stack per sibling.
//! A gap goes to the caller's [`GapPolicy`]: waited in place, or yielded
//! with the list as the continuation, so no call whose output is in the list
//! is invoked again.

use std::collections::{BTreeSet, HashSet, VecDeque};
use std::sync::Arc;

use cranelisp_types::{
    CranelispError, ErrorLocation, FQSymbol, ModuleFullPath, Sexp, Span, TopLevel,
};

use super::begin_split::{
    PendingCheckpoint, PriorMacro, RecordedCheckpoint, RefusalKind, kind_of_written,
};
use super::entry::{self, Open, Recognised};
use super::form_dispatch::{FormKind, classify_form};
use super::macro_resolution::SymbolTableMacroResolver;
use super::{
    AttemptFacts, AuthoredFacts, Built, BuiltProgram, ModuleCompiler, begin_members,
    is_binder_rich_declaration, publish_defmacro, reanchor_expansion_diagnostic,
    record_built_definition, record_turn_definition, without_bodies,
};
use crate::expander::template_scope::{self, ExpansionIds};
use crate::expander::{self, OneStep};
use crate::scheduler::{Expansion, OpenEntry, OriginatedForm, SourceContinuation};
use crate::session_v4::{BuiltIdentity, DefinitionOrigin, EntryKey, MacroCall, TurnDefinitions};
use crate::template_census;

/// One item of the work list.
enum Item {
    /// A form an earlier attempt expanded, built as it stands.
    Expanded(OriginatedForm),
    /// A form to walk, `depth` emitted calls below its written form.
    Walk { form: OriginatedForm, depth: usize },
    /// Where the open entry's output ends.
    EntryEnd,
}

/// What ended a walk before its list emptied.
pub(super) enum Halt {
    /// A gap the yield policy hands back: what remains of the list is the
    /// attempt's continuation.
    Yield { dep: ModuleFullPath, span: Span },
    /// A refusal, with the rule it takes (§2.3, *A refusal*).
    Refused(RefusalKind, CranelispError),
}

/// How a policy answered a gap.
pub(super) enum Met {
    /// Yield the list.
    Yield,
    /// The in-place wait was refused; the policy recorded why.
    Stopped(CranelispError),
}

/// The caller's answer to a gap (§2.7, *One gap rule, two policies*), as
/// `drive_load` takes its `Asker`.
pub(super) trait GapPolicy {
    /// Meet a gap on `dep` at `span`: wait for it, so the walk continues
    /// where it stands, or yield.
    fn meet(
        &mut self,
        ctx: &mut ModuleCompiler<'_>,
        dep: &ModuleFullPath,
        span: Span,
    ) -> Result<(), Met>;

    /// Step 2: discover a fully expanded form's loads. Under the yield
    /// policy the cluster's typecheck gap is the discovery.
    fn discover(&mut self, ctx: &mut ModuleCompiler<'_>, form: &Sexp)
    -> Result<(), CranelispError>;

    /// A written form is entered, the next kept form at `kept`.
    fn enter(&mut self, _kept: usize) {}
}

/// The scheduler's policy: a gap yields the list as the continuation.
pub(super) struct Yielding;

impl GapPolicy for Yielding {
    fn meet(
        &mut self,
        _ctx: &mut ModuleCompiler<'_>,
        _dep: &ModuleFullPath,
        _span: Span,
    ) -> Result<(), Met> {
        Err(Met::Yield)
    }

    fn discover(
        &mut self,
        _ctx: &mut ModuleCompiler<'_>,
        _form: &Sexp,
    ) -> Result<(), CranelispError> {
        Ok(())
    }
}

/// Where the walk's results go: the built program, the attempt's facts, the
/// turn's definitions, and the kept forms in source order, each with its
/// origin. The consumer, a REPL turn's partition or a module's cluster,
/// reads the kept forms; the walk does not know which.
pub(super) struct WalkTarget<'a, 'd> {
    pub(super) module: &'a ModuleFullPath,
    pub(super) built: &'a mut BuiltProgram,
    pub(super) attempt: &'a mut AttemptFacts,
    pub(super) definitions: &'a mut Option<&'d mut TurnDefinitions>,
    pub(super) kept: &'a mut Vec<OriginatedForm>,
}

/// The work list and the entry open on it.
pub(super) struct FormWalk {
    items: VecDeque<Item>,
    open: Option<Open>,
    /// Where the written form being walked began among the kept forms.
    written_start: usize,
    /// The open entry's fully expanded forms, held in walk order until its
    /// end (`design/int/expansion-qualification-scope.md` §5.7).
    held: Vec<OriginatedForm>,
    /// The open entry's checkpointed forms, while the template census
    /// records (`template_census`); empty otherwise.
    census_group: Vec<Sexp>,
}

/// Why one expansion step stopped.
enum Interrupted {
    Yield(ModuleFullPath, Span),
    Error(CranelispError),
}

impl FormWalk {
    /// The walk of `forms`, each written.
    pub(super) fn of_written(forms: &[Sexp]) -> Self {
        let items = forms
            .iter()
            .map(|form| Item::Walk {
                form: written(form.clone()),
                depth: 0,
            })
            .collect();
        FormWalk {
            items,
            open: None,
            written_start: 0,
            held: Vec::new(),
            census_group: Vec::new(),
        }
    }

    /// The walk a continuation resumes: its expanded forms first, then the
    /// forms still to walk, with the entry it left open.
    pub(super) fn of_continuation(continuation: &SourceContinuation) -> Self {
        let expanded = continuation.expanded_count();
        let open = continuation.open_entry();
        let ends_at = open.map(|(end, _)| end);
        let mut items = VecDeque::with_capacity(continuation.forms().len() + 1);
        for (index, form) in continuation.originated_from(0).enumerate() {
            if ends_at == Some(index) {
                items.push_back(Item::EntryEnd);
            }
            items.push_back(if index < expanded {
                Item::Expanded(form)
            } else {
                let depth = continuation.walk_depth(index);
                Item::Walk { form, depth }
            });
        }
        if ends_at.is_some_and(|end| end >= continuation.forms().len()) {
            items.push_back(Item::EntryEnd);
        }
        FormWalk {
            items,
            open: open.map(|(_, entry)| Open::resumed(entry)),
            written_start: 0,
            held: Vec::new(),
            census_group: Vec::new(),
        }
    }

    /// Where the written form the walk stopped in began among the kept forms.
    pub(super) fn written_start(&self) -> usize {
        self.written_start
    }

    /// Walk the list until it empties, a gap yields, or a refusal ends it. A
    /// refusal inside an open entry leaves the entry's key set whole
    /// (step 4).
    pub(super) fn run(
        &mut self,
        ctx: &mut ModuleCompiler<'_>,
        target: &mut WalkTarget<'_, '_>,
        policy: &mut dyn GapPolicy,
    ) -> Result<(), Halt> {
        while let Some(item) = self.items.pop_front() {
            let stepped = match item {
                Item::Expanded(form) => self.rebuild(ctx, target, form),
                Item::Walk { form, depth } => self.step(ctx, target, policy, form, depth),
                Item::EntryEnd => self.end_entry(ctx, target, policy),
            };
            if let Err(halt) = stepped {
                // A refused group keeps none of its forms; a yield records
                // nothing, its pending checkpoints riding the continuation
                // with the open entry (§5.7 step 4).
                if matches!(halt, Halt::Refused(..)) {
                    self.record_checkpoints(target, usize::MAX);
                }
                if matches!(halt, Halt::Refused(..))
                    && let Some(open) = self.open.take()
                {
                    entry::own_settled(ctx, target.module, &open.entry);
                }
                return Err(halt);
            }
        }
        Ok(())
    }

    /// What a yield leaves: the open entry's held forms, expanded and not
    /// yet built (§5.7); the forms still to walk, each with its expansion
    /// depth; and the open entry with the index among them at which it ends.
    /// Expanded forms all precede the first form walked, so none remains.
    #[allow(clippy::type_complexity)] // the continuation's three parts, as `resumed` takes them
    pub(super) fn remaining(
        self,
    ) -> (
        Vec<OriginatedForm>,
        Vec<(OriginatedForm, usize)>,
        Option<(usize, Arc<OpenEntry>)>,
    ) {
        let mut forms = Vec::with_capacity(self.items.len());
        let mut ends_at = None;
        for item in self.items {
            match item {
                Item::Expanded(form) => forms.push((form, 0)),
                Item::Walk { form, depth } => forms.push((form, depth)),
                Item::EntryEnd => ends_at = Some(forms.len()),
            }
        }
        let open = self
            .open
            .map(|open| (ends_at.unwrap_or(forms.len()), Arc::new(open.entry)));
        #[cfg(test)]
        hold_probe::yielded(self.held.len());
        (self.held, forms, open)
    }

    /// Walk one form: a written structural form was handled before the walk
    /// and a written `begin` dissolves into its members; a `defmacro` is
    /// checkpointed; anything else expands one step.
    fn step(
        &mut self,
        ctx: &mut ModuleCompiler<'_>,
        target: &mut WalkTarget<'_, '_>,
        policy: &mut dyn GapPolicy,
        form: OriginatedForm,
        depth: usize,
    ) -> Result<(), Halt> {
        if form.expansion.is_none() {
            self.written_start = target.kept.len();
            policy.enter(self.written_start);
            if self.dissolves(target.module, &form.form)? {
                return Ok(());
            }
        }
        if cranelisp_frontend::is_defmacro(&form.form) {
            return self.checkpoint(ctx, target, policy, form, depth);
        }
        let kind = kind_of_written(&form.form);
        if depth > expander::EXPANSION_DEPTH_LIMIT {
            return Err(Halt::Refused(
                RefusalKind::Member,
                depth_error(&form.authored),
            ));
        }
        // `deftype` and `deftrait` hold declaration binders and type syntax,
        // neither an expression reference: the frontend validates their raw
        // shape before the expansion walk visits any child. A default's body
        // is judged after it.
        if is_binder_rich_declaration(&form.form) {
            crate::worker::build_program_compat(&[without_bodies(&form.form)])
                .map_err(|error| Halt::Refused(kind, error))?;
        }
        // A macro the group has checkpointed is the group's declaration: a
        // template head naming it is read where the group declared it, so the
        // later forms expand against it (§5.4 rule 2, §5.10). Nothing else of
        // the pass runs before the group's release.
        let mut form = form;
        if let Some(open) = self.open.as_ref().filter(|_| form.expansion.is_some()) {
            template_scope::return_checkpointed(&mut form.form, &open.checkpointed_names());
        }
        // A form of the open entry's output steps with the entry's ids, and
        // a step that yields gives its invocations back, so its walk again
        // gives the same names. Any other form steps with ids of its own, made
        // new at each try (§6.1).
        let mut written_ids = None;
        let stepped = match self.open.as_mut().filter(|_| form.expansion.is_some()) {
            Some(open) => {
                let invocations = open.entry.expansion_ids.invocations();
                let ids = &mut open.entry.expansion_ids;
                let stepped = expand_step(ctx, target.module, policy, &form, ids);
                if matches!(stepped, Err(Interrupted::Yield(..))) {
                    open.entry.expansion_ids.restore_invocations(invocations);
                }
                stepped
            }
            None => {
                let ids = written_ids.insert(ExpansionIds::new(target.module, &form.form));
                expand_step(ctx, target.module, policy, &form, ids)
            }
        };
        let (stepped, recognised) = match stepped {
            Ok(expanded) => expanded,
            Err(Interrupted::Yield(dep, span)) => {
                self.items.push_front(Item::Walk { form, depth });
                return Err(Halt::Yield { dep, span });
            }
            Err(Interrupted::Error(error)) => return Err(Halt::Refused(kind, error)),
        };
        target
            .attempt
            .macro_lookup_dependencies
            .extend(recognised.macro_heads.iter().cloned());
        match stepped {
            OneStep::Call {
                fq,
                output,
                declaration,
            } => {
                if let Some(declaration) = declaration {
                    return Err(Halt::Refused(
                        RefusalKind::Cluster,
                        refuse_declaration(&form, &declaration, &fq),
                    ));
                }
                self.splice(
                    ctx,
                    target,
                    (form, depth),
                    (fq, output),
                    (recognised, written_ids),
                )
            }
            OneStep::Expanded(expanded) => self.keep(
                ctx,
                target,
                policy,
                (form, expanded),
                (recognised, written_ids),
            ),
        }
    }

    /// A written structural form is skipped, Pass 0 having handled it; a
    /// written `begin` is replaced by its members, each its own written form
    /// (`design/int/s125-binary-clean.md` §4.2).
    fn dissolves(&mut self, module: &ModuleFullPath, form: &Sexp) -> Result<bool, Halt> {
        let cluster = |error| Halt::Refused(RefusalKind::Cluster, error);
        match classify_form(form, module).map_err(cluster)? {
            FormKind::Import(_)
            | FormKind::Export(_)
            | FormKind::Mod(_)
            | FormKind::Platform(_) => Ok(true),
            FormKind::Defmacro => Ok(false),
            FormKind::Regular if cranelisp_frontend::is_begin(form) => {
                let members = begin_members(form).map_err(cluster)?;
                for member in members.into_iter().rev() {
                    self.items.push_front(Item::Walk {
                        form: written(member),
                        depth: 0,
                    });
                }
                Ok(true)
            }
            FormKind::Regular => Ok(false),
        }
    }

    /// Replace a call by its output, its forms at the front of the list. A
    /// written call opens its entry (step 1) with the call's ids, whose end
    /// follows the output; an emitted call's output joins the entry it is
    /// part of.
    fn splice(
        &mut self,
        ctx: &mut ModuleCompiler<'_>,
        target: &mut WalkTarget<'_, '_>,
        (form, depth): (OriginatedForm, usize),
        (fq, output): (FQSymbol, Sexp),
        (recognised, written_ids): (Recognised, Option<ExpansionIds>),
    ) -> Result<(), Halt> {
        let emitted = cranelisp_frontend::flatten_begin(output);
        let expansion = match &form.expansion {
            Some(expansion) => expansion.clone(),
            None => {
                let call = MacroCall::of(fq, &form.authored);
                let ids = written_ids.expect("a written form steps with ids of its own");
                let open = entry::enter(ctx, target, call, (&form.authored, &emitted), ids)
                    .map_err(|error| Halt::Refused(RefusalKind::Cluster, error))?;
                let expansion = open.entry.expansion.clone();
                self.open = Some(open);
                self.items.push_front(Item::EntryEnd);
                expansion
            }
        };
        if let Some(open) = self.open.as_mut() {
            open.recognise(recognised);
        }
        for emitted in emitted.into_iter().rev() {
            self.items.push_front(Item::Walk {
                form: OriginatedForm {
                    form: emitted,
                    authored: form.authored.clone(),
                    expansion: Some(expansion.clone()),
                },
                depth: depth + 1,
            });
        }
        Ok(())
    }

    /// Keep a fully expanded form. A form of the open entry's output is held
    /// until the entry ends (§5.7). Any other is passed (§5.4) against the
    /// expansion ids of its own step, built, and its loads discovered.
    fn keep(
        &mut self,
        ctx: &mut ModuleCompiler<'_>,
        target: &mut WalkTarget<'_, '_>,
        policy: &mut dyn GapPolicy,
        (form, expanded): (OriginatedForm, Sexp),
        (recognised, ids): (Recognised, Option<ExpansionIds>),
    ) -> Result<(), Halt> {
        if form.expansion.is_some()
            && let Some(open) = self.open.as_mut()
        {
            open.recognise(recognised);
            self.held.push(OriginatedForm {
                form: expanded,
                authored: form.authored,
                expansion: form.expansion,
            });
            return Ok(());
        }
        let mut expanded = expanded;
        let ids = ids.expect("a form outside an open entry steps with ids of its own");
        template_scope::pass_form(&mut expanded, &ids, &HashSet::new());
        let expansion = match form.expansion {
            Some(expansion) => expansion,
            None => written_expansion(
                ctx,
                target,
                (&form.form, &form.authored),
                &expanded,
                recognised,
            ),
        };
        let kept = OriginatedForm {
            form: expanded,
            authored: form.authored,
            expansion: Some(expansion),
        };
        self.build_and_keep(ctx, target, policy, kept)
    }

    /// Build a kept form, discover its loads, define its keys in the open
    /// entry when it is one of the entry's, and keep it.
    fn build_and_keep(
        &mut self,
        ctx: &mut ModuleCompiler<'_>,
        target: &mut WalkTarget<'_, '_>,
        policy: &mut dyn GapPolicy,
        kept: OriginatedForm,
    ) -> Result<(), Halt> {
        let open = self.open.as_mut().filter(|open| open.carries(&kept));
        let of_entry = open.is_some();
        if let Some(open) = open {
            open.note_kept(target.kept.len(), target.built);
        }
        let (kind, keys) = build_walked_form(ctx, target, &kept)
            .map_err(|(kind, error)| Halt::Refused(kind, error))?;
        policy
            .discover(ctx, &kept.form)
            .map_err(|error| Halt::Refused(kind, error))?;
        if of_entry && let Some(open) = self.open.as_mut() {
            for key in keys {
                open.define(key);
            }
        }
        if template_census::enabled() {
            if of_entry {
                self.census_group.push(kept.form.clone());
            } else {
                observe_census(ctx, target.module, std::slice::from_ref(&kept.form), false);
            }
        }
        target.kept.push(kept);
        Ok(())
    }

    /// Build a form an earlier attempt expanded, as it stands, at the
    /// position its expansion recorded.
    fn rebuild(
        &mut self,
        ctx: &mut ModuleCompiler<'_>,
        target: &mut WalkTarget<'_, '_>,
        form: OriginatedForm,
    ) -> Result<(), Halt> {
        if let Some(expansion) = &form.expansion {
            if let Some(position) = expansion.position {
                target.built.inherit_position(&form.authored, position);
            }
            target
                .attempt
                .macro_lookup_dependencies
                .extend(expansion.macro_heads.iter().cloned());
        }
        // A form the open entry carries was held when the walk yielded: it is
        // held again, and passed and built at the entry's end (§5.7).
        if self.open.as_ref().is_some_and(|open| open.carries(&form)) {
            #[cfg(test)]
            hold_probe::reheld();
            self.held.push(form);
            return Ok(());
        }
        // A form of an entry an earlier walk settled: the entry owns its
        // whole key set when this cluster publishes.
        if let Some(expansion) = &form.expansion
            && let DefinitionOrigin::Generated(call) = &expansion.origin
        {
            target.built.own_at_publication(call, &expansion.entry_keys);
        }
        build_walked_form(ctx, target, &form)
            .map_err(|(kind, error)| Halt::Refused(kind, error))?;
        target.kept.push(form);
        Ok(())
    }

    /// Checkpoint a `defmacro`, written or emitted, when it is reached: it
    /// publishes through the ordinary path, so the forms after it expand
    /// against it (§9.3.4, §9.12.1). It is never held.
    fn checkpoint(
        &mut self,
        ctx: &mut ModuleCompiler<'_>,
        target: &mut WalkTarget<'_, '_>,
        policy: &mut dyn GapPolicy,
        mut form: OriginatedForm,
        depth: usize,
    ) -> Result<(), Halt> {
        let cluster = |error| Halt::Refused(RefusalKind::Cluster, error);
        // An emitted `defmacro` is passed when it is reached, against the
        // declarations of the group's forms so far (§5.7 step 2).
        if form.expansion.is_some()
            && let Some(open) = self.open.as_ref()
        {
            let mut group: Vec<Sexp> = self.held.iter().map(|held| held.form.clone()).collect();
            group.push(form.form.clone());
            let mut declared: HashSet<String> =
                template_scope::declarations(&group).into_keys().collect();
            declared.extend(open.checkpointed_names());
            template_scope::pass_form(&mut form.form, &open.entry.expansion_ids, &declared);
        }
        let info = cranelisp_frontend::parse_defmacro(&form.form).map_err(cluster)?;
        let name = FQSymbol {
            module: target.module.clone(),
            symbol: info.name.clone(),
        };
        let open = self.open.as_mut().filter(|_| form.expansion.is_some());
        if let Some(open) = open {
            open.define(EntryKey::Name(info.name.clone()));
        }
        // A turn records the macro's state before the checkpoint, which a
        // stop before it restores (`design/int/s130-src-defects.md` §11.3).
        let prior = target
            .definitions
            .is_some()
            .then(|| PriorMacro::of(ctx, &name));
        loop {
            let facts = self.checkpoint_facts(ctx, target, &form);
            let Some(dep) = publish_defmacro(
                ctx,
                target.module,
                &info,
                &form.form,
                &form.authored,
                facts,
                target.attempt,
            )
            .map_err(cluster)?
            else {
                break;
            };
            let span = form.form.span();
            match policy.meet(ctx, &dep, span) {
                Ok(()) => {}
                Err(Met::Yield) => {
                    self.items.push_front(Item::Walk { form, depth });
                    return Err(Halt::Yield { dep, span });
                }
                Err(Met::Stopped(error)) => return Err(cluster(error)),
            }
        }
        if form.expansion.is_some()
            && let Some(open) = self.open.as_mut()
        {
            open.checkpointed(name.clone());
            if template_census::enabled() {
                self.census_group.push(form.form.clone());
            }
        }
        let pending = PendingCheckpoint {
            held_before: self.held.len(),
            name,
            prior,
        };
        // Inside a group the checkpoint is recorded among the held forms, in
        // source order, when they are built (§5.7).
        match self.open.as_mut().filter(|_| form.expansion.is_some()) {
            Some(open) => open.entry.pending_checkpoints.push(pending),
            None => record_checkpoint(target, pending),
        }
        Ok(())
    }

    /// Record, for the turn, each pending checkpoint that preceded the
    /// `held`th held form.
    fn record_checkpoints(&mut self, target: &mut WalkTarget<'_, '_>, held: usize) {
        let Some(open) = self.open.as_mut() else {
            return;
        };
        let due = open
            .entry
            .pending_checkpoints
            .iter()
            .take_while(|pending| pending.held_before <= held)
            .count();
        for pending in open.entry.pending_checkpoints.drain(..due) {
            record_checkpoint(target, pending);
        }
    }

    /// The facts a checkpoint publishes under: its entry's when it was
    /// emitted, else a written form's at its own position.
    fn checkpoint_facts(
        &self,
        ctx: &ModuleCompiler<'_>,
        target: &mut WalkTarget<'_, '_>,
        form: &OriginatedForm,
    ) -> AuthoredFacts {
        let mut position = || target.built.position_of(ctx, &form.authored);
        match (&form.expansion, &self.open) {
            (Some(_), Some(open)) => open.checkpoint_facts(position),
            (Some(expansion), None) => AuthoredFacts {
                position: expansion.position.unwrap_or_else(position),
                origin: expansion.origin.clone(),
                entry_keys: expansion.entry_keys.clone(),
            },
            (None, _) => AuthoredFacts::written(position()),
        }
    }

    /// Step 3 at the open entry's end: the held forms are passed together
    /// (§5.4, §5.7), then built, discovered and kept in walk order, and the
    /// entry settles.
    fn end_entry(
        &mut self,
        ctx: &mut ModuleCompiler<'_>,
        target: &mut WalkTarget<'_, '_>,
        policy: &mut dyn GapPolicy,
    ) -> Result<(), Halt> {
        let Some(open) = self.open.as_ref() else {
            return Ok(());
        };
        let held = std::mem::take(&mut self.held);
        let (mut forms, origins): (Vec<Sexp>, Vec<_>) = held
            .into_iter()
            .map(|held| (held.form, (held.authored, held.expansion)))
            .unzip();
        template_scope::pass_group(
            &mut forms,
            &open.entry.expansion_ids,
            &open.checkpointed_names(),
        );
        for (index, (form, (authored, expansion))) in forms.into_iter().zip(origins).enumerate() {
            self.record_checkpoints(target, index);
            let kept = OriginatedForm {
                form,
                authored,
                expansion,
            };
            self.build_and_keep(ctx, target, policy, kept)?;
        }
        self.record_checkpoints(target, usize::MAX);
        let Some(open) = self.open.take() else {
            return Ok(());
        };
        let group = std::mem::take(&mut self.census_group);
        observe_census(ctx, target.module, &group, true);
        entry::settle(ctx, target, open).map_err(|error| Halt::Refused(RefusalKind::Cluster, error))
    }
}

/// Record a checkpoint for the turn at the kept forms' current end: its
/// prior state, which a stop before it restores, and its definition.
fn record_checkpoint(target: &mut WalkTarget<'_, '_>, pending: PendingCheckpoint) {
    if let (Some(definitions), Some(prior)) = (target.definitions.as_deref_mut(), pending.prior) {
        definitions.record_checkpoint(RecordedCheckpoint::new(
            target.kept.len(),
            pending.name.clone(),
            prior,
        ));
    }
    record_turn_definition(target.definitions, BuiltIdentity::Keyed(pending.name), true);
}

/// Run the template census over kept forms: one group's when `group`, else
/// one written form.
fn observe_census(ctx: &ModuleCompiler<'_>, module: &ModuleFullPath, forms: &[Sexp], group: bool) {
    if forms.is_empty() {
        return;
    }
    let resolution = template_census::Resolution {
        symbol_tables: ctx.symbol_tables,
        module_aliases: ctx.module_aliases,
        prelude_fallback: ctx.prelude_fallback,
    };
    template_census::observe(&resolution, module, forms, group);
}

/// A written form, its own origin, not yet expanded.
fn written(form: Sexp) -> OriginatedForm {
    OriginatedForm {
        authored: form.clone(),
        form,
        expansion: None,
    }
}

/// The expansion a written form that is not a call establishes: its calls
/// in expression positions expanded, at its own position.
fn written_expansion(
    ctx: &ModuleCompiler<'_>,
    target: &mut WalkTarget<'_, '_>,
    (form, authored): (&Sexp, &Sexp),
    expanded: &Sexp,
    recognised: Recognised,
) -> Arc<Expansion> {
    Arc::new(Expansion {
        expanded: (expanded != form).then(|| expanded.clone()),
        origin: DefinitionOrigin::Written,
        entry_keys: Vec::new(),
        macros_used: recognised.macros_used,
        macro_heads: recognised.macro_heads,
        position: ctx
            .introspection
            .is_some()
            .then(|| target.built.position_of(ctx, authored)),
    })
}

/// Expand `form` one step, meeting a gap on an unloaded qualified head under
/// `policy`. Calls in expression positions expand recursively (int §6.8);
/// a call at the form's own head is invoked once and its output returned.
fn expand_step(
    ctx: &mut ModuleCompiler<'_>,
    module: &ModuleFullPath,
    policy: &mut dyn GapPolicy,
    form: &OriginatedForm,
    ids: &mut ExpansionIds,
) -> Result<(OneStep, Recognised), Interrupted> {
    let (tables, aliases, fallback, scheduler, shared) = (
        ctx.symbol_tables,
        ctx.module_aliases,
        ctx.prelude_fallback,
        ctx.scheduler,
        ctx.shared_state,
    );
    let origin_span = form.expansion.is_some().then(|| form.authored.span());
    let mut met = None;
    let mut wait = |dep: &ModuleFullPath, span: Span| match policy.meet(ctx, dep, span) {
        Ok(()) => Ok(()),
        Err(answer) => {
            met = Some((answer, dep.clone(), span));
            Err(interrupted())
        }
    };
    let mut resolver = SymbolTableMacroResolver {
        symbol_tables: tables,
        current_module: module.clone(),
        module_aliases: aliases,
        prelude_fallback: fallback,
        scheduler,
        shared_state: shared,
        blocked_on_fq_module: None,
        macro_lookup_dependencies: BTreeSet::new(),
        recognised_macros: BTreeSet::new(),
        waiter: Some(&mut wait),
        expansion_ids: ids,
    };
    let stepped = expander::expand_one_step(form.form.clone(), &mut resolver, origin_span);
    let macro_heads = std::mem::take(&mut resolver.macro_lookup_dependencies);
    let recognised = std::mem::take(&mut resolver.recognised_macros);
    drop(resolver);
    if let Some((answer, dep, span)) = met {
        return Err(match answer {
            Met::Yield => Interrupted::Yield(dep, span),
            Met::Stopped(error) => Interrupted::Error(error),
        });
    }
    let stepped = stepped.map_err(Interrupted::Error)?;
    let macros_used = recognised
        .into_iter()
        .filter(|fq| fq.module == *module)
        .collect();
    Ok((
        stepped,
        Recognised {
            macros_used,
            macro_heads,
        },
    ))
}

/// The error an interrupted expansion returns through the expander; the
/// walk reads what interrupted it instead.
fn interrupted() -> CranelispError {
    CranelispError::ModuleError {
        message: "the expansion stopped at a gap".to_string(),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    }
}

/// Refuse the call `form` to `emitter`, whose clause wrote `declaration`
/// (§5.5), located at the written call. An emitted call names the written
/// call's macro too.
fn refuse_declaration(
    form: &OriginatedForm,
    declaration: &Sexp,
    emitter: &FQSymbol,
) -> CranelispError {
    let written_macro = match form.expansion.as_deref().map(|e| &e.origin) {
        Some(DefinitionOrigin::Generated(call)) => call.macro_name(),
        _ => emitter,
    };
    let error =
        expander::emitted_declaration_error(declaration, emitter, written_macro, Span::SYNTHETIC);
    reanchor_expansion_diagnostic(error, form.authored.span(), &form.authored)
}

fn depth_error(authored: &Sexp) -> CranelispError {
    CranelispError::MacroError {
        message: format!(
            "macro expansion depth limit ({}) exceeded",
            expander::EXPANSION_DEPTH_LIMIT
        ),
        location: ErrorLocation::from_span(authored.span()),
    }
}

/// Build one fully expanded form that is not a call, from what its expansion
/// established: record its definitions for the turn, stage them with their
/// records, and re-anchor a build error in an expansion to the written form
/// (FIXME 0650). Returns the rule a later refusal of the form takes and the
/// keys its definitions record under.
fn build_walked_form(
    ctx: &ModuleCompiler<'_>,
    target: &mut WalkTarget<'_, '_>,
    form: &OriginatedForm,
) -> Result<(RefusalKind, Vec<EntryKey>), (RefusalKind, CranelispError)> {
    let unexpanded;
    let expansion = match form.expansion.as_deref() {
        Some(expansion) => expansion,
        None => {
            unexpanded = Expansion {
                expanded: None,
                origin: DefinitionOrigin::Written,
                entry_keys: Vec::new(),
                macros_used: Vec::new(),
                macro_heads: BTreeSet::new(),
                position: None,
            };
            &unexpanded
        }
    };
    let generated =
        !matches!(expansion.origin, DefinitionOrigin::Written) || expansion.expanded.is_some();
    let built =
        crate::worker::build_program_compat(std::slice::from_ref(&form.form)).map_err(|error| {
            let error = if generated {
                reanchor_expansion_diagnostic(error, form.authored.span(), &form.authored)
            } else {
                error
            };
            (kind_of_written(&form.form), error)
        })?;
    let kind = if built.iter().any(|top| !matches!(top, TopLevel::Expr(_))) {
        RefusalKind::Cluster
    } else {
        RefusalKind::Member
    };
    if kind == RefusalKind::Member && !ctx.eval_driven {
        return Err((kind, file_expression_error(&form.authored)));
    }
    let keys = built
        .iter()
        .filter_map(|top| crate::save::entry_key_of(top, target.module))
        .collect();
    record_built_definition(target.module, &built, target.definitions)
        .map_err(|error| (kind, error))?;
    target.built.extend(
        ctx,
        target.module,
        Built {
            authored_origin: &form.authored,
            expanded: expansion.expanded.as_ref(),
            origin: expansion.origin.clone(),
            entry_keys: &expansion.entry_keys,
            macros_used: &expansion.macros_used,
            forms: built,
        },
    );
    Ok((kind, keys))
}

/// A module file holds definitions and declarations; a top-level
/// expression, written or emitted by a call, is admitted only at the REPL
/// (spec §2.1). Located at the written form.
fn file_expression_error(authored: &Sexp) -> CranelispError {
    CranelispError::ModuleError {
        message: "a top-level expression is admitted only at the REPL; a module file \
                  holds definitions and declarations (spec §2.1)"
            .to_string(),
        location: ErrorLocation::from_span(authored.span()),
    }
}

#[cfg(test)]
mod gensym_name_tests;
#[cfg(test)]
mod hold_tests;
#[cfg(test)]
mod module_phase_tests;
#[cfg(test)]
mod unexpanded_declaration_tests;

/// What a module row observes of the hold across a yield (§5.9 row 11): the
/// forms held when a walk yielded, and the forms held again on resume.
#[cfg(test)]
pub(super) mod hold_probe {
    use std::sync::atomic::{AtomicUsize, Ordering};

    pub(crate) static HELD_AT_YIELD: AtomicUsize = AtomicUsize::new(0);
    pub(crate) static REHELD: AtomicUsize = AtomicUsize::new(0);

    pub(super) fn yielded(held: usize) {
        HELD_AT_YIELD.fetch_add(held, Ordering::Relaxed);
    }

    pub(super) fn reheld() {
        REHELD.fetch_add(1, Ordering::Relaxed);
    }
}
