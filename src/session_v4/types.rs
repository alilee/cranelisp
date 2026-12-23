// session_v4::types — data-transfer + pure-helper layer (S87 §2.1).
//
// Every value type the binary surface passes around (settings, results,
// introspection DTOs, symbol-display DTOs, the run-mode enum) plus the leaf
// pure functions (`parens_balanced`, the dedup/extract/comment/type helpers,
// the worker-count clamp). Zero session-state dependency — all are `&self`-free
// or operate on borrowed args. Moved verbatim from `session_v4.rs` (S87 §2.1).

use std::collections::BTreeSet;
use std::path::PathBuf;

use crate::source_text::{ReadSource, SourceText};
use cranelisp_types::{
    CodegenBehaviour, CranelispError, ErrorLocation, FQSymbol, ModuleFullPath, Sexp, Span, Symbol,
    TopLevel, Type, Warning, WrittenTraitImpl,
};

// ---------------------------------------------------------------------------
// RunMode (D1 ruling — design/arch/d1-introspection-repl-only.md §4)
// ---------------------------------------------------------------------------

/// Which CLI verb launched this session — the explicit run-mode carrier that
/// replaces the `introspection.is_some()` proxy (D1 ruling §4).
///
/// `RunMode` is an **int-internal** property of the running session; it is NOT
/// a `cranelisp-types` boundary type (frontend / typecheck / backend never see
/// it). It is deliberately **distinct** from backend's
/// `CompileMode::{Interactive, Batch, Release}` codegen-strategy axis (which
/// governs GOT-indirect-vs-direct codegen, not REPL-vs-batch session
/// behaviour). Do not conflate the two.
///
/// Two consumers:
/// - `populates_introspection()` — introspection is a REPL slash-command
///   facility (`/sig`, `/doc`, `/source`, `/clif`) and is populated ONLY in
///   `Repl` mode. The compile pipeline reads nothing from it; compile-necessary
///   data (macro `sexp`) lives on the symbol table.
/// - `is_repl()` — the platform layout-hash gate's REPL discriminator (REPL
///   warns-and-loads on drift; `--run`/`--link` refuse).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RunMode {
    /// `cranelisp` with no/REPL target — interactive prompt; populates
    /// introspection; layout-hash drift WARNS-AND-LOADS.
    Repl,
    /// `cranelisp --run <file>` — batch execute then `process::exit`;
    /// no introspection; layout-hash drift REFUSES. `cranelisp --test <file>`
    /// compiles in this mode too, then runs the program's tests instead of
    /// `main`.
    Run,
    /// `cranelisp --link <file>` — produce a standalone executable;
    /// no introspection; layout-hash drift REFUSES.
    Link,
}

impl RunMode {
    /// Introspection is REPL-only.
    pub fn populates_introspection(self) -> bool {
        matches!(self, RunMode::Repl)
    }

    /// The layout-hash gate's `is_repl` discriminator (REPL warns; Run/Link
    /// refuse).
    pub fn is_repl(self) -> bool {
        matches!(self, RunMode::Repl)
    }
}

// ---------------------------------------------------------------------------
// SessionSettings (pipeline-v4.md §10)
// ---------------------------------------------------------------------------

/// Session configuration. CLI flags override cranelisp.toml values.
pub struct SessionSettings {
    pub no_color: bool,
    pub no_cache: bool,
    pub codegen_behaviour: CodegenBehaviour,
    pub priority_workers: usize,
    pub nice_workers: usize,
    /// Which CLI verb launched the session (D1 ruling §4). Threaded onto
    /// `SharedState.run_mode`; the explicit REPL-vs-batch signal replacing the
    /// `introspection.is_some()` proxy.
    pub run_mode: RunMode,
}

// ---------------------------------------------------------------------------
// CommandResult (pipeline-v4.md §6.1)
// ---------------------------------------------------------------------------

/// Result of processing a REPL input line through `process_commands`.
pub enum CommandResult {
    /// Blank line, comment, or side-effect-only command.
    Nothing,
    /// Session should exit.
    Quit,
    /// Command that produces displayable output (e.g., /sig, /list).
    Final(String),
    /// Raw source text to submit for compilation.
    Compile(String),
}

// ---------------------------------------------------------------------------
// EvalResult (pipeline-v4.md §6.2)
// ---------------------------------------------------------------------------

/// Result of evaluating one input via `CompilerSession::eval()`.
///
/// Either an ordered batch of published definitions, a display-only candidate
/// listing, or a computed value. Every variant carries zero or more
/// warnings.
pub enum EvalResult {
    /// A genuine definition turn. Every symbol introduced by the entered
    /// statement is retained in emitted order; the producer invariant is that
    /// `symbols` is non-empty. This avoids selecting one arbitrary "primary"
    /// definition when a macro invocation emits several definitions.
    Definitions {
        symbols: Vec<FQSymbol>,
        warnings: Vec<Warning>,
    },
    /// A display-only lookup: every in-scope canonical candidate the entered
    /// spelling denotes (`repl/spec/04-self-documentation.md` §4.1.11), each
    /// rendered by its own §4.1 class rule.
    ///
    /// Introspection is not definition, and this variant carries identities
    /// only — no `defined` flag to get wrong, and no single type to invent for
    /// a set. That makes the Matrix E recording rule (FIXME 0486,
    /// `design/int/s102-defect-wave.md` §7.3) hold by construction: a lookup
    /// cannot write the turn's text over the authored `(defn …)` form that
    /// `/info` and `/source` serve, and cannot trigger §15.1 regeneration.
    Candidates {
        symbols: Vec<FQSymbol>,
        warnings: Vec<Warning>,
    },
    /// An expression was evaluated to a value.
    ///
    /// The value is NOT a loose `(i64, Type)` pair: it rides the ONE
    /// program-result owner (`design/int/result-owner.md` §4.2), armed across
    /// this boundary so the REPL driver can format it first and release it
    /// exactly once afterwards. `value()` / `ty()` read THROUGH the owner —
    /// there is no second copy of the owned word to leak or double-release.
    Val {
        result: crate::result_owner::OwnedProgramResult,
        warnings: Vec<Warning>,
    },
    /// A syntactically bare polymorphic value whose type is known but which
    /// cannot be executed because its `(expression)` wrapper is a slot-less
    /// template. The REPL renders the authored value form by introspection;
    /// no runtime word or program-result owner is fabricated.
    DisplayValue {
        ty: Type,
        form: Sexp,
        warnings: Vec<Warning>,
    },
}

/// Stack-owned collection of the definitions emitted by one entered REPL
/// statement. Macro checkpoints can become durable before the ordinary HM
/// batch, so each row records whether its own publication boundary has
/// completed. An `impl` row is recorded by its form and keyed at publication
/// ([`Self::settle`]). The collection never enters shared/session state.
#[derive(Default)]
pub(crate) struct TurnDefinitions {
    rows: Vec<TurnDefinition>,
    /// The declarations (`import`, `export`, `mod`, `platform`) installed on
    /// the module's table, by Pass 0 or the prologue.
    declarations: Declarations,
    /// Each macro checkpoint the turn's walk published, in publication
    /// order, with the macro's state before it
    /// (`design/int/s130-src-defects.md` §11.3).
    checkpoints: Vec<crate::process_form::RecordedCheckpoint>,
    /// Where the unit's check refused, among its kept forms, when the walk
    /// completed and the check did not (§11.4).
    check_refused_at: Option<usize>,
    /// Each child the unit's own `mod` forms declared.
    children: Vec<DeclaredChild>,
    /// Each child whose body the turn wrote and that stands failed: declared,
    /// and not driven (`design/int/s130-src-defects.md` §35, *A typed form*).
    failed_children: std::collections::BTreeSet<ModuleFullPath>,
}

/// One child a unit's `mod` declared on sight, with what a refusal needs to
/// leave no trace of it (`design/int/s130-src-defects.md` §33).
pub(crate) struct DeclaredChild {
    pub(crate) decl: cranelisp_types::ModDecl,
    /// The parent's declaration of the name before the unit, if it had one.
    pub(crate) before: Option<cranelisp_types::ModDecl>,
    /// The drive of the child answered ready in this unit.
    completed: bool,
}

impl DeclaredChild {
    /// The declaration as the turn's record holds it.
    pub(crate) fn declaration(decl: &cranelisp_types::ModDecl) -> (u32, u32, String) {
        (decl.span.start, decl.span.end, format!("mod {}", decl.name))
    }
}

/// The declaration forms a turn installed, each by its place and its text. A
/// form tried again, and a `mod` recorded on sight and then handled, is one
/// declaration.
pub(crate) type Declarations = std::collections::BTreeSet<(u32, u32, String)>;

struct TurnDefinition {
    identity: BuiltIdentity,
    published: bool,
}

impl TurnDefinitions {
    /// Each of `declarations` was installed on the module's table.
    pub(crate) fn declare(&mut self, declarations: Declarations) {
        self.declarations.extend(declarations);
    }

    /// The unit declares `decl`, where its parent held `before`. A retry sees
    /// the form again; the first sight holds what was there before the unit.
    pub(crate) fn declare_child(
        &mut self,
        decl: &cranelisp_types::ModDecl,
        before: Option<cranelisp_types::ModDecl>,
    ) {
        self.declarations.insert(DeclaredChild::declaration(decl));
        if self.child(&decl.name).is_none() {
            self.children.push(DeclaredChild {
                decl: decl.clone(),
                before,
                completed: false,
            });
        }
    }

    fn child(&mut self, name: &cranelisp_types::ModuleName) -> Option<&mut DeclaredChild> {
        self.children
            .iter_mut()
            .find(|child| child.decl.name == *name)
    }

    /// `child`, whose body the turn wrote, stands failed: the unit declares it.
    pub(crate) fn accept_failed_child(&mut self, child: ModuleFullPath) {
        self.failed_children.insert(child);
    }

    pub(crate) fn accepts_failed_child(&self, child: &ModuleFullPath) -> bool {
        self.failed_children.contains(child)
    }

    /// The drive of `name` answered ready; a child another unit declared is
    /// not this unit's.
    pub(crate) fn child_completed(&mut self, name: &cranelisp_types::ModuleName) {
        if let Some(child) = self.child(name) {
            child.completed = true;
        }
    }

    /// The unit was refused: take each child it declared whose `mod` did not
    /// complete. The turn did not declare it.
    pub(crate) fn take_refused_children(&mut self) -> Vec<DeclaredChild> {
        let (kept, refused): (Vec<_>, Vec<_>) = std::mem::take(&mut self.children)
            .into_iter()
            .partition(|child| child.completed);
        self.children = kept;
        for child in &refused {
            self.declarations
                .remove(&DeclaredChild::declaration(&child.decl));
        }
        refused
    }

    /// Record a checkpoint the walk published at `position` among the kept
    /// forms. One turn publishes a name once, so a name already recorded
    /// keeps its first record, whose prior state is the turn's start.
    pub(crate) fn record_checkpoint(
        &mut self,
        checkpoint: crate::process_form::RecordedCheckpoint,
    ) {
        if !self
            .checkpoints
            .iter()
            .any(|recorded| recorded.name() == checkpoint.name())
        {
            self.checkpoints.push(checkpoint);
        }
    }

    /// The checkpoints recorded so far, in publication order, leaving none.
    pub(crate) fn take_checkpoints(&mut self) -> Vec<crate::process_form::RecordedCheckpoint> {
        std::mem::take(&mut self.checkpoints)
    }

    /// The unit's check refused at `position` among its kept forms.
    pub(crate) fn refuse_check_at(&mut self, position: usize) {
        self.check_refused_at = Some(position);
    }

    /// Where the unit's check refused, if it did.
    pub(crate) fn check_refused_at(&self) -> Option<usize> {
        self.check_refused_at
    }

    /// Drop the row of a definition the turn withdrew: the turn did not
    /// install it.
    pub(crate) fn forget(&mut self, symbol: &FQSymbol) {
        self.rows
            .retain(|row| !matches!(&row.identity, BuiltIdentity::Keyed(keyed) if keyed == symbol));
    }

    pub(crate) fn record(&mut self, identity: BuiltIdentity, published: bool) {
        if let Some(existing) = self.rows.iter_mut().find(|row| row.identity == identity) {
            existing.published |= published;
            return;
        }
        self.rows.push(TurnDefinition {
            identity,
            published,
        });
    }

    /// Key every `impl` row from its writer record, in place, so the receipt
    /// keeps the emitted order. Rows that settle to one identity merge.
    pub(crate) fn settle(&mut self, identities: &ImplIdentities) -> Result<(), CranelispError> {
        let mut settled: Vec<TurnDefinition> = Vec::with_capacity(self.rows.len());
        for row in self.rows.drain(..) {
            let identity = BuiltIdentity::Keyed(identities.key_of(&row.identity)?);
            match settled.iter_mut().find(|kept| kept.identity == identity) {
                Some(kept) => kept.published |= row.published,
                None => settled.push(TurnDefinition {
                    identity,
                    published: row.published,
                }),
            }
        }
        self.rows = settled;
        Ok(())
    }

    /// Mark an ordinary batch published without inventing receipt rows. Every
    /// symbol must already have been recorded at its emitted position; a
    /// missing row means the source-order collector and typed program diverged.
    pub(crate) fn mark_published(&mut self, symbols: &[FQSymbol]) -> bool {
        let row_for = |row: &TurnDefinition, symbol: &FQSymbol| matches!(&row.identity, BuiltIdentity::Keyed(keyed) if keyed == symbol);
        if symbols
            .iter()
            .any(|symbol| !self.rows.iter().any(|row| row_for(row, symbol)))
        {
            return false;
        }
        for symbol in symbols {
            if let Some(row) = self.rows.iter_mut().find(|row| row_for(row, symbol)) {
                row.published = true;
            }
        }
        true
    }

    pub(crate) fn published_symbols(&self) -> Vec<FQSymbol> {
        self.rows
            .iter()
            .filter(|row| row.published)
            .filter_map(|row| match &row.identity {
                BuiltIdentity::Keyed(symbol) => Some(symbol.clone()),
                BuiltIdentity::Impl(_) => None,
            })
            .collect()
    }
}

/// One root's saved file as a reload plan read it, once: the read's result
/// with its parse, and the source state that read implies
/// (`design/int/s130-src-defects.md` §2). The plan's declaration phase makes
/// it and the root's rebuild consumes it, so the declarations and the rebuilt
/// body come from one text.
#[derive(Debug)]
pub(crate) struct SavedText {
    /// `None` when there is no file: it is missing, or the text was kept.
    pub(crate) state: Option<crate::watch::FileState>,
    pub(crate) read: std::io::Result<(
        std::sync::Arc<SourceText>,
        Result<ReadSource, CranelispError>,
    )>,
}

impl SavedText {
    pub(crate) fn read(file: &std::path::Path) -> Self {
        let read = std::fs::read_to_string(file);
        let state = crate::watch::FileState::of_read(&read);
        let read = read.map(|text| {
            let text = SourceText::of_file(file, text);
            (std::sync::Arc::clone(&text), text.read())
        });
        SavedText { state, read }
    }

    /// The text `module` is compiled from, each inline `mod` in it moved to its
    /// child's own file (`design/int/s130-src-defects.md` §35), and the loaded
    /// children whose files that changed.
    pub(crate) fn settled(
        self,
        shared: &super::SharedState,
        module: &ModuleFullPath,
        file: &std::path::Path,
    ) -> (Self, Vec<(ModuleFullPath, std::path::PathBuf)>) {
        let Ok((source, Ok(_))) = &self.read else {
            return (self, Vec::new());
        };
        match shared.settle_inline_mods(module, file, source.as_str().to_string()) {
            Ok(settled) => {
                let text = SourceText::of_file(file, settled.text);
                let read = Ok((std::sync::Arc::clone(&text), text.read()));
                let state = settled.state;
                (
                    SavedText {
                        state: Some(state),
                        read,
                    },
                    settled.loaded,
                )
            }
            Err(error) => {
                let read = Ok((std::sync::Arc::clone(source), Err(error)));
                (
                    SavedText {
                        state: self.state,
                        read,
                    },
                    Vec::new(),
                )
            }
        }
    }

    /// The parsed forms, when the file was read and parsed.
    pub(crate) fn parsed(&self) -> Option<&[Sexp]> {
        match &self.read {
            Ok((_, Ok(source))) => Some(source.forms()),
            _ => None,
        }
    }
}

/// The source of a module whose file is missing, kept from the reload that first
/// displaces its table until a rebuild of it succeeds
/// (`design/int/s130-src-defects.md` §23.8).
#[derive(Debug)]
pub(crate) struct UnsavedText {
    /// The text a save would have written, or why it could not be rendered.
    source: Result<String, String>,
    /// The names of the saved files whose reloads displaced the module.
    saves: BTreeSet<String>,
}

impl UnsavedText {
    pub(crate) fn new(source: Result<String, String>) -> Self {
        UnsavedText {
            source,
            saves: BTreeSet::new(),
        }
    }

    pub(crate) fn reloaded_for(&mut self, saves: &[(ModuleFullPath, std::path::PathBuf)]) {
        self.saves.extend(
            saves
                .iter()
                .map(|(module, file)| file_display_name(file, module).to_string()),
        );
    }

    /// Why the module stands failed when a rebuild from this text fails.
    pub(crate) fn failure_cause(&self) -> FailureCause {
        match &self.source {
            Ok(_) => FailureCause::Unsaved(self.saves.iter().cloned().collect()),
            Err(reason) => FailureCause::SourceUnavailable(reason.clone()),
        }
    }

    /// The text as a rebuild reads a saved file's. It implies no state of a
    /// file, and its errors name none.
    pub(crate) fn read(&self) -> Result<SavedText, CranelispError> {
        match &self.source {
            Ok(source) => {
                let text = SourceText::of_input(source);
                Ok(SavedText {
                    state: None,
                    read: Ok((std::sync::Arc::clone(&text), text.read())),
                })
            }
            Err(reason) => Err(CranelispError::ModuleError {
                message: reason.clone(),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            }),
        }
    }
}

/// What one REPL turn installed, across all its units: every definition a
/// unit published, a macro checkpoint included, and every declaration that was
/// recorded (`design/int/session-persistence.md` §1.1). The session
/// regenerates its backing file from it once, at the turn's end, whatever the
/// answer; the answer's formatter confirms its definitions from it.
#[derive(Debug, Default)]
pub(crate) struct TurnRecord {
    installed: Vec<FQSymbol>,
    declarations: Declarations,
}

impl TurnRecord {
    /// Record every definition `unit` published, in emitted order, and any
    /// declaration it installed.
    pub(crate) fn absorb(&mut self, unit: &TurnDefinitions) {
        self.declarations.extend(unit.declarations.iter().cloned());
        for symbol in unit.published_symbols() {
            if !self.installed.contains(&symbol) {
                self.installed.push(symbol);
            }
        }
    }

    /// Add what a later part of the same turn installed.
    pub(crate) fn merge(&mut self, later: TurnRecord) {
        self.declarations.extend(later.declarations);
        for symbol in later.installed {
            if !self.installed.contains(&symbol) {
                self.installed.push(symbol);
            }
        }
    }

    pub(crate) fn installed_anything(&self) -> bool {
        !self.declarations.is_empty() || !self.installed.is_empty()
    }

    /// What of the turn a failed save loses, as REPL §15.1 words it, with its
    /// pronoun.
    pub(crate) fn unsaved(&self) -> (&'static str, &'static str) {
        unsaved_words(self.installed.len(), self.declarations.len())
    }

    /// The declarations the turn installed.
    pub(crate) fn declarations(&self) -> &Declarations {
        &self.declarations
    }

    /// The definitions the turn installed, in emitted order.
    pub(crate) fn installed(&self) -> &[FQSymbol] {
        &self.installed
    }
}

/// The words for `definitions` and `declarations` that are not saved, and
/// their pronoun (`repl/spec/15-session-persistence.md` §15.1).
fn unsaved_words(definitions: usize, declarations: usize) -> (&'static str, &'static str) {
    match (definitions, declarations) {
        (0, 1) => ("the declaration is not saved", "it"),
        (0 | 1, 0) => ("the definition is not saved", "it"),
        (0, _) => ("the declarations are not saved", "them"),
        (_, 0) => ("the definitions are not saved", "them"),
        (_, _) => ("the definitions and declarations are not saved", "them"),
    }
}

/// What a module's file is written from (`design/int/s130-src-defects.md`
/// §32, *One held text*): the text that last compiled or was written, with
/// the declarations typed since, and what is owed to the file.
#[derive(Debug, Default)]
pub(crate) struct HeldText {
    /// The registration the text was taken from.
    pub(crate) from: Option<std::sync::Arc<SourceText>>,
    /// The text, or `None` while the module has none the session accepted:
    /// it never compiled, and its file could not be read.
    pub(crate) text: Option<String>,
    /// The file's text as the session last accepted it: read and compiled,
    /// or written from the held text or the table.
    pub(crate) accepted: Option<String>,
    /// The definitions whose write has failed since the last that worked.
    pub(crate) definitions: BTreeSet<FQSymbol>,
    /// The declarations owed: the turns', and each typed child's `mod`.
    pub(crate) declarations: Declarations,
    pub(crate) mods: Vec<cranelisp_types::ModDecl>,
    /// This turn owed something to the file.
    pub(crate) fresh: bool,
}

impl HeldText {
    pub(crate) fn owes(&self) -> bool {
        !(self.definitions.is_empty() && self.declarations.is_empty() && self.mods.is_empty())
    }

    /// The error's words for everything owed.
    pub(crate) fn unsaved(&self) -> (&'static str, &'static str) {
        unsaved_words(
            self.definitions.len(),
            self.declarations.len() + self.mods.len(),
        )
    }

    /// The file holds what is owed.
    pub(crate) fn paid(&mut self) {
        self.definitions.clear();
        self.declarations.clear();
        self.mods.clear();
    }
}

/// The canonical identity one built top-level definition form introduces, as
/// the build stage knows it (`design/int/int.md` §6.13).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum BuiltIdentity {
    /// A `defn`, `deftrait` or `deftype`, keyed by its declared name at build.
    Keyed(FQSymbol),
    /// An `impl`, keyed only once typecheck has written its record: by the
    /// one writer record that carries the form's authored label.
    Impl(ImplForm),
}

/// An `impl` form awaiting its writer record: its authored label, and the
/// form's span for the invariant error when no single record carries it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ImplForm {
    label: Symbol,
    span: Span,
}

/// The identity a built top-level form introduces; `None` for an expression.
/// Derived from the typed top-level representation, never from spelling
/// conventions or an ambient symbol-table scan.
pub(crate) fn definition_identity(
    module: &ModuleFullPath,
    top: &TopLevel,
) -> Option<BuiltIdentity> {
    let keyed = |symbol: Symbol| {
        Some(BuiltIdentity::Keyed(FQSymbol {
            module: module.clone(),
            symbol,
        }))
    };
    match top {
        TopLevel::Defn(defn) => keyed(defn.name.clone()),
        TopLevel::TraitDecl(trait_decl) => keyed(Symbol::from(trait_decl.name.to_string())),
        TopLevel::TypeDef { name, .. } => keyed(Symbol::from(name.to_string())),
        TopLevel::TraitImpl(trait_impl) => Some(BuiltIdentity::Impl(ImplForm {
            label: trait_impl.authored_label(),
            span: trait_impl.span,
        })),
        TopLevel::Expr(_) => None,
    }
}

/// The canonical identity of a written implementation: its writer module and
/// the settled pair, held injectively by the types-owned key.
pub(crate) fn impl_identity(record: &WrittenTraitImpl) -> FQSymbol {
    FQSymbol {
        module: record.impl_module.clone(),
        symbol: cranelisp_types::trait_impl_key(&record.impl_type, &record.trait_name),
    }
}

/// What a keyed read of a writer's records by an authored label found.
#[derive(Debug)]
pub(crate) enum ImplRecordMatch<'r> {
    /// Exactly one record carries the label: the form's record.
    One(&'r WrittenTraitImpl),
    /// No record carries it.
    Unmatched,
    /// Several do. Never a pick: the label is not a key.
    Several,
}

/// The record among `writer`'s that carries `label`, under the exactly-one
/// rule (approved row D10, `design/arch/interfaces.md`): none or several is no
/// match.
pub(crate) fn match_impl_record<'r>(
    records: &'r [WrittenTraitImpl],
    writer: &ModuleFullPath,
    label: &Symbol,
) -> ImplRecordMatch<'r> {
    let mut carrying = records
        .iter()
        .filter(|record| record.impl_module == *writer && record.authored_label == *label);
    match (carrying.next(), carrying.next()) {
        (Some(record), None) => ImplRecordMatch::One(record),
        (None, _) => ImplRecordMatch::Unmatched,
        (Some(_), Some(_)) => ImplRecordMatch::Several,
    }
}

/// The identities of one cluster's `impl` forms, read by authored label from
/// the records its check wrote (Principle 26: derived once they have settled).
#[derive(Debug, Default)]
pub(crate) struct ImplIdentities {
    by_label: Vec<(Symbol, FQSymbol)>,
}

impl ImplIdentities {
    /// Key every `impl` form of `program` from `writer`'s `records`. A form
    /// that no single record carries is a located invariant error: no fixed
    /// source produces one (spec §8.6.5, §8.6.4).
    pub(crate) fn settle(
        writer: &ModuleFullPath,
        records: &[WrittenTraitImpl],
        program: &[TopLevel],
    ) -> Result<Self, CranelispError> {
        let mut by_label: Vec<(Symbol, FQSymbol)> = Vec::new();
        for top in program {
            let Some(BuiltIdentity::Impl(form)) = definition_identity(writer, top) else {
                continue;
            };
            if by_label.iter().any(|(label, _)| *label == form.label) {
                continue;
            }
            match match_impl_record(records, writer, &form.label) {
                ImplRecordMatch::One(record) => by_label.push((form.label, impl_identity(record))),
                found => return Err(unkeyed_impl(writer, &form, &found)),
            }
        }
        Ok(ImplIdentities { by_label })
    }

    /// The settled identity of a built definition.
    pub(crate) fn key_of(&self, identity: &BuiltIdentity) -> Result<FQSymbol, CranelispError> {
        match identity {
            BuiltIdentity::Keyed(symbol) => Ok(symbol.clone()),
            BuiltIdentity::Impl(form) => self
                .by_label
                .iter()
                .find(|(label, _)| *label == form.label)
                .map(|(_, symbol)| symbol.clone())
                .ok_or_else(|| CranelispError::CodegenError {
                    message: format!(
                        "internal: the `impl` form labelled `{}` was not keyed at publication",
                        form.label
                    ),
                    location: ErrorLocation::from_span(form.span),
                }),
        }
    }
}

fn unkeyed_impl(
    writer: &ModuleFullPath,
    form: &ImplForm,
    found: &ImplRecordMatch<'_>,
) -> CranelispError {
    let count = match found {
        ImplRecordMatch::Unmatched => "no",
        _ => "more than one",
    };
    CranelispError::CodegenError {
        message: format!(
            "internal: {count} implementation record written by module '{writer}' carries the \
             `impl` form's label `{}`, so the form has no identity",
            form.label
        ),
        location: ErrorLocation::from_span(form.span),
    }
}

impl EvalResult {
    pub fn warnings(&self) -> &[Warning] {
        match self {
            EvalResult::Definitions { warnings, .. } => warnings,
            EvalResult::Candidates { warnings, .. } => warnings,
            EvalResult::Val { warnings, .. } => warnings,
            EvalResult::DisplayValue { warnings, .. } => warnings,
        }
    }

    pub fn warnings_mut(&mut self) -> &mut Vec<Warning> {
        match self {
            EvalResult::Definitions { warnings, .. } => warnings,
            EvalResult::Candidates { warnings, .. } => warnings,
            EvalResult::Val { warnings, .. } => warnings,
            EvalResult::DisplayValue { warnings, .. } => warnings,
        }
    }

    /// The raw i64 value, borrowed from the result owner for observation.
    /// Returns 0 for definition and display-only results. Reading
    /// this is a READ, never a transfer — only
    /// [`Self::release_program_result`] finalizes the word.
    pub fn value(&self) -> i64 {
        match self {
            EvalResult::Val { result, .. } => result.observed_value(),
            EvalResult::Definitions { .. }
            | EvalResult::Candidates { .. }
            | EvalResult::DisplayValue { .. } => 0,
        }
    }

    /// Release the turn's owning result exactly once, AFTER the turn's
    /// display has been fully built (`design/int/result-owner.md` §4.2 — the
    /// value feedback must be complete before the release). A no-op for every
    /// other variant and for an inert (scalar/value-layout) result. The
    /// owner's `Drop` backstop covers any path that never reaches here.
    pub fn release_program_result(&mut self) {
        if let EvalResult::Val { result, .. } = self {
            result.release_in_place();
        }
    }

    /// The inferred type of a result that has exactly one value/display
    /// subject. A definition batch and a candidate listing have no single
    /// truthful type, so both return `None`.
    pub fn ty(&self) -> Option<&Type> {
        match self {
            EvalResult::Val { result, .. } => Some(result.ty()),
            EvalResult::DisplayValue { ty, .. } => Some(ty),
            EvalResult::Definitions { .. } | EvalResult::Candidates { .. } => None,
        }
    }

    /// Whether this turn GENUINELY (re)defined a symbol — the regeneration
    /// trigger (repl/spec.md §15.1: regeneration fires on successful
    /// DEFINITIONS only). A bare lookup is [`Self::Candidates`] and is
    /// therefore not a defining turn by construction: regenerating on a pure
    /// lookup rewrote the backing file (S102 W5 review F6 — with a
    /// hand-authored adopted `user.cl` that was a data-loss surface, not a
    /// harmless no-op).
    pub fn is_defining(&self) -> bool {
        matches!(self, EvalResult::Definitions { .. })
    }
}

#[cfg(test)]
mod eval_result_tests {
    use super::*;
    use cranelisp_types::ModuleFullPath;

    // spec: repl/spec.md §15.1 — regen triggers on successful definitions
    // only; a bare-lookup candidate listing MUST NOT trigger regen (F6 cell:
    // regen-silence on bare lookup, pinned at the predicate seam both regen
    // sites — main.rs and agent/pull.rs — gate on).
    #[test]
    fn is_defining_true_only_for_genuine_definition() {
        let fq = FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: cranelisp_types::Symbol::from("f"),
        };
        let batch = EvalResult::Definitions {
            symbols: vec![fq.clone()],
            warnings: Vec::new(),
        };
        let lookup = EvalResult::Candidates {
            symbols: vec![fq],
            warnings: Vec::new(),
        };
        let val = EvalResult::Val {
            result: crate::result_owner::OwnedProgramResult::inert(1, Type::Int),
            warnings: Vec::new(),
        };
        let display_value = EvalResult::DisplayValue {
            ty: Type::Var(0),
            form: Sexp::Bracket(Vec::new(), cranelisp_types::Span::SYNTHETIC),
            warnings: Vec::new(),
        };
        assert!(batch.is_defining());
        assert!(!lookup.is_defining(), "bare lookup must not trigger regen");
        assert!(!val.is_defining());
        assert!(!display_value.is_defining());
        assert_eq!(
            lookup.ty(),
            None,
            "a candidate listing has no single truthful type"
        );
    }

    // design: design/int/s117-conformance-recovery.md §6.2 — retrying the
    // ordinary prefix around an already-published macro checkpoint must not
    // duplicate or reorder the turn's definition receipt.
    #[test]
    fn turn_definitions_preserve_emitted_order_across_retry() {
        let ordinary_before = FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: cranelisp_types::Symbol::from("backing"),
        };
        let macro_checkpoint = FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: cranelisp_types::Symbol::from("binding"),
        };
        let ordinary_after = FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: cranelisp_types::Symbol::from("later"),
        };

        let keyed = |symbol: &FQSymbol| BuiltIdentity::Keyed(symbol.clone());
        let mut definitions = TurnDefinitions::default();
        definitions.record(keyed(&ordinary_before), false);
        definitions.record(keyed(&macro_checkpoint), true);

        // Retry replays the uncommitted ordinary prefix but not the macro.
        definitions.record(keyed(&ordinary_before), false);
        definitions.record(keyed(&ordinary_after), false);
        definitions.mark_published(&[ordinary_before.clone(), ordinary_after.clone()]);

        assert_eq!(
            definitions.published_symbols(),
            vec![ordinary_before, macro_checkpoint, ordinary_after]
        );
    }

    #[test]
    fn turn_definitions_refuse_unrecorded_publication() {
        let recorded = FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: cranelisp_types::Symbol::from("recorded"),
        };
        let missing = FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: cranelisp_types::Symbol::from("missing"),
        };
        let mut definitions = TurnDefinitions::default();
        definitions.record(BuiltIdentity::Keyed(recorded), false);

        assert!(!definitions.mark_published(&[missing]));
        assert!(definitions.published_symbols().is_empty());
    }

    fn impl_top(source: &str) -> TopLevel {
        let sexp = cranelisp_frontend::parse(source).unwrap().remove(0);
        crate::worker::build_program_compat(std::slice::from_ref(&sexp))
            .unwrap()
            .remove(0)
    }

    fn written(type_home: &str, type_name: &str, label: &str) -> cranelisp_types::WrittenTraitImpl {
        cranelisp_types::WrittenTraitImpl::new(
            cranelisp_types::FQTraitName::new("prelude".into(), "Show".into()),
            cranelisp_types::FQTypeName::new(type_home.into(), type_name.into()),
            "user".into(),
            vec![cranelisp_types::ImplMethod {
                name: cranelisp_types::Symbol::from("show"),
                source: cranelisp_types::ImplMethodSource::Written,
            }],
            cranelisp_types::Visibility::Public,
            label.into(),
        )
    }

    // spec: design/int/int.md §6.13 — the live turn keys an `impl` from the
    // writer record carrying its authored label: a form whose head is the
    // renamed `B` takes the record's settled `lib/Box`, held injectively, and
    // the receipt row recorded at build settles in place.
    #[test]
    fn live_turn_keys_an_impl_from_its_writer_record() {
        let user = ModuleFullPath::from("user");
        let program = vec![
            impl_top("(impl Show B (defn show [x] \"lib\"))"),
            impl_top("(impl Show Box (defn show [x] \"local\"))"),
        ];
        let records = [
            written("user", "Box", "Show.Box"),
            written("lib", "Box", "Show.B"),
        ];
        let identities = ImplIdentities::settle(&user, &records, &program).unwrap();

        let keys: Vec<FQSymbol> = program
            .iter()
            .map(|top| {
                identities
                    .key_of(&definition_identity(&user, top).unwrap())
                    .unwrap()
            })
            .collect();
        assert_eq!(
            keys,
            vec![impl_identity(&records[1]), impl_identity(&records[0])]
        );
        assert_ne!(keys[0], keys[1], "same-named types stay two identities");

        let mut definitions = TurnDefinitions::default();
        for top in &program {
            definitions.record(definition_identity(&user, top).unwrap(), false);
        }
        assert!(
            definitions.published_symbols().is_empty(),
            "an unsettled impl row is never published"
        );
        definitions.settle(&identities).unwrap();
        assert!(definitions.mark_published(&keys));
        assert_eq!(definitions.published_symbols(), keys);
    }

    // spec: design/int/int.md §6.13 — none or several records carrying the
    // form's label is the live turn's located invariant error, never a pick.
    // The records are planted directly: no fixed source produces them.
    #[test]
    fn live_turn_refuses_an_impl_with_no_single_record() {
        let user = ModuleFullPath::from("user");
        let source = "(impl Show B (defn show [x] 1))";
        let program = vec![impl_top(source)];
        let span = match &program[0] {
            TopLevel::TraitImpl(trait_impl) => trait_impl.span,
            other => panic!("expected an impl, got {other:?}"),
        };

        let one = [written("lib", "Box", "Show.B")];
        assert!(
            ImplIdentities::settle(&user, &one, &program).is_ok(),
            "control"
        );

        let several = [
            written("lib", "Box", "Show.B"),
            written("alt", "Box", "Show.B"),
        ];
        let unmatched = [written("lib", "Box", "Show.lib/Box")];
        for records in [&several[..], &unmatched[..]] {
            match ImplIdentities::settle(&user, records, &program) {
                Err(CranelispError::CodegenError { message, location }) => {
                    assert!(message.contains("`Show.B`"), "{message}");
                    assert_eq!(location.span, span, "located at the impl form");
                }
                other => panic!("expected the invariant error, got {other:?}"),
            }
        }
    }

    // API: a definition batch deliberately has no singular inferred type.
    #[test]
    fn definition_batch_has_no_singular_type() {
        let result = EvalResult::Definitions {
            symbols: vec![FQSymbol {
                module: ModuleFullPath::from("user"),
                symbol: cranelisp_types::Symbol::from("f"),
            }],
            warnings: Vec::new(),
        };
        assert_eq!(result.ty(), None);
    }

    // -----------------------------------------------------------------------
    // §6 row 4 — REPL display: the result owner rides `EvalResult::Val` armed
    // across the execution/formatting boundary, and the turn releases it after
    // the display read (`design/int/result-owner.md` §4.2).
    // -----------------------------------------------------------------------

    use crate::result_owner::OwnedProgramResult;
    use crate::result_owner::test_support::{RecordingResolver, record, take_events};

    fn armed_val(value: i64) -> EvalResult {
        let tables: cranelisp_types::SymbolTables<crate::code::Code, ()> = dashmap::DashMap::new();
        let result = OwnedProgramResult::new(
            value,
            Type::String,
            None,
            &ModuleFullPath::from("user"),
            &tables,
            &RecordingResolver::new(),
        )
        .expect("String is an owning result");
        EvalResult::Val {
            result,
            warnings: Vec::new(),
        }
    }

    // spec: design/int/result-owner.md §4.2 — the formatter READS the word
    // through the armed owner; the release happens after the display is
    // complete, and exactly once.
    #[test]
    fn val_display_read_precedes_the_single_release() {
        let _ = take_events();
        let mut val = armed_val(77);
        record(format!("display-read({})", val.value()));
        assert_eq!(
            val.ty(),
            Some(&Type::String),
            "type reads through the owner too"
        );
        val.release_program_result();
        record("prompt-returns");
        drop(val);
        assert_eq!(
            take_events(),
            vec![
                "display-read(77)".to_string(),
                "glue(77)".to_string(),
                "prompt-returns".to_string(),
            ],
            "the display must be read before the release, and the release must \
             happen exactly once even though the carrier is dropped afterwards"
        );
    }

    // spec: design/int/result-owner.md §5 — a second release is a no-op: the
    // owner disarmed at the first, and there is one chokepoint.
    #[test]
    fn val_double_release_is_a_no_op() {
        let _ = take_events();
        let mut val = armed_val(5);
        val.release_program_result();
        val.release_program_result();
        drop(val);
        assert_eq!(take_events(), vec!["glue(5)".to_string()]);
    }

    // spec: design/int/result-owner.md §6 (REPL row negatives) — a bare-symbol
    // candidate listing and a display-only polymorphic value fabricate no
    // ownership and release nothing.
    #[test]
    fn non_runtime_turns_release_nothing() {
        let _ = take_events();
        let mut display_only = EvalResult::Candidates {
            symbols: vec![FQSymbol {
                module: ModuleFullPath::from("user"),
                symbol: cranelisp_types::Symbol::from("f"),
            }],
            warnings: Vec::new(),
        };
        display_only.release_program_result();
        let mut display_value = EvalResult::DisplayValue {
            ty: Type::Var(0),
            form: Sexp::Bracket(Vec::new(), cranelisp_types::Span::SYNTHETIC),
            warnings: Vec::new(),
        };
        display_value.release_program_result();
        assert_eq!(display_only.value(), 0, "a lookup turn carries no value");
        assert_eq!(
            display_value.value(),
            0,
            "display syntax is not a runtime word"
        );
        assert_eq!(display_value.ty(), Some(&Type::Var(0)));
        assert!(
            take_events().is_empty(),
            "non-runtime result variants must never invoke result glue"
        );
    }

    // spec: design/int/result-owner.md §4.2 — a scalar REPL result stays
    // call-free: nothing is armed, so the turn's release is a typed no-op.
    #[test]
    fn scalar_val_turn_is_release_free() {
        let _ = take_events();
        let mut val = EvalResult::Val {
            result: OwnedProgramResult::inert(9, Type::Int),
            warnings: Vec::new(),
        };
        assert_eq!(val.value(), 9);
        val.release_program_result();
        assert!(take_events().is_empty());
    }

    // spec: repl/spec/15-session-persistence.md §15.1 — the turn regenerates
    // from what every unit installed, whatever the last unit answered (L-7).
    #[test]
    fn turn_record_holds_every_units_published_definitions() {
        let symbol = |name: &str| FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: cranelisp_types::Symbol::from(name),
        };
        let mut record = TurnRecord::default();
        assert!(
            !record.installed_anything(),
            "a fresh turn installed nothing"
        );

        let mut first = TurnDefinitions::default();
        first.record(BuiltIdentity::Keyed(symbol("a")), true);
        first.record(BuiltIdentity::Keyed(symbol("refused")), false);
        record.absorb(&first);
        // A later unit (the value `5` of `(defn a [] 1) 5`) installs nothing.
        record.absorb(&TurnDefinitions::default());
        let mut again = TurnDefinitions::default();
        again.record(BuiltIdentity::Keyed(symbol("a")), true);
        again.record(BuiltIdentity::Keyed(symbol("b")), true);
        record.absorb(&again);

        assert_eq!(record.installed(), &[symbol("a"), symbol("b")]);
        assert!(record.installed_anything());

        let mut unit = TurnDefinitions::default();
        unit.declare(Declarations::from([(0, 9, "import".to_string())]));
        let mut declared = TurnRecord::default();
        declared.absorb(&unit);
        assert!(declared.installed_anything() && declared.installed().is_empty());
    }
}

// ---------------------------------------------------------------------------
// Slash command types (pipeline-v4.md §6.1)
// ---------------------------------------------------------------------------

/// Check if parentheses are balanced in input (for multi-line continuation).
/// Exposed as `parens_balanced_pub` for use by the REPL loop in main.rs.
pub fn parens_balanced_pub(input: &str) -> bool {
    parens_balanced(input)
}

pub(crate) fn parens_balanced(input: &str) -> bool {
    let mut depth: i32 = 0;
    let mut in_string = false;
    let mut in_comment = false;
    let mut prev_char = '\0';

    for ch in input.chars() {
        if in_comment {
            if ch == '\n' {
                in_comment = false;
            }
            prev_char = ch;
            continue;
        }
        if in_string {
            if ch == '"' && prev_char != '\\' {
                in_string = false;
            }
            prev_char = ch;
            continue;
        }
        match ch {
            ';' => in_comment = true,
            '"' => in_string = true,
            '(' | '[' => depth += 1,
            ')' | ']' => depth -= 1,
            _ => {}
        }
        prev_char = ch;
    }
    depth <= 0
}

// ---------------------------------------------------------------------------
// Target data model types (session-restructure.md)
// ---------------------------------------------------------------------------

/// TARGET STATE: per-module typecheck product. Replaces TC-internal storage.
/// Populated by typecheck or deserialized from .meta.json on cache hit.
/// Permanent for session lifetime. See session-restructure.md.
///
/// Sprint 56 Wave 0 (§9.8 G7 pull-forward): the per-module GOT table moved
/// onto `SymbolTable.got`. Readers who previously read `tp.got` now read
/// `symbol_tables[m].got` directly. The `got` field is deleted from this
/// struct. Sprint 56 Wave 2 retired `SessionCompilationEnv` entirely — the
/// only survivors on this struct are `file_path` (used by `/source`) and
/// `source_text` (used for sexp-span slicing in introspection).
pub struct TypecheckProduct {
    pub file_path: Option<PathBuf>,
    /// Module source text, retained in --repl mode for /source introspection.
    /// Sexp spans index into this string. None for cache-hit modules and batch mode.
    pub source_text: Option<String>,
    /// The 0611 carrier — return-poly dispatch sites still UNRESOLVED at
    /// finalize for THIS module (`design/typecheck/return-poly-dispatch-signal.md`;
    /// carrier (A), `design/arch/bounded-contexts.md` §2). EMPTY for every valid
    /// module. `src/exe.rs::validate_main` reads it for the entry module (the
    /// `--run`/`--link` leg of class (b), Principle 19): a `(defn main [] (pure
    /// (zed)))` whose IO payload never resolved dies with the §3.11 ambiguity
    /// instead of leaking `main has no GOT slot`. Written at the cluster commit
    /// seam (`worker::process_cluster_with_staging`), overwritten per re-check.
    pub unresolved_dispatch: Vec<cranelisp_typecheck::UnresolvedDispatchSite>,
}

// Sprint 58 Wave 3b (Decision 35): the `KeptJit` wrapper struct (Sprint 57
// Wave 2 G6) was deleted along with the `kept_jits` retention pool it served.
// Its `Send + Sync` rationale lives on at `src/code.rs` for the `Code` enum
// that subsumed its role (per-entry `Arc<Jit>` retention on `ModuleEntry::Def
// .code`).

/// REPL-only per-symbol introspection data.
/// Not populated during batch. See session-restructure.md.
#[derive(Debug, Clone, Default)]
pub struct Introspection {
    pub source: Option<String>,
    pub sexp: Option<Sexp>,
    pub expanded: Option<Sexp>,
    pub ast: Option<cranelisp_types::Defn>,
    /// The owner's compiled pieces, written only by
    /// `code_facts::record_installed_code` and read only through
    /// `code_facts::read_owner_code` (`design/int/int.md` §4.3).
    pub(crate) pieces: crate::code_facts::Pieces,
    /// Where the authored form stands in its module's authorship order
    /// (repl §15.4 rule 2; `design/int/s125-binary-clean.md` §4.2). `None`
    /// for an entry with no authored form recorded.
    pub(crate) position: Option<AuthoredPosition>,
    /// Whether the definition is its own written form or the product of a
    /// macro call (`spec/09-macros.md` §9.6.1; binary clean §4.4).
    pub(crate) origin: DefinitionOrigin,
    /// The same-module macros recognised while expanding the authored form,
    /// recorded at recognition (binary clean §4.2, macro-before-use).
    pub(crate) macros_used: Vec<FQSymbol>,
    /// For a definition a macro call generated, every key that call's
    /// expansion defined, before `impl` identities settle (binary clean §4.4,
    /// a re-entry that drops a definition). Empty for a written definition.
    pub(crate) entry_keys: Vec<EntryKey>,
    /// The form this record held before a different form replaced it, kept
    /// until a save writes the module or a reload reads it: the form a save
    /// finds in the file for an entry respelled or taken over by a macro call
    /// (`design/int/s130-src-defects.md` §22.3).
    pub(crate) superseded: Option<Sexp>,
    /// The record's text was typed since the module's file was last written
    /// or read, so a save writes it over an equal form (§22.4, *As built*).
    pub(crate) retyped: bool,
}

impl Introspection {
    /// Install a published turn's `staged` record over this one. The authored
    /// carriers are replaced; the codegen facts publication wrote stay. A
    /// redefinition within the same entry keeps the position of the record it
    /// replaces, moved just after `latest_macro_used` when that macro now
    /// follows it (repl §15.4 rule 2). A macro call that generates a key
    /// another entry owned becomes its owning entry, so the key takes the
    /// call's position and the replaced entry is retired
    /// (`tests/plan/s125-evidence-delta.md` §19.4).
    pub(crate) fn install_authored(
        &mut self,
        staged: Introspection,
        latest_macro_used: Option<AuthoredPosition>,
    ) {
        let joins_another_entry = match &staged.origin {
            DefinitionOrigin::Generated(call) => !self.origin.is_generated_by(call),
            DefinitionOrigin::Written => false,
        };
        let position = if joins_another_entry {
            staged.position.or(self.position)
        } else {
            self.position.or(staged.position)
        };
        self.position = match (position, latest_macro_used) {
            (Some(own), Some(fence)) if fence >= own => Some(fence.just_after()),
            _ => position,
        };
        // The form replaced is the file's until a save writes the module or
        // a reload reads it again (`CompilerSession::file_read_or_written`).
        if let Some(old) = &self.sexp {
            self.retyped = true;
            if self.superseded.is_none()
                && staged.sexp.as_ref().map(Sexp::format_flat) != Some(old.format_flat())
            {
                self.superseded = Some(old.clone());
            }
        }
        self.source = staged.source;
        self.sexp = staged.sexp;
        self.expanded = staged.expanded;
        self.ast = staged.ast;
        self.origin = staged.origin;
        self.macros_used = staged.macros_used;
        self.entry_keys = staged.entry_keys;
    }
}

/// The identity one authored top-level definition form records under before
/// the cluster's `impl` identities settle (`design/int/s125-binary-clean.md`
/// §4.4): a name-slot definition by its name, an `impl` by its authored label.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum EntryKey {
    Name(Symbol),
    Impl(Symbol),
}

impl std::fmt::Display for EntryKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            EntryKey::Name(name) => write!(f, "{name}"),
            EntryKey::Impl(label) => write!(f, "impl {label}"),
        }
    }
}

/// A position in a module's authorship order (repl §15.4 rule 2). Every form
/// read from the module's file stands before every form entered at the REPL;
/// within each, the file's byte order or the entry order decides. `after`
/// orders a record moved just after another (the macro-before-use exception).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct AuthoredPosition {
    base: PositionBase,
    after: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum PositionBase {
    /// The byte offset of the top-level form in the module's file.
    File(u32),
    /// The REPL entry sequence of the form, within this session.
    Entered(u64),
}

impl AuthoredPosition {
    /// The position of a top-level form read from the module's file.
    pub(crate) fn in_file(offset: u32) -> Self {
        AuthoredPosition {
            base: PositionBase::File(offset),
            after: 0,
        }
    }

    /// The position of the `sequence`-th form entered at the REPL.
    pub(crate) fn entered(sequence: u64) -> Self {
        AuthoredPosition {
            base: PositionBase::Entered(sequence),
            after: 0,
        }
    }

    /// Whether the form was read from the module's file.
    pub(crate) fn is_file(self) -> bool {
        matches!(self.base, PositionBase::File(_))
    }

    /// The position immediately after this one, before any later form.
    pub(crate) fn just_after(self) -> Self {
        AuthoredPosition {
            base: self.base,
            after: self.after.saturating_add(1),
        }
    }
}

/// Whether a definition was written or generated by a macro call
/// (`spec/09-macros.md` §9.6.1; binary clean §4.4). Set where the expander
/// recognised the authored form as a macro call; never inferred.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) enum DefinitionOrigin {
    /// Its own authored form, or a literal `begin` member.
    #[default]
    Written,
    /// A product of the macro call it names.
    Generated(MacroCall),
}

impl DefinitionOrigin {
    /// Whether this origin is generated by exactly `call`.
    pub(crate) fn is_generated_by(&self, call: &MacroCall) -> bool {
        matches!(self, DefinitionOrigin::Generated(own) if own == call)
    }
}

/// The identity of one macro call (binary clean §4.4): the canonical macro its
/// head resolved to, and its arguments by value with spans ignored. Two
/// spellings of one macro are one macro, and position is no part of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct MacroCall {
    macro_name: FQSymbol,
    arguments: Vec<String>,
}

impl MacroCall {
    /// The call `form` makes of the macro its head resolved to. A bare-symbol
    /// call has no arguments.
    pub(crate) fn of(macro_name: FQSymbol, form: &Sexp) -> Self {
        let arguments = match form {
            Sexp::List(children, _) => children.iter().skip(1).map(Sexp::format_flat).collect(),
            _ => Vec::new(),
        };
        MacroCall {
            macro_name,
            arguments,
        }
    }

    /// The canonical macro the call resolved to.
    pub(crate) fn macro_name(&self) -> &FQSymbol {
        &self.macro_name
    }

    /// The call as text: the canonical macro and its arguments, so two
    /// spellings of one call have one text.
    pub(crate) fn text(&self) -> String {
        let mut text = format!("({}", self.macro_name);
        for argument in &self.arguments {
            text.push(' ');
            text.push_str(argument);
        }
        text.push(')');
        text
    }
}

/// Who asks for a missing file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Asked {
    /// The failed module's text, by this form.
    By(crate::scheduler::RequestKind),
    /// The failed module's own file, which the module in this file still
    /// imports.
    StillImportedBy(std::path::PathBuf),
}

/// Why a module stands failed (`design/int/repl-lifecycle.md` §1.3.1). Each
/// cause names its own remedy in the session-lock refusal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum FailureCause {
    /// The saved source did not compile: any failure other than a refused type.
    FailedSource,
    /// The reload was refused because it changes this live type's structure,
    /// which only a restart can establish (`repl/spec/14-file-watching.md` §14.8).
    RestartRequired(cranelisp_types::FQTypeName),
    /// The module's load was refused at the drive's step 5: an ancestor does
    /// not declare it, or has no source (`design/int/s127-module-load-drive.md`
    /// §2.1). The fix is never in the module's own file.
    Undeclared(UndeclaredAncestor),
    /// The module has no file, and its kept text did not compile against the
    /// saves with these names (`design/int/s130-src-defects.md` §23.8).
    Unsaved(Vec<String>),
    /// The module has no file, and its source could not be kept, for this
    /// reason. No save brings it back.
    SourceUnavailable(String),
    /// A file is missing: `file`, of `module` (§32, *When a failed module is
    /// tried again*).
    Missing {
        module: ModuleFullPath,
        file: std::path::PathBuf,
        asked: Asked,
    },
    /// The module is on this cycle of modules, first and last the same, which
    /// a save of any member can end (`design/int/s130-src-defects.md` §25.2).
    Cycle(Vec<ModuleFullPath>),
}

/// The ancestor that refused a module at the drive's step 5, and the segment
/// it must declare (`design/int/repl-lifecycle.md` §1.3.1, *State*).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum UndeclaredAncestor {
    /// The ancestor has a source that does not declare `segment`; its save
    /// can clear the refusal.
    NotDeclaring {
        ancestor: ModuleFullPath,
        segment: String,
    },
    /// The ancestor has no source; `expected` is where it would be. Creating
    /// a file triggers nothing, so the module's own save retries.
    NoSource {
        ancestor: ModuleFullPath,
        segment: String,
        expected: PathBuf,
    },
}

impl UndeclaredAncestor {
    /// The remedy the session-lock refusal states.
    pub(crate) fn remedy(&self) -> String {
        match self {
            UndeclaredAncestor::NotDeclaring { ancestor, segment } => format!(
                "does not declare the submodule '{ancestor}.{segment}'; declare `(mod {segment})` \
                 in it and save"
            ),
            UndeclaredAncestor::NoSource {
                ancestor,
                segment,
                expected,
            } => format!(
                "is refused because its ancestor '{ancestor}' has no source; create {} \
                 declaring `(mod {segment})`, then save this file",
                expected.display()
            ),
        }
    }
}

/// A module standing failed: the file whose save the session awaits, and why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FailedModule {
    pub(crate) file: PathBuf,
    pub(crate) cause: FailureCause,
}

/// How notifications and the session-lock refusal name `module`'s `file`:
/// its bare file name (`design/int/repl-lifecycle.md` §1.4).
pub(crate) fn file_display_name<'a>(
    file: &'a std::path::Path,
    module: &'a ModuleFullPath,
) -> &'a str {
    file.file_name()
        .and_then(|name| name.to_str())
        .unwrap_or_else(|| module.as_ref())
}

/// The name a refusal gives a module that has no file.
pub(crate) fn unsaved_display_name(module: &ModuleFullPath) -> String {
    format!("{module} (not saved to a file)")
}

/// The outcome of a failed REPL startup's recovery
/// (`design/int/repl-lifecycle.md` §1.3.1, Startup).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StartupRecovery {
    pub(crate) report: Option<String>,
    pub(crate) entry_compiled: bool,
}

impl StartupRecovery {
    /// One notification per module standing failed, to print before the
    /// banner; `None` when no module stands failed.
    pub fn report(&self) -> Option<&str> {
        self.report.as_deref()
    }
}

// ---------------------------------------------------------------------------
// Sprint 67 W3 — Facade-prescribed introspection record types
// (FIXME 0176 partial close; `design/int/int.md` §4.3)
// ---------------------------------------------------------------------------

/// Symbol category for facade-level introspection. A coarser classification
/// than `ModuleEntry` itself — used by `list_user_definitions` and the
/// `/list` / `/exports` commands to bucket symbols for REPL display.
#[non_exhaustive]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymbolCategory {
    Module,
    Macro,
    Trait,
    Type,
    Fn,
    SpecialForm,
    Constructor,
}

/// Brief symbol record — name + category + optional scheme + optional doc.
/// Returned by `CompilerSession::list_user_definitions()`.
#[non_exhaustive]
#[derive(Debug, Clone)]
pub struct SymbolInfo {
    pub name: cranelisp_types::Symbol,
    pub category: SymbolCategory,
    pub scheme: Option<cranelisp_types::Scheme>,
    pub docstring: Option<String>,
}

/// Resolve the effective priority-worker count from a `SessionSettings`
/// request. `0` → auto-detect (`available_parallelism()-1`, clamped to
/// `[1, 8]`); any non-zero value is clamped to `[1, 8]`. Per
/// `persistent-workers.md` §5.1.
pub(crate) fn resolve_priority_worker_count(requested: usize) -> usize {
    if requested == 0 {
        std::thread::available_parallelism()
            .map(|n| n.get().saturating_sub(1))
            .unwrap_or(1)
            .clamp(1, 8)
    } else {
        requested.clamp(1, 8)
    }
}

/// Deduplicate platform names by identity, preserving first-seen order.
///
/// `SharedState::kept_dlls` carries one `LoadedPlatform` per *processed*
/// `(platform <P>)` form. Because the S78 cluster orchestration re-processes
/// the entry module's forms on every retry-from-top dependency drive, a
/// multi-module `(platform <P>)` program enumerates the SAME platform once per
/// retry. The backend startup-stub emitter trusts its input is already deduped
/// (it `define_data`s one `__cranelisp_expected_hash_<P>` symbol per entry), so
/// the enumeration MUST be deduped by platform name before it reaches the
/// backend — otherwise the duplicate entries collide on the same symbol
/// ("Duplicate definition of identifier", DEF-4). Order is preserved so the
/// manifest-index ↔ rlib ↔ layout-check correspondence stays stable.
pub(crate) fn dedup_platform_names_preserving_order<'a>(
    names: impl Iterator<Item = &'a str>,
) -> Vec<String> {
    let mut seen = std::collections::HashSet::new();
    let mut out = Vec::new();
    for name in names {
        if seen.insert(name) {
            out.push(name.to_string());
        }
    }
    out
}

/// Check if input is a comment-only line.
pub(crate) fn is_comment_only(input: &str) -> bool {
    input.lines().all(|line| {
        let trimmed = line.trim();
        trimmed.is_empty() || trimmed.starts_with(';')
    })
}

pub(crate) fn intrinsic_type_from_name(name: &str) -> Option<Type> {
    match name {
        "Int" => Some(Type::Int),
        "Bool" => Some(Type::Bool),
        "Float" => Some(Type::Float),
        "String" => Some(Type::String),
        _ => None,
    }
}

/// The stack of every thread that runs a compile walk: the reader, the expand
/// loop, the AST build, typecheck and codegen (`design/int/concurrency-architecture.md`
/// §2.11, row NL-1). Reserved address space; a page is committed only when a
/// walk touches it.
pub(crate) const COMPILE_STACK_BYTES: usize = 64 * 1024 * 1024;

/// A builder for a compile-walk thread named `name`, with
/// [`COMPILE_STACK_BYTES`] in place of `RUST_MIN_STACK`.
pub(crate) fn compile_thread(name: String) -> std::thread::Builder {
    std::thread::Builder::new()
        .name(name)
        .stack_size(COMPILE_STACK_BYTES)
}
