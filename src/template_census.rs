//! The template-reference census of row MH-1
//! (`design/int/expansion-qualification-scope.md` §5.8), kept runnable on the
//! stamping build to read gate G-3. It records each macro template symbol's
//! stamp (§5.2) and its own §5.4 verdict in a side map keyed by span, and
//! records the symbols whose meaning that scope changes from the rewrite the
//! stamping retired. It changes no behaviour: with
//! `CRANELISP_TEMPLATE_CENSUS` unset nothing is stamped or recorded.
//!
//! Two observation points (§5.8): a macro head consumed by expansion, at
//! recognition; and every reference the frontend reads in a kept form. For
//! the second the census builds a copy of the kept form whose symbols carry
//! their scopes, with the frontend's ordinary builder, and visits each
//! reference node the builder produced. The frontend alone decides what is
//! a reference, a type, a trait, a type variable or a binder.
//!
//! Each record is one JSON line in the file the variable names, appended by
//! every process. A process writes a header line when the census starts and
//! a footer with its record count when it exits normally. A failed write
//! marks the process's census failed, is reported once on stderr and
//! suppresses the footer, so a reading counts only processes whose footer
//! matches their records and names the rest incomplete.

use std::collections::{HashMap, HashSet};
use std::io::Write;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

use cranelisp_types::{
    BoundRef, Expr, FQSymbol, ModuleAliases, ModuleFullPath, Pattern, QuoteHead, ReferenceScope,
    Sexp, Span, TopLevel, TypeExpr, View,
};

use crate::code::Code;
use crate::expander;
use crate::marshal;

#[cfg(test)]
mod tests;

/// The variable naming the census's sink.
pub(crate) const CENSUS_VAR: &str = "CRANELISP_TEMPLATE_CENSUS";

/// Language §2.9's reserved words. The census drops them by name: the
/// frontend reads them as syntax, so a scope on one is never read.
const RESERVED_WORDS: [&str; 19] = [
    "defn",
    "defn-",
    "deftype",
    "deftype-",
    "deftrait",
    "deftrait-",
    "impl",
    "defmacro",
    "defmacro-",
    "mod",
    "mod-",
    "import",
    "export",
    "platform",
    "let",
    "if",
    "fn",
    "match",
    "trace",
];

/// The prefix of the census copy's stand-in scope module, `#census-<n>`,
/// naming the copy's `n`th scoped symbol. No module path takes this
/// spelling, and the copy is dropped after its visit.
const TOKEN_PREFIX: &str = "#census-";

/// One invocation of a macro, as §5.2 numbers them.
type ExpansionId = u64;

/// The scope §5.2 gives one output symbol: `Module(module)` of the macro
/// `macro_fq`, invoked as expansion `expansion` at the written call `call`.
/// `written` is the name as the clause returned it.
#[derive(Clone)]
struct Stamp {
    written: String,
    expansion: ExpansionId,
    macro_fq: FQSymbol,
    call: Span,
}

/// What the census counts (§5.8's table), and a form it could not build.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Counter {
    /// The defining module does not resolve the name.
    C1,
    /// The defining module resolves it to a declaration other than the
    /// caller's answer.
    C2,
    /// The name is declared by its own group in a later form, which the
    /// hold accepts (§5.7).
    C7,
    /// A same-module macro's name that resolves differently from today.
    C9,
    /// The frontend refused the census copy of a kept form; `today` holds
    /// the refusal.
    Unbuilt,
}

/// The reference node a counted symbol was read as.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Position {
    /// A value reference, `Expr::Var`.
    Value,
    /// A pattern's constructor.
    Constructor,
    /// A type reference, `TypeRef`.
    Type,
    /// A trait reference, `TraitRef`.
    Trait,
    /// A macro head, recognised and replaced by its expansion.
    ConsumedHead,
    /// No node: the form was not built.
    Form,
}

/// The caller's reading of a name at the symbol's position.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum CallerAnswer {
    /// A local binding of the enclosing form.
    Local,
    /// The caller module's candidates, empty when it has none; for a
    /// consumed head, the macro today recognised.
    Declarations(Vec<FQSymbol>),
}

impl CallerAnswer {
    fn resolves(&self) -> bool {
        match self {
            CallerAnswer::Local => true,
            CallerAnswer::Declarations(candidates) => !candidates.is_empty(),
        }
    }
}

/// One counted template symbol.
#[derive(Clone, Debug)]
pub(crate) struct Record {
    pub(crate) counter: Counter,
    pub(crate) macro_fq: FQSymbol,
    pub(crate) caller_module: ModuleFullPath,
    pub(crate) name: String,
    /// The symbol's spelling in today's output.
    pub(crate) today: String,
    pub(crate) position: Position,
    pub(crate) call: Span,
    /// The defining module's candidates; empty for C1 and not asked for C7.
    pub(crate) defining: Vec<FQSymbol>,
    /// The caller's answer; not asked for C7.
    pub(crate) caller: Option<CallerAnswer>,
}

/// A file sink's state, all of it under one lock, so a failed write, the
/// count and the footer are ordered with every write.
struct WriterState {
    writer: Box<dyn Write + Send>,
    /// Records written.
    written: u64,
    /// A write failed: nothing more is written, the footer included.
    failed: bool,
    finished: bool,
}

enum Sink {
    Writer(Mutex<WriterState>),
    #[cfg(test)]
    Memory(Mutex<Vec<Record>>),
}

struct Census {
    sink: Sink,
    /// This process's key on every line it writes.
    process: String,
    stamps: Mutex<HashMap<Span, Stamp>>,
    /// Consumed heads already observed: a retried walk recognises again.
    heads: Mutex<HashSet<Span>>,
    next_expansion: AtomicU64,
}

static CENSUS: OnceLock<Option<Census>> = OnceLock::new();

fn census() -> Option<&'static Census> {
    CENSUS.get_or_init(Census::from_environment).as_ref()
}

/// Is the census recording in this process?
pub(crate) fn enabled() -> bool {
    census().is_some()
}

/// Write the footer when the process exits normally.
extern "C" fn write_footer_at_exit() {
    if let Some(Some(census)) = CENSUS.get() {
        census.finish();
    }
}

/// What one line is, for the count the footer reports.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Line {
    Header,
    Record,
}

impl Census {
    fn new(sink: Sink, process: String) -> Census {
        Census {
            sink,
            process,
            stamps: Mutex::new(HashMap::new()),
            heads: Mutex::new(HashSet::new()),
            next_expansion: AtomicU64::new(1),
        }
    }

    /// A census writing to `writer`, its header written.
    fn with_writer(writer: Box<dyn Write + Send>, process: String) -> Census {
        let state = WriterState {
            writer,
            written: 0,
            failed: false,
            finished: false,
        };
        let census = Census::new(Sink::Writer(Mutex::new(state)), process);
        census.write_line(
            &format!(
                "{{\"record\":\"process\",\"process\":{},\"args\":{}}}",
                json_string(&census.process),
                json_strings(std::env::args())
            ),
            Line::Header,
        );
        census
    }

    fn from_environment() -> Option<Census> {
        let path = std::env::var_os(CENSUS_VAR)?;
        let file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&path);
        match file {
            Ok(file) => {
                let started = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map(|elapsed| elapsed.as_nanos())
                    .unwrap_or_default();
                let process = format!("{}-{started}", std::process::id());
                let census = Census::with_writer(Box::new(file), process);
                // SAFETY: `write_footer_at_exit` is a plain `extern "C" fn()`
                // that does not unwind; it reads only the census's own state.
                unsafe {
                    libc::atexit(write_footer_at_exit);
                }
                Some(census)
            }
            Err(error) => {
                // The instrument cannot start: no header is written, so the
                // reading sees no process rather than a zero.
                eprintln!(
                    "warning: {CENSUS_VAR}: cannot open {}: {error}; the census is off",
                    path.to_string_lossy()
                );
                None
            }
        }
    }

    /// Write one line, unless the census has failed or finished; on the
    /// first failure mark it failed and say so once.
    fn write_line(&self, line: &str, kind: Line) {
        let Some(state) = self.writer_state() else {
            return;
        };
        let mut state = state.lock().unwrap_or_else(|poison| poison.into_inner());
        if state.failed || state.finished {
            return;
        }
        // One write per line: an append-mode write is placed whole, so
        // processes sharing the file do not interleave records.
        let written = state
            .writer
            .write_all(format!("{line}\n").as_bytes())
            .and_then(|()| state.writer.flush());
        match written {
            Ok(()) if kind == Line::Record => state.written += 1,
            Ok(()) => {}
            Err(error) => {
                state.failed = true;
                eprintln!(
                    "warning: {CENSUS_VAR}: a write failed: {error}; this process's census \
                     is incomplete"
                );
            }
        }
    }

    fn emit(&self, record: Record) {
        match &self.sink {
            Sink::Writer(_) => self.write_line(&record.json_line(&self.process), Line::Record),
            #[cfg(test)]
            Sink::Memory(records) => records
                .lock()
                .unwrap_or_else(|poison| poison.into_inner())
                .push(record),
        }
    }

    /// Write the footer once, under the lock every write takes: a failed
    /// census has none, and a record written after it no longer matches it.
    fn finish(&self) {
        let Some(state) = self.writer_state() else {
            return;
        };
        let mut state = state.lock().unwrap_or_else(|poison| poison.into_inner());
        if state.failed || state.finished {
            return;
        }
        state.finished = true;
        let footer = format!(
            "{{\"record\":\"footer\",\"process\":{},\"records\":{}}}\n",
            json_string(&self.process),
            state.written
        );
        if let Err(error) = state.writer.write_all(footer.as_bytes()) {
            state.failed = true;
            eprintln!("warning: {CENSUS_VAR}: the footer's write failed: {error}");
        }
        let _ = state.writer.flush();
    }

    /// The file sink's state; none for a test's in-memory sink.
    fn writer_state(&self) -> Option<&Mutex<WriterState>> {
        match &self.sink {
            Sink::Writer(state) => Some(state),
            #[cfg(test)]
            Sink::Memory(_) => None,
        }
    }

    fn stamps(&self) -> std::sync::MutexGuard<'_, HashMap<Span, Stamp>> {
        self.stamps
            .lock()
            .unwrap_or_else(|poison| poison.into_inner())
    }
}

/// Stamp one clause result as it returns (§5.2): an argument's own symbol
/// takes its argument's stamp, if it has one, and every other symbol is the
/// template's, `Module` of the macro's defining module, under a new
/// expansion.
pub(crate) fn stamp(expansion: &marshal::Expansion, macro_fq: &FQSymbol, call: Span) {
    let Some(census) = census() else {
        return;
    };
    let id = census.next_expansion.fetch_add(1, Ordering::Relaxed);
    let mut stamps = census.stamps();
    stamp_node(
        &expansion.sexp,
        &mut |name, span| match expansion.caller_text.get(&span) {
            Some(argument) => {
                if let Some(inherited) = stamps.get(argument).cloned() {
                    stamps.insert(span, inherited);
                }
            }
            None => {
                stamps.insert(
                    span,
                    Stamp {
                        written: name.to_string(),
                        expansion: id,
                        macro_fq: macro_fq.clone(),
                        call,
                    },
                );
            }
        },
    );
}

fn stamp_node(sexp: &Sexp, visit: &mut dyn FnMut(&str, Span)) {
    match sexp {
        Sexp::Symbol(name, span, _) => visit(name, *span),
        Sexp::List(children, _) | Sexp::Bracket(children, _) => {
            for child in children {
                stamp_node(child, visit);
            }
        }
        Sexp::Annotated {
            annotation,
            subject,
            ..
        } => {
            stamp_node(annotation, visit);
            stamp_node(subject, visit);
        }
        _ => {}
    }
}

/// What the census resolves names against: the committed tables, as macro
/// recognition reads them.
pub(crate) struct Resolution<'a> {
    pub(crate) symbol_tables: &'a dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    pub(crate) module_aliases: &'a ModuleAliases,
    pub(crate) prelude_fallback: &'a cranelisp_typecheck::PreludeFallback,
}

impl Resolution<'_> {
    /// Every declaration `name` names at `module`'s top level, in order; a
    /// refusal is the empty set.
    fn candidates(&self, module: &ModuleFullPath, name: &str) -> Vec<FQSymbol> {
        let Some(table) = expander::committed_view(self.symbol_tables, module) else {
            return Vec::new();
        };
        let view: View<'_, Code, ()> = View::single(&table);
        let prelude = ModuleFullPath::from(expander::PRELUDE_MODULE);
        let mut candidates = expander::committed_scope(
            self.symbol_tables,
            self.module_aliases,
            self.prelude_fallback,
            module,
            &view,
            &prelude,
        )
        .resolve_candidates(name, Span::SYNTHETIC)
        .map(|found| {
            found
                .into_iter()
                .map(|resolved| resolved.canonical)
                .collect()
        })
        .unwrap_or_else(|_| Vec::new());
        candidates.sort();
        candidates
    }

    /// The macro `name` names at `module`'s top level, as recognition asks.
    fn macro_at(&self, module: &ModuleFullPath, name: &str) -> Option<FQSymbol> {
        expander::recognize_macro_head(
            self.symbol_tables,
            self.module_aliases,
            self.prelude_fallback,
            module,
            name,
            Span::SYNTHETIC,
        )
        .ok()
        .flatten()
    }
}

/// Observe a macro head today recognised as `today`, spelled `spelling`
/// (§5.8 (2)): a template's head is consumed before the form is fully
/// expanded, so it is compared here with what its defining module
/// recognises.
pub(crate) fn observe_head(
    resolution: &Resolution<'_>,
    caller: &ModuleFullPath,
    spelling: &str,
    span: Span,
    today: &FQSymbol,
) {
    let Some(census) = census() else {
        return;
    };
    let Some(stamp) = census.stamps().get(&span).cloned() else {
        return;
    };
    let defining_module = &stamp.macro_fq.module;
    // A same-module head reads the caller's top level today; a caller local
    // of its spelling stops its recognition, so the kept form shows it.
    if defining_module == caller || RESERVED_WORDS.contains(&stamp.written.as_str()) {
        return;
    }
    let first = census
        .heads
        .lock()
        .unwrap_or_else(|poison| poison.into_inner())
        .insert(span);
    if !first {
        return;
    }
    let defining = match resolution.macro_at(defining_module, &stamp.written) {
        Some(found) if found == *today => return,
        Some(found) => vec![found],
        None => resolution.candidates(defining_module, &stamp.written),
    };
    let counter = if defining.is_empty() {
        Counter::C1
    } else {
        Counter::C2
    };
    census.emit(Record {
        counter,
        macro_fq: stamp.macro_fq.clone(),
        caller_module: caller.clone(),
        name: stamp.written.clone(),
        today: spelling.to_string(),
        position: Position::ConsumedHead,
        call: stamp.call,
        defining,
        caller: Some(CallerAnswer::Declarations(vec![today.clone()])),
    });
}

/// Run §5.4's pass over fully expanded forms, in the order the walk kept
/// them, and record each reference the frontend reads in them that the pass
/// leaves `Module` and whose meaning that would change. `group` is true for
/// the forms of one written call's output (§5.7), whose declarations the
/// pass reads; a written form that no macro produced is observed alone.
pub(crate) fn observe(
    resolution: &Resolution<'_>,
    caller: &ModuleFullPath,
    forms: &[Sexp],
    group: bool,
) {
    let Some(census) = census() else {
        return;
    };
    let copies: Vec<CensusCopy> = {
        let stamps = census.stamps();
        let declared = if group {
            expander::template_scope::declarations(forms)
        } else {
            HashMap::new()
        };
        forms
            .iter()
            .enumerate()
            .filter_map(|(index, form)| {
                let mut walk = Walk {
                    stamps: &stamps,
                    declared: &declared,
                    form: index,
                    verdicts: HashMap::new(),
                };
                walk.node(form, &Scope::new());
                CensusCopy::of(form, &stamps, &walk.verdicts)
            })
            .collect()
    };
    for copy in copies {
        for record in copy.records(resolution, caller) {
            census.emit(record);
        }
    }
}

/// A symbol §5.4 leaves `Module`: the reference it becomes if the frontend
/// builds one from it.
struct Scoped {
    stamp: Stamp,
    /// The symbol's spelling in today's output.
    today: String,
    /// A binder of the caller's or of another expansion binds the name here.
    caller_bound: bool,
    /// Its group declares the name in a later form (C7).
    declared_later: bool,
}

/// §5.4's verdict on one stamped symbol left `Module`.
#[derive(Clone, Copy)]
struct Verdict {
    caller_bound: bool,
    declared_later: bool,
}

/// The census copy of one kept form, its scoped symbols numbered by their
/// stand-in module.
struct CensusCopy {
    sexp: Sexp,
    scoped: Vec<Scoped>,
}

impl CensusCopy {
    /// The copy of `form`, each stamped symbol spelled as the template wrote
    /// it, and `Module(#census-n)` on the `n`th symbol §5.4 leaves `Module`.
    /// `None` when the form holds no such symbol.
    fn of(
        form: &Sexp,
        stamps: &HashMap<Span, Stamp>,
        verdicts: &HashMap<Span, Verdict>,
    ) -> Option<CensusCopy> {
        if verdicts.is_empty() {
            return None;
        }
        let mut scoped = Vec::new();
        let sexp = copy_node(form, stamps, verdicts, &mut scoped);
        Some(CensusCopy { sexp, scoped })
    }

    /// Build the copy, visit each reference node, and classify each scoped
    /// symbol the frontend read as a reference, once.
    fn records(self, resolution: &Resolution<'_>, caller: &ModuleFullPath) -> Vec<Record> {
        let built = match crate::worker::build_program_compat(std::slice::from_ref(&self.sexp)) {
            Ok(built) => built,
            Err(error) => return self.unbuilt(caller, &error.to_string()),
        };
        let mut visitor = References::default();
        for top in &built {
            visitor.top_level(top);
        }
        let mut seen = HashSet::new();
        let mut records = Vec::new();
        for (index, position) in visitor.found {
            if !seen.insert(index) {
                continue;
            }
            let Some(scoped) = self.scoped.get(index) else {
                continue;
            };
            if let Some(record) = classify(resolution, caller, scoped, position) {
                records.push(record);
            }
        }
        records
    }

    /// The one record of a copy the frontend refused, at its first scoped
    /// symbol's call.
    fn unbuilt(&self, caller: &ModuleFullPath, refusal: &str) -> Vec<Record> {
        let Some(first) = self.scoped.first() else {
            return Vec::new();
        };
        vec![Record {
            counter: Counter::Unbuilt,
            macro_fq: first.stamp.macro_fq.clone(),
            caller_module: caller.clone(),
            name: String::new(),
            today: refusal.to_string(),
            position: Position::Form,
            call: first.stamp.call,
            defining: Vec::new(),
            caller: None,
        }]
    }
}

fn copy_node(
    sexp: &Sexp,
    stamps: &HashMap<Span, Stamp>,
    verdicts: &HashMap<Span, Verdict>,
    scoped: &mut Vec<Scoped>,
) -> Sexp {
    match sexp {
        Sexp::Symbol(today, span, _) => match (stamps.get(span), verdicts.get(span)) {
            (Some(stamp), Some(verdict)) => {
                let token = ModuleFullPath::from(format!("{TOKEN_PREFIX}{}", scoped.len()));
                scoped.push(Scoped {
                    stamp: stamp.clone(),
                    today: today.clone(),
                    caller_bound: verdict.caller_bound,
                    declared_later: verdict.declared_later,
                });
                Sexp::Symbol(stamp.written.clone(), *span, ReferenceScope::Module(token))
            }
            (Some(stamp), None) => {
                Sexp::Symbol(stamp.written.clone(), *span, ReferenceScope::Enclosing)
            }
            (None, _) => sexp.clone(),
        },
        Sexp::List(children, span) => Sexp::List(
            children
                .iter()
                .map(|child| copy_node(child, stamps, verdicts, scoped))
                .collect(),
            *span,
        ),
        Sexp::Bracket(children, span) => Sexp::Bracket(
            children
                .iter()
                .map(|child| copy_node(child, stamps, verdicts, scoped))
                .collect(),
            *span,
        ),
        Sexp::Annotated {
            annotation,
            subject,
            span,
        } => Sexp::Annotated {
            annotation: Box::new(copy_node(annotation, stamps, verdicts, scoped)),
            subject: Box::new(copy_node(subject, stamps, verdicts, scoped)),
            span: *span,
        },
        other => other.clone(),
    }
}

fn classify(
    resolution: &Resolution<'_>,
    caller: &ModuleFullPath,
    scoped: &Scoped,
    position: Position,
) -> Option<Record> {
    let name = &scoped.stamp.written;
    // Only a value reference can be bound by a local.
    let caller_bound = scoped.caller_bound && position == Position::Value;
    let record = |counter, defining, caller_answer| Record {
        counter,
        macro_fq: scoped.stamp.macro_fq.clone(),
        caller_module: caller.clone(),
        name: name.clone(),
        today: scoped.today.clone(),
        position,
        call: scoped.stamp.call,
        defining,
        caller: caller_answer,
    };
    if scoped.declared_later {
        return Some(record(Counter::C7, Vec::new(), None));
    }
    let defining_module = &scoped.stamp.macro_fq.module;
    if defining_module == caller {
        // Today a same-module template name is read in the caller's lexical
        // scope; its module's top level differs from that only under a local.
        return caller_bound.then(|| {
            let defining = resolution.candidates(defining_module, name);
            record(Counter::C9, defining, Some(CallerAnswer::Local))
        });
    }
    let defining = resolution.candidates(defining_module, name);
    let caller_answer = if caller_bound {
        CallerAnswer::Local
    } else {
        CallerAnswer::Declarations(resolution.candidates(caller, name))
    };
    let counter = if defining.is_empty() {
        Counter::C1
    } else {
        match &caller_answer {
            CallerAnswer::Local => Counter::C2,
            CallerAnswer::Declarations(found) if !found.is_empty() && *found != defining => {
                Counter::C2
            }
            CallerAnswer::Declarations(_) => return None,
        }
    };
    Some(record(counter, defining, Some(caller_answer)))
}

/// The index of a census copy's scoped symbol from its stand-in scope.
fn token(scope: &ReferenceScope) -> Option<usize> {
    match scope {
        ReferenceScope::Module(module) => module.as_ref().strip_prefix(TOKEN_PREFIX)?.parse().ok(),
        ReferenceScope::Enclosing => None,
    }
}

/// Every reference node of built forms, in order: each `Expr::Var`, pattern
/// constructor, `TypeRef` and `TraitRef`, through every node kind. The
/// matches name every variant, so a new node kind stops this compiling until
/// it is visited.
#[derive(Default)]
struct References {
    found: Vec<(usize, Position)>,
}

impl References {
    fn reference(&mut self, scope: &ReferenceScope, position: Position) {
        if let Some(index) = token(scope) {
            self.found.push((index, position));
        }
    }

    fn top_level(&mut self, top: &TopLevel) {
        match top {
            TopLevel::Defn(defn) => self.defn(defn),
            TopLevel::Expr(expr) => self.expr(expr),
            TopLevel::TraitDecl(decl) => {
                for method in &decl.methods {
                    for (_, ty) in &method.params {
                        self.type_expr(ty);
                    }
                    self.method_tail(&method.tail);
                }
            }
            TopLevel::TraitImpl(implementation) => {
                self.reference(&implementation.trait_name.scope, Position::Trait);
                self.type_expr(&implementation.target);
                for (_, bound) in &implementation.type_constraints {
                    self.bound(bound);
                }
                for method in &implementation.methods {
                    self.defn(method);
                }
            }
            TopLevel::TypeDef { constructors, .. } => {
                for constructor in constructors {
                    for field in &constructor.fields {
                        self.type_expr(&field.type_expr);
                    }
                }
            }
        }
    }

    fn defn(&mut self, defn: &cranelisp_types::Defn) {
        for variant in &defn.variants {
            for (_, ty) in &variant.params {
                if let Some(ty) = ty {
                    self.type_expr(ty);
                }
            }
            self.expr(&variant.body);
        }
    }

    /// A trait method's unparsed tail, read as typecheck reads it: an
    /// annotated default body, else a return type when it builds as one,
    /// else a default body.
    fn method_tail(&mut self, tail: &Sexp) {
        if let Sexp::Annotated {
            annotation,
            subject,
            ..
        } = tail
        {
            self.tail_type(annotation);
            if let Ok(body) = cranelisp_frontend::build_expr(subject) {
                self.expr(&body);
            }
            return;
        }
        if !self.tail_type(tail)
            && let Ok(body) = cranelisp_frontend::build_expr(tail)
        {
            self.expr(&body);
        }
    }

    /// Build `sexp` as a type, as typecheck's tail reader does, and visit it.
    fn tail_type(&mut self, sexp: &Sexp) -> bool {
        let span = sexp.span();
        let carrier = Sexp::Annotated {
            annotation: Box::new(sexp.clone()),
            subject: Box::new(Sexp::Bool(true, span)),
            span,
        };
        match cranelisp_frontend::build_expr(&carrier) {
            Ok(Expr::Annotate { annotation, .. }) => {
                self.type_expr(&annotation);
                true
            }
            _ => false,
        }
    }

    fn expr(&mut self, expr: &Expr) {
        match expr {
            Expr::IntLit { .. }
            | Expr::FloatLit { .. }
            | Expr::BoolLit { .. }
            | Expr::StringLit { .. } => {}
            Expr::Var { scope, .. } => self.reference(scope, Position::Value),
            Expr::Let { bindings, body, .. } | Expr::ParBind { bindings, body, .. } => {
                for (_, value) in bindings {
                    self.expr(value);
                }
                self.expr(body);
            }
            Expr::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                self.expr(cond);
                self.expr(then_branch);
                self.expr(else_branch);
            }
            Expr::Lambda { params, body, .. } => {
                for (_, ty) in params {
                    if let Some(ty) = ty {
                        self.type_expr(ty);
                    }
                }
                self.expr(body);
            }
            Expr::Apply { callee, args, .. } => {
                self.expr(callee);
                for arg in args {
                    self.expr(arg);
                }
            }
            Expr::Match {
                scrutinee, arms, ..
            } => {
                self.expr(scrutinee);
                for arm in arms {
                    match &arm.pattern {
                        Pattern::Constructor { name, .. } => {
                            self.reference(&name.scope, Position::Constructor)
                        }
                        Pattern::Wildcard { .. } | Pattern::Var { .. } => {}
                    }
                    self.expr(&arm.body);
                }
            }
            Expr::Annotate {
                annotation, expr, ..
            } => {
                self.type_expr(annotation);
                self.expr(expr);
            }
            Expr::VecLit { elements, .. } => {
                for element in elements {
                    self.expr(element);
                }
            }
            Expr::Trace { body, .. } => self.expr(body),
            Expr::LaunchContinue {
                launched,
                continuation,
                ..
            } => {
                self.expr(launched);
                self.expr(continuation);
            }
            Expr::ConstrADT { fields, .. } => {
                for field in fields {
                    self.expr(field);
                }
            }
        }
    }

    fn type_expr(&mut self, ty: &TypeExpr) {
        match ty {
            TypeExpr::Named(reference) => self.reference(&reference.scope, Position::Type),
            TypeExpr::SelfType | TypeExpr::TypeVar(_) => {}
            TypeExpr::FnType(params, result) => {
                for param in params {
                    self.type_expr(param);
                }
                self.type_expr(result);
            }
            TypeExpr::Applied(head, args) => {
                self.reference(&head.scope, Position::Type);
                for arg in args {
                    self.type_expr(arg);
                }
            }
            TypeExpr::Bounds(bounds) | TypeExpr::BoundedVar(bounds, _) => {
                for bound in bounds {
                    self.bound(bound);
                }
            }
        }
    }

    fn bound(&mut self, bound: &BoundRef) {
        self.reference(&bound.trait_ref.scope, Position::Trait);
        for arg in &bound.args {
            self.type_expr(arg);
        }
    }
}

/// The names bound at a position, each with the expansion of its binder
/// (`None` for a binder no template wrote).
type Scope = HashMap<String, Option<ExpansionId>>;

/// §5.4's walk over one form, with §2's binder model (the shared binder
/// enumeration, the quote shield, the `defmacro` shape): a verdict for every
/// stamped symbol it leaves `Module`, wherever it stands. Which of them the
/// frontend reads as a reference is the frontend's to say.
struct Walk<'a> {
    stamps: &'a HashMap<Span, Stamp>,
    declared: &'a HashMap<String, usize>,
    form: usize,
    verdicts: HashMap<Span, Verdict>,
}

impl Walk<'_> {
    fn node(&mut self, sexp: &Sexp, scope: &Scope) {
        match sexp {
            Sexp::Symbol(_, span, _) => self.symbol(*span, scope),
            Sexp::List(children, _) if !children.is_empty() => self.list(children, scope),
            Sexp::Bracket(children, _) => {
                for child in children {
                    self.node(child, scope);
                }
            }
            Sexp::Annotated {
                annotation,
                subject,
                ..
            } => {
                self.node(annotation, scope);
                self.node(subject, scope);
            }
            _ => {}
        }
    }

    fn symbol(&mut self, span: Span, scope: &Scope) {
        let Some(stamp) = self.stamps.get(&span) else {
            return;
        };
        let name = stamp.written.as_str();
        if RESERVED_WORDS.contains(&name) {
            return;
        }
        let bound = scope.get(name);
        // Rule 1: bound by a binder of its own expansion.
        if bound == Some(&Some(stamp.expansion)) {
            return;
        }
        // Rule 2: declared by its group, in this form or an earlier one.
        let declared_later = match self.declared.get(name) {
            Some(&at) if at <= self.form => return,
            Some(_) => true,
            None => false,
        };
        self.verdicts.insert(
            span,
            Verdict {
                caller_bound: bound.is_some(),
                declared_later,
            },
        );
    }

    fn binder(&self, scope: &mut Scope, name: &str, span: Span) {
        let expansion = self.stamps.get(&span).map(|stamp| stamp.expansion);
        scope.insert(name.to_string(), expansion);
    }

    fn list(&mut self, children: &[Sexp], scope: &Scope) {
        match cranelisp_types::quote_head(children) {
            Some(QuoteHead::Quote) => return,
            Some(QuoteHead::Quasiquote) => return self.quasiquoted(&children[1], scope, 0),
            Some(QuoteHead::Unquote | QuoteHead::UnquoteSplicing) | None => {}
        }
        if let Some(Sexp::Symbol(head, _, _)) = children.first() {
            match head.as_str() {
                "defn" | "defn-" | "defmacro" | "defmacro-" => return self.defn(children, scope),
                "let" => return self.let_form(children, scope),
                "fn" | "lambda" => return self.fn_form(children, scope),
                "match" => return self.match_form(children, scope),
                _ => {}
            }
        }
        for child in children {
            self.node(child, scope);
        }
    }

    /// Only the body of a live unquote is an expression (§2.4).
    fn quasiquoted(&mut self, sexp: &Sexp, scope: &Scope, depth: usize) {
        let children = match sexp {
            Sexp::List(children, _) | Sexp::Bracket(children, _) => children,
            _ => return,
        };
        if matches!(sexp, Sexp::List(..)) {
            match cranelisp_types::quote_head(children) {
                Some(QuoteHead::Unquote | QuoteHead::UnquoteSplicing) => {
                    return if depth == 0 {
                        self.node(&children[1], scope)
                    } else {
                        self.quasiquoted(&children[1], scope, depth - 1)
                    };
                }
                Some(QuoteHead::Quasiquote) => {
                    return self.quasiquoted(&children[1], scope, depth + 1);
                }
                Some(QuoteHead::Quote) | None => {}
            }
        }
        for child in children {
            self.quasiquoted(child, scope, depth);
        }
    }

    /// `defn`, and `defmacro` by the same shape: the name is in scope in the
    /// bodies (§2.5), each parameter in its own body.
    fn defn(&mut self, children: &[Sexp], scope: &Scope) {
        let mut scope = scope.clone();
        if let Some(Sexp::Symbol(name, span, _)) = children.get(1) {
            self.binder(&mut scope, name, *span);
        }
        for child in children.iter().take(2) {
            self.node(child, &scope);
        }
        let mut index = 2;
        if let Some(Sexp::Str(..)) = children.get(index) {
            index += 1;
        }
        match children.get(index) {
            Some(Sexp::Bracket(params, _)) => {
                let inner = self.with_params(&scope, params);
                for body in &children[index + 1..] {
                    self.node(body, &inner);
                }
            }
            _ => {
                for variant in &children[index..] {
                    match variant {
                        Sexp::List(items, _) if items.len() == 2 => match &items[0] {
                            Sexp::Bracket(params, _) => {
                                let inner = self.with_params(&scope, params);
                                self.node(&items[1], &inner);
                            }
                            _ => self.node(variant, &scope),
                        },
                        other => self.node(other, &scope),
                    }
                }
            }
        }
    }

    /// A parameter bracket walked in the enclosing scope (its annotations
    /// are read there), and the scope its binders extend.
    fn with_params(&mut self, scope: &Scope, params: &[Sexp]) -> Scope {
        for param in params {
            self.node(param, scope);
        }
        let mut inner = scope.clone();
        for (name, span) in expander::param_binders(params) {
            self.binder(&mut inner, name, span);
        }
        inner
    }

    fn fn_form(&mut self, children: &[Sexp], scope: &Scope) {
        match children {
            [head, Sexp::Bracket(params, _), body] => {
                self.node(head, scope);
                let inner = self.with_params(scope, params);
                self.node(body, &inner);
            }
            _ => self.children(children, scope),
        }
    }

    /// `let` binds sequentially: each value is read before its own name.
    fn let_form(&mut self, children: &[Sexp], scope: &Scope) {
        let [_, Sexp::Bracket(bindings, _), body] = children else {
            return self.children(children, scope);
        };
        let mut scope = scope.clone();
        let mut index = 0;
        while index < bindings.len() {
            let binder = match &bindings[index] {
                Sexp::Symbol(name, span, _) => Some((name.as_str(), *span)),
                _ => None,
            };
            self.node(&bindings[index], &scope);
            index += 1;
            while index < bindings.len() && expander::is_annotation_symbol(&bindings[index]) {
                self.node(&bindings[index], &scope);
                index += 1;
            }
            if let Some(value) = bindings.get(index) {
                self.node(value, &scope);
                index += 1;
            }
            if let Some((name, span)) = binder {
                self.binder(&mut scope, name, span);
            }
        }
        self.node(body, &scope);
    }

    /// A pattern is walked in the enclosing scope; its variables bind its
    /// arm's body.
    fn match_form(&mut self, children: &[Sexp], scope: &Scope) {
        let last = children.len() - 1;
        let (true, Sexp::Bracket(arms, _)) = (children.len() >= 3, &children[last]) else {
            return self.children(children, scope);
        };
        for scrutinee in &children[1..last] {
            self.node(scrutinee, scope);
        }
        for arm in arms.chunks(2) {
            let [pattern, body] = arm else {
                self.node(&arm[0], scope);
                continue;
            };
            self.node(pattern, scope);
            let mut inner = scope.clone();
            for (name, span) in expander::pattern_binder_symbols(pattern) {
                self.binder(&mut inner, name, span);
            }
            self.node(body, &inner);
        }
    }

    fn children(&mut self, children: &[Sexp], scope: &Scope) {
        for child in children {
            self.node(child, scope);
        }
    }
}

impl Record {
    fn json_line(&self, process: &str) -> String {
        let counter = format!("{:?}", self.counter);
        let position = match self.position {
            Position::Value => "value",
            Position::Constructor => "constructor",
            Position::Type => "type",
            Position::Trait => "trait",
            Position::ConsumedHead => "consumed-head",
            Position::Form => "form",
        };
        let caller = match &self.caller {
            None => "null".to_string(),
            Some(CallerAnswer::Local) => json_string("local"),
            Some(CallerAnswer::Declarations(found)) => {
                json_strings(found.iter().map(ToString::to_string))
            }
        };
        let caller_resolves = match &self.caller {
            Some(answer) if self.counter == Counter::C1 => answer.resolves().to_string(),
            _ => "null".to_string(),
        };
        format!(
            "{{\"record\":\"symbol\",\"process\":{},\"counter\":{},\"macro\":{},\
             \"defining_module\":{},\"caller_module\":{},\"name\":{},\"today\":{},\
             \"position\":{},\"caller_resolves\":{},\"defining\":{},\"caller\":{},\
             \"call\":[{},{}],\"args\":{}}}",
            json_string(process),
            json_string(&counter),
            json_string(&self.macro_fq.to_string()),
            json_string(self.macro_fq.module.as_ref()),
            json_string(self.caller_module.as_ref()),
            json_string(&self.name),
            json_string(&self.today),
            json_string(position),
            caller_resolves,
            json_strings(self.defining.iter().map(ToString::to_string)),
            caller,
            self.call.start,
            self.call.end,
            json_strings(std::env::args()),
        )
    }
}

fn json_strings(items: impl IntoIterator<Item = String>) -> String {
    let items: Vec<String> = items.into_iter().map(|item| json_string(&item)).collect();
    format!("[{}]", items.join(","))
}

fn json_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Record into memory for this process, in place of the variable's file.
#[cfg(test)]
pub(crate) fn record_in_memory() {
    let installed = CENSUS
        .get_or_init(|| {
            Some(Census::new(
                Sink::Memory(Mutex::new(Vec::new())),
                "test".to_string(),
            ))
        })
        .as_ref();
    assert!(
        matches!(installed.map(|census| &census.sink), Some(Sink::Memory(_))),
        "the census was already started from the environment in this process"
    );
}

/// Take what the in-memory census has recorded so far.
#[cfg(test)]
pub(crate) fn take_records() -> Vec<Record> {
    match census().map(|census| &census.sink) {
        Some(Sink::Memory(records)) => {
            std::mem::take(&mut *records.lock().unwrap_or_else(|poison| poison.into_inner()))
        }
        _ => Vec::new(),
    }
}
