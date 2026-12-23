//! Row 9 of `design/int/expansion-qualification-scope.md` §5.9: the
//! census's detection proof. One planted case per counter is counted once,
//! and a conforming fixture records nothing.

use std::path::Path;

use cranelisp_types::{CodegenBehaviour, FQSymbol, ModuleFullPath, Sexp, Symbol};

use super::{CallerAnswer, Counter, Record, record_in_memory, take_records};
use crate::session_v4::{CompilerSession, RunMode, SessionSettings};

/// A prompt session over `root`, where a module `h` is `h.cl` holding
/// `home`, with the census recording into memory.
fn session(root: &Path, home: &str) -> CompilerSession {
    record_in_memory();
    std::fs::write(root.join("h.cl"), home).unwrap();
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

/// Evaluate each setup line, which must succeed, then `call`, and return what
/// the census recorded for the call alone, with the call's value when it
/// evaluated.
fn census_of(home: &str, setup: &[&str], call: &str) -> (Vec<Record>, Option<i64>) {
    let (records, evaluated) = census_of_call(home, setup, call);
    (records, evaluated.ok().flatten())
}

/// As [`census_of`], with the call's outcome: its value, or its error text.
fn census_of_call(
    home: &str,
    setup: &[&str],
    call: &str,
) -> (Vec<Record>, Result<Option<i64>, String>) {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path(), home);
    for line in setup {
        s.eval(line)
            .unwrap_or_else(|e| panic!("`{line}` evaluates: {e}"));
    }
    take_records();
    let evaluated = s
        .eval(call)
        .map(|result| result.map(|result| result.value()))
        .map_err(|e| e.to_string());
    let records = take_records();
    s.shutdown();
    (records, evaluated)
}

/// The counter and name of each record, in order.
fn counted(records: &[Record]) -> Vec<(Counter, &str)> {
    records
        .iter()
        .map(|record| (record.counter, record.name.as_str()))
        .collect()
}

fn fq(module: &str, name: &str) -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from(module),
        symbol: Symbol::from(name),
    }
}

/// The one record of a planted case.
fn only((records, _): (Vec<Record>, Option<i64>)) -> Record {
    assert_eq!(records.len(), 1, "counted once: {records:#?}");
    records.into_iter().next().unwrap()
}

// spec: language §9.8; design/int/expansion-qualification-scope.md §5.8 C1 —
// a foreign template names what its module does not define and the caller
// does: counted once, as resolved by the caller.
#[test]
fn a_name_the_defining_module_lacks_is_counted_c1() {
    let record = only(census_of(
        "(defmacro mz [] '(zed))\n",
        &["(defn zed [] 3)"],
        "(h/mz)",
    ));
    assert_eq!(record.counter, Counter::C1);
    assert_eq!(record.name, "zed");
    assert_eq!(record.macro_fq, fq("h", "mz"));
    assert!(record.defining.is_empty());
    assert_eq!(
        record.caller,
        Some(CallerAnswer::Declarations(vec![fq("user", "zed")]))
    );
}

// spec: language §9.8; design/int/expansion-qualification-scope.md §5.8 C2 —
// a foreign template's name that the caller also defines: counted once,
// with both answers.
#[test]
fn a_name_the_caller_answers_differently_is_counted_c2() {
    let record = only(census_of(
        "(defn helper [] 1)\n(defmacro mh [] '(helper))\n",
        &["(defn helper [] 2)"],
        "(h/mh)",
    ));
    assert_eq!(record.counter, Counter::C2);
    assert_eq!(record.name, "helper");
    assert_eq!(record.defining, vec![fq("h", "helper")]);
    assert_eq!(
        record.caller,
        Some(CallerAnswer::Declarations(vec![fq("user", "helper")]))
    );
}

// spec: language §9.8; design/int/expansion-qualification-scope.md §5.7, §5.8
// C7 — a reference to a name an inner macro of the same output declares in a
// later form: counted once.
#[test]
fn a_name_declared_by_a_later_form_of_its_expansion_is_counted_c7() {
    let record = only(census_of(
        "(defmacro def [n v] `(defn ~n [] ~v))\n\
         (defmacro mm [] '(begin (defn g [] (x)) (def x 1)))\n",
        &[],
        "(h/mm)",
    ));
    assert_eq!(record.counter, Counter::C7);
    assert_eq!(record.name, "x");
    assert_eq!(record.macro_fq, fq("h", "mm"));
}

// spec: language §9.8; design/int/expansion-qualification-scope.md §5.8 C9 —
// a same-module template name under a caller local of its spelling: counted
// once.
#[test]
fn a_same_module_name_under_a_caller_local_is_counted_c9() {
    let record = only(census_of(
        "",
        &["(defn y [] 5)", "(defmacro ms [] 'y)"],
        "(let [y 1] (ms))",
    ));
    assert_eq!(record.counter, Counter::C9);
    assert_eq!(record.name, "y");
    assert_eq!(record.macro_fq, fq("user", "ms"));
    assert_eq!(record.caller, Some(CallerAnswer::Local));
}

// spec: language §9.8; design/int/expansion-qualification-scope.md §5.4,
// §5.8 — negative leg: a template naming only what its module imports, its
// own binders, its own declarations and quoted data, used from a caller that
// defines its binders' names, records nothing.
#[test]
fn a_conforming_template_records_nothing() {
    let home = "\
(import [primitives [add-i64]])
(defmacro conf [a] `(let [x 1 q (quote (zork))] (add-i64 x ~a)))
(defmacro decl [] '(begin (defn tw [n] (add-i64 n n)) (tw 3)))
";
    let setup = [
        "(import [primitives [add-i64]])",
        "(defn x [] 9)",
        "(defn n [] 9)",
    ];
    for (call, expected) in [("(h/conf 2)", 3), ("(h/decl)", 6)] {
        let (records, value) = census_of(home, &setup, call);
        assert_eq!(value, Some(expected), "{call} evaluates");
        assert!(records.is_empty(), "{call} records nothing: {records:#?}");
    }
}

// spec: language §9.8, §9.3.4; design/int/expansion-qualification-scope.md
// §5.8 (2) — a template head is read at its defining module: the caller's
// macro only is C1, and with the template's names stamped (change-set B) the
// head is no macro at `h`, so it stays a call that `h` cannot answer; `h`'s
// own macro, nothing; `h`'s function against the caller's macro is C2 and
// calls `h`'s function.
#[test]
fn a_consumed_template_head_is_counted_at_recognition() {
    let outer = "(defmacro outer [] '(helper))\n";
    let (records, value) = census_of(outer, &["(defmacro helper [] '7)"], "(h/outer)");
    assert_eq!(value, None, "the caller's macro does not answer");
    assert_eq!(counted(&records), [(Counter::C1, "helper")], "{records:#?}");

    let own = format!("(defmacro helper [] '7)\n{outer}");
    let (records, value) = census_of(&own, &[], "(h/outer)");
    assert_eq!(value, Some(7));
    assert!(records.is_empty(), "{records:#?}");

    let function = format!("(defn helper [] 7)\n{outer}");
    let (records, value) = census_of(&function, &["(defmacro helper [] '8)"], "(h/outer)");
    assert_eq!(value, Some(7), "`h`'s function answers");
    assert_eq!(counted(&records), [(Counter::C2, "helper")], "{records:#?}");
}

// spec: language §9.8; design/int/expansion-qualification-scope.md §5.8 (3) —
// a template's type reference to a type only the caller has is C1 at every
// type position, once each.
#[test]
fn a_template_type_name_only_the_caller_has_is_counted_c1() {
    let setup = [
        "(deftype T [:primitives/Int v])",
        "(deftrait Tr (tr [x] primitives/Int))",
    ];
    let cases: [(&str, &str, &[&str]); 5] = [
        ("(defmacro m [] '(fn [:T x] x))", "((h/m) (T 1))", &["T"]),
        ("(defmacro m [x] `(let [y :T ~x] 1))", "(h/m (T 1))", &["T"]),
        ("(defmacro m [] '(deftype Box [:T v]))", "(h/m)", &["T"]),
        (
            "(defmacro m [] '(deftrait Sh (sh [:T x] primitives/Int)))",
            "(h/m)",
            &["T"],
        ),
        (
            "(defmacro m [] '(impl Tr T (defn tr [x] 7)))",
            "(h/m)",
            &["Tr", "T"],
        ),
    ];
    for (template, call, names) in cases {
        let (records, evaluated) = census_of_call(template, &setup, call);
        let expected: Vec<(Counter, &str)> = names.iter().map(|n| (Counter::C1, *n)).collect();
        assert_eq!(
            counted(&records),
            expected,
            "{template}, evaluated {evaluated:?}: {records:#?}"
        );
    }
}

// spec: language §9.8; design/int/expansion-qualification-scope.md §5.8 (3) —
// a type both modules declare, differently, is C2; a type variable, `self`
// and a type both see alike record nothing.
#[test]
fn a_template_type_name_both_declare_is_c2_and_variables_record_nothing() {
    let (records, _) = census_of_call(
        "(deftype T [:primitives/Int v])\n(defmacro m [] '(fn [:T x] x))\n",
        &["(deftype T [:primitives/Int v])"],
        "(h/m)",
    );
    assert_eq!(counted(&records), [(Counter::C2, "T")], "{records:#?}");
    for (template, call) in [
        ("(defmacro m [] '(fn [:primitives/Int x] x))", "((h/m) 5)"),
        ("(defmacro m [] '(deftrait Q (q [x] self)))", "(h/m)"),
        ("(defmacro m [] '(deftype (Bx a) (Bx [:a v])))", "(h/m)"),
    ] {
        let (records, evaluated) = census_of_call(template, &[], call);
        assert!(evaluated.is_ok(), "{template} evaluates: {evaluated:?}");
        assert!(records.is_empty(), "{template}: {records:#?}");
    }
}

// spec: language §9.8; design/int/expansion-qualification-scope.md §5.4
// rule 2, §5.8 (4) — J11's shape: `mk` refers to `b`, which the inner macro
// `defb` declares in its own template; the group owns the declaration, so it
// is C7 and not C1. A name no form of the group declares is C1.
#[test]
fn a_declaration_an_inner_macro_spells_belongs_to_the_group() {
    let home = "\
(defmacro defb [] '(defn b [] 7))
(defmacro mk [] '(begin (defn a [] (b)) (defb)))
(defmacro mz [] '(begin (defn a [] (zz)) (defb)))
";
    let (records, _) = census_of(home, &[], "(h/mk)");
    assert_eq!(counted(&records), [(Counter::C7, "b")], "{records:#?}");
    let (records, _) = census_of(home, &["(defn zz [] 1)"], "(h/mz)");
    assert_eq!(counted(&records), [(Counter::C1, "zz")], "{records:#?}");
}

// spec: language §9.8; design/int/expansion-qualification-scope.md §5.4 —
// a parameter under stacked annotations is a binder: `t` records nothing,
// beside a control reference that is counted.
#[test]
fn a_parameter_under_stacked_annotations_records_nothing() {
    let home = "\
(deftrait Tr (tr [x] primitives/Int))
(deftrait Tr2 (tr2 [x] primitives/Int))
(defmacro mt [] '(fn [:Tr :Tr2 t] (zz t)))
";
    let (records, _) = census_of_call(home, &["(defn zz [x] 1)"], "(h/mt)");
    assert_eq!(counted(&records), [(Counter::C1, "zz")], "{records:#?}");
}

/// A sink that fails its write numbered `fail_at`, from 0, and accepts
/// every other.
struct Planted {
    out: std::sync::Arc<std::sync::Mutex<Vec<u8>>>,
    fail_at: Option<usize>,
    writes: usize,
}

impl std::io::Write for Planted {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let this = self.writes;
        self.writes += 1;
        if self.fail_at == Some(this) {
            return Err(std::io::Error::other("planted write failure"));
        }
        self.out.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Write a header, one record and the footer through a sink that fails its
/// write `fail_at`, and return each line's kind, process and record count.
fn protocol_lines(fail_at: Option<usize>) -> Vec<(String, String, Option<u64>)> {
    let out = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let census = super::Census::with_writer(
        Box::new(Planted {
            out: out.clone(),
            fail_at,
            writes: 0,
        }),
        "p-1".to_string(),
    );
    census.emit(Record {
        counter: Counter::C1,
        macro_fq: fq("h", "m"),
        caller_module: ModuleFullPath::from("user"),
        name: "zed".to_string(),
        today: "zed".to_string(),
        position: super::Position::Value,
        call: cranelisp_types::Span::new(1, 2),
        defining: Vec::new(),
        caller: Some(CallerAnswer::Declarations(Vec::new())),
    });
    census.finish();
    census.finish();
    let text = String::from_utf8(out.lock().unwrap().clone()).unwrap();
    text.lines()
        .map(|line| {
            let field = |key: &str| {
                let start = line
                    .find(&format!("\"{key}\":"))
                    .map(|at| at + key.len() + 3)?;
                Some(
                    line[start..]
                        .split(['"', ',', '}'])
                        .find(|s| !s.is_empty())?
                        .to_string(),
                )
            };
            (
                field("record").unwrap(),
                field("process").unwrap(),
                field("records").map(|n| n.parse().unwrap()),
            )
        })
        .collect()
}

// spec: design/int/expansion-qualification-scope.md §5.8, *A run is complete
// only if every process says so* — a process writes its header, its records
// and one footer whose count is its records; a write that fails after the
// header leaves the process without a footer, so the reading cannot count
// it as a zero.
#[test]
fn a_failed_write_leaves_the_process_without_a_footer() {
    let line = |record: &str, records| (record.to_string(), "p-1".to_string(), records);
    assert_eq!(
        protocol_lines(None),
        [
            line("process", None),
            line("symbol", None),
            line("footer", Some(1))
        ]
    );
    // The record's write fails; the sink would accept the footer's.
    assert_eq!(protocol_lines(Some(1)), [line("process", None)]);
}

/// As [`census_of_call`], with further modules written beside `h`.
fn census_with(
    files: &[(&str, &str)],
    home: &str,
    setup: &[&str],
    call: &str,
) -> (Vec<Record>, Result<Option<i64>, String>) {
    let root = tempfile::tempdir().unwrap();
    for (name, source) in files {
        std::fs::write(root.path().join(name), source).unwrap();
    }
    let mut s = session(root.path(), home);
    for line in setup {
        s.eval(line)
            .unwrap_or_else(|e| panic!("`{line}` evaluates: {e}"));
    }
    take_records();
    let evaluated = s
        .eval(call)
        .map(|result| result.map(|result| result.value()))
        .map_err(|e| e.to_string());
    let records = take_records();
    s.shutdown();
    (records, evaluated)
}

const TRAIT_LIB: (&str, &str) = ("lib.cl", "(deftrait Tr (trm [x] primitives/Int))\n");

// spec: language §9.8, spec/08-modules.md §8.3.5; design/int/
// expansion-qualification-scope.md §5.8 (3) — a lowercase name in a bound's
// place is a trait reference: a template's `tr` that only the caller binds,
// by a renamed import, is C1; bound at the defining module to the same
// trait, nothing.
#[test]
fn a_lowercase_trait_alias_in_a_template_bound_is_counted() {
    let template =
        "(deftrait Tr2 (tr2 [x] primitives/Int))\n(defmacro m [] '(fn [:tr :Tr2 x] x))\n";
    let (records, _) = census_with(
        &[TRAIT_LIB],
        template,
        &["(import [lib [(Tr tr)]])"],
        "(h/m)",
    );
    assert_eq!(counted(&records), [(Counter::C1, "tr")], "{records:#?}");
    assert_eq!(records[0].position, super::Position::Trait);

    let bound = format!("(import [lib [(Tr tr)]])\n{template}");
    let (records, _) = census_with(&[TRAIT_LIB], &bound, &["(import [lib [(Tr tr)]])"], "(h/m)");
    assert!(records.is_empty(), "{records:#?}");
}

// spec: language §9.8; design/int/expansion-qualification-scope.md §5.8 (3)
// — a qualified lowercase annotation is a named type: a template's `:m/x`
// that only the caller's alias resolves is C1.
#[test]
fn a_qualified_lowercase_template_type_is_counted_c1() {
    let (records, _) = census_with(
        &[("lib.cl", "(defn x [] 1)\n")],
        "(defmacro mq [] '(fn [:m/x y] y))\n",
        &["(import [(lib m) []])"],
        "(h/mq)",
    );
    assert_eq!(counted(&records), [(Counter::C1, "m/x")], "{records:#?}");
    assert_eq!(records[0].position, super::Position::Type);
}

// spec: language §9.8; design/int/expansion-qualification-scope.md §5.8 (3)
// — type-variable control: `:a`, and `:self` in an impl's method, build no
// reference node and record nothing, beside a counted control reference.
#[test]
fn a_template_type_variable_records_nothing() {
    let home = "\
(deftrait Tr2 (tr2 [x] primitives/Int))
(deftype T [:primitives/Int v])
(defmacro ma [] '(fn [:a x] (zz x)))
(defmacro ms [] '(impl Tr2 T (defn tr2 [:self x] (zz x))))
";
    for call in ["(h/ma)", "(h/ms)"] {
        let (records, _) = census_of_call(home, &["(defn zz [x] 7)"], call);
        assert_eq!(
            counted(&records),
            [(Counter::C1, "zz")],
            "{call}: {records:#?}"
        );
    }
}

/// Mark every symbol of `sexp` with its own stand-in scope, recording its
/// spelling by index.
fn mark_every_symbol(sexp: &Sexp, names: &mut Vec<String>) -> Sexp {
    match sexp {
        Sexp::Symbol(name, span, _) => {
            let token = format!("{}{}", super::TOKEN_PREFIX, names.len());
            names.push(name.clone());
            Sexp::Symbol(
                name.clone(),
                *span,
                cranelisp_types::ReferenceScope::Module(ModuleFullPath::from(token)),
            )
        }
        Sexp::List(children, span) => Sexp::List(
            children
                .iter()
                .map(|c| mark_every_symbol(c, names))
                .collect(),
            *span,
        ),
        Sexp::Bracket(children, span) => Sexp::Bracket(
            children
                .iter()
                .map(|c| mark_every_symbol(c, names))
                .collect(),
            *span,
        ),
        Sexp::Annotated {
            annotation,
            subject,
            span,
        } => Sexp::Annotated {
            annotation: Box::new(mark_every_symbol(annotation, names)),
            subject: Box::new(mark_every_symbol(subject, names)),
            span: *span,
        },
        other => other.clone(),
    }
}

// spec: design/int/expansion-qualification-scope.md §5.8 (3), *visitor
// completeness* — forms holding every node kind that carries a `TypeRef`,
// `TraitRef`, `Expr::Var` or a pattern's constructor have each reference
// visited once, as the frontend built it, and no binder, declaration name,
// type variable or syntax word.
#[test]
fn every_reference_node_kind_is_visited_once() {
    let source = "\
(defn f [:T a :tr :Tr2 b :(Fn [d :(Lk Ar) e] Fr) c0]
  (g (fn [:U c] (h1 c)) [v1] (match s1 [(K y) y _ w1]) (let [z :V u1] z)
     (if p1 q1 r1) (trace t1) :W x1))
(deftype (D q) (DC [:F x2 :q x3]))
(deftrait Q (qm [:P x4] R1) (qd [x5] :R2 (dflt x5)))
(impl Tq (Ty :Cn r) (defn m2 [x6] (k2 x6)))
";
    let mut names = Vec::new();
    let mut visitor = super::References::default();
    for form in cranelisp_frontend::parse(source).unwrap() {
        let marked = mark_every_symbol(&form, &mut names);
        let built = crate::worker::build_program_compat(std::slice::from_ref(&marked))
            .unwrap_or_else(|e| panic!("{} builds: {e}", form.format_flat()));
        for top in &built {
            visitor.top_level(top);
        }
    }
    let mut visited: Vec<(String, super::Position)> = visitor
        .found
        .iter()
        .map(|(index, position)| (names[*index].clone(), *position))
        .collect();
    visited.sort_by(|a, b| a.0.cmp(&b.0));
    use super::Position::{Constructor, Trait, Type, Value};
    let mut expected: Vec<(String, super::Position)> = [
        ("g", Value),
        ("h1", Value),
        ("c", Value),
        ("v1", Value),
        ("s1", Value),
        ("y", Value),
        ("w1", Value),
        ("z", Value),
        ("u1", Value),
        ("p1", Value),
        ("q1", Value),
        ("r1", Value),
        ("t1", Value),
        ("x1", Value),
        ("dflt", Value),
        ("x5", Value),
        ("k2", Value),
        ("x6", Value),
        ("K", Constructor),
        ("T", Type),
        ("U", Type),
        ("V", Type),
        ("W", Type),
        ("Fr", Type),
        ("Ar", Type),
        ("F", Type),
        ("P", Type),
        ("R1", Type),
        ("R2", Type),
        ("Ty", Type),
        ("tr", Trait),
        ("Tr2", Trait),
        ("Lk", Trait),
        ("Tq", Trait),
        ("Cn", Trait),
    ]
    .into_iter()
    .map(|(name, position)| (name.to_string(), position))
    .collect();
    expected.sort_by(|a, b| a.0.cmp(&b.0));
    assert_eq!(visited, expected);
}

// spec: design/int/expansion-qualification-scope.md §5.8 (3) — a census copy
// the frontend refuses is recorded as unbuilt at its call, not skipped.
#[test]
fn a_copy_the_frontend_refuses_is_recorded_unbuilt() {
    let stamp = super::Stamp {
        written: "defn".to_string(),
        expansion: 1,
        macro_fq: fq("h", "m"),
        call: cranelisp_types::Span::new(3, 9),
    };
    let copy = super::CensusCopy {
        sexp: cranelisp_frontend::parse("(defn)").unwrap().remove(0),
        scoped: vec![super::Scoped {
            stamp,
            today: "defn".to_string(),
            caller_bound: false,
            declared_later: false,
        }],
    };
    let tables = dashmap::DashMap::new();
    let aliases = cranelisp_types::ModuleAliases::default();
    let fallback = cranelisp_typecheck::PreludeFallback::default();
    let resolution = super::Resolution {
        symbol_tables: &tables,
        module_aliases: &aliases,
        prelude_fallback: &fallback,
    };
    let records = copy.records(&resolution, &ModuleFullPath::from("user"));
    assert_eq!(counted(&records), [(Counter::Unbuilt, "")], "{records:#?}");
    assert_eq!(records[0].call, cranelisp_types::Span::new(3, 9));
    assert_eq!(records[0].macro_fq, fq("h", "m"));
}

/// A sink whose second write, the record's, waits for `release`, then
/// fails; it signals `entered` when that write begins.
struct HeldFailure {
    out: std::sync::Arc<std::sync::Mutex<Vec<u8>>>,
    entered: std::sync::mpsc::Sender<()>,
    release: std::sync::mpsc::Receiver<()>,
    writes: usize,
}

impl std::io::Write for HeldFailure {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let this = self.writes;
        self.writes += 1;
        if this == 1 {
            self.entered.send(()).unwrap();
            self.release.recv().unwrap();
            return Err(std::io::Error::other("planted write failure"));
        }
        self.out.lock().unwrap().extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

// spec: design/int/expansion-qualification-scope.md §5.8, *A run is complete
// only if every process says so* — a footer requested while a record's
// write is failing is ordered after that failure, so the process has no
// footer. The footer's thread is given time to reach the sink's lock before
// the write fails; were the failure checked outside the lock, it would see
// none and write the footer.
#[test]
fn a_footer_requested_during_a_failing_write_is_not_written() {
    let out = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
    let (entered_tx, entered) = std::sync::mpsc::channel();
    let (release, release_rx) = std::sync::mpsc::channel();
    let census = std::sync::Arc::new(super::Census::with_writer(
        Box::new(HeldFailure {
            out: out.clone(),
            entered: entered_tx,
            release: release_rx,
            writes: 0,
        }),
        "p-2".to_string(),
    ));
    let recording = {
        let census = census.clone();
        std::thread::spawn(move || {
            census.emit(Record {
                counter: Counter::C1,
                macro_fq: fq("h", "m"),
                caller_module: ModuleFullPath::from("user"),
                name: "zed".to_string(),
                today: "zed".to_string(),
                position: super::Position::Value,
                call: cranelisp_types::Span::new(1, 2),
                defining: Vec::new(),
                caller: None,
            })
        })
    };
    entered.recv().unwrap();
    let finishing = {
        let census = census.clone();
        std::thread::spawn(move || census.finish())
    };
    std::thread::sleep(std::time::Duration::from_millis(200));
    release.send(()).unwrap();
    recording.join().unwrap();
    finishing.join().unwrap();
    let text = String::from_utf8(out.lock().unwrap().clone()).unwrap();
    assert_eq!(text.lines().count(), 1, "only the header: {text}");
    assert!(text.contains("\"record\":\"process\""), "{text}");
}
