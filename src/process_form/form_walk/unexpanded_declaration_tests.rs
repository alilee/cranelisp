//! Row AG13 of `design/int/expansion-qualification-scope.md` §6.4: the
//! pre-check of a `deftrait` judges its head and its signatures before any
//! macro runs, and leaves a default's body to the build after expansion
//! (§6.6).

use std::path::Path;

use cranelisp_types::CodegenBehaviour;

use crate::expander::invocations;
use crate::session_v4::{CompilerSession, RunMode, SessionSettings};

fn session(root: &Path) -> CompilerSession {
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

// spec: spec/09-macros.md §9.4.4, spec/05-definitions.md §5.3 — a macro
// call's argument in a default is data until the macro expands. The spliced
// template has no reading as code, so only the macro can give it one.
#[test]
fn a_default_is_not_judged_before_its_macros_expand() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path());
    s.eval("(defmacro keep [e] `(quote ~e))").unwrap();
    s.eval("(defmacro drop-it [e] '(quote (a b)))").unwrap();
    for (name, default) in [("Quoted", "(keep `(a x#))"), ("Dropped", "(drop-it `~@e)")] {
        let method = name.to_lowercase();
        s.eval(&format!("(deftrait {name} ({method} [self] {default}))"))
            .unwrap_or_else(|error| panic!("{default}: {error}"));
        s.eval(&format!("(impl {name} primitives/Int)")).unwrap();
        let read = format!("(match ({method} 1) [(macros/SexpList _) 3 _ 0])");
        let value = s.eval(&read).unwrap().map(|result| result.value());
        assert_eq!(value, Some(3), "{default}");
    }
    s.shutdown();
}

// spec: spec/05-definitions.md §5.3 — a malformed head or signature is
// refused as the frontend reads it, and no macro named in the form runs.
#[test]
fn a_malformed_trait_is_refused_before_its_macros_run() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path());
    s.eval("(defmacro ag13-arg [e] 'primitives/Int)").unwrap();
    let mut wrong = Vec::new();
    for (form, refusal) in [
        (
            "(deftrait (T [a b]) (m [self] (ag13-arg 1)))",
            "one impl-fixed variable only",
        ),
        (
            "(deftrait T ((ag13-arg 1) [self] primitives/Int))",
            "expected symbol",
        ),
        (
            "(deftrait T (m [(ag13-arg 1)] primitives/Int))",
            "expected symbol",
        ),
        (
            "(deftrait T (m [self] (ag13-arg 1) (ag13-arg 2)))",
            "exactly one trailing type or default body",
        ),
        (
            "(deftrait T (m [self]) (n [self] (ag13-arg 1)))",
            "one trailing form",
        ),
    ] {
        let before = invocations::count("ag13-arg");
        let text = match s.eval(form) {
            Ok(_) => "accepted".to_string(),
            Err(error) => error.to_string(),
        };
        let ran = invocations::count("ag13-arg") - before;
        if !text.contains(refusal) || ran != 0 {
            wrong.push(format!("{form}: {ran} macro calls ran; {text}"));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
    s.shutdown();
}
