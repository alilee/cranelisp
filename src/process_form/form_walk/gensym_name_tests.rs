//! Rows AG4, AG4b, AG8 and AG11 of
//! `design/int/expansion-qualification-scope.md` §6.4: the names a written
//! call's walk gives, across a yield, for every form of its output, as
//! `/expand` shows them, and when the call is entered again.

use std::path::Path;

use cranelisp_types::CodegenBehaviour;

use crate::session_v4::{CompilerSession, RunMode, SessionSettings};

fn session(root: &Path, home: &str) -> CompilerSession {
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
    s.register_module_with_source("m", home, &root.join("m.cl"))
        .expect("m compiles");
    s
}

fn value(s: &mut CompilerSession, src: &str) -> Result<Option<i64>, String> {
    s.eval(src)
        .map(|result| result.map(|result| result.value()))
        .map_err(|e| e.to_string())
}

/// The generated names in `text`, each once, in order.
fn names(text: &str) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    for word in text.split(|c: char| !(c.is_alphanumeric() || c == '_')) {
        if word.contains("__auto_") && !names.iter().any(|name| name == word) {
            names.push(word.to_string());
        }
    }
    names
}

/// The generated names `user` defines, sorted.
fn defined(s: &CompilerSession) -> Vec<String> {
    let user = cranelisp_types::ModuleFullPath::from("user");
    let table = s.shared.symbol_tables.get(&user).unwrap();
    let mut names: Vec<String> = table
        .all_symbols()
        .map(|(name, _)| name.to_string())
        .filter(|name| name.contains("__auto_"))
        .collect();
    names.sort();
    names
}

/// A generated name without its invocation's number: the stem, the template's
/// place and the written form's digits.
fn of_form(name: &str) -> &str {
    name.rsplit_once('_').expect("an invocation's number").0
}

/// `mk4` emits a form whose walk invokes `loc` before it meets `q`, then a
/// form whose `dg` defines a `g`.
const YIELDING: &str = "\
(defmacro loc [] `(let [g# 1] g#))
(defmacro dg [] `(defn g# [] 5))
(defmacro mk4 [] '(begin (defn a4 [] (primitives/add-i64 (loc) (q/v4))) (dg)))
";

/// The name `(m/mk4)` defines, with `q` loaded first or met by the walk.
fn after_mk4(loaded_first: bool) -> Vec<String> {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("q.cl"), "(defmacro v4 [] '3)\n").unwrap();
    let mut s = session(root.path(), YIELDING);
    if loaded_first {
        assert_eq!(value(&mut s, "(q/v4)"), Ok(Some(3)), "q loads");
    }
    let before = crate::expander::invocations::count("loc");
    value(&mut s, "(m/mk4)").expect("the call is accepted");
    assert_eq!(
        crate::expander::invocations::count("loc") - before,
        if loaded_first { 1 } else { 2 },
        "`loc` is invoked again only when the walk yields"
    );
    assert_eq!(value(&mut s, "(a4)"), Ok(Some(4)));
    let defined = defined(&s);
    s.shutdown();
    defined
}

// spec: spec/09-macros.md §9.8.1 — row AG4: an emitted form whose step
// yields after an invocation in it, then resumes, gives the names of a walk
// that does not yield.
#[test]
fn a_step_that_yields_gives_its_names_back() {
    let unyielded = after_mk4(true);
    assert_eq!(unyielded.len(), 1, "{unyielded:?}");
    assert_eq!(after_mk4(false), unyielded, "the walk that yields on q");
}

// spec: spec/09-macros.md §9.6.1, §9.8.1 — row AG4b: a written call whose
// output holds two calls gives two definitions, both named for the written
// call.
#[test]
fn every_form_of_an_entry_names_for_the_written_call() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(
        root.path(),
        "(defmacro dg [v] `(defn g# [] ~v))\n(defmacro both [] '(begin (dg 1) (dg 2)))\n",
    );
    value(&mut s, "(m/both)").expect("two definitions, no redefinition");
    let defined = defined(&s);
    let [first, second] = &defined[..] else {
        panic!("two definitions: {defined:?}");
    };
    assert_eq!(of_form(first), of_form(second));
    assert_eq!(value(&mut s, &format!("({first})")), Ok(Some(1)));
    assert_eq!(value(&mut s, &format!("({second})")), Ok(Some(2)));
    s.shutdown();
}

// spec: repl/spec/11-macro-introspection.md §11.1; spec/09-macros.md §9.8.1
// — row AG8: `/expand` shows the names the compile gives, for a call, for a
// `defn` that holds one inside another's argument, and for each member of a
// `begin`.
#[test]
fn expand_shows_the_names_the_compile_gives() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(
        root.path(),
        "(defmacro mm [v] `(let [x# ~v] x#))\n(defmacro d [v] `(defn foo# [] ~v))\n",
    );
    let shown =
        |s: &CompilerSession, form: &str| names(&s.expand_form_sexp(form).unwrap().format_flat());
    let kept = |s: &CompilerSession, name: &str| names(&s.handle_ast(name));

    let call = shown(&s, "(m/d 1)");
    value(&mut s, "(m/d 1)").unwrap();
    assert_eq!(call.len(), 1);
    assert_eq!(defined(&s), call);

    let nested = "(defn f [] (m/mm (m/mm 7)))";
    let defn = shown(&s, nested);
    value(&mut s, nested).unwrap();
    assert_eq!(defn, kept(&s, "f"));
    let [outer, inner] = &defn[..] else {
        panic!("each invocation has its own name: {defn:?}");
    };
    assert_eq!(of_form(outer), of_form(inner));

    let begin = "(begin (defn g [] (m/mm 8)) (defn h [] (m/mm 9)))";
    let members = shown(&s, begin);
    value(&mut s, begin).unwrap();
    let compiled: Vec<String> = kept(&s, "g").into_iter().chain(kept(&s, "h")).collect();
    assert_eq!(members, compiled);
    assert_ne!(of_form(&members[0]), of_form(&members[1]));
    s.shutdown();
}

// spec: spec/09-macros.md §9.6.1 — row AG11: an identical call entered again
// replaces what it defined. Once a macro it uses is redefined to call another
// macro first, its definition has another name, and the call is refused
// because it would drop the first one.
#[test]
fn an_identical_call_is_refused_only_when_its_expansion_renames_a_definition() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path(), "");
    for turn in [
        "(defmacro id [x] x)",
        "(defmacro d [v] `(defn foo# [] ~v))",
        "(defmacro both [] '(d 1))",
        "(both)",
    ] {
        value(&mut s, turn).unwrap();
    }
    let first = defined(&s);
    assert_eq!(first.len(), 1, "{first:?}");
    value(&mut s, "(both)").expect("the identical call is accepted");
    assert_eq!(defined(&s), first);

    value(
        &mut s,
        "(defmacro both [] '(begin (id (defn g [] 1)) (d 1)))",
    )
    .unwrap();
    let refusal = value(&mut s, "(both)").unwrap_err();
    assert!(refusal.contains(&first[0]), "{refusal}");
    assert_eq!(defined(&s), first);
    s.shutdown();
}
