//! Rows 10 to 14 of `design/int/expansion-qualification-scope.md` §5.9: the
//! hold of §5.7. A group's forms are passed and built once it is fully
//! expanded, across a yield, around a checkpoint and through a refusal; a
//! written form is not held.

use std::path::Path;
use std::sync::atomic::Ordering;

use cranelisp_types::CodegenBehaviour;

use super::hold_probe::{HELD_AT_YIELD, REHELD};
use crate::expander::invocations;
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

/// `mk10`'s output refers to `x#` before the inner macro `def10` declares it.
const LATER_DECLARATION: &str = "\
(defmacro def10 [n v] `(defn ~n [] ~v))
(defmacro mk10 [] `(begin (defn g10 [] (x#)) (def10 x# 1)))
";

// spec: spec/09-macros.md §9.8; §5.9 row 10 — a template emitting
// `(begin (defn g [] (x#)) (def x# 1))`, `def` a macro, builds: `x#` returns
// to `Enclosing` in both forms, so `g` reads the declaration its group made,
// at the prompt and in a module.
#[test]
fn a_group_is_passed_and_built_once_its_last_form_expands() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path(), LATER_DECLARATION);
    value(&mut s, "(m/mk10)").expect("the call is accepted");
    assert_eq!(value(&mut s, "(g10)"), Ok(Some(1)));
    s.register_module_with_source(
        "u",
        "(import [m [mk10]])\n(mk10)\n(defn v [] (g10))\n",
        &root.path().join("u.cl"),
    )
    .expect("the group compiles in a module");
    assert_eq!(value(&mut s, "(u/v)"), Ok(Some(1)));
    s.shutdown();
}

// spec: spec/09-macros.md §9.8, §9.3.6; §5.9 row 11 — a group whose walk
// yields on `q`'s load after `(defn a11 …)` is held: the held form is put
// back as expanded and held again on resume, neither macro is invoked again,
// and the result is the unyielded walk's.
#[test]
fn a_group_held_across_a_yield_is_held_again_not_rebuilt() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(
        root.path().join("q.cl"),
        "(defmacro defb11 [] '(defn b11 [] 7))\n",
    )
    .unwrap();
    let mut s = session(
        root.path(),
        "(defmacro mk11 [] '(begin (defn a11 [] (b11)) (q/defb11)))\n",
    );
    value(&mut s, "(m/mk11)").expect("the call is accepted");
    assert_eq!(value(&mut s, "(a11)"), Ok(Some(7)));
    assert_eq!(
        (invocations::count("mk11"), invocations::count("defb11")),
        (1, 1),
        "no call is invoked again"
    );
    assert!(
        HELD_AT_YIELD.load(Ordering::Relaxed) >= 1,
        "the walk yielded holding a form"
    );
    assert!(
        REHELD.load(Ordering::Relaxed) >= 1,
        "the resumed walk held it again"
    );
    s.shutdown();
}

// spec: spec/09-macros.md §9.3.4, §9.12.1; §5.9 row 12 — an emitted
// `defmacro` in the middle of a group is checkpointed when it is reached, and
// a later form of the group expands against it.
#[test]
fn a_checkpoint_inside_a_group_publishes_when_reached() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(
        root.path(),
        "(defmacro mk12 [] '(begin (defn a12 [] 1) (defmacro two12 [] '2) (defn c12 [] (two12))))\n",
    );
    value(&mut s, "(m/mk12)").expect("the call is accepted");
    assert_eq!(
        value(&mut s, "(primitives/add-i64 (a12) (c12))"),
        Ok(Some(3))
    );
    s.shutdown();
}

// spec: spec/09-macros.md §9.6; §5.9 row 13 — an expansion error after a held
// form builds nothing of the group; a build error at release refuses the call
// and builds nothing of the group either.
#[test]
fn a_refusal_inside_a_group_builds_none_of_it_neg() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(
        root.path(),
        "\
(defmacro needs13 [x] x)
(defmacro late13 [] '(begin (defn a13 [] 1) (needs13)))
(defmacro bad13 [] '(begin (defn b13 [] 1) (defn)))
",
    );
    assert!(
        value(&mut s, "(m/late13)").is_err(),
        "the expansion error refuses"
    );
    assert!(value(&mut s, "(a13)").is_err(), "a13 was never built");
    assert!(
        value(&mut s, "(m/bad13)").is_err(),
        "the build error refuses"
    );
    assert!(value(&mut s, "(b13)").is_err(), "b13 was never built");
    s.shutdown();
}

// spec: §5.9 row 14 — a written form that no macro produced is built where
// the walk keeps it: a malformed written member is refused before the next
// member's call is invoked.
#[test]
fn a_written_form_is_built_at_keep_not_held_neg() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(root.path(), "(defmacro count14 [] '(defn c14 [] 1))\n");
    assert!(value(&mut s, "(begin (defn w14) (m/count14))").is_err());
    assert_eq!(
        invocations::count("count14"),
        0,
        "the walk stopped at the written form"
    );
    s.shutdown();
}

// spec: spec/05-definitions.md §5.13.2, spec/09-macros.md §9.12.1; §5.7 step
// 2 — a checkpoint inside a group is recorded for the turn in source order:
// a stop at a held form before it restores the macro the checkpoint
// published, as it did when the held form was built first.
#[test]
fn a_checkpoint_after_a_stopped_held_form_is_restored_neg() {
    let root = tempfile::tempdir().unwrap();
    let mut s = session(
        root.path(),
        "(defmacro mk15 [] '(begin (primitives/add-i64 true 1) (defmacro z15 [] '5)))\n",
    );
    assert!(
        value(&mut s, "(m/mk15)").is_err(),
        "the held form stops the turn"
    );
    assert!(
        value(&mut s, "(z15)").is_err(),
        "z15 is not retained past the stop"
    );
    s.shutdown();
}

// spec: spec/05-definitions.md §5.13.2; §5.7 step 4 — a yield records no
// pending checkpoint: with the walk yielding on `q`'s load after `z17`, a
// stop at the earlier held form still withdraws `z17`, as without the yield.
#[test]
fn a_checkpoint_pending_across_a_yield_keeps_its_source_position_neg() {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("q.cl"), "(defmacro later17 [] '1)\n").unwrap();
    let mut s = session(
        root.path(),
        "(defmacro mk17 [] '(begin (primitives/add-i64 true 1) (defmacro z17 [] '5) (q/later17)))\n",
    );
    assert!(
        value(&mut s, "(m/mk17)").is_err(),
        "the held form stops the turn"
    );
    assert!(
        HELD_AT_YIELD.load(Ordering::Relaxed) >= 1,
        "the walk yielded"
    );
    assert!(
        value(&mut s, "(z17)").is_err(),
        "z17 is withdrawn past the stop"
    );
    s.shutdown();
}
