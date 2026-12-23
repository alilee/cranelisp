//! The rows of `design/int/s130-src-defects.md` §27: the signatures of a
//! function written with several can be changed at the prompt.

use std::path::Path;

use super::{RedefKind, classify_redefinition};
use crate::code::Code;
use crate::session_v4::{CompilerSession, RunMode, SessionSettings};
use cranelisp_types::{Binding, CodegenBehaviour, Decl, Life, ModuleFullPath};

struct World {
    root: tempfile::TempDir,
    s: CompilerSession,
}

fn open(root: &Path) -> CompilerSession {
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
    s.register_module("user").unwrap();
    s.mark_entry_eval_owned();
    s
}

impl World {
    fn new(turns: &[&str]) -> Self {
        let root = tempfile::tempdir().unwrap();
        let s = open(root.path());
        let mut w = World { root, s };
        for turn in turns {
            w.accept(turn);
        }
        w
    }

    fn accept(&mut self, turn: &str) {
        self.answer(turn)
            .unwrap_or_else(|error| panic!("{turn}: {error}"));
    }

    fn answer(&mut self, source: &str) -> Result<i64, String> {
        match self.s.eval(source) {
            Ok(Some(mut result)) => {
                let value = result.value();
                result.release_program_result();
                Ok(value)
            }
            Ok(None) => Ok(0),
            Err(error) => Err(error.to_string()),
        }
    }

    fn binding(&self, name: &str) -> Binding<Code> {
        let table = self
            .s
            .shared
            .symbol_tables
            .get(&ModuleFullPath::from("user"))
            .unwrap();
        table.get(name).unwrap().clone()
    }

    fn saved(&self) -> String {
        std::fs::read_to_string(self.root.path().join("user.cl")).unwrap()
    }
}

/// The slots of every concrete clause, or of the one signature.
fn slots(binding: &Binding<Code>) -> Vec<usize> {
    let slot = |life: &Life<Code>| match life {
        Life::Concrete { slot, .. } => Some(slot.index()),
        _ => None,
    };
    match &binding.declaration {
        Decl::Callable(callable) => slot(&callable.arm.life).into_iter().collect(),
        Decl::Overloaded(family) => {
            let arms = family.arms.iter();
            arms.filter_map(|arm| slot(&arm.callable.life)).collect()
        }
        other => panic!("a function: {other:?}"),
    }
}

const FAMILY: &str = "(defn g ([:primitives/Int p] p) ([:primitives/Int a :primitives/Int b] (primitives/add-i64 a b)))";
const CHANGED: &str =
    "(defn g ([:primitives/Int p] p) ([:primitives/Int a :primitives/Bool b] 70))";
const GROWN: &str = "(defn g ([:primitives/Int p] p) \
    ([:primitives/Int a :primitives/Int b] (primitives/add-i64 a b)) ([:primitives/Bool p] 80))";
const THREE: &str = "(defn g ([:primitives/Int p] p) ([:primitives/Int a :primitives/Int b] a) \
    ([:primitives/Int a :primitives/Int b :primitives/Int c] c))";
const PLAIN: &str = "(defn g [:primitives/Int p] (primitives/add-i64 p 90))";
const REORDERED: &str = "(defn g \
    ([:primitives/Int a :primitives/Int b] (primitives/add-i64 a (primitives/add-i64 b 100))) \
    ([:primitives/Int p] (primitives/add-i64 p 100)))";
const GENERIC: &str = "(defn g ([x] 1) ([x y] 2))";

// spec: repl/spec/18-redefinition.md §18.3 — row 1: a family with a compiled
// clause is compared by its whole set of signatures. One of templates alone has
// no slot to keep or to retire, so its replacement is new.
#[test]
fn a_concrete_family_is_classified_by_its_signature_set() {
    let bound = |source: &str| {
        let mut w = World::new(&[source]);
        let binding = w.binding("g");
        w.s.shutdown();
        binding
    };
    let mut faults = Vec::new();
    for (what, prior, staged, expected) in [
        ("changed", FAMILY, CHANGED, RedefKind::AbiChanging),
        ("grown", FAMILY, GROWN, RedefKind::AbiChanging),
        ("shrunk", THREE, FAMILY, RedefKind::AbiChanging),
        ("one signature", FAMILY, PLAIN, RedefKind::AbiChanging),
        ("reordered", FAMILY, REORDERED, RedefKind::AbiPreserving),
        ("templates", GENERIC, FAMILY, RedefKind::New),
        (
            "a macro",
            "(defmacro g [] `1)",
            "(defmacro g [] `2)",
            RedefKind::AbiPreserving,
        ),
    ] {
        let kind = classify_redefinition("g", Some(&bound(prior)), &bound(staged));
        if kind != expected {
            faults.push(format!("{what}: {kind:?}, not {expected:?}"));
        }
    }
    assert!(faults.is_empty(), "{faults:#?}");
}

/// A change of `g` with its name, the calls it answers, and one it refuses.
type Change = (
    &'static str,
    &'static str,
    &'static str,
    &'static [(&'static str, i64)],
    Option<&'static str>,
);

// spec: repl/spec/18-redefinition.md §18.3; repl/spec/15-session-persistence.md
// §15.1 — rows 2 to 4: with no caller outside, a signature is changed, added and
// removed, and a family becomes one function and back. A clause's call of its
// sibling is no such caller. The new function answers, a removed signature is
// refused, the file holds it, and a restart agrees.
#[test]
fn a_familys_signatures_are_changed_at_the_prompt() {
    const CHANGES: [Change; 7] = [
        (
            "changed",
            FAMILY,
            CHANGED,
            &[("(g 3)", 3), ("(g 3 true)", 70)],
            Some("(g 3 4)"),
        ),
        (
            "added",
            FAMILY,
            GROWN,
            &[("(g 3)", 3), ("(g 3 4)", 7), ("(g true)", 80)],
            None,
        ),
        (
            "removed",
            THREE,
            FAMILY,
            &[("(g 3)", 3), ("(g 3 4)", 7)],
            Some("(g 3 4 5)"),
        ),
        (
            "to one signature",
            FAMILY,
            PLAIN,
            &[("(g 3)", 93)],
            Some("(g 3 4)"),
        ),
        (
            "from one signature",
            PLAIN,
            FAMILY,
            &[("(g 3)", 3), ("(g 3 4)", 7)],
            None,
        ),
        (
            "a generic clause beside it",
            "(defn g ([x] 1) ([:primitives/Int a :primitives/Int b] a))",
            "(defn g ([x] 1) ([:primitives/Int a :primitives/Bool b] 70))",
            &[("(g 3)", 1), ("(g \"s\")", 1), ("(g 3 true)", 70)],
            Some("(g 3 4)"),
        ),
        (
            "a clause that calls its sibling",
            "(defn g ([:primitives/Int p] (g p 1)) ([:primitives/Int a :primitives/Int b] a))",
            "(defn g ([:primitives/Int p] (g p true)) ([:primitives/Int a :primitives/Bool b] 70))",
            &[("(g 3)", 70), ("(g 3 true)", 70)],
            Some("(g 3 4)"),
        ),
    ];
    let mut faults = Vec::new();
    for (what, old, new, answers, refused) in CHANGES {
        let mut w = World::new(&[old]);
        w.accept("(g 3)");
        if old.contains("a :primitives/Int b]") {
            w.accept("(g 3 4)");
        }
        if let Err(error) = w.answer(new) {
            faults.push(format!("{what}: {error}"));
            continue;
        }
        let saved = w.saved();
        assert!(saved.contains(new), "{what}: {saved}");
        assert_eq!(saved.matches("(defn g").count(), 1, "{what}: {saved}");
        for restarted in [false, true] {
            let leg = format!("{what}, restarted={restarted}");
            for (call, value) in answers {
                assert_eq!(w.answer(call), Ok(*value), "{leg}: {call}");
            }
            if let Some(call) = refused {
                let error = w.answer(call).unwrap_err();
                assert!(error.starts_with("type error"), "{leg}: {call}: {error}");
            }
            w.s.shutdown();
            w.s = open(w.root.path());
        }
        w.s.shutdown();
    }
    assert!(faults.is_empty(), "{faults:#?}");
}

// spec: repl/spec/18-redefinition.md §18.1 — row 5: a caller outside, by a call
// or through a function value, refuses the change with both types and its name,
// and the old family answers.
#[test]
fn a_familys_outside_caller_refuses_a_change_of_its_signatures() {
    for caller in [
        "(defn caller [] (g 3 4))",
        "(defn caller [] ((fn [x] (g x 4)) 3))",
    ] {
        let mut w = World::new(&[FAMILY, caller]);
        let before = w.saved();
        let error = w.answer(CHANGED).unwrap_err();
        assert!(
            error.contains(
                "cannot redefine user/g; old language type: \
                 {(Fn [primitives/Int primitives/Int] primitives/Int), \
                 (Fn [primitives/Int] primitives/Int)}; proposed language type: \
                 {(Fn [primitives/Int primitives/Bool] primitives/Int), \
                 (Fn [primitives/Int] primitives/Int)}; blocking dependents: user/caller; \
                 retain the old type or introduce a new name"
            ),
            "{caller}: {error}"
        );
        assert_eq!(w.answer("(g 3)"), Ok(3), "{caller}");
        assert_eq!(w.answer("(caller)"), Ok(7), "{caller}");
        assert_eq!(w.saved(), before, "{caller}");
        w.s.shutdown();
    }
}

// spec: repl/spec/18-redefinition.md §18.3 — row 6, control: with the same
// signatures, new bodies in another order keep the slots, and a caller compiled
// before reaches them.
#[test]
fn a_family_with_the_same_signatures_keeps_its_slots() {
    let mut w = World::new(&[FAMILY, "(defn caller [] (g 3 4))"]);
    let sorted = |w: &World| {
        let mut slots = slots(&w.binding("g"));
        slots.sort_unstable();
        slots
    };
    let before = sorted(&w);
    assert_eq!(before.len(), 2);
    assert_eq!(w.answer("(caller)"), Ok(7));
    w.accept(REORDERED);
    assert_eq!(sorted(&w), before);
    assert_eq!(w.answer("(caller)"), Ok(107));
    assert_eq!(w.answer("(g 3)"), Ok(103));
    w.s.shutdown();
}

/// Every binding of `user` that names `of` or was minted from it, with its
/// kind and its stored callees, one per line (FD1's print).
fn stored_callees(w: &World, of: &[&str]) -> String {
    let table =
        w.s.shared
            .symbol_tables
            .get(&ModuleFullPath::from("user"))
            .unwrap();
    let mut lines: Vec<String> = table
        .all_symbols()
        .filter_map(|(name, binding)| {
            let minted = binding
                .callable()
                .and_then(|callable| match &callable.arm.life {
                    Life::Concrete {
                        minted_from: Some(link),
                        ..
                    } => Some(format!("{:?}", link.template)),
                    _ => None,
                });
            let named = of.iter().any(|of| name.as_ref() == *of);
            let from = minted
                .as_ref()
                .is_some_and(|m| of.iter().any(|of| m.contains(&format!("\"{of}\""))));
            (named || from).then(|| {
                let kind = match binding.callable().map(|c| &c.arm.life) {
                    Some(Life::Template { .. }) => "template",
                    Some(Life::Concrete { .. }) => "concrete",
                    _ => "other",
                };
                let callees: Vec<String> = crate::callee_edges::binding_callees(binding)
                    .map(ToString::to_string)
                    .collect();
                format!("{name} [{kind}] minted_from={minted:?} callees={callees:?}")
            })
        })
        .collect();
    lines.sort();
    lines.join("\n")
}

// spec: repl/spec/18-redefinition.md §18.3, §18.2 — FD1 (evidence delta
// §13.198): a generic caller of a generic family blocks a change of the
// family's signatures, and the refusal names it. Two controls, a concrete
// caller of the generic family and a generic caller of a concrete family,
// take the same rule. The failure prints each shape's stored callees.
#[test]
fn fd1_a_generic_caller_of_a_generic_family_blocks_its_change() {
    let shapes: [(&str, &str, &str, &str, &str); 3] = [
        (
            "generic caller, generic family",
            "(defn pick ([x] x) ([x y] y))",
            "(defn wrap [x] (pick x x))",
            "(wrap 3)",
            "(defn pick ([x] x) ([x y] y) ([x y z] z))",
        ),
        (
            "concrete caller, generic family",
            "(defn pick ([x] x) ([x y] y))",
            "(defn wrap [] (pick 3 4))",
            "(wrap)",
            "(defn pick ([x] x) ([x y] y) ([x y z] z))",
        ),
        (
            "generic caller, concrete family",
            "(defn pick ([:primitives/Int p] p) ([:primitives/Int a :primitives/Int b] b))",
            "(defn wrap [x] (pick 3 4))",
            "(wrap true)",
            "(defn pick ([:primitives/Int p] p) ([:primitives/Int a :primitives/Bool b] 70))",
        ),
    ];
    let mut report = Vec::new();
    let mut faults = Vec::new();
    for (shape, family, caller, call, change) in shapes {
        let mut w = World::new(&[family, caller]);
        w.accept(call);
        report.push(format!(
            "== {shape}\n{}",
            stored_callees(&w, &["pick", "wrap"])
        ));
        match w.answer(change) {
            Err(error) if error.contains("blocking dependents: user/wrap") => {}
            other => faults.push(format!("{shape}: {other:?}")),
        }
        w.s.shutdown();
    }
    println!("{}", report.join("\n"));
    assert!(faults.is_empty(), "{faults:#?}\n{}", report.join("\n"));
}
