//! Rows DF1–DF8 of `design/typecheck/traits.md` §3.6: an implementation has
//! the type its trait's unannotated default fixes.

use cranelisp_types::{Decl, ModuleFullPath, Span};

use crate::checker::TestFixture;
use crate::program::dispatch_test_support::*;
use crate::program::test_support::tc_with_prims;

/// The declarations the rows' programs use.
const PRELUDE: &str = "(deftype (Box a) (Bx [:a v]))\n\
     (deftrait Show (show [self] primitives/String))\n\
     (defn pk ([:primitives/Int x] 5) ([:primitives/Bool x] \"b\"))\n";

/// What a row expects of its last cluster.
#[derive(Clone, Copy)]
enum Verdict {
    Accepted,
    /// Refused at the written method, its text ending as given.
    Refused(&'static str),
}
use Verdict::{Accepted, Refused};

const INT_FOR_STRING: Verdict = Refused(
    "its type is `(Fn [primitives/Int] primitives/String)`, but the trait's default fixes \
     `(Fn [primitives/Int] primitives/Int)`",
);

fn assert_verdict(outcome: Result<(), (String, Span)>, source: &str, verdict: Verdict) {
    match (outcome, verdict) {
        (Ok(()), Accepted) => {}
        (Ok(()), Refused(_)) => panic!("accepted"),
        (Err((message, _)), Accepted) => panic!("refused: {message}"),
        (Err((message, span)), Refused(text)) => {
            assert!(message.ends_with(text), "{message}");
            assert!(
                message.starts_with("impl of trait `"),
                "names the implementation: {message}"
            );
            let last = source.rfind("(defn ").expect("a written method");
            assert_eq!(span.start as usize, last, "at the method: {message}");
        }
    }
}

/// No shell, method or record of the trait `trait_name` is in a live table.
fn assert_no_implementation(tc: &TestFixture, trait_name: &str) {
    for table in tc.modules.iter() {
        for (name, binding) in table.all_symbols() {
            if let Decl::ImplShell(shell) = &binding.declaration {
                assert_ne!(shell.trait_name.name.as_ref(), trait_name, "a shell");
            }
            assert!(
                !name.as_ref().starts_with(&format!("{trait_name}."))
                    || !name.as_ref().contains('$'),
                "a method: {name}"
            );
        }
        assert!(
            table
                .written_trait_impls
                .iter()
                .all(|record| record.trait_name.name.as_ref() != trait_name),
            "a record"
        );
    }
}

// spec: spec/07-traits.md §7.1.5; spec/05-definitions.md §5.4.5 — DF1: each
// default of the verdict table, as a first implementation.
#[test]
fn df1_a_written_method_has_the_type_its_default_fixes() {
    let int = "primitives/Int";
    let bool = "primitives/Bool";
    let mut legs = Legs::default();
    for (default, target, method, verdict) in [
        ("7", int, "8", Accepted),
        ("7", bool, "8", Accepted),
        ("7", int, "\"abc\"", INT_FOR_STRING),
        (
            "7",
            "(Box a)",
            "(match x [(Bx v) v])",
            Refused(
                "its type is `(Fn [(test/Box a)] a)`, but the trait's default fixes \
                 `(Fn [(test/Box a)] primitives/Int)`",
            ),
        ),
        ("(show self)", bool, "\"w\"", Accepted),
        (
            "(show self)",
            bool,
            "42",
            Refused(
                "its type is `(Fn [primitives/Bool] primitives/Int)`, but the trait's default \
                 fixes `(Fn [primitives/Bool] primitives/String)`",
            ),
        ),
        ("(let [k 1] self)", int, "x", Accepted),
        ("(let [k 1] self)", "primitives/String", "x", Accepted),
        ("(let [k 1] self)", int, "\"abc\"", INT_FOR_STRING),
        ("(primitives/add-i64 self 1)", int, "8", Accepted),
        ("(primitives/add-i64 self 1)", bool, "8", Accepted),
        (
            "(primitives/add-i64 self 1)",
            int,
            "\"abc\"",
            INT_FOR_STRING,
        ),
        (
            "(primitives/add-i64 self 1)",
            bool,
            "\"abc\"",
            Refused(
                "its type is `(Fn [primitives/Bool] primitives/String)`, but the trait's \
                 default fixes `(Fn [primitives/Bool] primitives/Int)`",
            ),
        ),
        ("(yy self)", int, "8", Accepted),
        ("(yy self)", int, "\"abc\"", INT_FOR_STRING),
        ("((ya self) 1)", int, "8", Accepted),
        ("((ya self) 1)", int, "\"abc\"", INT_FOR_STRING),
        ("[1]", int, "[]", Accepted),
        (
            "[1]",
            int,
            "[\"s\"]",
            Refused(
                "its type is `(Fn [primitives/Int] (primitives/Vec primitives/String))`, but \
                 the trait's default fixes `(Fn [primitives/Int] (primitives/Vec \
                 primitives/Int))`",
            ),
        ),
    ] {
        legs.run(format!("{default} at {target}: {method}"), || {
            let tc = tc_with_prims();
            let source = format!(
                "{PRELUDE}(deftrait Y (yy [self] 7) (ya [self :primitives/Int n] n))\n\
                 (deftrait Z (zz [self] {default}))\n\
                 (impl Z {target} (defn zz [x] {method}))"
            );
            let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
            assert_verdict(outcome, &source, verdict);
            assert_no_implementation_after(&tc, verdict);
        });
    }
    legs.finish();
}

fn assert_no_implementation_after(tc: &TestFixture, verdict: Verdict) {
    if matches!(verdict, Refused(_)) {
        assert_no_implementation(tc, "Z");
    }
}

// spec: spec/07-traits.md §7.1.5 — DF1: an annotated default and a required
// method have a declared result, and this check has nothing to say of them.
#[test]
fn df1_a_declared_result_is_the_signatures_to_check() {
    let mut legs = Legs::default();
    for decl in [
        "(zz [self] :primitives/Int 7)",
        "(zz [self] primitives/Int)",
    ] {
        legs.run(decl, || {
            let tc = tc_with_prims();
            let source =
                format!("(deftrait Z {decl})\n(impl Z primitives/Int (defn zz [x] \"abc\"))");
            let (message, _) = staged_turn_in(&tc, "test", &source).expect_err("refused");
            assert!(message.contains("does not conform"), "{message}");
            assert!(!message.contains("default fixes"), "{message}");
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.4 — DF2: the default
// is read where its trait is written, with the helpers of that module.
#[test]
fn df2_the_default_is_read_in_its_traits_home() {
    const GENERIC: &str = "(defn gk ([x] x) ([x y] y))";
    const TWO_TYPES: &str = "(let [s (gk \"s\")] (gk 3))";
    // Only the drain decides `h`'s result.
    const LATE: &str = "(defn h [] (let [r (pk 3)] r))\n\
         (defn pk ([:primitives/Int x] 5) ([:primitives/Bool x] \"b\"))";
    let mut legs = Legs::default();
    for (label, home, helper, default) in [
        ("plain", "test", "(defn h [] 7)", "(h)"),
        ("plain, elsewhere", "lib", "(defn h [] 7)", "(h)"),
        ("private, elsewhere", "lib", "(defn- h [] 7)", "(h)"),
        ("overloaded", "test", PRELUDE, "(pk 3)"),
        ("overloaded, elsewhere", "lib", PRELUDE, "(pk 3)"),
        ("a helper settled late", "test", LATE, "(h)"),
        ("a generic clause", "test", GENERIC, TWO_TYPES),
        ("a generic clause, elsewhere", "lib", GENERIC, TWO_TYPES),
    ] {
        let decl = format!("(deftrait Z (zz [self] {default}))");
        for (method, verdict) in [("8", Accepted), ("\"abc\"", INT_FOR_STRING)] {
            legs.run(format!("{label}, an earlier turn: {method}"), || {
                let mut tc = tc_with_prims();
                turn_in(&mut tc, home, &format!("{helper}\n{decl}")).expect("the trait");
                // The writer's own `h` is another function.
                turn(&mut tc, "(defn h2 [] \"s\")").expect("a first turn");
                let source = format!("(impl {home}/Z primitives/Int (defn zz [x] {method}))");
                let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
                assert_verdict(outcome, &source, verdict);
            });
            if home != "test" {
                continue;
            }
            for order in ["before", "after"] {
                legs.run(format!("{label}, defined {order}: {method}"), || {
                    let tc = tc_with_prims();
                    let impl_ = format!("{decl}\n(impl Z primitives/Int (defn zz [x] {method}))");
                    let source = match order {
                        "before" => format!("{helper}\n{impl_}"),
                        _ => format!("{impl_}\n{helper}"),
                    };
                    let written = source.find("(defn zz").expect("the method");
                    match (staged_turn_in(&tc, "test", &source), verdict) {
                        (Ok(_), Accepted) => {}
                        (Err((message, span)), Refused(text)) => {
                            assert!(message.ends_with(text), "{message}");
                            assert_eq!(span.start as usize, written);
                        }
                        (Ok(_), Refused(_)) => panic!("accepted"),
                        (Err((message, _)), Accepted) => panic!("refused: {message}"),
                    }
                });
            }
        }
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5, §7.3.6 — DF3: for an impl-fixed trait the
// binder is the implementation's binding.
#[test]
fn df3_the_binder_is_the_implementations_binding() {
    let mut legs = Legs::default();
    for (label, default, method, verdict) in [
        (
            "the binding",
            "(ez [self] (el self))",
            "(defn ez [x] \"t\")",
            Accepted,
        ),
        (
            "not the binding",
            "(ez [self] (el self))",
            "(defn ez [x] 8)",
            Refused(
                "its type is `(Fn [primitives/Bool] primitives/Int)`, but the trait's default \
                 fixes `(Fn [primitives/Bool] primitives/String)`",
            ),
        ),
        (
            "a default that fixes the binder",
            "(ez [self :a y] (primitives/add-i64 y 1))",
            "(defn ez [x y] 8)",
            Accepted,
        ),
        (
            "a default that fixes the binder, another result",
            "(ez [self :a y] (primitives/add-i64 y 1))",
            "(defn ez [x y] y)",
            Refused(
                "its type is `(Fn [primitives/Bool primitives/String] primitives/String)`, but \
                 the trait's default fixes `(Fn [primitives/Bool primitives/String] \
                 primitives/Int)`",
            ),
        ),
    ] {
        legs.run(label, || {
            let tc = tc_with_prims();
            let source = format!(
                "(deftrait (E [a]) (el [self] a) {default})\n\
                 (impl E primitives/Bool (defn el [x] \"s\") {method})"
            );
            let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
            assert_verdict(outcome, &source, verdict);
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5; spec/05-definitions.md §5.1.2 — DF4: a
// method whose result only the drain decides is compared once it has.
#[test]
fn df4_a_held_method_is_compared_when_it_is_settled() {
    let mut legs = Legs::default();
    for (label, default, verdict) in [
        ("the same type", "7", Accepted),
        (
            "another type",
            "\"abc\"",
            Refused(
                "its type is `(Fn [primitives/Int] primitives/Int)`, but the trait's default \
                 fixes `(Fn [primitives/Int] primitives/String)`",
            ),
        ),
    ] {
        legs.run(label, || {
            let tc = tc_with_prims();
            let source = format!(
                "{PRELUDE}(deftrait Z (zz [self] {default}))\n\
                 (impl Z primitives/Int (defn zz [x] (let [r (pk x)] r)))"
            );
            let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
            assert_verdict(outcome, &source, verdict);
        });
    }
    legs.finish();
}

/// The live traits, helpers and methods of every module, to compare.
fn live_types(tc: &TestFixture) -> Vec<String> {
    let mut types: Vec<String> = tc
        .modules
        .iter()
        .flat_map(|table| {
            let module = table.key().clone();
            table
                .all_symbols()
                .map(|(name, binding)| format!("{module}/{name}: {:?}", binding.declaration))
                .collect::<Vec<_>>()
        })
        .collect();
    types.sort();
    types
}

const LIVE_INT_NOW_STRING: &str = "would have the type `(Fn [primitives/Int] \
     primitives/String)`, but the implementation for `primitives/Int` has `(Fn \
     [primitives/Int] primitives/Int)`";

// spec: repl/spec/15-session-persistence.md §15.6; spec/07-traits.md §7.1.5 —
// DF5: a turn is refused when a live implementation would no longer have the
// type its trait's default fixes, since the saved file could not load again.
#[test]
fn df5_a_live_implementation_keeps_conforming() {
    const HELPER: &str = "(defn h [x] 5)\n(deftrait Z (zz [self] (h self)))";
    const OPEN: &str = "(deftrait Z (zz [self] 6))";
    const THROUGH: &str = "(defn h [x] 5)\n(deftrait Y (yy [self] (h self)))\n\
         (deftrait Z (zz [self] (yy self)))";
    let mut legs = Legs::default();
    for (label, world, written, change, refused) in [
        (
            "a helper",
            HELPER,
            "(defn zz [x] 8)",
            "(defn h [x] \"s\")",
            Some((LIVE_INT_NOW_STRING, "(defn h")),
        ),
        (
            "a helper, inherited",
            HELPER,
            "",
            "(defn h [x] \"s\")",
            Some((LIVE_INT_NOW_STRING, "(defn h")),
        ),
        (
            "a helper, through another default",
            THROUGH,
            "(defn zz [x] 8)",
            "(defn h [x] \"s\")",
            Some((LIVE_INT_NOW_STRING, "(defn h")),
        ),
        (
            "a helper of one type",
            HELPER,
            "(defn zz [x] 8)",
            "(defn h [x] 6)",
            None,
        ),
        (
            "the trait again, of the live type",
            OPEN,
            "(defn zz [x] 8)",
            "(deftrait Z (zz [self] 7))",
            None,
        ),
        (
            "another name",
            HELPER,
            "(defn zz [x] 8)",
            "(defn k [x] \"s\")",
            None,
        ),
    ] {
        for module in ["test", "other"] {
            legs.run(format!("{label}, implemented in {module}"), || {
                let mut tc = tc_with_prims();
                turn(&mut tc, world).expect("the world");
                turn_in(
                    &mut tc,
                    module,
                    &format!("(impl test/Z primitives/Int {written})"),
                )
                .expect("the implementation");
                let before = live_types(&tc);
                match (staged_turn_in(&tc, "test", change), refused) {
                    (Ok(_), None) => {}
                    (Ok(_), Some(_)) => panic!("accepted"),
                    (Err((message, _)), None) => panic!("refused: {message}"),
                    (Err((message, span)), Some((text, at))) => {
                        assert_eq!(message, format!("the default `zz` of trait `Z` {text}"));
                        let at = change.find(at).expect("the place");
                        assert_eq!(span.start as usize, at, "{message}");
                        assert_eq!(live_types(&tc), before, "nothing live has changed");
                    }
                }
            });
        }
        legs.run(format!("{label}, not implemented"), || {
            let mut tc = tc_with_prims();
            turn(&mut tc, world).expect("the world");
            staged_turn_in(&tc, "test", change)
                .unwrap_or_else(|(message, _)| panic!("refused: {message}"));
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5 — DF6: a pair the turn implements again is
// judged on the new implementation, never as a live one.
#[test]
fn df6_a_pair_implemented_again_is_not_judged_as_live() {
    let mut tc = tc_with_prims();
    turn(
        &mut tc,
        "(defn h [x] 5)\n(deftrait Z (zz [self] (h self)))\n\
         (impl Z primitives/Int (defn zz [x] 8))",
    )
    .expect("the first turn");
    let again = "(defn h [x] \"s\")\n(impl Z primitives/Int (defn zz [x] \"t\"))";
    if let Err((message, _)) = staged_turn_in(&tc, "test", again) {
        assert!(!message.contains("would have the type"), "{message}");
    }
    let wrong = "(defn h [x] \"s\")\n(impl Z primitives/Int (defn zz [x] 8))";
    let (message, span) = staged_turn_in(&tc, "test", wrong).expect_err("refused");
    assert!(
        message.ends_with(
            "its type is `(Fn [primitives/Int] primitives/Int)`, but the trait's default fixes \
             `(Fn [primitives/Int] primitives/String)`"
        ),
        "{message}"
    );
    assert_eq!(Some(span.start as usize), wrong.find("(defn zz"));
}

// spec: design/typecheck/traits.md §2, "In a fresh `CheckState`" — reading a
// default adds nothing to the cluster: no instance, no method, and no lookup
// dependency of the trait's own.
#[test]
fn reading_a_default_leaves_nothing_in_the_cluster() {
    let mut tc = tc_with_prims();
    for (module, source) in [
        ("dep", "(defn idt [x] x)"),
        (
            "lib",
            "(deftrait Z (zz [self] (let [s (dep/idt \"s\")] (dep/idt 3))))",
        ),
    ] {
        turn_in(&mut tc, module, source).unwrap_or_else(|message| panic!("{message}"));
    }
    let staging = staged_turn_in(&tc, "test", "(impl lib/Z primitives/Bool (defn zz [x] 9))")
        .unwrap_or_else(|(message, _)| panic!("{message}"));
    let looked_up: Vec<&str> = staging
        .lookup_dependencies()
        .map(|module| module.as_ref())
        .collect();
    assert!(looked_up.contains(&"lib"), "{looked_up:?}");
    assert!(!looked_up.contains(&"dep"), "{looked_up:?}");
    let written: Vec<&str> = staging
        .all_symbols()
        .map(|(name, _)| name.as_ref())
        .collect();
    assert_eq!(written, ["Z.zz$primitives/Bool$lib"]);
    let dep = tc.modules.get(&ModuleFullPath::from("dep")).expect("dep");
    assert_eq!(dep.all_symbols().count(), 1, "no instance of `idt`");
}

// spec: spec/07-traits.md §7.1.5; spec/05-definitions.md §5.4.5 — DF1, to
// add: the rows the reading with the implementing type held builds, each with
// its accepted twin, and at the target the default can take.
#[test]
fn df1_the_rows_the_held_reading_builds() {
    let mut legs = Legs::default();
    let narrow = "(let [k (primitives/add-i64 self 1)]";
    for (label, trait_decl, impl_head, method, verdict) in [
        (
            "sh 3, w",
            "(deftrait Z (zz [self] (sh 3)))".to_string(),
            "primitives/Bool",
            "(defn zz [x] \"w\")",
            Accepted,
        ),
        (
            "sh 3, 5",
            "(deftrait Z (zz [self] (sh 3)))".to_string(),
            "primitives/Bool",
            "(defn zz [x] 5)",
            Refused("but the trait's default fixes `(Fn [primitives/Bool] primitives/String)`"),
        ),
        (
            "sh self after the narrowing, w",
            format!("(deftrait Z (zz [self] {narrow} (sh self))))"),
            "primitives/Bool",
            "(defn zz [x] \"w\")",
            Accepted,
        ),
        (
            "sh self after the narrowing, 5",
            format!("(deftrait Z (zz [self] {narrow} (sh self))))"),
            "primitives/Bool",
            "(defn zz [x] 5)",
            Refused("but the trait's default fixes `(Fn [primitives/Bool] primitives/String)`"),
        ),
        (
            "the implementing type after the narrowing, x",
            format!("(deftrait Z (zz [self] {narrow} self)))"),
            "primitives/Bool",
            "(defn zz [x] x)",
            Accepted,
        ),
        (
            "the implementing type after the narrowing, 8",
            format!("(deftrait Z (zz [self] {narrow} self)))"),
            "primitives/Bool",
            "(defn zz [x] 8)",
            Refused("but the trait's default fixes `(Fn [primitives/Bool] primitives/Bool)`"),
        ),
        (
            "the narrowing at Int, x",
            format!("(deftrait Z (zz [self] {narrow} self)))"),
            "primitives/Int",
            "(defn zz [x] x)",
            Accepted,
        ),
        (
            "y after the narrowing, y",
            format!("(deftrait Z (zz [self :a y] {narrow} y)))"),
            "primitives/Bool",
            "(defn zz [x y] y)",
            Accepted,
        ),
        (
            "y after the narrowing, s",
            format!("(deftrait Z (zz [self :a y] {narrow} y)))"),
            "primitives/Bool",
            "(defn zz [x y] \"s\")",
            Refused("but the trait's default fixes `(Fn [primitives/Bool a] a)`"),
        ),
    ] {
        legs.run(label, || {
            let tc = tc_with_prims();
            let source = format!(
                "(deftrait Sh (sh [self] primitives/String))\n{trait_decl}\n(impl Z {impl_head} {method})"
            );
            let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
            assert_verdict_containing(outcome, &source, verdict);
        });
    }
    // An impl-fixed trait: the binder is the implementation's binding.
    for (label, default, binding, method, verdict) in [
        (
            "el self after the narrowing, 6",
            format!("(ez [self] {narrow} (el self)))"),
            "6",
            "(defn ez [x] 6)",
            Accepted,
        ),
        (
            "el self after the narrowing, t",
            format!("(ez [self] {narrow} (el self)))"),
            "6",
            "(defn ez [x] \"t\")",
            Refused("but the trait's default fixes `(Fn [primitives/Bool] primitives/Int)`"),
        ),
        (
            "y of the binder after the narrowing, y",
            format!("(ez [self :a y] {narrow} y))"),
            "\"s\"",
            "(defn ez [x y] y)",
            Accepted,
        ),
        (
            "y of the binder after the narrowing, 5",
            format!("(ez [self :a y] {narrow} y))"),
            "\"s\"",
            "(defn ez [x y] 5)",
            Refused(
                "but the trait's default fixes `(Fn [primitives/Bool primitives/String] \
                 primitives/String)`",
            ),
        ),
        (
            "self after a narrowing of y, x",
            "(ez [self :a y] (let [k (primitives/add-i64 y 1)] self))".to_string(),
            "\"s\"",
            "(defn ez [x y] x)",
            Accepted,
        ),
        (
            "self after a narrowing of y, 5",
            "(ez [self :a y] (let [k (primitives/add-i64 y 1)] self))".to_string(),
            "\"s\"",
            "(defn ez [x y] 5)",
            Refused(
                "but the trait's default fixes `(Fn [primitives/Bool primitives/String] \
                 primitives/Bool)`",
            ),
        ),
    ] {
        legs.run(label, || {
            let tc = tc_with_prims();
            let source = format!(
                "(deftrait (E [a]) (el [self] a) {default})\n\
                 (impl E primitives/Int (defn el [x] 5))\n\
                 (impl E primitives/Bool (defn el [x] {binding}) {method})"
            );
            let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
            assert_verdict_containing(outcome, &source, verdict);
        });
    }
    // A generic caller over the narrowing default, used at a known type,
    // still reads `y`'s type.
    legs.run("a generic caller at a known type", || {
        let tc = tc_with_prims();
        let source = format!(
            "(deftrait Z (zz [self :a y] {narrow} y)))\n\
             (impl Z primitives/Int)\n\
             (defn g [:Z x y] (zz x y))\n\
             (defn u [] (primitives/str-len (g 3 \"s\")))"
        );
        staged_turn_in(&tc, "test", &source).unwrap_or_else(|(m, _)| panic!("{m}"));
    });
    legs.finish();
}

/// As [`assert_verdict`], with the refusal's text contained rather than ending
/// it.
fn assert_verdict_containing(outcome: Result<(), (String, Span)>, source: &str, verdict: Verdict) {
    match (outcome, verdict) {
        (Ok(()), Accepted) => {}
        (Ok(()), Refused(_)) => panic!("accepted"),
        (Err((message, _)), Accepted) => panic!("refused: {message}"),
        (Err((message, span)), Refused(text)) => {
            assert!(message.contains(text), "{message}");
            let last = source.rfind("(defn ").expect("a written method");
            assert_eq!(span.start as usize, last, "at the method: {message}");
        }
    }
}

// spec: spec/07-traits.md §7.1.5; repl/spec/15-session-persistence.md §15.6 —
// DF8: what a default fixes is read from declarations alone. Over each body,
// an override of another type is refused and one of the fixed type accepted,
// with the called trait's implementation absent, in the same cluster, in an
// earlier one and in another module; an implementation entered after an
// accepted one is accepted, and the whole text then checks in one cluster.
#[test]
fn df8_no_implementation_is_consulted() {
    const CALLED: &str = "(deftype (Box a) (Bx [:a v]))\n\
         (deftrait Sh (sh [self] primitives/String))\n\
         (deftrait Y (yy [self] 7))\n\
         (deftrait W (ww [self] 7))\n\
         (defn relay [:W x] (ww x))\n";
    const CALLED_IMPLS: &str = "(impl Sh primitives/Int (defn sh [x] \"i\"))\n\
         (impl Sh (Box a) (defn sh [x] \"b\"))\n\
         (impl Y primitives/Int (defn yy [x] 8))\n\
         (impl W primitives/Int (defn ww [x] 8))\n";
    let mut legs = Legs::default();
    for (body, fixed, other) in [
        ("(sh 3)", "\"w\"", "5"),
        (
            "(let [k (primitives/add-i64 self 1)] (sh self))",
            "\"w\"",
            "5",
        ),
        ("(sh (Bx self))", "\"w\"", "5"),
        ("(yy 3)", "5", "\"w\""),
        ("(relay 3)", "5", "\"w\""),
        // A bound judged at a known type: the reading does not ask whether
        // the type implements it.
        ("(let [k :Sh 3] 7)", "5", "\"w\""),
    ] {
        let decl = format!("(deftrait Z (zz [self] {body}))\n");
        for (place, called_impls) in [
            ("absent", None),
            ("in the same cluster", Some("same")),
            ("in an earlier cluster", Some("earlier")),
            ("in another module", Some("lib")),
        ] {
            for (method, accepted) in [(fixed, true), (other, false)] {
                legs.run(
                    format!("{body}, the implementation {place}: {method}"),
                    || {
                        let mut tc = tc_with_prims();
                        let mut source = String::new();
                        match called_impls {
                            None => source.push_str(CALLED),
                            Some("same") => {
                                source.push_str(CALLED);
                                source.push_str(CALLED_IMPLS);
                            }
                            Some("earlier") => {
                                turn(&mut tc, &format!("{CALLED}{CALLED_IMPLS}")).expect("earlier");
                            }
                            Some(_) => {
                                turn_in(&mut tc, "lib", &format!("{CALLED}{CALLED_IMPLS}"))
                                    .expect("another module");
                                tc.set_current_module(ModuleFullPath::from("test"));
                                crate::program::test_support::seed_specific_import(
                                    &mut tc,
                                    &ModuleFullPath::from("lib"),
                                    &["Box", "Bx", "Sh", "sh", "Y", "yy", "W", "ww", "relay"],
                                );
                            }
                        }
                        source.push_str(&decl);
                        source
                            .push_str(&format!("(impl Z primitives/Bool (defn zz [x] {method}))"));
                        match staged_turn_in(&tc, "test", &source) {
                            Ok(_) if accepted => {}
                            Err((message, _)) if !accepted => {
                                assert!(message.contains("the trait's default fixes"), "{message}");
                            }
                            Ok(_) => panic!("accepted"),
                            Err((message, _)) => panic!("refused: {message}"),
                        }
                    },
                );
            }
        }
        // Accepted with the called implementation absent; then entered, here
        // and in another module; then the whole text in one cluster.
        legs.run(format!("{body}, the implementation entered after"), || {
            let mut tc = tc_with_prims();
            let first = format!("{CALLED}{decl}(impl Z primitives/Bool (defn zz [x] {fixed}))");
            turn(&mut tc, &first).expect("the first turn");
            turn(&mut tc, CALLED_IMPLS).expect("the implementations after");
            accepted(&format!("{first}\n{CALLED_IMPLS}"));
        });
        legs.run(
            format!("{body}, the implementation entered after in another module"),
            || {
                let mut tc = tc_with_prims();
                let first = format!("{CALLED}{decl}(impl Z primitives/Bool (defn zz [x] {fixed}))");
                turn(&mut tc, &first).expect("the first turn");
                turn_in(
                    &mut tc,
                    "other",
                    "(impl test/Sh primitives/Int (defn sh [x] \"i\"))",
                )
                .expect("an implementation in another module");
            },
        );
    }
    // An inherited copy with the implementation missing is still refused.
    legs.run("an inherited copy, the implementation missing", || {
        let tc = tc_with_prims();
        let source =
            format!("{CALLED}(deftrait Z (zz [self] (sh self)))\n(impl Z primitives/Bool)");
        let (message, _) = staged_turn_in(&tc, "test", &source).expect_err("refused");
        assert!(message.contains("Sh"), "{message}");
    });
    legs.finish();
}
