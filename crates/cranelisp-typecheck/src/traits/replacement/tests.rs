//! Rows RM1–RM8 and DF7 of `design/typecheck/traits.md` §3.5 and §3.6: an
//! implementation entered again keeps every method's type.

use crate::checker::TestFixture;
use crate::program::dispatch_test_support::*;
use crate::program::test_support::tc_with_prims;

const REPLACES: &str = "but the implementation this one replaces has ";

/// Refuse `change` over `world`, and return the message and where it is.
fn refused(tc: &TestFixture, change: &str) -> (String, usize) {
    let (message, span) = staged_turn_in(tc, "test", change)
        .map(|_| ())
        .expect_err("refused");
    (message, span.start as usize)
}

fn world(source: &str) -> TestFixture {
    let mut tc = tc_with_prims();
    turn(&mut tc, source).unwrap_or_else(|message| panic!("the first turn: {message}"));
    tc
}

/// The text of a refusal whose method had the type `live` and would have
/// `new`.
fn changed(method: &str, new: &str, live: &str, remedy: &str) -> String {
    format!(
        "method `{method}` does not conform: its type is {new}, {REPLACES}{live}. {remedy}, use \
         a new trait and method name, or edit the implementation and its callers in the source \
         file"
    )
}

const INTS: &str = "`(Fn [primitives/Int] (primitives/Vec primitives/Int))`";
const ANY: &str = "`(Fn [primitives/Int] (primitives/Vec a))`";

/// RM1's changes of `zz` at `Int`: the default, the live body and its type,
/// and the new body and its type.
const CHANGES: &[(&str, &str, &str, &str, &str)] = &[
    ("[1]", "[]", ANY, "[1]", INTS),
    ("[1]", "[1]", INTS, "[]", ANY),
];

fn trait_z(default: &str) -> String {
    format!("{WORLD}(deftrait W (zw [self] {default}))\n")
}

fn impl_w(body: &str) -> String {
    format!("(impl W primitives/Int (defn zw [x] {body}))")
}

// spec: repl/spec/18-redefinition.md §18.7 — RM1: a method's type changes by
// no re-`impl`, whoever calls it and whether anything does; made more or less
// general, it has changed.
#[test]
fn rm1_a_method_keeps_its_type() {
    let mut legs = Legs::default();
    for (default, live, live_type, new, new_type) in CHANGES {
        for (caller, uses) in [
            ("no caller", ""),
            ("a direct caller", "(defn u [] (zw 3))"),
            ("held as a value", "(defn u [] (let [f zw] (f 3)))"),
            (
                "a generic bounded caller",
                "(defn g [:W x] (let [r (zw x)] 1))\n(defn u [] (g 3))",
            ),
        ] {
            // A use of an undetermined vector is ambiguous.
            if *live == "[]" && !uses.is_empty() {
                continue;
            }
            let first = format!("{}{}\n{uses}", trait_z(default), impl_w(live));
            legs.run(format!("{live} to {new}, {caller}"), || {
                let (message, at) = refused(&world(&first), &impl_w(new));
                assert!(
                    message.ends_with(&changed("zw", new_type, live_type, "Keep that type")),
                    "{message}"
                );
                assert_eq!(Some(at), impl_w(new).find("(defn"), "at the method");
            });
            legs.run(
                format!("{live} to {new}, {caller}, the live method"),
                || {
                    let tc = world(&first);
                    let key = method_key("W", "zw", "primitives", "Int");
                    let before = format!("{:?}", scheme(&tc, &key));
                    refused(&tc, &impl_w(new));
                    assert_eq!(format!("{:?}", scheme(&tc, &key)), before);
                },
            );
        }
        // With no staging table the candidate is written over the live one.
        legs.run(format!("{live} to {new}, no staging table"), || {
            let mut tc = world(&format!("{}{}", trait_z(default), impl_w(live)));
            let message = turn(&mut tc, &impl_w(new)).expect_err("refused");
            assert!(message.contains(REPLACES), "{message}");
        });
    }
    legs.finish();
}

// spec: repl/spec/18-redefinition.md §18.7; spec/07-traits.md §7.1.5 — RM2: a
// written method and an inherited copy replace each other under one rule.
#[test]
fn rm2_a_default_and_a_written_method_replace_each_other() {
    let mut legs = Legs::default();
    let inherits = "(impl W primitives/Int)";
    legs.run("inherited to written", || {
        let tc = world(&format!("{}{inherits}", trait_z("[1]")));
        let (message, at) = refused(&tc, &impl_w("[]"));
        assert!(
            message.ends_with(&changed("zw", ANY, INTS, "Keep that type")),
            "{message}"
        );
        assert_eq!(Some(at), impl_w("[]").find("(defn"));
    });
    legs.run("written to inherited", || {
        let tc = world(&format!("{}{}", trait_z("[1]"), impl_w("[]")));
        let (message, at) = refused(&tc, inherits);
        assert!(
            message.ends_with(&changed(
                "zw",
                INTS,
                ANY,
                "Write `zw` in this `impl` with that type"
            )),
            "{message}"
        );
        assert_eq!(at, 0, "at the `impl` form");
    });
    legs.run("written to inherited, one type", || {
        let tc = world(&format!("{}{}", trait_z("[1]"), impl_w("[8]")));
        staged_turn_in(&tc, "test", inherits).unwrap_or_else(|(message, _)| panic!("{message}"));
    });
    legs.finish();
}

const TRAITS: &str = "(deftype (Box a) (Bx [:a v]))\n\
     (deftrait V (vv [self] primitives/Int))\n\
     (impl V primitives/Int (defn vv [x] 1))\n\
     (deftrait (E [c]) (el [self] c))\n\
     (impl E primitives/Int (defn el [x] \"s\"))\n\
     (deftrait G (gg [self] primitives/Int))\n\
     (deftrait (Functor f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))\n\
     (defn pk ([:primitives/Int x] 5) ([:primitives/Bool x] \"b\"))\n";

// spec: repl/spec/18-redefinition.md §18.7 — RM3: another body of the same
// type replaces the first, whatever its variables are called or numbered.
#[test]
fn rm3_another_body_of_one_type_is_accepted() {
    let mut legs = Legs::default();
    for (label, first, second) in [
        (
            "a concrete target",
            "(impl G primitives/Int (defn gg [x] 1))",
            "(impl G primitives/Int (defn gg [y] (primitives/add-i64 y 1)))",
        ),
        (
            "a generic target",
            "(impl G (Box a) (defn gg [x] 1))",
            "(impl G (Box q) (defn gg [x] (let [k (fn [z w] w)] (k x 2))))",
        ),
        (
            "a result that is the target's variable",
            "(deftrait (O [r]) (oo [self] r))\n(impl O (Box a) (defn oo [x] (match x [(Bx v) v])))",
            "(impl O (Box q) (defn oo [x] (let [k 1] (match x [(Bx v) v]))))",
        ),
        (
            "a bounded target",
            "(impl G (Box :V a) (defn gg [x] (match x [(Bx v) (vv v)])))",
            "(impl G (Box :V q) (defn gg [x] 2))",
        ),
        (
            "a bound with a binding",
            "(impl E (Box :(E primitives/String) a) (defn el [x] (match x [(Bx v) (let [r (el v) n (primitives/str-len r)] r)])))",
            "(impl E (Box :(E primitives/String) q) (defn el [x] (match x [(Bx v) (let [r (el v) n (primitives/str-len r) k 1] r)])))",
        ),
        (
            "a higher-kinded trait",
            "(impl (Functor f) (Functor Box) (defn fmap [g x] (match x [(Bx v) (Bx (g v))])))",
            "(impl (Functor f) (Functor Box) (defn fmap [h y] (match y [(Bx v) (let [w (h v)] (Bx w))])))",
        ),
        (
            "a method the drain settles",
            "(deftrait O (oo [self] 7))\n(impl O primitives/Int (defn oo [x] 1))",
            "(impl O primitives/Int (defn oo [x] (let [r (pk x)] r)))",
        ),
    ] {
        legs.run(label, || {
            let tc = world(&format!("{TRAITS}{first}"));
            staged_turn_in(&tc, "test", second).unwrap_or_else(|(message, _)| panic!("{message}"));
        });
        // The same text again, as a cached start finds its own methods.
        legs.run(format!("{label}, the same text"), || {
            let tc = world(&format!("{TRAITS}{first}"));
            let again = &first[first.find("(impl").expect("an impl")..];
            staged_turn_in(&tc, "test", again).unwrap_or_else(|(message, _)| panic!("{message}"));
        });
    }
    legs.finish();
}

// spec: repl/spec/18-redefinition.md §18.7; spec/07-traits.md §7.3.3 — RM4: a
// target's bound is part of each method's type.
#[test]
fn rm4_a_targets_bound_is_part_of_the_type() {
    const BOX: &str = "`(Fn [(test/Box a)] primitives/Int)`";
    let plain = "(impl G (Box a) (defn gg [x] 7))";
    let bounded = "(impl G (Box :V a) (defn gg [x] 7))";
    let with_bound = format!("{BOX} with `a` bounded by `test/V`");
    let with_none = format!("{BOX} with no bounds");
    let mut legs = Legs::default();
    for (label, first, second, new, live) in [
        ("added", plain, bounded, &with_bound, &with_none),
        ("removed", bounded, plain, &with_none, &with_bound),
    ] {
        legs.run(label, || {
            let (message, _) = refused(&world(&format!("{TRAITS}{first}")), second);
            assert!(
                message.ends_with(&changed("gg", new, live, "Keep that type")),
                "{message}"
            );
        });
    }
    legs.run("another binding of a bound", || {
        let decls = "(deftrait (P [b]) (pp [self] b))\n";
        let first = "(impl G (Box :(P primitives/Int) a) (defn gg [x] 7))";
        let second = "(impl G (Box :(P primitives/String) a) (defn gg [x] 7))";
        let (message, _) = refused(&world(&format!("{TRAITS}{decls}{first}")), second);
        assert!(
            message.contains("with `a` bounded by `(test/P primitives/String)`, but")
                && message.contains("with `a` bounded by `(test/P primitives/Int)`. Keep"),
            "{message}"
        );
    });
    legs.finish();
}

// spec: spec/07-traits.md §7.3.6 — RM5: a changed binding keeps its own text.
#[test]
fn rm5_a_changed_binding_keeps_its_own_text() {
    let tc = world(TRAITS);
    let (message, _) = refused(&tc, "(impl E primitives/Int (defn el [x] 3))");
    assert!(message.contains("(spec §7.3.6)"), "{message}");
    assert!(!message.contains(REPLACES), "{message}");
}

// spec: repl/spec/18-redefinition.md §18.7 — RM6: of two changed methods the
// first in the trait's order is named, whatever the order in the `impl`.
#[test]
fn rm6_the_first_method_in_the_traits_order_is_named() {
    let decl = "(deftrait O (o1 [self] [1]) (o2 [self] [1]))\n";
    let tc = world(&format!("{TRAITS}{decl}(impl O primitives/Int)"));
    let (one, two) = ("(defn o1 [x] [])", "(defn o2 [x] [])");
    for body in [format!("{one} {two}"), format!("{two} {one}")] {
        let change = format!("(impl O primitives/Int {body})");
        let (message, at) = refused(&tc, &change);
        assert!(
            message.contains("method `o1` does not conform"),
            "{message}"
        );
        assert_eq!(Some(at), change.find(one));
    }
}

// spec: repl/spec/18-redefinition.md §18.7 — RM7: a use of the new type in the
// same turn does not make the change one that is allowed.
#[test]
fn rm7_a_use_in_the_same_turn_changes_nothing() {
    let tc = world(&format!("{}{}", trait_z("[1]"), impl_w("[1]")));
    let change = format!(
        "{}\n(defn u [] (let [v :(primitives/Vec primitives/String) (zw 3)] 1))",
        impl_w("[]")
    );
    let (message, _) = refused(&tc, &change);
    assert!(
        message.ends_with(&changed("zw", ANY, INTS, "Keep that type")),
        "{message}"
    );
}

// spec: spec/07-traits.md §7.1.5; repl/spec/14-file-watching.md §14.4 — RM8:
// with nothing live to replace, each of RM1's candidates is a first one.
#[test]
fn rm8_a_first_implementation_replaces_nothing() {
    let mut legs = Legs::default();
    for (default, _, _, new, _) in CHANGES {
        legs.run(*new, || {
            let tc = world(&trait_z(default));
            staged_turn_in(&tc, "test", &impl_w(new))
                .unwrap_or_else(|(message, _)| panic!("{message}"));
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5 — DF7: a type the trait's default forbids is
// reported against the trait, not against the implementation replaced.
#[test]
fn df7_a_type_the_trait_forbids_names_the_trait() {
    let tc = world(&format!("{}{}", trait_z("7"), impl_w("8")));
    let (message, _) = refused(&tc, &impl_w("\"abc\""));
    assert!(message.contains("the trait's default fixes"), "{message}");
    assert!(!message.contains(REPLACES), "{message}");
}
