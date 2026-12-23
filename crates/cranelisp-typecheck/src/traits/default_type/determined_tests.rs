//! Rows RD1–RD8 of `design/typecheck/traits.md` §2, "The trait determines
//! what a default returns": an unannotated default whose result the trait's
//! own text does not determine refuses its `deftrait`.

use cranelisp_types::Span;

use crate::program::dispatch_test_support::*;
use crate::program::test_support::tc_with_prims;

/// The declarations the rows' bodies use.
const WORLD: &str = "(deftype (Box a) (Bx [:a v]))\n\
     (deftype Shape (Circle [:primitives/Int r]))\n\
     (deftype (Opt a) None (Some [:a v]))\n\
     (deftrait Show (show [self] primitives/String))\n\
     (deftrait Sh (sh [self] primitives/String))\n\
     (deftrait (E [a]) (el [self] a))\n\
     (deftrait Y (yy [self] 7))\n\
     (defn size [x] 4)\n\
     (defn same [:a x :a y] x)\n\
     (defn spin [x] (spin x))\n\
     (defn pj ([:primitives/Int x] 7) ([:primitives/Bool x] 8))\n\
     (defn pk ([:primitives/Int x] 5) ([:primitives/Bool x] \"b\"))\n\
     (defn pa ([x] 7) ([x y] 8))\n\
     (defn pq ([x :primitives/Int y] 7) ([x :primitives/Bool y] 8))\n";

/// What a row expects.
#[derive(Clone, Copy, Debug)]
pub(super) enum Verdict {
    Accepted,
    /// Refused at the default's body, for the reason given.
    Undetermined(&'static str),
    /// Refused at the call of the family named.
    Ambiguous(&'static str),
    /// Refused with an error of the body's own, its text ending as given,
    /// inside the body.
    Failed(&'static str),
}
pub(super) use Verdict::{Accepted, Ambiguous, Failed, Undetermined};

pub(super) const OTHER_TRAIT: &str =
    "it is the result of `el`, which each implementation of `E` decides";
pub(super) const PART: &str = "it is part of the implementing type";
pub(super) const NOTHING: &str = "nothing in the body fixes it";

/// The whole text of the refusal of `R`'s default `pr`.
pub(super) fn undetermined(reason: &str, params: &str, repair: &str) -> String {
    format!(
        "trait `R`: nothing in the trait determines what its default `pr` returns: {reason}. \
         Write the type before the body, as `(pr [{params}] :primitives/String …)`, or {repair}"
    )
}

pub(super) const NO_PARAMETER: &str = "give the trait a parameter and write that";

pub(super) fn ambiguous(family: &str) -> String {
    format!(
        "trait `R`: its default `pr` calls `{family}`, whose clause would be chosen by the \
         implementing type, so the trait cannot choose it. Write the type of the argument, as \
         `({family} :primitives/Int …)`, or qualify a clause's function"
    )
}

/// The trait `R` with `pr`'s default `body`.
fn trait_r(body: &str) -> String {
    format!("(deftrait R (pr [self] {body}))")
}

/// Judge `source`, whose last form declares `R`, against `verdict`: the whole
/// message and its place.
pub(super) fn assert_judged(
    outcome: Result<(), (String, Span)>,
    source: &str,
    body: &str,
    verdict: Verdict,
) {
    match (outcome, verdict) {
        (Ok(()), Accepted) => {}
        (Ok(()), _) => panic!("accepted"),
        (Err((message, _)), Accepted) => panic!("refused: {message}"),
        (Err((message, span)), Undetermined(reason)) => {
            assert_eq!(message, undetermined(reason, "self", NO_PARAMETER));
            let at = source.rfind(body).expect("the body");
            assert_eq!(
                (span.start as usize, span.end as usize),
                (at, at + body.len()),
                "at the body: {message}"
            );
        }
        (Err((message, span)), Failed(text)) => {
            assert!(message.ends_with(text), "{message}");
            let at = source.rfind(body).expect("the body");
            assert!(
                span.start as usize >= at && (span.end as usize) <= at + body.len(),
                "in the body: {message}"
            );
        }
        (Err((message, span)), Ambiguous(family)) => {
            assert_eq!(message, ambiguous(family));
            let call = source.rfind(&format!("({family} ")).expect("the call");
            assert_eq!(span.start as usize, call, "at the call: {message}");
        }
    }
}

/// The rows of the verdict table (traits §2), each with no implementation.
pub(super) const TABLE: &[(&str, &str, Verdict)] = &[
    ("a literal", "7", Accepted),
    ("a narrowing body", "(primitives/add-i64 self 1)", Accepted),
    (
        "the implementing type after a narrowing",
        "(let [k (primitives/add-i64 self 1)] self)",
        Accepted,
    ),
    ("a declared result", "(show self)", Accepted),
    ("a declared result at a known type", "(sh 3)", Accepted),
    ("an ordinary function", "(size self)", Accepted),
    ("another trait's default", "(yy self)", Accepted),
    (
        "another trait's default at a known type",
        "(yy 3)",
        Accepted,
    ),
    (
        "another trait's parameter",
        "(el 3)",
        Undetermined(OTHER_TRAIT),
    ),
    (
        "another trait's parameter at self",
        "(el self)",
        Undetermined(OTHER_TRAIT),
    ),
    ("clauses of one result", "(pj self)", Ambiguous("pj")),
    ("clauses of two results", "(pk self)", Ambiguous("pk")),
    // The call inside the body: the refusal is at the call, not the body.
    (
        "clauses of two results, the call inside",
        "(let [k (pk self)] k)",
        Ambiguous("pk"),
    ),
    ("a known argument", "(pk 3)", Accepted),
    ("the arity chooses", "(pa self)", Accepted),
    ("a known argument chooses", "(pq self 3)", Accepted),
    (
        "a part of the implementing type",
        "(match self [(Bx v) v])",
        Undetermined(PART),
    ),
    (
        "a field of a known type",
        "(match self [(Circle r) r])",
        Accepted,
    ),
    (
        "a field not in the result",
        "(match self [(Bx v) 3])",
        Accepted,
    ),
    ("an empty vector", "[]", Undetermined(NOTHING)),
    ("a constructor of no field", "None", Undetermined(NOTHING)),
    (
        "a call that never returns",
        "(spin self)",
        Undetermined(NOTHING),
    ),
    // Asserted, not named by the text (traits §2).
    ("same, self first", "(same self 5)", Undetermined(NOTHING)),
    ("same, self second", "(same 5 self)", Undetermined(NOTHING)),
    (
        "a chain through an unknown part",
        "(let [k (same self 5)] (primitives/add-i64 k 1))",
        Accepted,
    ),
    (
        "the unknown part itself",
        "(let [k (same self 5)] (let [j (primitives/add-i64 k 1)] k))",
        Undetermined(NOTHING),
    ),
    (
        "branches of the implementing type and Int",
        "(if true self 5)",
        Undetermined(NOTHING),
    ),
    (
        "an error of its own",
        "(primitives/add-i64 self \"s\")",
        Failed("type mismatch: expected primitives/Int, got primitives/String"),
    ),
];

// spec: spec/07-traits.md §7.1.5 — RD1: each row of the verdict table, with no
// implementation, as one cluster and after an earlier one; a refused trait
// leaves no trait and no method.
#[test]
fn rd1_each_default_of_the_verdict_table() {
    let mut legs = Legs::default();
    for (label, body, verdict) in TABLE {
        legs.run(format!("{label}: one cluster"), || {
            let tc = tc_with_prims();
            let source = format!("{WORLD}{}", trait_r(body));
            let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
            assert_judged(outcome, &source, body, *verdict);
        });
        legs.run(format!("{label}: an earlier cluster"), || {
            let mut tc = tc_with_prims();
            turn(&mut tc, WORLD).expect("the world");
            let source = trait_r(body);
            let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
            assert_judged(outcome, &source, body, *verdict);
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5 — RD1: rows that need forms of their own.
#[test]
fn rd1_the_rows_with_their_own_forms() {
    let mut legs = Legs::default();
    for (label, forms, body, verdict) in [
        (
            "the trait's own required method, the binder",
            "",
            "(el self)",
            Accepted,
        ),
        (
            "a bound says the binding",
            "(deftrait (E [a]) (el [self] a))\n",
            "(el y)",
            Accepted,
        ),
        (
            "a settled definition",
            "(deftrait (E [a]) (el [self] a))\n\
             (impl E primitives/Int (defn el [x] 5))\n\
             (defn c2 [] (el 3))\n",
            "(c2)",
            Accepted,
        ),
        (
            "a known argument from a definition",
            "(defn c3 [] 3)\n(defn pk ([:primitives/Int x] 5) ([:primitives/Bool x] \"b\"))\n",
            "(pk (c3))",
            Accepted,
        ),
        (
            "a written parameter's field",
            "(deftype (Box a) (Bx [:a v]))\n",
            "(match y [(Bx v) v])",
            Accepted,
        ),
        (
            "a constructor of the written variable",
            "(deftype (Box a) (Bx [:a v]))\n",
            "(Bx y)",
            Accepted,
        ),
    ] {
        legs.run(label, || {
            let tc = tc_with_prims();
            let decl = match label {
                "the trait's own required method, the binder" => {
                    format!("(deftrait (R [a]) (el [self] a) (pr [self] {body}))")
                }
                "a bound says the binding" => {
                    format!("(deftrait R (pr [self :(E primitives/Int) y] {body}))")
                }
                "a written parameter's field" => {
                    format!("(deftrait R (pr [self :(Box a) y] {body}))")
                }
                "a constructor of the written variable" => {
                    format!("(deftrait R (pr [self :a y] {body}))")
                }
                _ => trait_r(body),
            };
            let source = format!("{forms}{decl}");
            let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
            assert_judged(outcome, &source, body, verdict);
        });
    }
    // The binder as the written variable's type.
    legs.run("a constructor of the binder", || {
        let tc = tc_with_prims();
        let source = "(deftype (Box a) (Bx [:a v]))\n(deftrait (R [a]) (pr [self :a y] (Bx y)))";
        staged_turn_in(&tc, "test", source).expect("accepted");
    });
    // A trait with a parameter is told to write it.
    legs.run("the repair names the parameter", || {
        let tc = tc_with_prims();
        let source = "(deftrait (R [a]) (anchor [self :a y] primitives/Int) (pr [self] []))";
        let (message, _) = staged_turn_in(&tc, "test", source).expect_err("refused");
        assert_eq!(
            message,
            undetermined(NOTHING, "self", "write its parameter `:a`")
        );
    });
    // The written parameters are shown as written.
    legs.run("the repair shows the parameters", || {
        let tc = tc_with_prims();
        let source = "(deftrait R (pr [self y] []))";
        let (message, _) = staged_turn_in(&tc, "test", source).expect_err("refused");
        assert_eq!(message, undetermined(NOTHING, "self y", NO_PARAMETER));
    });
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5, §7.4 — RD1: a default over a bounded
// caller of a trait whose default is `7` reads `Int` (traits §3.8), in this
// cluster and over an earlier one.
#[test]
fn rd1_a_default_over_a_generic_helper() {
    const HELPER: &str = "(deftrait Z (zz [self] 7))\n(defn relay [:Z x] (zz x))\n";
    let mut legs = Legs::default();
    for (label, body) in [
        ("relay", "(relay self)"),
        ("relay at a known type", "(relay 3)"),
    ] {
        legs.run(format!("{label}: one cluster"), || {
            let tc = tc_with_prims();
            let source = format!("{HELPER}{}", trait_r(body));
            staged_turn_in(&tc, "test", &source).unwrap_or_else(|(m, _)| panic!("{m}"));
        });
        legs.run(format!("{label}: an earlier cluster"), || {
            let mut tc = tc_with_prims();
            turn(&mut tc, HELPER).expect("the helper");
            let source = trait_r(body);
            staged_turn_in(&tc, "test", &source).unwrap_or_else(|(m, _)| panic!("{m}"));
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5 — RD1: a constructor reached only through
// the type of `self`. With types of another module imported and not their
// constructors, a bare `Mk` is chosen by the implementing type, so a field in
// the result is part of it, however many such types are in scope; a field not
// in the result, or the dotted name, decides nothing by the implementing type.
#[test]
fn rd1_a_constructor_reached_only_through_the_type_of_self() {
    let mut legs = Legs::default();
    for (label, imported, body, verdict) in [
        (
            "one type",
            &["S"][..],
            "(match self [(Mk x) x])",
            Undetermined(PART),
        ),
        (
            "two types",
            &["S", "T"][..],
            "(match self [(Mk x) x])",
            Undetermined(PART),
        ),
        (
            "the field not in the result",
            &["S", "T"][..],
            "(match self [(Mk x) 1])",
            Accepted,
        ),
        (
            "the dotted name",
            &["S", "T"][..],
            "(match self [(S.Mk x) x])",
            Accepted,
        ),
    ] {
        legs.run(label, || {
            let mut tc = tc_with_prims();
            turn_in(&mut tc, "lib1", "(deftype S (Mk [:primitives/Int v]))").expect("S");
            turn_in(&mut tc, "lib2", "(deftype T (Mk [:primitives/String v]))").expect("T");
            tc.set_current_module(cranelisp_types::ModuleFullPath::from("test"));
            for name in imported {
                let home = if *name == "S" { "lib1" } else { "lib2" };
                crate::program::test_support::seed_specific_import(
                    &mut tc,
                    &cranelisp_types::ModuleFullPath::from(home),
                    &[name],
                );
            }
            let source = trait_r(body);
            let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
            assert_judged(outcome, &source, body, verdict);
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5 — RD2: each refused row with its repair, a
// written result and, where it fits, the trait's parameter: accepted.
#[test]
fn rd2_each_refused_row_with_its_repair() {
    let mut legs = Legs::default();
    for (label, body, verdict) in TABLE {
        if matches!(verdict, Accepted | Failed(_)) {
            continue;
        }
        let repairs: Vec<String> = match verdict {
            // A written result does not choose the clause; the argument's type does.
            Ambiguous(family) => vec![format!("(pr [self] ({family} 3))")],
            _ => vec![
                format!("(pr [self] :primitives/String (let [k {body}] \"s\"))"),
                format!("(pr [self] :primitives/Int (let [k {body}] 1))"),
            ],
        };
        for (index, repair) in repairs.into_iter().enumerate() {
            legs.run(format!("{label}: repair {index}"), || {
                let tc = tc_with_prims();
                let source = format!("{WORLD}(deftrait R {repair})");
                staged_turn_in(&tc, "test", &source).unwrap_or_else(|(m, _)| panic!("{m}"));
            });
        }
    }
    for (label, body) in [
        ("an empty vector", ":(primitives/Vec a) []"),
        ("another trait's parameter", ":a (el self)"),
    ] {
        legs.run(format!("{label}: the trait's parameter"), || {
            let tc = tc_with_prims();
            let decl = if label == "an empty vector" {
                format!("(deftrait (R [a]) (anchor [self :a y] primitives/Int) (pr [self] {body}))")
            } else {
                format!("(deftrait (R [a]) (pr [self :(E a) z] {body}))")
            };
            let source = format!("{WORLD}{decl}");
            staged_turn_in(&tc, "test", &source).unwrap_or_else(|(m, _)| panic!("{m}"));
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5 — RD3: a use at a known type is read from
// declarations alone: the called trait's implementation, absent or present,
// in the same cluster, an earlier one or another module, changes nothing.
#[test]
fn rd3_a_known_receiver_is_not_read_from_its_implementation() {
    const TRAITS: &str = "(deftrait (E [a]) (el [self] a))\n\
         (deftrait Sh (sh [self] primitives/String))\n";
    const IMPLS: &str = "(impl E primitives/Int (defn el [x] 5))\n\
         (impl Sh primitives/Int (defn sh [x] \"s\"))\n";
    let mut legs = Legs::default();
    for (body, verdict) in [
        ("(el 3)", Undetermined(OTHER_TRAIT)),
        ("(el self)", Undetermined(OTHER_TRAIT)),
        ("(sh 3)", Accepted),
    ] {
        for (place, implemented) in [
            ("absent", None),
            ("in the same cluster", Some("same")),
            ("in an earlier cluster", Some("earlier")),
            ("in another module", Some("lib")),
        ] {
            legs.run(format!("{body}, the implementation {place}"), || {
                let mut tc = tc_with_prims();
                let mut source = String::new();
                match implemented {
                    None => source.push_str(TRAITS),
                    Some("same") => {
                        source.push_str(TRAITS);
                        source.push_str(IMPLS);
                    }
                    Some("earlier") => {
                        turn(&mut tc, &format!("{TRAITS}{IMPLS}")).expect("an earlier cluster");
                    }
                    Some(_) => {
                        turn_in(&mut tc, "lib", &format!("{TRAITS}{IMPLS}"))
                            .expect("another module");
                        tc.set_current_module(cranelisp_types::ModuleFullPath::from("test"));
                        crate::program::test_support::seed_specific_import(
                            &mut tc,
                            &cranelisp_types::ModuleFullPath::from("lib"),
                            &["E", "el", "Sh", "sh"],
                        );
                    }
                }
                source.push_str(&trait_r(body));
                let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
                assert_judged(outcome, &source, body, verdict);
            });
        }
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5 — RD4: what a dropped pair would have decided
// is unknown, so the order of the arguments cannot change a verdict.
#[test]
fn rd4_a_dropped_pair_leaves_its_callees_variable_unknown() {
    let mut legs = Legs::default();
    for (body, verdict) in [
        ("(same self 5)", Undetermined(NOTHING)),
        ("(same 5 self)", Undetermined(NOTHING)),
        ("(let [k (same self 5)] (primitives/add-i64 k 1))", Accepted),
        ("(let [k (same 5 self)] (primitives/add-i64 k 1))", Accepted),
        (
            "(let [k (same self 5)] (let [j (primitives/add-i64 k 1)] k))",
            Undetermined(NOTHING),
        ),
        (
            "(let [k (same 5 self)] (let [j (primitives/add-i64 k 1)] k))",
            Undetermined(NOTHING),
        ),
    ] {
        legs.run(body, || {
            let tc = tc_with_prims();
            let source = format!("{WORLD}{}", trait_r(body));
            let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
            assert_judged(outcome, &source, body, verdict);
        });
    }
    // The accepted chain is an `Int` at every implementing type.
    legs.run("the chain's result", || {
        let tc = tc_with_prims();
        let source = format!(
            "{WORLD}(deftrait R (pr [self] (let [k (same self 5)] (primitives/add-i64 k 1))))\n\
             (impl R primitives/Bool (defn pr [x] \"s\"))"
        );
        let (message, _) = staged_turn_in(&tc, "test", &source).expect_err("an Int");
        assert!(message.contains("the trait's default fixes"), "{message}");
    });
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5; spec/04-expressions.md §4.5 — RD4's split
// calls (PA1, PA2): a partial application is the same call, so a call has one
// verdict however its arguments are split (traits §2, "One reading").
#[test]
fn rd4_a_call_has_one_verdict_however_it_is_split() {
    const SPLIT: &str = "(defn take-second [:primitives/Int x :primitives/Int y] y)\n\
         (defn same3 [:a x :a y :a z] z)\n\
         (defn app [f x] (f x))\n";
    let mut legs = Legs::default();
    for (body, verdict) in [
        // PA1: only `take-second`'s first parameter is unknown.
        ("(take-second self 3)", Accepted),
        ("(let [f (take-second self)] (f 3))", Accepted),
        // PA2: the same reason as the full call, in both orders.
        ("(let [f (same self)] (f 5))", Undetermined(NOTHING)),
        ("(let [f (same 5)] (f self))", Undetermined(NOTHING)),
        // Every split of a call of three: the full call's verdict.
        ("(same3 5 self 7)", Undetermined(NOTHING)),
        ("(let [f (same3 5)] (f self 7))", Undetermined(NOTHING)),
        ("(let [f (same3 5 self)] (f 7))", Undetermined(NOTHING)),
        (
            "(let [f (same3 5) g (f self)] (g 7))",
            Undetermined(NOTHING),
        ),
        // Kept and never completed: refused only if its type holds an unknown.
        ("(same3 5 self)", Undetermined(NOTHING)),
        ("(take-second self)", Accepted),
        // Completed by another function: that function's call decides the
        // verdict (traits §2, "One reading"). `app`'s first argument fixes
        // its variables, and its dropped pair makes only `x` unknown.
        ("(app (take-second self) 3)", Accepted),
        ("(app (same 5) self)", Accepted),
        ("(app (same self) 5)", Accepted),
        // No held type in it: as before.
        ("(let [f (take-second 4)] (f 3))", Accepted),
        ("(let [f (same 4)] (f 3))", Accepted),
    ] {
        legs.run(body, || {
            let tc = tc_with_prims();
            let source = format!("{WORLD}{SPLIT}{}", trait_r(body));
            let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
            assert_judged(outcome, &source, body, verdict);
        });
    }
    // Each accepted completion is an `Int` at every implementing type.
    for body in [
        "(let [f (take-second self)] (f 3))",
        "(app (take-second self) 3)",
        "(app (same 5) self)",
    ] {
        legs.run(format!("{body} is an Int"), || {
            let tc = tc_with_prims();
            let source = format!(
                "{WORLD}{SPLIT}(deftrait R (pr [self] {body}))\n\
                 (impl R primitives/Bool (defn pr [x] \"s\"))"
            );
            let (message, _) = staged_turn_in(&tc, "test", &source).expect_err("an Int");
            assert!(message.contains("the trait's default fixes"), "{message}");
            assert!(message.contains("Int"), "{message}");
        });
    }
    // `app`'s first argument fixes its variables to the implementing type,
    // so `(app (same self) 5)` is that type, at every target.
    legs.run("(app (same self) 5) is the implementing type", || {
        let tc = tc_with_prims();
        let source = format!(
            "{WORLD}{SPLIT}(deftrait R (pr [self] (app (same self) 5)))\n\
             (impl R primitives/Bool (defn pr [x] \"s\"))"
        );
        let (message, _) = staged_turn_in(&tc, "test", &source).expect_err("a Bool");
        assert!(
            message.contains("the trait's default fixes `(Fn [primitives/Bool] primitives/Bool)`"),
            "{message}"
        );
    });
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5 — RD5: defaults that only call each other are
// refused, each at its own body, the first reported; the broken twin is
// accepted.
#[test]
fn rd5_a_cycle_of_defaults() {
    let cycle = |called: &str, own: &str| {
        format!("it is the result of `{called}`, whose default returns what `{own}` returns")
    };
    let mut legs = Legs::default();
    legs.run("its own", || {
        let tc = tc_with_prims();
        let source = trait_r("(pr self)");
        let (message, span) = staged_turn_in(&tc, "test", &source).expect_err("refused");
        assert_eq!(
            message,
            undetermined(&cycle("pr", "pr"), "self", NO_PARAMETER)
        );
        assert_eq!(span.start as usize, source.find("(pr self)").expect("body"));
    });
    for (label, source, first) in [
        (
            "one trait",
            "(deftrait R (pr [self] (q2 self)) (q2 [self] (pr self)))",
            ("q2", "pr"),
        ),
        (
            "one trait, the other order",
            "(deftrait R (q2 [self] (pr self)) (pr [self] (q2 self)))",
            ("pr", "q2"),
        ),
        (
            "two traits",
            "(deftrait R (pr [self] (q2 self)))\n(deftrait Q (q2 [self] (pr self)))",
            ("q2", "pr"),
        ),
        (
            "two traits, the other order",
            "(deftrait Q (q2 [self] (pr self)))\n(deftrait R (pr [self] (q2 self)))",
            ("pr", "q2"),
        ),
    ] {
        legs.run(label, || {
            let tc = tc_with_prims();
            let (message, span) = staged_turn_in(&tc, "test", source).expect_err("refused");
            let (called, own) = first;
            assert!(
                message.contains(&format!("default `{own}` returns: {}", cycle(called, own))),
                "{message}"
            );
            let body = format!("({called} self)");
            let first_trait = source.find("(deftrait").expect("a trait");
            let at = source[first_trait..].find(&body).expect("body") + first_trait;
            assert_eq!(span.start as usize, at, "{message}");
        });
    }
    for (label, source) in [
        (
            "broken",
            "(deftrait R (pr [self] (q2 self)) (q2 [self] (if false 7 (pr self))))",
        ),
        (
            "broken, across two traits",
            "(deftrait Q (q2 [self] (if false 7 (pr self))))\n(deftrait R (pr [self] (q2 self)))",
        ),
    ] {
        legs.run(label, || {
            let tc = tc_with_prims();
            staged_turn_in(&tc, "test", source).unwrap_or_else(|(m, _)| panic!("{m}"));
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5 — RD7: a helper defined after the trait in the
// cluster, plain and overloaded; a default in another module with a private
// helper.
#[test]
fn rd7_helpers_defined_later_and_elsewhere() {
    let mut legs = Legs::default();
    for (label, helper, body, verdict) in [
        ("plain", "(defn h [x] 4)", "(h self)", Accepted),
        (
            "plain, generic",
            "(defn h [x] x)",
            "(h [])",
            Undetermined(NOTHING),
        ),
        (
            "overloaded, a known argument",
            "(defn pk ([:primitives/Int x] 5) ([:primitives/Bool x] \"b\"))",
            "(pk 3)",
            Accepted,
        ),
        (
            "overloaded, at self",
            "(defn pk ([:primitives/Int x] 5) ([:primitives/Bool x] \"b\"))",
            "(pk self)",
            Ambiguous("pk"),
        ),
    ] {
        legs.run(format!("{label}, after the trait"), || {
            let tc = tc_with_prims();
            let source = format!("{}\n{helper}", trait_r(body));
            let outcome = staged_turn_in(&tc, "test", &source).map(|_| ());
            let at_body = format!("{}\n", trait_r(body));
            assert_judged(outcome, &at_body, body, verdict);
        });
    }
    legs.run("another module, a private helper", || {
        let mut tc = tc_with_prims();
        let source = format!("(defn- h [x] 4)\n{}", trait_r("(h self)"));
        turn_in(&mut tc, "lib", &source).expect("accepted in its home");
        // Read in its home from another module: an `Int`.
        tc.set_current_module(cranelisp_types::ModuleFullPath::from("test"));
        let ok = "(defn h [x] \"s\")\n(impl lib/R primitives/Bool (defn pr [x] 8))";
        staged_turn_in(&tc, "test", ok).unwrap_or_else(|(m, _)| panic!("{m}"));
        let wrong = "(impl lib/R primitives/Bool (defn pr [x] \"s\"))";
        let (message, _) = staged_turn_in(&tc, "test", wrong).expect_err("an Int");
        assert!(message.contains("the trait's default fixes"), "{message}");
    });
    legs.run("another module, a private generic helper", || {
        let tc = tc_with_prims();
        let body = "(h [])";
        let source = format!("(defn- h [x] x)\n{}", trait_r(body));
        let outcome = staged_turn_in(&tc, "lib", &source).map(|_| ());
        assert_judged(outcome, &source, body, Undetermined(NOTHING));
    });
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5 — RD8: a trait with two undetermined defaults
// names the first; an undefined name in the same body is what is reported.
#[test]
fn rd8_the_first_default_is_named() {
    let mut tc = tc_with_prims();
    turn(&mut tc, "(deftype (Box a) (Bx [:a v]))").expect("Box");
    let source = "(deftrait R (pr [self] []) (qr [self] (match self [(Bx v) v])))";
    let (message, span) = staged_turn_in(&tc, "test", source).expect_err("refused");
    assert_eq!(message, undetermined(NOTHING, "self", NO_PARAMETER));
    assert_eq!(
        span.start as usize,
        source.find("[])").expect("the first body")
    );
    let source = "(deftrait R (pr [self] (nowhere self)) (qr [self] []))";
    let (message, _) = staged_turn_in(&tc, "test", source).expect_err("refused");
    assert!(message.contains("nowhere"), "{message}");
    assert!(!message.contains("determines"), "{message}");
}

// spec: spec/07-traits.md §7.1.5; repl/spec/15-session-persistence.md §15.6 —
// RD6: a live trait with no implementation is judged again when its helper is
// written again: to a generic result, refused; to another body of one type,
// accepted. The trait in this module and in another.
#[test]
fn rd6_a_live_trait_with_no_implementation_is_judged_again() {
    let mut legs = Legs::default();
    for home in ["test", "lib"] {
        for (label, helper, refused) in [
            ("a generic result", "(defn h [x] [])", true),
            ("another body of one type", "(defn h [x] 5)", false),
        ] {
            legs.run(format!("{label}, the trait in {home}"), || {
                let mut tc = tc_with_prims();
                turn_in(
                    &mut tc,
                    home,
                    "(defn h [x] 4)\n(deftrait R (pr [self] (h self)))",
                )
                .expect("the trait");
                let outcome = staged_turn_in(&tc, home, helper);
                match (outcome, refused) {
                    (Ok(_), false) => {}
                    (Err((message, span)), true) => {
                        assert_eq!(message, undetermined(NOTHING, "self", NO_PARAMETER));
                        assert_eq!(span.start, 0, "at the definition: {message}");
                    }
                    (Ok(_), true) => panic!("accepted"),
                    (Err((message, _)), false) => panic!("refused: {message}"),
                }
            });
        }
    }
    legs.finish();
}
