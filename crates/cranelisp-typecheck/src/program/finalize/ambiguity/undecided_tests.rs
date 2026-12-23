//! Row EX1 of `design/typecheck/traits.md` §7.0.9: an entered expression's
//! root call whose result is not concrete is recorded, at the call, in
//! `CheckResult::undecided_value` (row UV-1); what is decided, displayed or
//! recorded elsewhere is not.

use cranelisp_types::Span;

use crate::program::test_support::tc_with_prims;

const DEFINITIONS: &str = "(deftype (Opt a) Nn (Sm [:a v]))\n\
     (deftype (Res a b) (Ok [:a v]) (Er [:b w]))\n\
     (defn e [x] [])\n\
     (defn e2 [] [])\n\
     (defn nn [x] Nn)\n\
     (defn r [x] (Ok x))\n\
     (defn gf [] (fn [x] 3))\n\
     (defn io [] (primitives/pure []))\n\
     (defn fam ([x] []) ([x y] 0))\n\
     (deftrait T (tm [self] (Opt a)))\n\
     (impl T primitives/Int (defn tm [x] Nn))\n\
     (deftrait R (r3 [self :a y] primitives/Int))\n\
     (impl R primitives/Int (defn r3 [x y] 5))\n\
     (deftrait RR (rr [self y] primitives/Int))\n\
     (impl RR primitives/Int (defn rr [x y] 5))\n\
     (deftrait Zero (zed [] self))\n\
     (impl Zero primitives/Int (defn zed [] 0))\n\
     (impl Zero primitives/Bool (defn zed [] true))\n";

/// The recorded span for the entered `expression`, and the expression's own.
fn undecided(expression: &str) -> (Option<Span>, Span) {
    let source = format!("{DEFINITIONS}{expression}\n");
    let forms =
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(&source).expect("parse"))
            .expect("build");
    let result = tc_with_prims()
        .check_program_self(&forms)
        .unwrap_or_else(|error| panic!("`{expression}` is checked: {error:?}"));
    let start = DEFINITIONS.len() as u32;
    (
        result.undecided_value,
        Span::new(start, start + expression.len() as u32),
    )
}

// spec: design/typecheck/traits.md §7.0.9 (EV1), row EX1 — recorded, at the
// call.
#[test]
fn ex1_an_undecided_root_call_is_recorded_at_the_call() {
    for expression in [
        "(e 3)", "(e2)", "(nn 3)", "(r 1)", "(gf)", "(io)", "(fam 3)", "(tm 3)", "(r3 3)",
    ] {
        let (recorded, call) = undecided(expression);
        assert_eq!(recorded, Some(call), "`{expression}`");
    }
}

// spec: design/typecheck/traits.md §7.0.9 (EV1), row EX1 — not recorded:
// decided, displayed, annotated, or recorded as a return dispatch.
#[test]
fn ex1_a_decided_or_displayed_expression_is_not_recorded() {
    for expression in [
        "(rr 3)",
        "((r3 3) 4)",
        ":(Opt primitives/Int) (nn 3)",
        "(Ok 1)",
        "[]",
        "Nn",
        "(fn [x] 3)",
        "(zed)",
    ] {
        let (recorded, _) = undecided(expression);
        assert_eq!(recorded, None, "`{expression}`");
    }
}
