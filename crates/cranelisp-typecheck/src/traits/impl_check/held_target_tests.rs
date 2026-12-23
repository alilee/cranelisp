//! An impl's target variables are held abstract in every method body, in the
//! cluster's drain and in the discharge of obligations
//! (`design/typecheck/traits.md` §3.3.2, "Target variables are held abstract";
//! user ruling Q-0059). Rows H1, H2 and H4–H7; H3 is in
//! `applicability_tests.rs`. Each cell runs the cluster through
//! `check_program_self`, the production Pass 1 / Pass 2 / finalize pipeline.

use crate::traits::test_helpers::*;

fn check(source: &str) -> Result<(), cranelisp_types::CranelispError> {
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    tc_with_prims().check_program_self(&forms).map(|_| ())
}

/// The refusal of `source`, asserted to be the held-variable escape located
/// at the first occurrence of `site` at or after `after`.
fn escape_at(source: &str, after: &str, site: &str) -> String {
    let error = check(source).expect_err(source);
    let message = error.message().to_string();
    assert!(
        message.contains("is held abstract"),
        "refused as an escape: {message}"
    );
    let from = source.find(after).expect("anchor");
    let at = from + source[from..].find(site).expect("site");
    assert_eq!(
        error.span().start as usize,
        at,
        "located at `{site}`: {message}"
    );
    message
}

const SHOW: &str = "(deftrait Show (show [x] primitives/Int))\n\
                    (deftype (Opt a) (Som [:a v]) Non)\n\
                    (impl Show primitives/Int (defn show [x] x))\n";

// spec: spec/03-types.md §3.3; spec/07-traits.md §7.3.5 — H1: a written method
// that forces its target's variable to `Int` is refused where it narrows it,
// the arm whose `0` meets the `v` arm's `a`, naming the variable and the type,
// attributed to the impl and the method; the same with a constrained target
// variable.
#[test]
fn h1_a_method_that_forces_a_target_variable_is_refused() {
    for target in ["(Opt a)", "(Opt :Show a)"] {
        let source =
            format!("{SHOW}(impl Show {target} (defn show [o] (match o [(Som v) v Non 0])))");
        let message = escape_at(&source, "[(Som v)", "Non 0");
        assert!(
            message.contains("`a`")
                && message.contains("primitives/Int")
                && message.contains("impl of trait `Show` for `test/Opt`")
                && message.contains("method `show`"),
            "{target}: {message}"
        );
    }
}

// spec: spec/03-types.md §3.3; spec/07-traits.md §7.1.5, §7.3.5 — H2: an
// inherited default copy is held to the same rule: forcing the target's
// variable at its `add-i64` call is refused, attributed to the impl and the
// default method.
#[test]
fn h2_an_inherited_default_that_forces_a_target_variable_is_refused() {
    let source = "(deftype (Opt a) (Som [:a v]) Non)\n\
                  (deftrait T (dflt [o] (match o [(Som v) (primitives/add-i64 v 1) Non 0])))\n\
                  (impl T (Opt a))";
    let error = check(source).expect_err("the default forces `a`");
    let message = error.message().to_string();
    assert!(
        message.contains("is held abstract")
            && message.contains("`a`")
            && message.contains("impl of trait `T` for `test/Opt`")
            && message.contains("method `dflt`"),
        "{message}"
    );
    let call = source.find("(primitives/add-i64").expect("call");
    let span = error.span();
    assert!(
        span.start as usize >= call
            && (span.end as usize) <= call + "(primitives/add-i64 v 1)".len(),
        "located in the default's call: {span:?} {message}"
    );
}

const PICK_R: &str = "(defn pick ([:primitives/Int x] 41) ([:primitives/Bool x] 73))\n\
                      (defn r [] (pick 1))\n\
                      (defn same [:t x :t y] 0)\n";

// spec: spec/03-types.md §3.3, §3.5.2; spec/07-traits.md §7.3.5 — H4: a body
// that ties its target's variable to a definition's withheld result is
// refused at the use of `r` when the use's obligation is discharged against
// `r`'s settled `Int`.
#[test]
fn h4_a_target_variable_a_discharged_obligation_forces_is_refused_at_the_use() {
    let source = format!(
        "{PICK_R}{SHOW}(impl Show (Opt a) \
         (defn show [o] (match o [(Som v) (same v (r)) Non 0])))"
    );
    let message = escape_at(&source, "(same v (", "r)");
    assert!(
        message.contains("`a`") && message.contains("primitives/Int"),
        "{message}"
    );
}

// spec: spec/03-types.md §3.3; spec/07-traits.md §7.3.5 — H5: two target
// variables are not merged: `(Pair a b)` claims every pair, so a body that
// ties `a` to `b` is refused, also when `same` is a contested name chosen by
// a candidate trial.
#[test]
fn h5_two_target_variables_are_not_merged() {
    let program = |extra: &str| {
        format!(
            "(deftrait Eq2 (eq2 [p] primitives/Int))\n\
             (deftype (Pair a b) (P [:a x :b y]))\n\
             (defn same [:t x :t y] 0)\n{extra}\
             (impl Eq2 (Pair a b) (defn eq2 [p] (match p [(P x y) (same x y)])))"
        )
    };
    let error = check(&program("")).expect_err("`a` and `b` are not merged");
    let message = error.message().to_string();
    assert!(
        message.contains("is held abstract")
            && message.contains("target variable `b`")
            && message.contains("`a`"),
        "{message}"
    );

    // A trait method `same` of the same arity makes the name contested, so
    // `same` is chosen by a candidate trial: the trial of the definition
    // cannot merge `a` and `b`, and the trait method's `String` parameter
    // fails, so no declaration matches.
    let source =
        program("(deftrait Sm (same [self :primitives/String other] primitives/String))\n");
    let error = check(&source).expect_err("the trial does not merge `a` and `b`");
    let message = error.message().to_string();
    assert!(
        message.contains("no matching declaration for 'same'") && message.contains("method `eq2`"),
        "{message}"
    );
}

// spec: spec/03-types.md §3.3; spec/07-traits.md §7.3.5 — H6, controls: a body
// that ignores the target's variable, one that uses a constrained variable
// through its bound's interface, and one that passes it to a generic function
// are accepted.
#[test]
fn h6_a_body_that_uses_a_target_variable_abstractly_is_accepted() {
    for source in [
        format!("{SHOW}(impl Show (Opt a) (defn show [o] 7))"),
        format!(
            "{SHOW}(impl Show (Opt :Show a) (defn show [o] (match o [(Som v) (show v) Non 0])))"
        ),
        format!(
            "{PICK_R}(defn id [x] x)\n{SHOW}(impl Show (Opt a) \
             (defn show [o] (match o [(Som v) (same (id v) v) Non 0])))"
        ),
    ] {
        check(&source).unwrap_or_else(|error| panic!("{source}: {}", error.message()));
    }
}

// spec: spec/07-traits.md §7.3.6 — H7: the impl-fixed binding is not a target
// variable and stays flexible: a generic impl's body determines it.
#[test]
fn h7_a_body_determines_the_impl_fixed_binding() {
    let source = "(deftrait (Lookup [a]) (contains? [:a needle stack] primitives/Bool))\n\
                  (deftype (Wrap t) (W [:t v]))\n\
                  (impl Lookup (Wrap t) (defn contains? [needle stack] \
                  (primitives/eq-i64 needle 1)))";
    check(source).unwrap_or_else(|error| panic!("{}", error.message()));
}
