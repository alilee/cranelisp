//! An impl target's bound is an applicability condition
//! (`design/typecheck/traits.md` §3.4; defect I2): it joins each method's
//! scheme and is judged at the mint like any constrained template's bound; a
//! body cannot pin the target variable it lifts onto (traits §3.3.2). Each
//! cell runs through `check_program_self`, the production Pass 1 / Pass 2 /
//! finalize pipeline.

use cranelisp_types::{Binding, Life, Type};

use crate::checker::TestFixture;
use crate::traits::test_helpers::*;

fn check(tc: &mut TestFixture, source: &str) -> Result<(), String> {
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    tc.check_program_self(&forms)
        .map(|_| ())
        .map_err(|error| error.message().to_string())
}

/// `twice` is a default method, inherited by every impl below.
const WORLD: &str = "(deftrait Show (show [x] primitives/Int) (twice [x] 2))\n\
     (deftype (Opt a) (Som [:a v]) Non)\n\
     (deftype NS (Ns [:primitives/Int v]))\n\
     (impl Show primitives/Int (defn show [x] x))\n";

const BOUNDED: &str = "(impl Show (Opt :Show a) (defn show [o] 7))\n";

fn checked(source: &str) -> (TestFixture, Result<(), String>) {
    let mut tc = tc_with_prims();
    let result = check(&mut tc, source);
    (tc, result)
}

fn refused(source: &str) -> String {
    match checked(source) {
        (_, Err(message)) => message,
        (_, Ok(())) => panic!("accepted: {source}"),
    }
}

/// The bounds `name`'s scheme carries on the argument of its `Opt`
/// parameter.
fn bounds_on_opt_argument(tc: &TestFixture, name: &str) -> Vec<String> {
    let callable = tc
        .symbol_table()
        .get(name)
        .and_then(Binding::callable)
        .unwrap_or_else(|| panic!("{name} is checked"))
        .clone();
    assert!(
        matches!(callable.arm.life, Life::Template { .. }),
        "{name} settles as a template: {:?}",
        callable.arm.life
    );
    let scheme = callable.arm.scheme;
    let Type::Fn(params, _) = &scheme.ty else {
        panic!("not a function: {scheme:?}")
    };
    let Type::ADT(_, args) = &params[0] else {
        panic!("not an Opt parameter: {scheme:?}")
    };
    let Type::Var(argument) = &args[0] else {
        panic!("the argument is a variable: {scheme:?}")
    };
    scheme
        .constraints
        .get(argument)
        .into_iter()
        .flatten()
        .map(|bound| bound.trait_name.name.to_string())
        .collect()
}

// spec: spec/07-traits.md §7.3.3, §7.3.6 — traits §3.4 "The bound joins each
// method's scheme": the methods of `(impl Show (Opt :Show a) …)` settle as
// constrained templates with `Show` on `a`, for a written method whose body
// does not use `a` and for an inherited default copy.
#[test]
fn a_target_bound_joins_each_methods_scheme() {
    let (tc, result) = checked(&format!("{WORLD}{BOUNDED}"));
    result.unwrap_or_else(|message| panic!("{message}"));
    for method in ["Show.show$test/Opt$test", "Show.twice$test/Opt$test"] {
        assert_eq!(
            bounds_on_opt_argument(&tc, method),
            vec!["Show".to_string()],
            "{method}"
        );
    }
}

// spec: spec/07-traits.md §7.3.3, §7.4.1 — traits §3.4 "Judged where every
// constrained template's bound is": a call at `(Opt NS)`, where `NS` has no
// `Show`, is refused, naming `Show` and `NS`, in the same cluster and in a
// later one, for the written method and the inherited default. The control
// at `(Opt Int)` is accepted.
#[test]
fn a_call_at_a_type_without_the_bounds_impl_is_refused() {
    for call in ["(show (Som (Ns 1)))", "(twice (Som (Ns 1)))"] {
        let message = refused(&format!("{WORLD}{BOUNDED}(defn bad [] {call})"));
        assert!(
            message.contains("Show") && message.contains("NS"),
            "{call}: {message}"
        );

        let mut tc = tc_with_prims();
        check(&mut tc, &format!("{WORLD}{BOUNDED}")).expect("the world checks");
        let message = check(&mut tc, &format!("(defn bad [] {call})"))
            .expect_err("a later-cluster call is refused");
        assert!(
            message.contains("Show") && message.contains("NS"),
            "{call}: {message}"
        );
    }
    checked(&format!(
        "{WORLD}{BOUNDED}(defn ok [] (show (Som 1)))\n(defn ok2 [] (twice (Som 1)))"
    ))
    .1
    .unwrap_or_else(|message| panic!("{message}"));
}

// spec: spec/03-types.md §3.3; spec/07-traits.md §7.3.3, §7.3.5 — traits §3.4
// "The bound lifts onto a variable that stays abstract" (H1's constrained
// leg): a body that pins `a`, to `NS` without `Show` or to `Int` with it, is
// refused as an escape where it narrows `a`, not judged at the impl's target.
#[test]
fn a_body_that_pins_the_target_variable_is_judged_at_the_impl() {
    for (arm, pinned) in [("(match v [(Ns n) n])", "test/NS"), ("v", "primitives/Int")] {
        let source = format!(
            "{WORLD}(impl Show (Opt :Show a) \
             (defn show [o] (match o [(Som v) {arm} Non 0])))"
        );
        let mut tc = tc_with_prims();
        let forms =
            cranelisp_frontend::build_forms(&cranelisp_frontend::parse(&source).expect("parse"))
                .expect("build");
        let error = tc.check_program_self(&forms).expect_err("pinned");
        let message = error.message().to_string();
        assert!(
            message.contains("is held abstract")
                && message.contains("`a`")
                && message.contains(pinned)
                && !message.contains("does not implement"),
            "{arm}: {message}"
        );
        assert!(
            error.span().start as usize > source.find("(defn show").expect("method"),
            "located in the body, not at the impl: {message}"
        );
    }
}

// spec: spec/03-types.md §3.3; spec/07-traits.md §7.3.5 — H3: a target
// variable the cluster's drain would pin, through the overloaded `mk`, is
// refused as an escape at the queued call `(mk 1)`, whether the selected
// clause returns `NS`, without `Show`, or `Int`, with it.
#[test]
fn a_target_variable_the_drain_pins_is_refused_at_the_call() {
    let family = |int_arm: &str| {
        format!(
            "{WORLD}(defn mk ([:primitives/Int x] {int_arm}) ([:primitives/Bool x] 1))\n\
             (defn same [:t x :t y] 0)\n\
             (impl Show (Opt :Show a) (defn show [o] (match o [(Som v) (same v (mk 1)) Non 0])))"
        )
    };
    for (int_arm, pinned) in [("(Ns x)", "test/NS"), ("x", "primitives/Int")] {
        let source = family(int_arm);
        let mut tc = tc_with_prims();
        let forms =
            cranelisp_frontend::build_forms(&cranelisp_frontend::parse(&source).expect("parse"))
                .expect("build");
        let error = tc
            .check_program_self(&forms)
            .expect_err("pinned by the drain");
        let message = error.message().to_string();
        assert!(
            message.contains("is held abstract")
                && message.contains("`a`")
                && message.contains(pinned)
                && !message.contains("does not implement"),
            "{int_arm}: {message}"
        );
        assert_eq!(
            error.span().start as usize,
            source.find("(mk 1)").expect("call"),
            "located at the queued call: {message}"
        );
    }
}

const LOOKUP_WORLD: &str = "(deftrait (Lookup [e]) (contains? [:e needle stack] primitives/Bool))\n\
     (deftrait Disp (disp [x] primitives/Int))\n\
     (deftype IntBox (IB [:primitives/Int v]))\n\
     (deftype StrBox (SB [:primitives/String v]))\n\
     (deftype (Box a) (Bx [:a v]))\n\
     (impl Lookup IntBox (defn contains? [needle stack] (match stack [(IB v) (primitives/eq-i64 needle v)])))\n\
     (impl Lookup StrBox (defn contains? [needle stack] (match stack [(SB v) (primitives/str-eq needle v)])))\n\
     (impl Disp (Box :(Lookup primitives/Int) t) (defn disp [b] 1))\n";

// spec: spec/07-traits.md §7.3.3, §7.3.6, §7.8 — traits §3.4 "An impl-fixed
// target bound ... is normalised like any other bound": `(Box :(Lookup
// primitives/Int) t)` puts `Lookup(Int)` on `t` in `disp`'s scheme, so a
// call at `(Box StrBox)`, whose `Lookup` is fixed to `String`, is refused
// naming both bindings; at `(Box IntBox)` it is accepted.
#[test]
fn an_impl_fixed_target_bound_is_normalised() {
    let (tc, result) = checked(LOOKUP_WORLD);
    result.unwrap_or_else(|message| panic!("{message}"));
    let scheme = tc
        .symbol_table()
        .get("Disp.disp$test/Box$test")
        .and_then(Binding::callable)
        .expect("disp is checked")
        .arm
        .scheme
        .clone();
    let bindings: Vec<_> = scheme
        .constraints
        .values()
        .flatten()
        .filter(|bound| bound.trait_name.name.as_ref() == "Lookup")
        .map(|bound| bound.binding.clone())
        .collect();
    assert_eq!(bindings, vec![Some(Type::Int)], "{scheme:?}");

    let message = refused(&format!(
        "{LOOKUP_WORLD}(defn bad [] (disp (Bx (SB \"s\"))))"
    ));
    assert!(
        message.contains("Lookup") && message.contains("String") && message.contains("Int"),
        "{message}"
    );
    checked(&format!("{LOOKUP_WORLD}(defn ok [] (disp (Bx (IB 1))))"))
        .1
        .unwrap_or_else(|message| panic!("{message}"));
}
