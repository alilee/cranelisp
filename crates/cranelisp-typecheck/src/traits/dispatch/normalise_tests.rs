//! Row IV-1's normalisation (`design/typecheck/traits.md` §3.3.4): one binding
//! per receiver and trait, and a nominal receiver's binding meeting its
//! impl's. Each cell runs through `check_program_self`; the world is checked
//! in its own cluster first, so its impls are published records, and the
//! same-cluster cells read the pending entries.

use cranelisp_types::{Binding, Type};

use crate::checker::TestFixture;
use crate::traits::test_helpers::*;

fn check(tc: &mut TestFixture, source: &str) -> Result<(), String> {
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    tc.check_program_self(&forms)
        .map(|_| ())
        .map_err(|error| error.message().to_string())
}

const WORLD: &str = "(deftrait (Lookup [a]) (contains? [:a needle stack] primitives/Bool))\n\
     (deftype IntBox (IB [:primitives/Int v]))\n\
     (deftype StrBox (SB [:primitives/String v]))\n\
     (impl Lookup IntBox (defn contains? [needle stack] (match stack [(IB v) (primitives/eq-i64 needle v)])))\n\
     (impl Lookup StrBox (defn contains? [needle stack] (match stack [(SB v) (primitives/str-eq needle v)])))\n";

const REQUIREMENTS: &str = "(defn has-zero? [:(Lookup a) s] (contains? 0 s))\n\
     (defn member? [:a needle :(Lookup a) stack] (contains? needle stack))\n";

/// The world published, then `source` checked as a later cluster.
fn after_world(source: &str) -> (TestFixture, Result<(), String>) {
    let mut tc = tc_with_prims();
    check(&mut tc, &format!("{WORLD}{REQUIREMENTS}")).expect("the world checks");
    let result = check(&mut tc, source);
    (tc, result)
}

/// Where the refusal of `source`, checked after the world, is located.
fn refusal_start(source: &str) -> u32 {
    let mut tc = tc_with_prims();
    check(&mut tc, &format!("{WORLD}{REQUIREMENTS}")).expect("the world checks");
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    tc.check_program_self(&forms)
        .expect_err("refused")
        .span()
        .start
}

fn refused_after_world(source: &str) -> String {
    match after_world(source) {
        (_, Err(message)) => message,
        (_, Ok(())) => panic!("accepted: {source}"),
    }
}

fn scheme_of(tc: &TestFixture, name: &str) -> cranelisp_types::Scheme {
    tc.symbol_table()
        .get(name)
        .and_then(Binding::callable)
        .unwrap_or_else(|| panic!("{name} is checked"))
        .arm
        .scheme
        .clone()
}

// spec: spec/07-traits.md §7.8; spec/03-types.md §3.4 — traits §3.3.7
// normalisation: two `Lookup` bindings on one receiver are one, so the
// scheme carries a single `Lookup` bound on `s`, fixed to `Int`.
#[test]
fn two_bindings_on_one_receiver_are_merged() {
    let (tc, result) =
        after_world("(defn both? [:(Lookup a) s] (if (contains? 0 s) (contains? 1 s) false))");
    result.expect("both calls fix the needle to Int");
    let scheme = scheme_of(&tc, "both?");
    let bounds: Vec<_> = scheme.constraints.values().flatten().collect();
    assert_eq!(bounds.len(), 1, "{scheme:?}");
    assert_eq!(bounds[0].binding, Some(Type::Int), "{scheme:?}");
}

// spec: spec/07-traits.md §7.8 — BB4: one letter makes two bindings equal,
// and two letters keep them apart.
#[test]
fn a_shared_letter_makes_two_bindings_equal() {
    let uses = "(defn u [] (both (IB 1) (SB \"x\")))";
    let two = "(defn both [:(Lookup a) s :(Lookup b) t] 1)";
    after_world(&format!("{two}\n{uses}"))
        .1
        .expect("two letters");
    let one = "(defn both [:(Lookup a) s :(Lookup a) t] 1)";
    let message = refused_after_world(&format!("{one}\n{uses}"));
    for part in ["Lookup", "Int", "String"] {
        assert!(message.contains(part), "names `{part}`: {message}");
    }
    after_world(&format!("{one}\n(defn u [] (both (IB 1) (IB 2)))"))
        .1
        .expect("one binding");
}

// spec: spec/07-traits.md §7.8 — traits §3.3.7 normalisation: a contradiction
// between two bindings on one receiver is refused at the definition, unused.
#[test]
fn a_contradiction_is_refused_at_the_definition() {
    let message = refused_after_world(
        "(defn contradictory? [:(Lookup a) s] (if (contains? 0 s) (contains? \"x\" s) false))",
    );
    for part in ["Lookup", "Int", "String"] {
        assert!(message.contains(part), "names `{part}`: {message}");
    }
}

// spec: spec/07-traits.md §7.4.1 — traits §3.3.7 normalisation in dispatch: a
// nominal receiver determines the needle, so `n` is `String`; a needle that
// disagrees is refused at the call's reference to `contains?`, where the
// bound was introduced (traits §1.5), naming both bindings.
#[test]
fn a_nominal_receiver_meets_its_impl_in_dispatch() {
    let (tc, result) = after_world("(defn f [n] (contains? n (SB \"x\")))");
    result.expect("the receiver determines the needle");
    assert_eq!(
        scheme_of(&tc, "f").ty,
        Type::Fn(vec![Type::String], Box::new(Type::Bool))
    );

    let source = "(defn g [] (contains? 0 (SB \"x\")))";
    let message = refused_after_world(source);
    assert_eq!(
        refusal_start(source),
        source.find("contains?").expect("call") as u32,
        "located at the call: {message}"
    );
    assert!(
        message.contains("Lookup")
            && message.contains("is fixed to primitives/String")
            && message.contains("Int"),
        "{message}"
    );
}

// spec: spec/07-traits.md §7.8 — traits §3.3.4 and §1.5, normalisation
// "located at the bound": a step-1 refusal is at the bound unified second,
// a step-2 refusal at the bound's introduction span. `contradictory?` is
// refused at its second `contains?` reference; a written
// `:(Lookup primitives/Int) s`, introduced at its definition, contradicted by
// `(contains? "x" s)` is refused at that reference; `(has-zero? (SB "x"))` is
// refused at the `has-zero?` reference.
#[test]
fn normalisation_reports_at_the_bounds_site() {
    let cases = [
        (
            "(defn contradictory? [:(Lookup a) s] (if (contains? 0 s) (contains? \"x\" s) false))",
            "contains? \"x\"",
        ),
        (
            "(defn written? [:(Lookup primitives/Int) s] (contains? \"x\" s))",
            "contains? \"x\"",
        ),
        ("(defn g [] (has-zero? (SB \"x\")))", "has-zero?"),
    ];
    for (source, at) in cases {
        let message = refused_after_world(source);
        assert!(
            message.contains("Lookup") && message.contains("String") && message.contains("Int"),
            "{source}: {message}"
        );
        assert_eq!(
            refusal_start(source),
            source.find(at).expect("site") as u32,
            "{source}: {message}"
        );
    }
}

// spec: spec/07-traits.md §7.4.1, §7.8 — traits §3.3.7 normalisation from an
// instantiated constrained scheme: `has-zero?` fixes `Lookup` to `Int`, so a
// call at `StrBox` is refused before any specialisation.
#[test]
fn a_nominal_receiver_meets_its_impl_through_an_instantiated_scheme() {
    let message = refused_after_world("(defn g [] (has-zero? (SB \"x\")))");
    assert!(
        message.contains("Lookup")
            && message.contains("is fixed to primitives/String")
            && message.contains("Int"),
        "{message}"
    );
    let (_, result) = after_world("(defn g [] (has-zero? (IB 0)))");
    result.expect("IntBox fixes Lookup to Int");
}

// spec: spec/03-types.md §3.9.2 — traits §3.3.7 normalisation: `:(Lookup a)`
// co-refers with the needle's `a`, so the receiver decides the needle's type.
#[test]
fn an_applied_bound_co_refers_with_a_parameter_variable() {
    let (_, result) = after_world("(defn ok [] (member? \"x\" (SB \"x\")))");
    result.expect("String needle, StrBox receiver");
    let message = refused_after_world("(defn bad [] (member? 0 (SB \"x\")))");
    assert!(
        message.contains("is fixed to primitives/String") && message.contains("Int"),
        "{message}"
    );
}

// spec: spec/07-traits.md §7.4.1 — traits §3.3.4: in the cluster that
// declares the impl, the receiver meets the pending entry.
#[test]
fn a_nominal_receiver_meets_a_pending_impl_in_its_own_cluster() {
    let mut tc = tc_with_prims();
    let message = check(
        &mut tc,
        &format!("{WORLD}(defn g [] (contains? 0 (SB \"x\")))"),
    )
    .expect_err("StrBox fixes Lookup to String");
    assert!(
        message.contains("is fixed to primitives/String") && message.contains("Int"),
        "{message}"
    );
}

fn str_box() -> Type {
    Type::ADT(
        cranelisp_types::FQTypeName::new(
            cranelisp_types::ModuleFullPath::from("test"),
            cranelisp_types::TypeName::from("StrBox"),
        ),
        vec![],
    )
}

// spec: spec/07-traits.md §7.8 — traits §3.3.7 satisfaction step: an
// impl-fixed bound is judged by its binding, not its trait alone. `StrBox`
// implements `Lookup` fixed to `String`: the bound `Lookup(String)` holds,
// `Lookup(Int)` differs, and a bound with no binding judges the trait alone.
#[test]
fn the_satisfaction_step_judges_an_impl_fixed_binding() {
    let (tc, result) = after_world("");
    result.expect("nothing to check");
    let lookup = cranelisp_types::FQTraitName::new(
        cranelisp_types::ModuleFullPath::from("test"),
        cranelisp_types::TraitName::from("Lookup"),
    );
    let env = tc.env();
    let judge =
        |binding: Option<&Type>| env.bound_satisfaction(&tc.state, &lookup, binding, &str_box());
    assert_eq!(
        judge(Some(&Type::String)),
        crate::traits::TraitSatisfaction::Satisfied
    );
    assert_eq!(
        judge(Some(&Type::Int)),
        crate::traits::TraitSatisfaction::BindingDiffers
    );
    assert_eq!(judge(None), crate::traits::TraitSatisfaction::Satisfied);
}

const DISP: &str = "(deftrait Disp (disp [x] primitives/Int))\n\
     (deftype IB2 (Ib2 [:primitives/Int v]))\n\
     (impl Disp IB2 (defn disp [x] 1))\n";

// spec: spec/03-types.md §3.9.4; spec/07-traits.md §7.3.6 — traits §3.3.7
// bound resolver: in a `defn` signature a bound type variable joins the
// variable's bounds and is rigid in the body. Its control uses it through the
// trait; narrowing it is refused.
#[test]
fn a_bound_type_variable_in_a_defn_signature_is_declared_and_rigid() {
    let mut tc = tc_with_prims();
    check(
        &mut tc,
        &format!("{DISP}(defn f [:(Fn [:Disp a] primitives/Int) g :a x] (primitives/add-i64 (g x) (disp x)))"),
    )
    .expect("a is used through Disp");
    let scheme = scheme_of(&tc, "f");
    let traits: Vec<_> = scheme
        .constraints
        .values()
        .flatten()
        .map(|bound| bound.trait_name.name.to_string())
        .collect();
    assert_eq!(traits, vec!["Disp".to_string()], "{scheme:?}");

    let mut tc = tc_with_prims();
    let message = check(
        &mut tc,
        &format!("{DISP}(defn f [:(Fn [:Disp a] primitives/Int) g] (g (Ib2 0)))"),
    )
    .expect_err("a is held abstract, although IB2 implements Disp");
    assert!(message.contains("IB2"), "{message}");
}

// spec: spec/07-traits.md §7.8; spec/03-types.md §3.3.3 MUST (c) — traits
// §3.3.4 value annotation ("checked"): an impl-fixed bound's binding meets the
// receiver's impl as in normalisation step 2, for a trait annotation and for
// a bound type variable. `IntBox` fixes `Int`, so `String` is refused; the
// controls write `Int`.
#[test]
fn a_value_annotation_judges_an_impl_fixed_binding() {
    for (refused, accepted) in [
        (
            "(defn f [] :(Lookup primitives/String) (IB 1))",
            "(defn f [] :(Lookup primitives/Int) (IB 1))",
        ),
        (
            "(defn f [] :(Fn [:(Lookup primitives/String) s] primitives/Bool) (fn [:IntBox x] true))",
            "(defn f [] :(Fn [:(Lookup primitives/Int) s] primitives/Bool) (fn [:IntBox x] true))",
        ),
    ] {
        let message = refused_after_world(refused);
        assert!(
            message.contains("Lookup") && message.contains("String"),
            "{refused}: {message}"
        );
        after_world(accepted)
            .1
            .unwrap_or_else(|message| panic!("{accepted}: {message}"));
    }
}

// spec: spec/03-types.md §3.9.4, §3.3.2 — traits §3.3.4 "A declared bound
// names its subject": a recursive-group partner pins `f`'s bound type
// variable `a` to `NS`, which has no `Disp`; generalisation drops the bound,
// so settlement's declared-bound check refuses it, naming the written
// variable. Its control pins `a` to `IB2`, which implements `Disp`.
#[test]
fn the_declared_bound_check_names_a_written_variable() {
    let group = |pinned: &str| {
        format!(
            "{DISP}(deftype NS Ns)\n\
             (defn f [:(Fn [:Disp a] primitives/Int) g :a x] (if (h) (g x) 0))\n\
             (defn h [] (primitives/eq-i64 (f (fn [y] 1) {pinned}) 0))"
        )
    };
    let mut tc = tc_with_prims();
    let message = check(&mut tc, &group("Ns")).expect_err("NS has no Disp");
    assert!(
        message.contains("Disp") && message.contains("type variable `a`"),
        "{message}"
    );
    let mut tc = tc_with_prims();
    check(&mut tc, &group("(Ib2 0)")).unwrap_or_else(|message| panic!("{message}"));
}

// spec: spec/07-traits.md §7.8, §7.4.1 — traits §3.3.4 normalisation "once
// after finalize's top-level drain": `g`'s receiver is decided only by the
// cluster's drain (the overloaded `pick`). Normalisation meets it with its
// impl there, before regeneralisation and the mint: `StrBox` fixes `String`
// where `has-zero?` fixes `Int`, refused naming both bindings at the
// `has-zero?` reference that introduced the bound (traits §1.5); and a free
// needle is determined by the drain-decided receiver, so the regeneralised
// scheme of `k` carries `Int`. Its control's drain picks `IntBox`.
#[test]
fn normalisation_after_the_drain_meets_a_drain_decided_receiver() {
    let family = |int_arm: &str, user: &str| {
        format!("(defn pick ([:primitives/Int x] {int_arm}) ([:primitives/Bool x] (IB 2)))\n{user}")
    };
    let refused_source = family("(SB \"a\")", "(defn g [] (has-zero? (pick 1)))");
    assert_eq!(
        refusal_start(&refused_source),
        refused_source.find("(has-zero?").expect("reference") as u32 + 1,
        "located at the reference that introduced the bound"
    );
    let message = refused_after_world(&refused_source);
    assert!(
        message.contains("Lookup")
            && message.contains("is fixed to primitives/String")
            && message.contains("Int"),
        "{message}"
    );
    after_world(&family("(IB 1)", "(defn g [] (has-zero? (pick 1)))"))
        .1
        .unwrap_or_else(|message| panic!("{message}"));

    let (tc, result) = after_world(&family("(IB 1)", "(defn k [n] (contains? n (pick 1)))"));
    result.unwrap_or_else(|message| panic!("{message}"));
    assert_eq!(
        scheme_of(&tc, "k").ty,
        Type::Fn(vec![Type::Int], Box::new(Type::Bool))
    );
}

// spec: spec/07-traits.md §7.8; spec/03-types.md §3.5.1 — traits §3.3.4
// "Generalisation and instantiation": a variable occurring only in a bound's
// binding is quantified in the trait method's scheme, so each call
// instantiates it afresh. Two calls of `use` whose `Lookup` receivers fix
// different bindings (`Int`, `String`) are independent.
#[test]
fn a_binding_only_variable_of_a_trait_method_is_quantified() {
    let (tc, result) = after_world(
        "(deftrait Use (use [:(Lookup e) y x] primitives/Bool))\n\
         (deftype Un (Unc [:primitives/Int v]))\n\
         (impl Use Un (defn use [y x] true))\n\
         (defn h [:Un x] (if (use (IB 1) x) (use (SB \"s\") x) false))",
    );
    result.expect("each call instantiates the binding afresh");
    let record = tc
        .symbol_table()
        .get("Use.use")
        .and_then(Binding::trait_method)
        .cloned()
        .expect("Use.use is a method record");
    let binding_vars: Vec<_> = record
        .scheme
        .constraints
        .values()
        .flatten()
        .filter_map(|bound| bound.binding.as_ref())
        .flat_map(cranelisp_types::free_vars)
        .collect();
    assert!(!binding_vars.is_empty(), "{record:?}");
    for var in binding_vars {
        assert!(record.scheme.type_vars.contains(&var), "{record:?}");
    }
}

// spec: spec/07-traits.md §7.8; repl/spec.md §5.3 — CM1: a contradiction on a
// type variable names the trait and both types, and prints no internal
// variable; a nominal receiver is named too.
#[test]
fn cm1_a_contradiction_names_the_trait_and_both_types() {
    let mut legs = crate::program::dispatch_test_support::Legs::default();
    const INT: &str = "primitives/Int";
    const STRING: &str = "primitives/String";
    for (label, source, parts) in [
        (
            "a written binding variable",
            "(defn f [:(Lookup a) s] (if (contains? 0 s) (contains? \"x\" s) false))",
            [INT, STRING],
        ),
        (
            "no written bound",
            "(defn f [s] (if (contains? 0 s) (contains? \"x\" s) false))",
            [INT, STRING],
        ),
        (
            "a nested use",
            "(defn f [s] (if (has-zero? s) (contains? \"x\" s) false))",
            [INT, STRING],
        ),
        (
            "a binding that holds a variable",
            "(defn f [:(Lookup (Wrap a)) s] (contains? 0 s))",
            [INT, "(test/Wrap a)"],
        ),
        (
            "a nominal receiver",
            "(defn f [] (contains? 0 (SB \"x\")))",
            [INT, STRING],
        ),
    ] {
        legs.run(label, || {
            let source = format!("(deftype (Wrap a) (Wr [:a v]))\n{source}");
            let message = refused_after_world(&source);
            crate::message_types::tests::assert_no_internal_variable(&message);
            assert!(message.contains("test/Lookup"), "{message}");
            for part in parts {
                assert!(message.contains(part), "`{part}`: {message}");
            }
            assert_eq!(
                message.contains("test/StrBox"),
                label == "a nominal receiver",
                "{message}"
            );
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.8; spec/03-types.md §3.3.2; repl/spec.md §5.3 —
// CM1: a side that is one variable nothing here may fix is described, since its
// letter is one the reader did not write; a variable inside a type keeps one.
#[test]
fn cm1_a_type_only_the_caller_chooses_is_described() {
    const WORLD: &str = "(deftype (Box a) (Bx [:a v]))\n\
         (deftrait D (dd [self] primitives/Int))\n\
         (deftrait (Conv [e]) (cv [self :e y] primitives/Int))\n\
         (impl Conv primitives/Int (defn cv [x :primitives/Int y] y))\n\
         (impl Conv (Box t) (defn cv [b :t y] 1))\n";
    let mut legs = crate::program::dispatch_test_support::Legs::default();
    for (label, source, text) in [
        (
            "a bounded parameter on a nominal receiver",
            "(defn f [:D x] (cv 3 x))",
            "trait `test/Conv` on `primitives/Int` is fixed to primitives/Int, but this use \
             fixes it to a type chosen only by the caller (spec §7.8)",
        ),
        (
            "a bounded parameter first",
            "(defn f [:D x y] (if true (cv y x) (cv y 3)))",
            "trait `test/Conv` is fixed to two types for one argument: a type chosen only by \
             the caller and primitives/Int (spec §7.8)",
        ),
        (
            "a bounded parameter second",
            "(defn f [:D x y] (if true (cv y 3) (cv y x)))",
            "trait `test/Conv` is fixed to two types for one argument: primitives/Int and a \
             type chosen only by the caller (spec §7.8)",
        ),
        (
            "an impl's target variable",
            "(impl D (Box t) (defn dd [b] (match b [(Bx v) (cv 3 v)])))",
            "trait `test/Conv` on `primitives/Int` is fixed to primitives/Int, but this use \
             fixes it to the impl's target variable `t` (spec §7.8)",
        ),
        (
            "a variable the receiver shows",
            "(defn f [:D x] (cv (Bx x) 3))",
            "trait `test/Conv` on `(test/Box a)` is fixed to a, but this use fixes it to \
             primitives/Int (spec §7.8)",
        ),
        (
            "a variable inside a type",
            "(defn f [:D x] (cv 3 (Bx x)))",
            "trait `test/Conv` on `primitives/Int` is fixed to primitives/Int, but this use \
             fixes it to (test/Box a) (spec §7.8)",
        ),
    ] {
        legs.run(label, || {
            let mut tc = tc_with_prims();
            let message =
                check(&mut tc, &format!("{WORLD}{source}")).expect_err("the binding differs");
            assert!(message.contains(text), "{message}");
        });
    }
    legs.finish();
}
