//! Rows BC1–BC5 of `design/typecheck/traits.md` §3.8: a caller that does not
//! know the receiver reads the type its method's unannotated default fixes.

use cranelisp_types::Type;

use crate::program::dispatch_test_support::*;
use crate::program::test_support::tc_with_prims;

const BOX: &str = "(deftype (Box a) (Bx [:a v]))\n";
const USE_STR: &str = "(defn use-str [:primitives/String s] (primitives/str-len s))\n";

/// `name`'s published type, as a message shows it.
fn published(tc: &crate::checker::TestFixture, name: &str) -> String {
    let [ty] = crate::message_types::message_types([&scheme(tc, name).ty]);
    ty
}

/// The forms `world` with `callers`, accepted, then each caller's result.
fn results(world: &str, callers: &str, names: &[&str]) -> Vec<Type> {
    let tc = accepted(&format!("{world}{callers}"));
    names.iter().map(|name| result_of(&tc, name)).collect()
}

/// The twin `(use-str {call})` over `world` and `callers` is a mismatch.
fn twin_refused(label: &str, world: &str, callers: &str, call: &str) {
    let (message, _) = refusal(&format!(
        "{world}{callers}{USE_STR}(defn bad [] (use-str {call}))"
    ));
    assert_string_int_mismatch(label, &message);
}

// spec: spec/07-traits.md §7.1.5, §7.4 — BC1: a bounded caller of a method
// whose default fixes `Int` publishes `Int`, with a written and an inferred
// bound, used at `Int`, at `(Box t)` and through a second caller.
#[test]
fn bc1_a_bounded_callers_result_is_what_the_default_fixes() {
    let mut legs = Legs::default();
    let z = format!("{BOX}(deftrait Z (zz [self] 7))\n(impl Z primitives/Int)\n(impl Z (Box t))\n");
    for (bound, caller) in [
        ("written", "(defn b [:Z x] (zz x))\n"),
        ("inferred", "(defn b [x] (zz x))\n"),
    ] {
        let callers = format!(
            "{caller}(defn b2 [x] (b x))\n(defn u [] (primitives/add-i64 (b 3) (b2 (Bx 3))))\n"
        );
        legs.run(format!("7, {bound}"), || {
            assert_eq!(results(&z, &callers, &["b", "b2", "u"]), vec![Type::Int; 3]);
        });
        for call in ["(b 3)", "(b (Bx 3))", "(b2 3)"] {
            legs.run(format!("7, {bound}, twin {call}"), || {
                twin_refused(call, &z, &callers, call);
            });
        }
    }
    for (label, body, sibling) in [
        ("y", "y", ""),
        ("a field of y", "(match (Bx y) [(Bx v) v])", ""),
        ("a sibling", "(echo self y)", "(echo [self :a y] y)"),
    ] {
        let p = format!(
            "{BOX}(deftrait (P [a]) (w1 [self :a y] {body}) {sibling} (anchor [self :a y] primitives/Int))\n\
             (impl P primitives/Int (defn anchor [x :primitives/Int y] 1))\n"
        );
        let callers = "(defn b [:(P primitives/Int) x] (w1 x 4))\n(defn b2 [x] (b x))\n";
        legs.run(label, || {
            assert_eq!(results(&p, callers, &["b", "b2"]), vec![Type::Int; 2]);
        });
        legs.run(format!("{label}, twin"), || {
            twin_refused(label, &p, callers, "(b 3)")
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5, §7.4 — BC2: a required method `self`, a
// default that returns `self` and the narrowing one that does: the caller's
// result is the receiver's type, and a default over such a caller is
// determined.
#[test]
fn bc2_a_result_that_is_the_receivers_type() {
    let mut legs = Legs::default();
    for (label, decl, implementation) in [
        (
            "required",
            "(deftrait Z (zz [self] self))",
            "(impl Z primitives/Int (defn zz [x] x))",
        ),
        (
            "a default",
            "(deftrait Z (zz [self] (let [k 1] self)))",
            "(impl Z primitives/Int)",
        ),
        (
            "a narrowing default",
            "(deftrait Z (zz [self] (let [k (primitives/add-i64 self 1)] self)))",
            "(impl Z primitives/Int)",
        ),
    ] {
        let world = format!("{decl}\n{implementation}\n(defn b [:Z x] (zz x))\n");
        legs.run(label, || {
            let tc = accepted(&world);
            assert_eq!(published(&tc, "b"), "(Fn [a] a)");
        });
        legs.run(format!("{label}, a default over the caller"), || {
            accepted(&format!("{world}(deftrait R (pr [self] (b self)))"));
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5, §7.4 — BC3: a default that names a
// definition the drain decides, before and after it in the text.
#[test]
fn bc3_a_default_over_a_definition_the_drain_decides() {
    let mut legs = Legs::default();
    let family = "(defn pk ([:primitives/Int x] 5) ([:primitives/Bool x] \"b\"))\n";
    let z = "(deftrait Z (zz [self] (h)))\n(impl Z primitives/Int)\n";
    let caller = "(defn b [:Z x] (zz x))\n";
    for (helper, definition) in [
        ("a known argument", "(defn h [] (let [r (pk 3)] r))\n"),
        (
            "an argument a later definition decides",
            "(defn h [] (pk (c3)))\n(defn c3 [] 3)\n",
        ),
        // `ovz`'s clause leaves work behind its copy that only the drain
        // decides (traits §7.0.7's world), so `h` is `Int` after step 1.
        (
            "a result the drain decides",
            "(deftype (Box a) (Bx [:a v]))\n(deftrait R (zed [] self))\n\
             (impl R primitives/Int (defn zed [] 5))\n(defn gen2 ([x] x) ([x y] x))\n\
             (defn bb ([:primitives/Int x] (gen2 (Bx (zed)))) ([:primitives/Bool x] 4))\n\
             (defn ov ([:primitives/Int x] x) ([:primitives/Bool x] 9))\n\
             (defn ovz ([:primitives/Int n] (bb (ov 3))) ([:primitives/Bool n] 4))\n\
             (defn h [] (match (ovz 1) [(Bx w) (primitives/add-i64 w 0)]))\n",
        ),
        // `c3`'s variable is held by generic work, so `(ovo (c3))` is decided
        // only after a generic discharge (OD4): the use waits a round.
        (
            "a result decided after a generic discharge",
            "(deftype (Opt a) Nn (Sm [:a v]))\n(defn gen2 ([x] x) ([x y] x))\n\
             (defn c3 [] (gen2 Nn))\n\
             (defn ovo ([:(Opt primitives/Int) x] 1) ([:primitives/String x] \"s\"))\n\
             (defn h [] (ovo (c3)))\n",
        ),
        (
            "an argument its body decides after the call",
            "(deftrait R (zed [] self))\n(impl R primitives/Int (defn zed [] 3))\n\
             (defn h [] (let [n (zed) r (pk n) k (primitives/add-i64 n 1)] r))\n",
        ),
    ] {
        for (place, world) in [
            ("before", format!("{family}{definition}{z}{caller}")),
            ("after", format!("{caller}{z}{family}{definition}")),
        ] {
            let label = format!("{helper}, {place}");
            legs.run(label.clone(), || {
                assert_eq!(results(&world, "", &["b"]), vec![Type::Int]);
            });
            legs.run(format!("{label}, twin"), || {
                twin_refused(&label, &world, "", "(b 3)")
            });
        }
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5, §7.4; spec/08-modules.md §8.4 — BC4: the
// trait in this cluster, in an earlier one, and in another module with a
// private helper.
#[test]
fn bc4_the_trait_here_earlier_and_elsewhere() {
    let mut legs = Legs::default();
    let z = "(defn- h [x] 7)\n(deftrait Z (zz [self] (h self)))\n(impl Z primitives/Int)\n";
    let caller = "(defn b [:Z x] (zz x))\n";
    legs.run("this cluster", || {
        assert_eq!(results(z, caller, &["b"]), vec![Type::Int]);
    });
    legs.run("an earlier cluster", || {
        let mut tc = tc_with_prims();
        turn(&mut tc, z).expect("the trait");
        turn(&mut tc, caller).expect("the caller");
        assert_eq!(result_of(&tc, "b"), Type::Int);
    });
    legs.run("another module", || {
        let mut tc = tc_with_prims();
        turn_in(&mut tc, "lib", z).expect("the trait");
        tc.set_current_module(cranelisp_types::ModuleFullPath::from("test"));
        crate::program::test_support::seed_specific_import(
            &mut tc,
            &cranelisp_types::ModuleFullPath::from("lib"),
            &["Z", "zz"],
        );
        // The writer's own `h` is another function.
        turn(&mut tc, &format!("(defn h [x] \"s\")\n{caller}")).expect("the caller");
        assert_eq!(result_of(&tc, "b"), Type::Int);
    });
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5, §7.4 — BC5: a caller over the narrowing
// default `(primitives/add-i64 self 1)` returns an `Int` for every `Z`, and
// its receiver stays a variable.
#[test]
fn bc5_a_narrowing_default_fixes_the_result_not_the_receiver() {
    let mut legs = Legs::default();
    let world = "(deftrait Z (zz [self] (primitives/add-i64 self 1)))\n\
         (impl Z primitives/Bool (defn zz [x] 9))\n\
         (impl Z primitives/Int)\n\
         (defn relay [:Z x] (zz x))\n";
    legs.run("published", || {
        let tc = accepted(world);
        assert_eq!(published(&tc, "relay"), "(Fn [a] primitives/Int)");
        assert_eq!(scheme(&tc, "relay").type_vars.len(), 1);
    });
    legs.run("used at Bool and Int", || {
        let tc = accepted(&format!(
            "{world}(defn u [] (primitives/add-i64 (relay true) (relay 3)))"
        ));
        assert_eq!(result_of(&tc, "u"), Type::Int);
    });
    legs.run("twin", || twin_refused("relay", world, "", "(relay true)"));
    legs.finish();
}
