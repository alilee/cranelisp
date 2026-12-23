//! Rows BB1–BB3 and BB5–BB7 of `design/typecheck/traits.md` §3.3.9: a trait
//! whose head declares a parameter is no bound without it, in any position
//! that admits a bound.

use crate::checker::TestFixture;
use crate::program::dispatch_test_support::{Legs, scheme};
use crate::program::test_support::tc_with_prims;

const WORLD: &str = "(deftype (Box a) (Bx [:a v]))\n\
     (deftype (Opt a) Nn (Som [:a v]))\n\
     (deftype IntBox (IB [:primitives/Int v]))\n\
     (deftype StrBox (SB [:primitives/String v]))\n\
     (deftrait (Lookup [a]) (contains? [:a needle stack] primitives/Bool))\n\
     (deftrait (Functor f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))\n\
     (deftrait Disp (disp [self] primitives/Int))\n\
     (deftrait T (tm [self] primitives/Int))\n\
     (impl Lookup IntBox (defn contains? [n s] (match s [(IB v) (primitives/eq-i64 n v)])))\n\
     (impl Lookup StrBox (defn contains? [n s] (match s [(SB v) (primitives/str-eq n v)])))\n\
     (impl (Functor f) (Functor Opt) (defn fmap [g x] (match x [Nn Nn (Som v) (Som (g v))])))\n\
     (impl Disp IntBox (defn disp [s] 1))\n";

/// Each position that admits a bound, the bound written `{b}`, with the form
/// its refusal is located at.
const POSITIONS: &[(&str, &str, &str)] = &[
    (
        "`defn` parameter",
        "(defn f [{b} s] 1)",
        "(defn f [{b} s] 1)",
    ),
    (
        "family clause",
        "(defn f ([{b} s] 1) ([s t] 2))",
        "([{b} s] 1)",
    ),
    (
        "`fn` parameter",
        "(defn f [] (fn [{b} s] 1))",
        "(fn [{b} s] 1)",
    ),
    (
        "trait method parameter",
        "(deftrait W (wm [self {b} y] primitives/Int))",
        "(deftrait W (wm [self {b} y] primitives/Int))",
    ),
    (
        "trait method result",
        "(deftrait W (wm [self] (Fn [{b} y] primitives/Int)))",
        "(deftrait W (wm [self] (Fn [{b} y] primitives/Int)))",
    ),
    (
        "implementation parameter",
        "(impl T IntBox (defn tm [{b} s] 1))",
        "(defn tm [{b} s] 1)",
    ),
    ("value annotation", "(defn f [] {b} (IB 1))", "{b} (IB 1)"),
    (
        "impl target",
        "(impl T (Box {b} t) (defn tm [s] 1))",
        "(impl T (Box {b} t) (defn tm [s] 1))",
    ),
    (
        "inside a type",
        "(defn f [:(Fn [{b} q] primitives/Int) g] 1)",
        "(defn f [:(Fn [{b} q] primitives/Int) g] 1)",
    ),
];

fn check(world: &str, source: &str) -> Result<TestFixture, (String, String)> {
    let mut tc = tc_with_prims();
    let source = format!("{world}{source}\n");
    let forms =
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(&source).expect("parse"))
            .expect("build");
    match tc.check_program_self(&forms) {
        Ok(_) => Ok(tc),
        Err(error) => {
            let span = error.span();
            let at = source
                .get(span.start as usize..span.end as usize)
                .unwrap_or("<no source>");
            Err((error.message().to_string(), at.to_string()))
        }
    }
}

fn accepted(source: &str) -> TestFixture {
    check(WORLD, source)
        .unwrap_or_else(|(message, at)| panic!("refused at `{at}`: {message}\n{source}"))
}

fn refused(source: &str) -> (String, String) {
    check(WORLD, source)
        .err()
        .unwrap_or_else(|| panic!("accepted: {source}"))
}

fn assert_names_the_parameter(message: &str) {
    for part in ["test/Lookup", "(Lookup [a])", ":(Lookup a)"] {
        assert!(message.contains(part), "names `{part}`: {message}");
    }
}

// spec: spec/07-traits.md §7.8; spec/03-types.md §3.9.2 — BB1, BB2, BB7: the
// bare bound is refused where it is written; the applied form, and a trait
// with no parameter, are accepted in the same places.
#[test]
fn bb1_bb2_bb7_a_bare_parameterised_bound_is_refused_in_every_position() {
    let mut legs = Legs::default();
    for (label, form, at) in POSITIONS {
        legs.run(format!("{label}, bare"), || {
            let (message, found) = refused(&form.replace("{b}", ":Lookup"));
            assert_names_the_parameter(&message);
            assert_eq!(found, at.replace("{b}", ":Lookup"), "{message}");
        });
        legs.run(format!("{label}, two arguments"), || {
            assert_names_the_parameter(&refused(&form.replace("{b}", ":(Lookup c d)")).0);
        });
        legs.run(format!("{label}, applied"), || {
            accepted(&form.replace("{b}", ":(Lookup e)"));
        });
        legs.run(format!("{label}, `Disp`"), || {
            accepted(&form.replace("{b}", ":Disp"));
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.8, §7.9 — BB3: a requirement on a constructor
// variable is inferred, so neither spelling is a bound or offers the other.
#[test]
fn bb3_a_higher_kinded_trait_has_no_written_bound() {
    let mut legs = Legs::default();
    for bound in [":Functor", ":(Functor f)"] {
        for form in [
            "(defn f [{b} x] 1)",
            "(defn f [] {b} (Som 1))",
            "(impl T (Box {b} t) (defn tm [s] 1))",
        ] {
            legs.run(format!("{bound} in {form}"), || {
                let (message, _) = refused(&form.replace("{b}", bound));
                for part in ["test/Functor", "inferred from use", "remove"] {
                    assert!(message.contains(part), "names `{part}`: {message}");
                }
                assert!(!message.contains(":Functor"), "{message}");
                assert!(!message.contains(":(Functor"), "{message}");
            });
        }
    }
    legs.finish();
}

// spec: spec/03-types.md §3.9.2 — BB5: wherever the bare bound stands in a
// stacked run.
#[test]
fn bb5_a_stacked_run_is_refused_for_its_bare_bound() {
    for run in [":Disp :Lookup", ":Lookup :Disp"] {
        assert_names_the_parameter(&refused(&format!("(defn f [{run} s] 1)")).0);
    }
    accepted("(defn f [:Disp :(Lookup a) s] 1)");
}

// spec: spec/07-traits.md §7.4.1, §7.9 — BB6: an unwritten requirement is
// inferred with its binding.
#[test]
fn bb6_an_inferred_requirement_needs_no_written_bound() {
    let tc = accepted(
        "(defn f [n s] (contains? n s))\n\
         (defn lift [g x] (fmap g x))",
    );
    let f = scheme(&tc, "f");
    let bounds: Vec<_> = f.constraints.values().flatten().collect();
    assert_eq!(bounds.len(), 1, "{f:?}");
    assert_eq!(bounds[0].trait_name.to_string(), "test/Lookup");
    assert!(bounds[0].binding.is_some(), "{f:?}");
}

// spec: spec/03-types.md §3.9.3 — BB7: a type named `Lookup` is read first.
// The world's implementation heads are not bounds and stay bare.
#[test]
fn bb7_a_type_of_the_name_is_no_bound() {
    let tc = check(
        "(deftype Lookup (Lk [:primitives/Int v]))\n",
        "(defn f [:Lookup s] 1)",
    )
    .unwrap_or_else(|(message, _)| panic!("{message}"));
    assert_eq!(scheme(&tc, "f").ty.to_string(), "(Fn [test/Lookup] Int)");
}
