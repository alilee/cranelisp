//! Rows TM1–TM4 of `design/typecheck/traits.md` §3.1, "The key names the
//! trait's module": two traits of one short name can be implemented for one
//! type in one module.

use cranelisp_types::{
    FQSymbol, FQTraitName, FQTypeName, ModuleFullPath, Span, Symbol, TraitName, Type, TypeName,
};

use super::mangle_trait_method;
use crate::checker::TestFixture;
use crate::program::dispatch_test_support::*;
use crate::program::test_support::{seed_glob_import, tc_with_prims};

fn module(path: &str) -> ModuleFullPath {
    ModuleFullPath::from(path)
}

/// The key of `zz` of the trait `Z` of `home`, for the type `T` of `ty`.
fn key(home: &str, ty: &str) -> String {
    mangle_trait_method(
        &FQTraitName::new(module(home), TraitName::from("Z")),
        "zz",
        &FQTypeName::new(module(ty), TypeName::from("T")),
    )
}

// spec: spec/07-traits.md §7.3; spec/03-types.md §3.8.4 — TM1: the key holds
// the whole identity of the trait and of the type, and what precedes the first
// `$` is the trait's and the method's short names.
#[test]
fn tm1_one_key_for_one_trait_and_one_type() {
    assert_eq!(key("a", "b"), "Z.zz$b/T$a");
    let mut legs = Legs::default();
    // A module path can hold a `$`: an entry file `a$b.cl` is module `a$b`.
    for (label, traits, types) in [
        ("plain", ["a", "b"], ["a", "b"]),
        ("the type's module holds a `$`", ["a", "b"], ["a$b", "a"]),
        ("the trait's module holds a `$`", ["a$b", "b"], ["a", "b"]),
        ("both hold a `$`", ["a$b", "b"], ["a$b", "a"]),
        ("a nested module", ["a.b", "b"], ["a.b", "a"]),
    ] {
        legs.run(label, || {
            let keys: std::collections::BTreeSet<String> = traits
                .iter()
                .flat_map(|home| types.iter().map(|ty| key(home, ty)))
                .collect();
            assert_eq!(keys.len(), 4, "{keys:?}");
            assert!(keys.iter().all(|key| key.starts_with("Z.zz$")), "{keys:?}");
        });
    }
    legs.finish();
}

/// `a/Z` and `b/Z`, whose `zz` returns `Int` and `b_result`, each with its
/// default when its own is `Some`.
fn two_traits(a: &str, b: &str) -> TestFixture {
    let mut tc = tc_with_prims();
    for (home, method) in [("a", a), ("b", b)] {
        turn_in(&mut tc, home, &format!("(deftrait Z (zz [self] {method}))"))
            .unwrap_or_else(|message| panic!("{home}: {message}"));
    }
    tc
}

/// What the one call in `u` names.
fn named_by(tc: &TestFixture, u: &str) -> Vec<String> {
    let mut targets = Vec::new();
    for carrier in carriers_of(tc, u) {
        if let Carrier::Call(_, Some(call), _) = &carrier {
            resolution_targets(call, &mut targets);
        }
    }
    targets.iter().map(ToString::to_string).collect()
}

const USES: &str = "(defn ua [] (a/zz 1))\n(defn ub [] (b/zz 1))\n";

fn assert_each_has_its_own(tc: &TestFixture, homes: [&str; 2], b_result: &Type) {
    for (user, home, writer, result) in [
        ("ua", "a", homes[0], &Type::Int),
        ("ub", "b", homes[1], b_result),
    ] {
        let method = method_key(&format!("{home}/Z"), "zz", "primitives", "Int");
        assert_eq!(named_by(tc, user), [format!("{writer}/{method}")]);
        assert_eq!(&result_of(tc, user), result);
        let table = tc.modules.get(&module(writer)).expect("the writer");
        let record = table
            .written_trait_impl(
                &FQTypeName::new(module("primitives"), TypeName::from("Int")),
                &FQTraitName::new(module(home), TraitName::from("Z")),
            )
            .unwrap_or_else(|| panic!("{home}/Z has its record"));
        assert_eq!(record.trait_name.module, module(home));
    }
}

// spec: spec/07-traits.md §7.3, §7.4 — TM2: `a/Z` and `b/Z` for `Int` in one
// module, in one cluster and in two; results alike and unlike; each method
// written or inherited.
#[test]
fn tm2_two_traits_of_one_name_for_one_type_in_one_module() {
    let mut legs = Legs::default();
    for (result, b_type, value) in [
        ("alike", Type::Int, ("primitives/Int", "9")),
        ("unlike", Type::String, ("primitives/String", "\"s\"")),
    ] {
        for (source, a_inherits, b_inherits) in [
            ("both written", false, false),
            ("a inherited", true, false),
            ("b inherited", false, true),
            ("both inherited", true, true),
        ] {
            let a = if a_inherits { "7" } else { "primitives/Int" };
            let b = if b_inherits { value.1 } else { value.0 };
            let written = |inherits: bool, body: &str| match inherits {
                true => String::new(),
                false => format!("(defn zz [x] {body})"),
            };
            let a_impl = format!("(impl a/Z primitives/Int {})\n", written(a_inherits, "8"));
            let b_impl = format!(
                "(impl b/Z primitives/Int {})\n",
                written(b_inherits, value.1)
            );
            for (clusters, turns) in [
                ("one cluster", vec![format!("{a_impl}{b_impl}{USES}")]),
                (
                    "two clusters",
                    vec![a_impl.clone(), format!("{b_impl}{USES}")],
                ),
                (
                    "two clusters, reversed",
                    vec![b_impl.clone(), format!("{a_impl}{USES}")],
                ),
            ] {
                legs.run(format!("{result}, {source}, {clusters}"), || {
                    let mut tc = two_traits(a, b);
                    for source in &turns {
                        turn(&mut tc, source).unwrap_or_else(|message| panic!("{message}"));
                    }
                    assert_each_has_its_own(&tc, ["test", "test"], &b_type);
                });
            }
        }
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.3; spec/08-modules.md §8.6.4 — TM2, in two
// modules: a third that imports both by wildcard holds two names, not two
// declarations of one.
#[test]
fn tm2_a_third_module_imports_both_implementations() {
    let mut legs = Legs::default();
    for (label, b_type, (result, body)) in [
        ("alike", Type::Int, ("primitives/Int", "9")),
        ("unlike", Type::String, ("primitives/String", "\"s\"")),
    ] {
        legs.run(label, || {
            let mut tc = two_traits("primitives/Int", result);
            for (writer, source) in [
                ("m", "(impl a/Z primitives/Int (defn zz [x] 7))".to_string()),
                (
                    "n",
                    format!("(impl b/Z primitives/Int (defn zz [x] {body}))"),
                ),
            ] {
                turn_in(&mut tc, writer, &source).unwrap_or_else(|message| panic!("{message}"));
            }
            let exposures: Vec<(Symbol, FQSymbol)> = ["m", "n"]
                .iter()
                .flat_map(|writer| {
                    let table = tc.modules.get(&module(writer)).expect("the writer");
                    table
                        .public_name_candidates()
                        .map(|(name, candidate)| (name.clone(), candidate.source))
                        .collect::<Vec<_>>()
                })
                .collect();
            assert!(
                exposures.len() >= 2,
                "both methods are public: {exposures:?}"
            );
            crate::check_exposure_overlap(
                &tc.modules,
                &module("test"),
                &tc.prelude_fallback,
                &exposures,
                Span::new(0, 1),
            )
            .unwrap_or_else(|error| panic!("{}", error.message()));
            tc.set_current_module(module("test"));
            for writer in ["m", "n"] {
                seed_glob_import(&mut tc, &module(writer));
            }
            turn(&mut tc, USES).unwrap_or_else(|message| panic!("{message}"));
            assert_each_has_its_own(&tc, ["m", "n"], &b_type);
        });
    }
    legs.finish();
}

// spec: repl/spec/18-redefinition.md §18.7; spec/07-traits.md §7.3 — TM3: the
// `impl` of `a/Z` again, beside a live `b/Z` for the same type, is compared
// with `a/Z`'s method alone. In both programs the trait determines every
// default.
#[test]
fn tm3_a_true_reentry_is_compared_with_its_own_trait_alone() {
    const BOX: &str = "(deftype (Box a) (Bx [:a v]))\n\
         (deftrait V (vv [self] primitives/Int))\n(impl V primitives/Int (defn vv [x] 1))\n";
    const REPLACES: &str = "but the implementation this one replaces has";
    let mut legs = Legs::default();
    for (label, method, target, body, again, new, live) in [
        (
            "a bound is added",
            "primitives/Int",
            "(Box a)",
            "7",
            ("(Box :V a)", "8"),
            "`(Fn [(test/Box a)] primitives/Int)` with `a` bounded by `test/V`",
            "`(Fn [(test/Box a)] primitives/Int)` with no bounds",
        ),
        (
            "more general",
            "[1]",
            "primitives/Int",
            "[7 8]",
            ("primitives/Int", "[]"),
            "`(Fn [primitives/Int] (primitives/Vec a))`",
            "`(Fn [primitives/Int] (primitives/Vec primitives/Int))`",
        ),
    ] {
        // `b/Z`'s method returns a String.
        let world = || {
            let mut tc = two_traits(method, "primitives/String");
            let first = format!(
                "{BOX}(impl a/Z {target} (defn zz [x] {body}))\n\
                 (impl b/Z {target} (defn zz [x] \"s\"))"
            );
            turn(&mut tc, &first).unwrap_or_else(|message| panic!("{message}"));
            tc
        };
        legs.run(label, || {
            let tc = world();
            let source = format!("(impl a/Z {} (defn zz [x] {}))", again.0, again.1);
            let (message, span) = staged_turn_in(&tc, "test", &source).expect_err("refused");
            assert!(
                message.contains(&format!("its type is {new}, {REPLACES} {live}.")),
                "{message}"
            );
            assert_eq!(Some(span.start as usize), source.find("(defn"));
        });
        legs.run(format!("{label}, its accepted twin"), || {
            let tc = world();
            let body = if body == "7" { "8" } else { "[9]" };
            for source in [
                format!("(impl a/Z {target} (defn zz [x] {body}))"),
                format!("(impl b/Z {target} (defn zz [x] \"t\"))"),
            ] {
                staged_turn_in(&tc, "test", &source)
                    .unwrap_or_else(|(message, _)| panic!("{message}"));
            }
        });
    }
    legs.finish();
}

// spec: spec/03-types.md §3.10 — TM4: the depth refusal names the method
// alone, wherever the trait is. (The binary's base name is `src/`'s leg.)
#[test]
fn tm4_the_depth_refusal_names_the_method() {
    let mut legs = Legs::default();
    for home in ["test", "lib", "lib.deep", "a$b"] {
        legs.run(home, || {
            let mut tc = tc_with_prims();
            let decl = "(deftrait Size (size [self] primitives/Int))\n";
            let body = "(deftype (Opt a) Nope (Yep [:a v]))\n\
                 (impl Size primitives/Int (defn size [x] x))\n\
                 (impl Size (Opt :Size a) (defn size [o] \
                  (match o [Nope 0 (Yep x) (primitives/add-i64 1 (size (Yep o)))])))\n\
                 (defn u [] (size (Yep 3)))";
            let message = if home == "test" {
                turn(&mut tc, &format!("{decl}{body}"))
            } else {
                turn_in(&mut tc, home, decl).expect("the trait");
                tc.set_current_module(module("test"));
                seed_glob_import(&mut tc, &module(home));
                turn(&mut tc, body)
            }
            .expect_err("a growing re-entry");
            assert!(
                message.starts_with(&format!(
                    "the instantiation of `size` of the implementation of `{home}/Size` for \
                     `test/Opt` exceeds"
                )),
                "{message}"
            );
        });
    }
    legs.finish();
}
