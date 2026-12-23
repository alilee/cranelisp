//! Rows OT1–OT7 of `design/typecheck/traits.md` §3.7: one target for a trait
//! and type constructor, for now. A second is refused, and the first is kept.

use crate::checker::{CheckState, TestFixture};
use crate::program::dispatch_test_support::*;
use crate::program::test_support::{seed_glob_import, tc_with_prims};
use cranelisp_types::{
    FQTraitName, FQTypeName, ModuleFullPath, ReferenceScope, Span, Symbol, SymbolTable, TopLevel,
    TraitName, TypeExpr, TypeName, TypeRef, WrittenTraitImpl,
};

const TYPES: &str = "(deftype (Box a) (Bx [:a v]))\n(deftype (P a b) (Pr [:a l :b r]))\n\
     (deftype (Opt a) Nn (Sm [:a v]))\n\
     (deftrait G (gg [self] primitives/Int))\n\
     (deftrait V (vv [self] primitives/Int))\n(impl V primitives/Int (defn vv [x] 1))\n";

/// The text of a refusal of `new` while `kept` is implemented; `tail` ends it.
fn another(trait_name: &str, kept: &str, place: &str, new: &str, on: &str, tail: &str) -> String {
    format!(
        "only one implementation per trait and type constructor is supported for now: trait \
         `{trait_name}` is already implemented for `{kept}`{place}, and `{new}` is another target \
         on `{on}`. {tail}"
    )
}

fn module(path: &str) -> ModuleFullPath {
    ModuleFullPath::from(path)
}

fn record(tc: &TestFixture, writer: &str, trait_name: &str, ty: &str) -> Option<WrittenTraitImpl> {
    let (home, name) = trait_name.split_once('/').expect("qualified");
    let (ty_home, ty) = ty.split_once('/').expect("qualified");
    tc.modules
        .get(&module(writer))
        .expect("the writer")
        .written_trait_impl(
            &FQTypeName::new(module(ty_home), TypeName::from(ty)),
            &FQTraitName::new(module(home), TraitName::from(name)),
        )
        .cloned()
}

/// All of `test` but what a check only reads: its bindings, shells included,
/// and its records.
fn published(tc: &TestFixture) -> (Vec<String>, Vec<WrittenTraitImpl>) {
    let table = tc.modules.get(&module("test")).expect("test");
    let mut names: Vec<String> = table
        .all_symbols()
        .map(|(name, binding)| {
            let declaration = format!("{:?}", binding.declaration);
            format!("{name}: {declaration}")
        })
        .collect();
    names.sort();
    (names, table.written_trait_impls.clone())
}

/// The target argument `(primitives/Vec b)`, which the reader of an `impl`
/// form does not accept: [`check`] puts it where this name is written.
const VEC: &str = "VecOfB";

/// Check `source` as the next cluster of `test`, with no staging table.
fn check(tc: &mut TestFixture, source: &str) -> Result<(), (String, Span)> {
    let mut forms =
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
            .expect("build");
    for form in &mut forms {
        if let TopLevel::TraitImpl(impl_) = form
            && let TypeExpr::Applied(_, args) = &mut impl_.target
        {
            for arg in args {
                if matches!(arg, TypeExpr::Named(name) if name.name.as_ref() == VEC) {
                    let vec = TypeRef::new(
                        Some(module("primitives")),
                        TypeName::from("Vec"),
                        ReferenceScope::Enclosing,
                    );
                    *arg = TypeExpr::Applied(vec, vec![TypeExpr::TypeVar(Symbol::from("b"))]);
                }
            }
        }
    }
    tc.set_current_module(module("test"));
    tc.state = CheckState::new(module("test"));
    tc.check_program_self(&forms)
        .map(|_| ())
        .map_err(|error| (error.message().to_string(), error.span()))
}

/// One implementation as written: its target, the body of its method, and the
/// target as a message shows it, alone.
type Form = (&'static str, &'static str, &'static str);

/// `first` then `second`, implementations of `method` of `trait_name` on `on`,
/// in one cluster and in two: each refused with this text, the first as it was.
fn assert_second_refused(
    legs: &mut Legs,
    label: &str,
    decls: &str,
    (trait_name, method, params): (&str, &str, &str),
    on: &str,
    (first, second): (Form, Form),
    shown: (&str, &str),
) {
    let form = |(target, body, _): Form| {
        format!("(impl {trait_name} {target} (defn {method} [{params}] {body}))")
    };
    let (one, two) = (form(first), form(second));
    let text = |tail: &str| {
        another(
            &format!("test/{trait_name}"),
            shown.0,
            "",
            shown.1,
            on,
            tail,
        )
    };
    legs.run(format!("{label}, one cluster"), || {
        let world = format!("{TYPES}{decls}");
        let source = format!("{one}\n{two}");
        let mut tc = accepted(&world);
        let (message, span) = check(&mut tc, &source).expect_err("refused");
        assert_eq!(message, text(&format!("The other is at 0..{}", one.len())),);
        assert_eq!(span.start as usize, one.len() + 1, "at the second `impl`");
        assert_eq!(record(&tc, "test", &format!("test/{trait_name}"), on), None);
    });
    for staged in [true, false] {
        if staged && two.contains(VEC) {
            continue;
        }
        legs.run(format!("{label}, two clusters, staging {staged}"), || {
            let mut tc = accepted(&format!("{TYPES}{decls}"));
            check(&mut tc, &one).unwrap_or_else(|(message, _)| panic!("{message}"));
            let before = published(&tc);
            let (message, start) = if staged {
                let (message, span) = staged_turn_in(&tc, "test", &two).expect_err("refused");
                (message, span.start)
            } else {
                let (message, span) = check(&mut tc, &two).expect_err("refused");
                (message, span.start)
            };
            assert_eq!(
                message,
                text(&format!("The implementation for `{}` is kept", shown.0))
            );
            assert_eq!(start, 0, "at the `impl`");
            assert_eq!(published(&tc), before, "the first is unchanged");
        });
    }
}

const G: (&str, &str, &str) = ("G", "gg", "x");
const BOX_A: Form = ("(Box a)", "1", "(test/Box a)");
const BOX_INT: Form = ("(Box primitives/Int)", "2", "(test/Box primitives/Int)");

// spec: spec/07-traits.md §7.4.3 — OT1: another target on one constructor is
// refused, in either order, and the first keeps its shell, record and method.
#[test]
fn ot1_another_target_is_refused_and_the_first_is_kept() {
    let mut legs = Legs::default();
    let string: Form = (
        "(Box primitives/String)",
        "3",
        "(test/Box primitives/String)",
    );
    let vec: Form = ("(Box VecOfB)", "4", "(test/Box (primitives/Vec a))");
    for (label, first, second, shown) in [
        ("a, Int", BOX_A, BOX_INT, (BOX_A.2, BOX_INT.2)),
        ("Int, a", BOX_INT, BOX_A, (BOX_INT.2, BOX_A.2)),
        ("Int, String", BOX_INT, string, (BOX_INT.2, string.2)),
        ("String, Int", string, BOX_INT, (string.2, BOX_INT.2)),
        (
            "a, Vec",
            BOX_A,
            vec,
            (BOX_A.2, "(test/Box (primitives/Vec b))"),
        ),
        ("Vec, a", vec, BOX_A, (vec.2, "(test/Box b)")),
    ] {
        assert_second_refused(&mut legs, label, "", G, "test/Box", (first, second), shown);
    }
    legs.finish();
}

// spec: spec/05-definitions.md §5.4.5; repl/spec/18-redefinition.md §18.7 —
// OT2: a variable's name and a bound are no part of which target it is.
#[test]
fn ot2_one_target_is_a_duplicate_or_a_replacement() {
    let first = "(impl G (Box a) (defn gg [x] 1))";
    let mut legs = Legs::default();
    for (target, later) in [
        ("(Box q)", Ok(())),
        (
            "(Box :V a)",
            Err("but the implementation this one replaces has"),
        ),
    ] {
        let again = format!("(impl G {target} (defn gg [x] 2))");
        legs.run(format!("{target}, one cluster"), || {
            let (message, _) = refusal(&format!("{TYPES}{first}\n{again}"));
            assert!(
                message.starts_with("duplicate implementation of trait `test/G`"),
                "{message}"
            );
        });
        legs.run(format!("{target}, two clusters"), || {
            let tc = accepted(&format!("{TYPES}{first}"));
            match (staged_turn_in(&tc, "test", &again), later) {
                (Ok(_), Ok(())) => {}
                (Err((message, _)), Err(text)) => assert!(message.contains(text), "{message}"),
                (Ok(_), Err(text)) => panic!("accepted, not {text}"),
                (Err((message, _)), Ok(())) => panic!("{message}"),
            }
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.4.3 — OT3: the variables correspond one to one.
#[test]
fn ot3_targets_are_one_under_a_one_to_one_renaming() {
    let mut legs = Legs::default();
    let same: Form = ("(P a a)", "1", "(test/P a a)");
    let two: Form = ("(P a b)", "2", "(test/P a b)");
    for (label, first, second, shown) in [
        ("a a, a b", same, two, (same.2, "(test/P b c)")),
        ("a b, a a", two, same, (two.2, "(test/P c c)")),
    ] {
        assert_second_refused(&mut legs, label, "", G, "test/P", (first, second), shown);
    }
    let first = "(impl G (P a b) (defn gg [x] 1))";
    let swapped = "(impl G (P b a) (defn gg [x] 2))";
    legs.run("a b, b a, one cluster", || {
        let (message, _) = refusal(&format!("{TYPES}{first}\n{swapped}"));
        assert!(message.starts_with("duplicate implementation"), "{message}");
    });
    legs.run("a b, b a, two clusters", || {
        let tc = accepted(&format!("{TYPES}{first}"));
        staged_turn_in(&tc, "test", swapped).unwrap_or_else(|(message, _)| panic!("{message}"));
    });
    legs.finish();
}

/// `lib` with [`TYPES`] and `forms`, and an empty `test`.
fn library(forms: &str) -> TestFixture {
    let mut tc = tc_with_prims();
    tc.set_current_module(module("lib"));
    seed_glob_import(&mut tc, &module("primitives"));
    turn_in(&mut tc, "lib", &format!("{TYPES}{forms}")).expect("the library");
    tc.set_current_module(module("test"));
    tc
}

// spec: spec/07-traits.md §7.3, §7.4.3 — OT4: the first implementation in
// another module, which the refusal names; one target from another module is
// the coherence refusal.
#[test]
fn ot4_the_first_in_another_module() {
    let mut legs = Legs::default();
    for (label, kept, new) in [
        ("a, Int", BOX_A.0, BOX_INT.0),
        ("Int, a", BOX_INT.0, BOX_A.0),
    ] {
        legs.run(label, || {
            let mut tc = library(&format!("(impl G {kept} (defn gg [x] 1))"));
            let before = record(&tc, "lib", "lib/G", "lib/Box");
            let source = format!(
                "(impl lib/G {} (defn gg [x] 2))",
                new.replace("Box", "lib/Box")
            );
            for staged in [true, false] {
                let message = if staged {
                    staged_turn_in(&tc, "test", &source).expect_err("refused").0
                } else {
                    turn(&mut tc, &source).expect_err("refused")
                };
                let kept = kept.replace("Box", "lib/Box");
                assert_eq!(
                    message,
                    another(
                        "lib/G",
                        &kept,
                        " in module `lib`",
                        &new.replace("Box", "lib/Box"),
                        "lib/Box",
                        &format!("The implementation for `{kept}` is kept"),
                    )
                );
            }
            assert_eq!(record(&tc, "lib", "lib/G", "lib/Box"), before);
            assert_eq!(record(&tc, "test", "lib/G", "lib/Box"), None);
        });
    }
    legs.run("one target", || {
        let tc = library("(impl G (Box a) (defn gg [x] 1))");
        let (message, _) = staged_turn_in(&tc, "test", "(impl lib/G (lib/Box q) (defn gg [x] 2))")
            .expect_err("refused");
        assert!(
            !message.contains("another target") && message.contains("`lib` and `test`"),
            "{message}"
        );
    });
    legs.finish();
}

// spec: spec/07-traits.md §7.4.3, §7.3.6 — OT5: the target is read where the
// trait's method has the implementing type: in its result alone, inside
// another type, after another parameter, or beside an impl-fixed variable.
#[test]
fn ot5_the_target_is_read_where_the_method_has_it() {
    let mut legs = Legs::default();
    for (label, decl, method, (poly, exact)) in [
        (
            "only in the result",
            "(deftrait M (mk [:primitives/Int n] (Opt self)))\n",
            ("M", "mk", "n"),
            ("Nn", "Nn"),
        ),
        (
            "after another parameter",
            "(deftrait L (ll [:(Box primitives/Bool) n self] primitives/Int))\n",
            ("L", "ll", "n x"),
            ("1", "2"),
        ),
        (
            "an impl-fixed trait",
            "(deftrait (C [e]) (cc [self :e y] primitives/Int))\n",
            ("C", "cc", "x :primitives/Int y"),
            ("1", "2"),
        ),
    ] {
        let (poly, exact) = ((BOX_A.0, poly, BOX_A.2), (BOX_INT.0, exact, BOX_INT.2));
        for (order, first, second) in [("a, Int", poly, exact), ("Int, a", exact, poly)] {
            assert_second_refused(
                &mut legs,
                &format!("{label}, {order}"),
                decl,
                method,
                "test/Box",
                (first, second),
                (first.2, second.2),
            );
        }
    }
    legs.finish();
}

// spec: repl/spec/14-file-watching.md §14.4 — OT6: after a reload emptied the
// writer's table there is no prior target, so another is a first one.
#[test]
fn ot6_an_emptied_writer_holds_no_target() {
    let mut tc = library("");
    turn(&mut tc, "(impl lib/G (lib/Box a) (defn gg [x] 1))").expect("the first");
    tc.modules
        .insert(module("test"), SymbolTable::new_with_params(module("test")));
    let again = "(impl lib/G (lib/Box primitives/Int) (defn gg [x] 2))";
    staged_turn_in(&tc, "test", again).unwrap_or_else(|(message, _)| panic!("{message}"));
    turn(&mut tc, again).expect("another target");
    assert!(record(&tc, "test", "lib/G", "lib/Box").is_some());
}

// spec: spec/07-traits.md §7.4.3; spec/03-types.md §3.3 — OT7: a use at a type
// the one target does not cover says that there is no implementation for it, and
// for what there is one. A receiver that can still be covered goes on.
#[test]
fn ot7_a_use_outside_the_target_names_both() {
    const E: &str = "(deftrait E (ee [self] primitives/Int))\n\
         (impl E (Box primitives/Int) (defn ee [x] 1))\n";
    let mut legs = Legs::default();
    for home in ["test", "lib"] {
        let checked = |source: &str| {
            if home == "test" {
                return turn(&mut tc_with_prims(), &format!("{TYPES}{E}{source}"));
            }
            let mut tc = library(E);
            seed_glob_import(&mut tc, &module("lib"));
            turn(&mut tc, source)
        };
        for (label, source) in [
            ("a call", "(defn u [] (ee (Bx true)))"),
            ("a value", "(defn u [] (let [f ee] (f (Bx true))))"),
            (
                "a value, passed",
                "(defn ap [f x] (f x))\n(defn u [] (ap ee (Bx true)))",
            ),
            (
                "a branch never taken",
                "(defn u [] (if false (ee (Bx true)) 1))",
            ),
            (
                "under a bound",
                "(defn g [:E x] (ee x))\n(defn u [] (g (Bx true)))",
            ),
        ] {
            legs.run(format!("{home}, {label}"), || {
                assert_eq!(
                    checked(source).expect_err("refused"),
                    format!(
                        "no impl of trait `{home}/E` for type `({home}/Box primitives/Bool)`: it \
                         is implemented for `({home}/Box primitives/Int)`"
                    )
                );
            });
        }
        for (label, source) in [
            (
                "a variable fixed later",
                "(defn u [x] (let [r (ee (Bx x))] (let [k (primitives/add-i64 x 1)] r)))",
            ),
            ("covered", "(defn u [] (ee (Bx 3)))"),
        ] {
            legs.run(format!("{home}, {label}"), || {
                checked(source).unwrap_or_else(|message| panic!("{message}"));
            });
        }
    }
    legs.finish();
}
