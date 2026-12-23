//! Rows TD1 to TD8 (`design/typecheck/traits.md` §2, "A default keeps its
//! inferred type"): a re-entered `deftrait` is refused when the declarations
//! show that a default's type changes. Each edit is one cluster with a staging
//! table over the published first declaration, as a REPL turn is checked.

use cranelisp_types::{Binding, Decl};

use crate::checker::TestFixture;
use crate::program::dispatch_test_support::{Legs, staged_turn_in, turn_in};
use crate::program::test_support::tc_with_prims;

/// The definitions every row's trait may use.
const WORLD: &str = "(deftype (Y a) (Yep [:a v]))\n\
     (deftrait Sz (size [self] primitives/Int))\n\
     (impl Sz primitives/Int (defn size [x] 1))\n\
     (defn pa ([x] 1) ([x y] 2))\n\
     (defn pj ([:primitives/Int x] 7) ([:primitives/Bool x] 8))\n\
     (defn pk ([:primitives/Int x] 5) ([:primitives/Bool x] \"b\"))\n";

fn trait_with(body: &str) -> String {
    format!("(deftrait Z \"the trait\" (yy [self] 7) (zz \"the method\" [self] {body}))")
}

/// How the trait is implemented when it is entered again.
#[derive(Clone, Copy, Debug)]
enum Implementation {
    None,
    Inherits,
    Overrides,
}

impl Implementation {
    fn source(self, old: &str) -> String {
        match self {
            Implementation::None => String::new(),
            Implementation::Inherits => "(impl Z primitives/Int)".to_string(),
            Implementation::Overrides => format!(
                "(impl Z primitives/Int (defn zz [x] {}))",
                old.replace("self", "x")
            ),
        }
    }
}

/// The world and the first trait, published; then `edit` checked as one
/// cluster with a staging table.
fn reenter(first: &str, edit: &str) -> (TestFixture, Result<(), (String, cranelisp_types::Span)>) {
    let mut tc = tc_with_prims();
    turn_in(&mut tc, "test", first).unwrap_or_else(|message| panic!("{first}: {message}"));
    let outcome = staged_turn_in(&tc, "test", edit).map(|_| ());
    (tc, outcome)
}

fn live_trait(tc: &TestFixture) -> String {
    let table = tc.symbol_table();
    let record = match table.get("Z").map(|binding| &binding.declaration) {
        Some(Decl::Trait(record)) => format!("{record:?}"),
        other => panic!("Z is a trait: {other:?}"),
    };
    let method = table
        .get("Z.zz")
        .and_then(Binding::trait_method)
        .map(|record| format!("{:?}", record.docstring))
        .expect("Z.zz is a method record");
    format!("{record}\n{method}")
}

/// The words of §2's refusal for the default `zz`.
const CHANGED: &str = "trait `Z` already defined: its default `zz` has the type `";

#[derive(Clone, Copy, Debug)]
enum Verdict {
    Accepted,
    /// Refused by §2's comparison.
    Changed,
    /// Refused by the rule that the trait determines the result, naming the
    /// family.
    Undetermined(&'static str),
}

/// One edit of `zz`'s default from `old` to `new`, with every kind of
/// implementation.
fn edit(legs: &mut Legs, old: &str, new: &str, verdict: Verdict, kinds: &[Implementation]) {
    for implementation in kinds {
        let label = format!("{old} -> {new} {implementation:?}");
        legs.run(label.clone(), || {
            let first = format!("{WORLD}{}\n{}", trait_with(old), implementation.source(old));
            let (tc, outcome) = reenter(&first, &trait_with(new));
            let before = {
                let (fresh, _) = reenter(&first, "(defn unrelated [] 0)");
                live_trait(&fresh)
            };
            match (verdict, outcome) {
                (Verdict::Accepted, Ok(())) => {}
                (Verdict::Accepted, Err((message, _))) => panic!("refused: {message}"),
                (_, Ok(())) => panic!("accepted"),
                (Verdict::Changed, Err((message, _))) => {
                    assert!(message.starts_with(CHANGED), "{message}");
                    assert!(
                        message.ends_with(
                            ". Keep that type, use a new trait and method name, or edit the \
                             trait and its callers in the source file"
                        ),
                        "{message}"
                    );
                }
                (Verdict::Undetermined(family), Err((message, _))) => {
                    assert!(
                        message.contains(&format!("its default `zz` calls `{family}`")),
                        "{message}"
                    );
                }
            }
            // The live trait, methods and documentation are the first ones.
            assert_eq!(live_trait(&tc), before);
        });
    }
}

const EVERY: &[Implementation] = &[
    Implementation::None,
    Implementation::Inherits,
    Implementation::Overrides,
];

// spec: repl/spec/18-redefinition.md §18.6; spec/07-traits.md §7.1.5 —
// traits §2, row TD1: each row of the verdict table, both directions where
// refused, with no implementation, an inheriting one and an overriding one.
#[test]
fn td1_a_reentered_default_keeps_its_type() {
    use Verdict::*;
    let mut legs = Legs::default();
    let none_or_override = &[Implementation::None, Implementation::Overrides];
    for (old, new, verdict, kinds) in [
        ("7", "40", Accepted, EVERY),
        ("7", "(let [k 1] k)", Accepted, EVERY),
        ("7", "\"abc\"", Changed, EVERY),
        ("\"abc\"", "7", Changed, EVERY),
        ("(let [k 1] self)", "7", Changed, EVERY),
        ("7", "(let [k 1] self)", Changed, EVERY),
        (
            "(let [k 1] self)",
            "(primitives/add-i64 self 1)",
            Changed,
            EVERY,
        ),
        (
            "(primitives/add-i64 self 1)",
            "(let [k 1] self)",
            Changed,
            EVERY,
        ),
        (
            "(let [k 1] self)",
            "(let [k (primitives/add-i64 self 1)] self)",
            Accepted,
            EVERY,
        ),
        ("(primitives/add-i64 self 1)", "7", Accepted, EVERY),
        // No type inherits both bodies; an inheritor is §3.10's.
        (
            "(primitives/add-i64 self 1)",
            "(primitives/str-len self)",
            Accepted,
            none_or_override,
        ),
        ("(Yep self)", "(Yep 7)", Changed, EVERY),
        ("(Yep 7)", "(Yep self)", Changed, EVERY),
        ("7", "(size self)", Accepted, EVERY),
        ("(yy self)", "7", Accepted, EVERY),
        ("(yy self)", "\"abc\"", Changed, EVERY),
        ("\"abc\"", "(yy self)", Changed, EVERY),
        ("(pa self)", "7", Accepted, EVERY),
        ("(pa self)", "\"abc\"", Changed, EVERY),
        ("\"abc\"", "(pa self)", Changed, EVERY),
        ("7", "(pj self)", Undetermined("pj"), EVERY),
    ] {
        edit(&mut legs, old, new, verdict, kinds);
    }
    legs.finish();
}

// spec: repl/spec/18-redefinition.md §18.6 — traits §2, row TD1: the
// message, whole, with each type printed by its own call.
#[test]
fn td1_the_message_names_both_types() {
    let (_, outcome) = reenter(
        &format!("{WORLD}{}", trait_with("7")),
        &trait_with("\"abc\""),
    );
    let (message, _) = outcome.expect_err("refused");
    assert_eq!(
        message,
        "trait `Z` already defined: its default `zz` has the type `(Fn [a] primitives/Int)`, \
         and this one has `(Fn [a] primitives/String)`. Keep that type, use a new trait and \
         method name, or edit the trait and its callers in the source file"
    );
}

// spec: repl/spec/18-redefinition.md §18.6 — traits §2, row TD1: the place
// is the new default's body.
#[test]
fn td1_the_refusal_is_at_the_new_body() {
    let edit = trait_with("\"abc\"");
    let (_, outcome) = reenter(&format!("{WORLD}{}", trait_with("7")), &edit);
    let (_, span) = outcome.expect_err("refused");
    assert_eq!(&edit[span.start as usize..span.end as usize], "\"abc\"");
}

const LOOKUP: &str = "(deftrait (Lk [a]) (el [self] a) (zz [self] BODY))";

// spec: repl/spec/18-redefinition.md §18.6; spec/07-traits.md §7.3.6 —
// traits §2, row TD2: an impl-fixed trait's default whose result is the
// binder keeps it.
#[test]
fn td2_an_impl_fixed_default_keeps_the_binder() {
    let first = LOOKUP.replace("BODY", "(el self)");
    let (_, refused) = reenter(&first, &LOOKUP.replace("BODY", "7"));
    let (message, _) = refused.expect_err("7 is refused");
    assert!(
        message.starts_with("trait `Lk` already defined: its default `zz` has the type `"),
        "{message}"
    );
    let (_, accepted) = reenter(&first, &LOOKUP.replace("BODY", "(let [k 1] (el self))"));
    accepted.unwrap_or_else(|(message, _)| panic!("refused: {message}"));
}

// spec: spec/07-traits.md §7.1.5 — traits §2, row TD3: a default replaced
// by one the trait does not determine is refused by that rule.
#[test]
fn td3_an_undetermined_replacement_is_refused_by_its_own_rule() {
    let (_, outcome) = reenter(
        &format!("{WORLD}{}", trait_with("7")),
        &trait_with("(pk self)"),
    );
    let (message, _) = outcome.expect_err("refused");
    assert!(
        message.starts_with("trait `Z`: its default `zz` calls `pk`, whose clause"),
        "{message}"
    );
}

// spec: repl/spec/18-redefinition.md §18.6 — traits §2, row TD4: a helper
// changed in an earlier turn counts on both sides; one defined in the
// cluster, before or after the trait, plain or overloaded, refuses the edit
// when it changes the result, and its twin is accepted.
#[test]
fn td4_helpers_are_read_on_both_sides() {
    let mut legs = Legs::default();
    legs.run("an earlier turn", || {
        let mut tc = tc_with_prims();
        let first = "(defn h [x] 7)\n(deftrait Z (zz [self] (h self)))";
        turn_in(&mut tc, "test", first).expect("first");
        turn_in(&mut tc, "test", "(defn h [x] \"abc\")").expect("the helper changes");
        staged_turn_in(&tc, "test", "(deftrait Z (zz [self] (h self)))")
            .unwrap_or_else(|(message, _)| panic!("refused: {message}"));
    });
    for (helper, changes) in [
        ("(defn h [x] \"abc\")", true),
        ("(defn h [x] 8)", false),
        ("(defn h ([x] \"abc\") ([x y] 1))", true),
        ("(defn h ([x] 8) ([x y] \"s\"))", false),
    ] {
        for before in [true, false] {
            legs.run(format!("{helper} before={before}"), || {
                let trait_ = "(deftrait Z (zz [self] (h self)))";
                let edit = if before {
                    format!("{helper}\n{trait_}")
                } else {
                    format!("{trait_}\n{helper}")
                };
                let (_, outcome) = reenter("(deftrait Z (zz [self] 7))", &edit);
                match (outcome, changes) {
                    (Err((message, _)), true) => {
                        assert!(message.starts_with(CHANGED), "{message}")
                    }
                    (Ok(()), false) => {}
                    (Ok(()), true) => panic!("accepted"),
                    (Err((message, _)), false) => panic!("refused: {message}"),
                }
            });
        }
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5 — traits §2, row TD5: an ill-typed new
// body is refused with its own error.
#[test]
fn td5_an_ill_typed_new_body_is_refused_with_its_error() {
    let (_, outcome) = reenter(
        &format!("{WORLD}{}", trait_with("7")),
        &trait_with("(primitives/add-i64 \"a\" 1)"),
    );
    let (message, _) = outcome.expect_err("refused");
    assert!(!message.contains("already defined"), "{message}");
    assert!(
        message.contains("String") && message.contains("Int"),
        "{message}"
    );
}

// spec: repl/spec/18-redefinition.md §18.6 — traits §2, row TD6: of two
// changed defaults the first is named; a written result is a change of the
// written interface, as today.
#[test]
fn td6_the_first_changed_default_is_named() {
    let first = "(deftrait Z (yy [self] 7) (zz [self] 7))";
    let (_, outcome) = reenter(first, "(deftrait Z (yy [self] \"a\") (zz [self] \"b\"))");
    let (message, _) = outcome.expect_err("refused");
    assert!(
        message.starts_with("trait `Z` already defined: its default `yy` has the type `"),
        "{message}"
    );
    let (_, outcome) = reenter(
        first,
        "(deftrait Z (yy [self] 7) (zz [self] :primitives/Int 7))",
    );
    let (message, _) = outcome.expect_err("refused");
    assert!(
        message.contains("already defined") && !message.contains("its default"),
        "{message}"
    );
}

/// What a check leaves: the names staged, the warnings and the display, with
/// its variables numbered by first appearance.
fn outcome_of(tc: &TestFixture, source: &str) -> String {
    let module = cranelisp_types::ModuleFullPath::from("test");
    let entries = cranelisp_frontend::parse(source)
        .expect("parse")
        .iter()
        .flat_map(|sexp| cranelisp_frontend::build_form(sexp).expect("build"))
        .collect();
    let mut staging = cranelisp_types::SymbolTable::new_with_params(module.clone());
    let result = crate::check_forms(
        entries,
        &mut crate::SymbolTableAccess::cluster(&tc.modules, &mut staging, module),
        &tc.modules,
        &tc.module_aliases,
        &tc.prelude_fallback,
    )
    .expect("accepted");
    crate::checker::test_support::publish_held_impl_shells(&mut staging);
    let mut names: Vec<String> = staging
        .all_symbols()
        .map(|(name, _)| name.to_string())
        .collect();
    names.sort();
    format!(
        "{names:?}\n{:?}\n{:?}\n{:?}",
        result.warnings, result.display, result.unresolved_dispatch
    )
}

// spec: repl/spec/18-redefinition.md §18.6 — traits §2, row TD8: after an
// accepted comparison the cluster's result, warnings, published callees and
// instances equal those of the same cluster as a first declaration.
#[test]
fn td8_an_accepted_comparison_leaves_nothing_in_the_cluster() {
    let cluster = "(deftrait Z (zz [self] (let [k (pa self)] 40)))\n\
                   (impl Z primitives/Int)\n\
                   (defn u [] (primitives/add-i64 (zz 3) (pa 1 2)))";
    let mut again = tc_with_prims();
    turn_in(
        &mut again,
        "test",
        &format!("{WORLD}(deftrait Z (zz [self] (let [k (pa self)] 7)))"),
    )
    .expect("first");
    let mut first = tc_with_prims();
    turn_in(&mut first, "test", WORLD).expect("world");
    assert_eq!(outcome_of(&again, cluster), outcome_of(&first, cluster));
}
