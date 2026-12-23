//! Rows TI1 to TI11 (`design/typecheck/traits.md` §3.10): a trait entered
//! again is refused when a live implementation could not inherit its new
//! default. The trait and its implementations are published turn by turn;
//! each edit is one cluster with a staging table over them, as a REPL turn is
//! checked.

use cranelisp_types::{Binding, Decl, ModuleFullPath};

use crate::checker::TestFixture;
use crate::program::dispatch_test_support::{Legs, staged_turn_in, turn_in};
use crate::program::test_support::{seed_glob_import, tc_with_prims};

/// Each `(module, source)` published in turn; a module other than `test`
/// imports every public name of `test`.
fn published(turns: &[(&str, &str)]) -> TestFixture {
    let mut tc = tc_with_prims();
    for (module, source) in turns {
        if *module != "test" {
            tc.set_current_module(ModuleFullPath::from(*module));
            seed_glob_import(&mut tc, &ModuleFullPath::from("test"));
        }
        turn_in(&mut tc, module, source).unwrap_or_else(|message| panic!("{source}: {message}"));
    }
    tc
}

fn edit(tc: &TestFixture, source: &str) -> Result<(), String> {
    staged_turn_in(tc, "test", source)
        .map(|_| ())
        .map_err(|(message, _)| message)
}

/// The words of §3.10's refusal, up to its reason.
fn refusal(target: &str, place: &str, method: &str) -> String {
    format!(
        "trait `R` cannot take this default: the implementation for `{target}`{place} inherits \
         `{method}` and could not inherit this one: "
    )
}

const ENDING: &str = ". The trait and its implementations are unchanged. Write `present` in \
                      that implementation first, or keep a default that it can inherit";

/// Every live table, as text: what a refused or accepted edit must not
/// change.
fn live_tables(tc: &TestFixture) -> String {
    let mut modules: Vec<String> = tc
        .modules
        .iter()
        .map(|table| {
            let mut names: Vec<String> = table
                .all_symbols()
                .map(|(name, binding)| format!("{name}: {binding:?}"))
                .collect();
            names.sort();
            format!("{}\n{}", table.key(), names.join("\n"))
        })
        .collect();
    modules.sort();
    modules.join("\n\n")
}

fn assert_refused(tc: &TestFixture, change: &str, target: &str, place: &str, reason: &str) {
    let before = live_tables(tc);
    let message = edit(tc, change).expect_err("refused");
    assert!(
        message.starts_with(&refusal(target, place, "present")),
        "{message}"
    );
    assert!(message.contains(reason), "{reason}: {message}");
    assert!(message.ends_with(ENDING), "{message}");
    assert_eq!(live_tables(tc), before, "the live tables are unchanged");
}

fn trait_r(body: &str) -> String {
    format!("(deftrait R \"the trait\" (present \"the method\" [self] {body}))")
}

const AMB: &str = "(defn amb [] [])";
const BOX: &str = "(deftype (Box a) (Bx [:a v]))";
const GROWING: &str = "(deftrait G (gg [self] primitives/Int))\n\
     (impl G (Box t) (defn gg [x] (gg (Bx x))))";
const SH: &str = "(deftrait Sh (sh [self] primitives/String))";

// spec: repl/spec/18-redefinition.md §18.6 — traits §3.10, row TI1: the
// first four programs of the fault table, each refused naming the target and
// the method; the live trait, its documentation, method and record
// unchanged.
#[test]
fn ti1_a_default_an_inheritor_could_not_take_is_refused() {
    let mut legs = Legs::default();
    legs.run("a target", || {
        let tc = published(&[(
            "test",
            &format!("{}\n(impl R primitives/Bool)", trait_r("7")),
        )]);
        assert_refused(
            &tc,
            &trait_r("(primitives/add-i64 self 1)"),
            "primitives/Bool",
            "",
            "Bool",
        );
    });
    legs.run("a target in another module", || {
        let tc = published(&[("test", &trait_r("7")), ("m", "(impl R primitives/Bool)")]);
        assert_refused(
            &tc,
            &trait_r("(primitives/add-i64 self 1)"),
            "primitives/Bool",
            " in module `m`",
            "Bool",
        );
    });
    legs.run("a bound", || {
        let tc = published(&[(
            "test",
            &format!("{SH}\n{}\n(impl R primitives/Bool)", trait_r("\"opaque\"")),
        )]);
        assert_refused(&tc, &trait_r("(sh self)"), "primitives/Bool", "", "Sh");
    });
    legs.run("an ambiguous body", || {
        let tc = published(&[(
            "test",
            &format!("{AMB}\n{}\n(impl R primitives/Int)", trait_r("7")),
        )]);
        assert_refused(
            &tc,
            &trait_r("(let [k (amb)] 7)"),
            "primitives/Int",
            "",
            "ambiguous",
        );
    });
    legs.run("instances that do not end", || {
        let tc = published(&[(
            "test",
            &format!(
                "{BOX}\n{GROWING}\n{}\n(impl R primitives/Int)",
                trait_r("7")
            ),
        )]);
        assert_refused(&tc, &trait_r("(gg (Bx self))"), "primitives/Int", "", "");
    });
    legs.finish();
}

const SH_BOX: &str = "(impl Sh primitives/Bool (defn sh [x] \"b\"))\n\
     (impl Sh (Box :Sh t) (defn sh [x] (match x [(Bx v) (sh v)])))";

// spec: repl/spec/18-redefinition.md §18.6, §18.7 — traits §3.10, row TI2:
// a default that adds a bound the inheritor's target does not guarantee is
// refused with both types and the bound, with and without a caller; a
// target that already guarantees it is accepted.
#[test]
fn ti2_a_new_bound_on_a_generic_inheritor_is_refused() {
    let mut legs = Legs::default();
    for caller in ["", "(defn caller [] (present (Bx 3)))"] {
        legs.run(format!("caller={caller}"), || {
            let tc = published(&[(
                "test",
                &format!(
                    "{BOX}\n{SH}\n{SH_BOX}\n{}\n(impl R (Box t))\n{caller}",
                    trait_r("\"o\"")
                ),
            )]);
            let message = edit(&tc, &trait_r("(sh self)")).expect_err("refused");
            assert!(
                message.starts_with(&refusal("test/Box", "", "present")),
                "{message}"
            );
            assert!(
                message.contains("its type would be `(Fn [(test/Box a)] primitives/String)` with `a` bounded by `test/Sh`, and it has `(Fn [(test/Box a)] primitives/String)` with no bounds"),
                "{message}"
            );
        });
    }
    legs.run("the twin", || {
        let tc = published(&[(
            "test",
            &format!(
                "{BOX}\n{SH}\n{SH_BOX}\n{}\n(impl R (Box :Sh t))",
                trait_r("\"o\"")
            ),
        )]);
        edit(&tc, &trait_r("(sh self)")).unwrap_or_else(|message| panic!("refused: {message}"));
    });
    legs.finish();
}

// spec: repl/spec/18-redefinition.md §18.6 — traits §3.10, row TI3: an
// inheritor in another module is named with it; a default that calls a
// private helper of the trait's home is accepted for it.
#[test]
fn ti3_an_inheritor_in_another_module() {
    let tc = published(&[("test", &trait_r("7")), ("m", "(impl R primitives/Int)")]);
    let message = edit(&tc, &trait_r("\"abc\"")).expect_err("refused by §2 first");
    assert!(message.contains("already defined"), "{message}");
    let tc = published(&[
        ("test", &format!("(defn- helper [x] 9)\n{}", trait_r("7"))),
        ("m", "(impl R primitives/Int)"),
    ]);
    edit(&tc, &trait_r("(helper self)")).unwrap_or_else(|message| panic!("refused: {message}"));
}

// spec: repl/spec/18-redefinition.md §18.6 — traits §3.10, row TI4: every
// inheritor can take the body; the method is overridden; there is no
// implementation: each accepted.
#[test]
fn ti4_an_edit_every_inheritor_can_take_is_accepted() {
    let mut legs = Legs::default();
    for (setup, change) in [
        (
            "(impl R primitives/Int)\n(impl R primitives/Bool)",
            "(let [k (primitives/add-i64 1 1)] 7)",
        ),
        (
            "(impl R primitives/Bool (defn present [x] 9))",
            "(primitives/add-i64 self 1)",
        ),
        ("", "(primitives/add-i64 self 1)"),
    ] {
        legs.run(format!("{setup} {change}"), || {
            let tc = published(&[("test", &format!("{}\n{setup}", trait_r("7")))]);
            edit(&tc, &trait_r(change)).unwrap_or_else(|message| panic!("refused: {message}"));
        });
    }
    legs.finish();
}

// spec: repl/spec/18-redefinition.md §18.6 — traits §3.10, row TI5: of two
// defaults, one inherited and one overridden, an edit of the overridden one
// is accepted and of the inherited one refused.
#[test]
fn ti5_only_the_inherited_default_is_judged() {
    let first = "(deftrait R (present [self] 7) (other [self] 8))";
    let tc = published(&[(
        "test",
        &format!("{first}\n(impl R primitives/Bool (defn other [x] 9))"),
    )]);
    edit(
        &tc,
        "(deftrait R (present [self] 7) (other [self] (primitives/add-i64 self 1)))",
    )
    .unwrap_or_else(|message| panic!("the overridden one: {message}"));
    let message = edit(
        &tc,
        "(deftrait R (present [self] (primitives/add-i64 self 1)) (other [self] 8))",
    )
    .expect_err("the inherited one");
    assert!(
        message.starts_with(&refusal("primitives/Bool", "", "present")),
        "{message}"
    );
}

// spec: repl/spec/18-redefinition.md §18.6 — traits §3.10, row TI6: an
// implementation the cluster enters again is judged by that entry: an
// override added there is accepted; the bare `impl` again is refused with
// the `impl`'s own text.
#[test]
fn ti6_an_implementation_entered_again_is_judged_by_its_entry() {
    let tc = published(&[(
        "test",
        &format!("{}\n(impl R primitives/Bool)", trait_r("7")),
    )]);
    let change = trait_r("(primitives/add-i64 self 1)");
    edit(
        &tc,
        &format!("{change}\n(impl R primitives/Bool (defn present [x] 9))"),
    )
    .unwrap_or_else(|message| panic!("the override: {message}"));
    let message =
        edit(&tc, &format!("{change}\n(impl R primitives/Bool)")).expect_err("the bare impl");
    assert!(!message.starts_with("trait `R` cannot take"), "{message}");
}

// spec: repl/spec/18-redefinition.md §18.6 — traits §3.10, row TI7: a
// default that calls another family, each clause chosen by arity and
// returning `Int`: accepted where a clause takes the target, refused where
// none does.
#[test]
fn ti7_another_family_by_arity() {
    let families = "(defn pa ([x] 1) ([x y] 2))\n\
                    (defn pb ([:primitives/Int x] 1) ([x y] 2))";
    for (target, accepted) in [("primitives/Int", true), ("primitives/Bool", false)] {
        let tc = published(&[(
            "test",
            &format!("{families}\n{}\n(impl R {target})", trait_r("(pa self)")),
        )]);
        let outcome = edit(&tc, &trait_r("(pb self)"));
        match (outcome, accepted) {
            (Ok(()), true) => {}
            (Err(message), false) => assert!(
                message.starts_with(&refusal(target, "", "present")),
                "{message}"
            ),
            (outcome, _) => panic!("{target}: {outcome:?}"),
        }
    }
}

/// The names an accepted edit stages, its warnings and its display.
fn staged_names(tc: &TestFixture, source: &str) -> Vec<String> {
    let staging = staged_turn_in(tc, "test", source)
        .unwrap_or_else(|(message, _)| panic!("refused: {message}"));
    let mut names: Vec<String> = staging
        .all_symbols()
        .map(|(name, binding)| format!("{name}: {:?}", kind(binding)))
        .collect();
    names.sort();
    names
}

fn kind(binding: &Binding) -> &'static str {
    match &binding.declaration {
        Decl::Trait(_) => "trait",
        Decl::TraitMethod(_) => "method",
        Decl::ImplShell(_) => "shell",
        Decl::Callable(_) => "callable",
        _ => "other",
    }
}

// spec: repl/spec/18-redefinition.md §18.6 — traits §3.10, row TI8: after
// an accepted edit the staging table and the other modules' tables equal
// those of the same edit with no inheritor: the trial writes nothing.
#[test]
fn ti8_a_trial_writes_nothing() {
    let change = trait_r("(let [k (primitives/add-i64 1 1)] 7)");
    let inheriting = published(&[
        (
            "test",
            &format!("{}\n(impl R primitives/Int)", trait_r("7")),
        ),
        ("m", "(impl R primitives/Bool)"),
    ]);
    let alone = published(&[("test", &trait_r("7"))]);
    let before = live_tables(&inheriting);
    assert_eq!(
        staged_names(&inheriting, &change),
        staged_names(&alone, &change)
    );
    assert_eq!(live_tables(&inheriting), before);
}

// spec: repl/spec/18-redefinition.md §18.6; spec/07-traits.md §7.3.6 —
// traits §3.10, row TI9: an impl-fixed trait's default that needs the
// binding to be `Int`, with a live binding `String` inheriting: refused.
#[test]
fn ti9_an_inheritors_binding_is_read() {
    let sz = "(deftrait Sz (sz [self] primitives/Int))\n(impl Sz primitives/Int (defn sz [x] x))";
    let first = "(deftrait (Lk [a]) (el [self] a) (present [self] 0))";
    let change = "(deftrait (Lk [a]) (el [self] a) (present [self] (sz (el self))))";
    let tc = published(&[(
        "test",
        &format!("{sz}\n{first}\n(impl Lk primitives/Bool (defn el [x] \"s\"))"),
    )]);
    let message = edit(&tc, change).expect_err("refused");
    assert!(
        message.starts_with(
            "trait `Lk` cannot take this default: the implementation for `primitives/Bool` \
             inherits `present`"
        ),
        "{message}"
    );
    // The twin: a live binding `Int` inherits it.
    let tc = published(&[(
        "test",
        &format!("{sz}\n{first}\n(impl Lk primitives/Bool (defn el [x] 3))"),
    )]);
    edit(&tc, change).unwrap_or_else(|message| panic!("the twin: {message}"));
}

// spec: repl/spec/18-redefinition.md §18.6 — traits §3.10, row TI11: a
// default that uses a definition of its own cluster, before and after it in
// the text, is accepted for an inheritor that can take it.
#[test]
fn ti11_a_default_uses_its_own_cluster() {
    let tc = published(&[(
        "test",
        &format!("{}\n(impl R primitives/Int)", trait_r("7")),
    )]);
    for change in [
        format!("(defn h [x] 8)\n{}", trait_r("(h self)")),
        format!("{}\n(defn h [x] 8)", trait_r("(h self)")),
    ] {
        edit(&tc, &change).unwrap_or_else(|message| panic!("{change}: {message}"));
    }
}

/// The verdict of `change` over `R` with its default `old` and `setup` live.
fn tf1(setup: &str, old: &str, change: &str) -> Result<(), String> {
    let tc = published(&[("test", &format!("{}\n{setup}", trait_r(old)))]);
    edit(&tc, change)
}

const FAMILY: &str = "(defn h ([x] 8) ([x y] 9))";
const BY_TYPE: &str = "(defn h ([:primitives/Int x] 8) ([:primitives/Bool x] \"b\"))";
const ANNOTATED: &str =
    "(deftrait R \"the trait\" (present \"the method\" [self] :primitives/Int BODY))";

// spec: repl/spec/18-redefinition.md §18.6 — traits §3.10, rows TI11 and
// TI7, §13.189 (TF1): a trial checks the new default with the overload
// families of its own cluster, before and after the trait, chosen by arity
// and by the type of `self`, and a live family the cluster extends; the
// controls are a first declaration, no inheritor and a family live earlier;
// two negatives keep their own reasons.
#[test]
fn tf1_a_trial_reads_the_families_of_its_own_cluster() {
    let mut legs = Legs::default();
    let inheritor = "(impl R primitives/Int)";
    let accepted =
        |result: Result<(), String>| result.unwrap_or_else(|message| panic!("refused: {message}"));
    legs.run("a: the family before the trait", || {
        accepted(tf1(
            inheritor,
            "7",
            &format!("{FAMILY}\n{}", trait_r("(h self self)")),
        ))
    });
    legs.run("b: the family after the trait", || {
        accepted(tf1(
            inheritor,
            "7",
            &format!("{}\n{FAMILY}", trait_r("(h self self)")),
        ))
    });
    legs.run("c: the clause of one parameter", || {
        accepted(tf1(
            inheritor,
            "7",
            &format!("{FAMILY}\n{}", trait_r("(h self)")),
        ))
    });
    // An annotated default, whose overloaded call the type of `self` chooses,
    // stands at Q-0088's current design: accepted.
    legs.run("a clause chosen by the type of self", || {
        let tc = published(&[(
            "test",
            &format!("{}\n{inheritor}", ANNOTATED.replace("BODY", "7")),
        )]);
        accepted(edit(
            &tc,
            &format!("{BY_TYPE}\n{}", ANNOTATED.replace("BODY", "(h self)")),
        ))
    });
    legs.run("j: a live family extended", || {
        let tc = published(&[(
            "test",
            &format!(
                "(defn h ([x] 8) ([x y z] 1))\n{}\n{inheritor}",
                trait_r("7")
            ),
        )]);
        accepted(edit(
            &tc,
            &format!(
                "(defn h ([x] 8) ([x y] 9) ([x y z] 1))\n{}",
                trait_r("(h self self)")
            ),
        ))
    });
    legs.run("control: a first declaration", || {
        let tc = tc_with_prims();
        staged_turn_in(
            &tc,
            "test",
            &format!("{FAMILY}\n{}\n{inheritor}", trait_r("(h self self)")),
        )
        .unwrap_or_else(|(message, _)| panic!("refused: {message}"));
    });
    legs.run("control: no inheritor", || {
        accepted(tf1(
            "",
            "7",
            &format!("{FAMILY}\n{}", trait_r("(h self self)")),
        ))
    });
    legs.run("control: the family live earlier", || {
        accepted(tf1(
            &format!("{FAMILY}\n{inheritor}"),
            "7",
            &trait_r("(h self self)"),
        ))
    });
    legs.run("h: a clause of another result", || {
        let message = tf1(
            inheritor,
            "7",
            &format!(
                "(defn h ([x] 8) ([x y] \"s\"))\n{}",
                trait_r("(h self self)")
            ),
        )
        .expect_err("refused");
        assert!(!message.contains("undefined variable"), "{message}");
        assert!(
            message.contains("present") && message.contains("primitives/"),
            "{message}"
        );
    });
    legs.run("i: an arity the family lacks", || {
        let edit_text = format!("{FAMILY}\n{}", trait_r("(h self self self)"));
        let message = tf1(inheritor, "7", &edit_text).expect_err("refused");
        let first = staged_turn_in(&tc_with_prims(), "test", &edit_text)
            .map(|_| ())
            .expect_err("a first declaration refuses it too")
            .0;
        assert!(!message.contains("undefined variable"), "{message}");
        assert_eq!(message, first);
    });
    legs.finish();
}

// spec: repl/spec/18-redefinition.md §18.6 — traits §3.10, row TI8 over
// §13.189's leg a: after the accepted edit the staging table and the other
// modules' tables equal those of the same edit with no inheritor, and the
// family is registered once.
#[test]
fn tf1_ti8_a_trial_writes_nothing_over_a_family() {
    let change = format!("{FAMILY}\n{}", trait_r("(h self self)"));
    let inheriting = published(&[(
        "test",
        &format!("{}\n(impl R primitives/Int)", trait_r("7")),
    )]);
    let alone = published(&[("test", &trait_r("7"))]);
    let before = live_tables(&inheriting);
    let names = staged_names(&inheriting, &change);
    assert_eq!(names, staged_names(&alone, &change));
    assert_eq!(
        names.iter().filter(|name| name.starts_with("h: ")).count(),
        1
    );
    assert_eq!(live_tables(&inheriting), before);
}
