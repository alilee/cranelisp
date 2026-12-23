//! Rows HB1–HB4 of `design/typecheck/hkt.md` §5.4.1: an `impl` head of a
//! higher-kinded trait may spell the constructor variable its own way, and its
//! shape and its trait are still required.

use crate::checker::TestFixture;
use crate::program::dispatch_test_support::*;
use crate::program::test_support::{seed_glob_import, tc_with_prims};
use crate::traits::registry::Renaming;
use cranelisp_types::{Decl, ImplShell, ModuleFullPath, WrittenTraitImpl};

const TYPES: &str = "(deftype (Box a) (Bx [:a v]))\n(deftype (Pair a b) (Pr [:a l :b r]))\n";
const FMAP_BOX: &str = "(defn fmap [g x] (match x [(Bx v) (Bx (g v))]))";

fn functor(con: &str) -> String {
    format!("(deftrait (Functor {con}) (fmap [:(Fn [a] b) g :({con} a) x] ({con} b)))\n")
}

fn impl_box(con: &str) -> String {
    format!("(impl (Functor {con}) (Functor Box) {FMAP_BOX})\n")
}

fn records(tc: &TestFixture) -> Vec<WrittenTraitImpl> {
    let table = tc.modules.get(&ModuleFullPath::from("test")).expect("test");
    table.written_trait_impls.clone()
}

/// Every shell in `home`.
fn shells(tc: &TestFixture, home: &str) -> Vec<ImplShell> {
    let table = tc.modules.get(&ModuleFullPath::from(home)).expect("home");
    table
        .all_symbols()
        .filter_map(|(_, binding)| match &binding.declaration {
            Decl::ImplShell(shell) => Some(shell.clone()),
            _ => None,
        })
        .collect()
}

/// `tc`'s one record and shell of the pair, and its `fmap`, are those of
/// `expected`.
fn assert_one_implementation(tc: &TestFixture, expected: &TestFixture, home: &str) {
    assert_eq!(records(tc).len(), 1, "one record");
    assert_eq!(records(tc), records(expected));
    assert_eq!(shells(tc, home).len(), 1, "one shell");
    assert_eq!(shells(tc, home), shells(expected, home));
    let key = method_key(&format!("{home}/Functor"), "fmap", "test", "Box");
    let (got, want) = (scheme(tc, &key), scheme(expected, &key));
    assert!(
        Renaming::default().schemes(&want, &got),
        "{got:?}\nis not\n{want:?}"
    );
}

const USE: &str = "(defn u [] (match (fmap (fn [x] (primitives/add-i64 x 1)) (Bx 3)) [(Bx v) v]))";

// spec: spec/05-definitions.md §5.4.4; spec/07-traits.md §7.3, §7.3.4 — HB1:
// every spelling gives the method type and the record of the trait's own, the
// names of the method's own variables included.
#[test]
fn hb1_another_spelling_is_the_same_implementation() {
    let of = |con: &str| accepted(&format!("{TYPES}{}{}{USE}", functor("f"), impl_box(con)));
    let expected = of("f");
    let mut legs = Legs::default();
    for con in ["g", "a", "b", "x"] {
        legs.run(con, || {
            let tc = of(con);
            assert_one_implementation(&tc, &expected, "test");
            assert_eq!(result_of(&tc, "u"), cranelisp_types::Type::Int);
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.3, §7.3.5 — HB2: the head's shape, its trait, the
// pairing's trait and the constructor's arity are still required, and each
// keeps its own text when the head's variable is renamed.
#[test]
fn hb2_shape_trait_and_arity_are_still_required() {
    let world = format!(
        "{TYPES}{}(deftrait (Other h) (omap [:(h a) x] (h a)))\n\
         (deftrait Show (shw [self] primitives/Int))\n",
        functor("f")
    );
    let mut legs = Legs::default();
    for (label, form, text) in [
        (
            "the bare head",
            format!("(impl Functor (Functor Box) {FMAP_BOX})"),
            "trait Functor is higher-kinded; its impl head must echo the declared form \
             `(Functor f)`",
        ),
        (
            "a conventional trait",
            "(impl (Show g) Box (defn shw [x] 1))".to_string(),
            "trait Show is a conventional (kind-`*`) trait; its impl head is the bare name `Show`",
        ),
        (
            "another trait in slot 1",
            format!("(impl (Other g) (Functor Box) {FMAP_BOX})"),
            "impl of trait `Other` (slot 1) pairs slot 2 with head `Functor`: a \
             trait-constructor pairing's head must name the trait being implemented — write \
             `(Other Box)`, not `(Functor Box)`.",
        ),
        (
            "another trait in the pairing",
            format!("(impl (Functor g) (Other Box) {FMAP_BOX})"),
            "impl of trait `Functor` (slot 1) pairs slot 2 with head `Other`: a \
             trait-constructor pairing's head must name the trait being implemented — write \
             `(Functor Box)`, not `(Other Box)`.",
        ),
        (
            "a constructor of another arity",
            format!("(impl (Functor g) (Functor Pair) {FMAP_BOX})"),
            "Pair has 2 type parameters; trait Functor expects a constructor of arity 1",
        ),
    ] {
        legs.run(label, || {
            let mut tc = accepted(&world);
            let (message, span) = refusal_in(&mut tc, &form);
            assert_eq!(message, text);
            assert_eq!(span.start, 0, "at the `impl`");
            assert_eq!(records(&tc), []);
            assert_eq!(shells(&tc, "test"), []);
        });
    }
    legs.finish();
}

// spec: spec/05-definitions.md §5.4.4; repl/spec/18-redefinition.md §18.7 —
// HB3: the trait entered again with another variable, then the `impl` again in
// the old spelling or the new, replaces the one implementation. The live trait
// keeps its first spelling, so it is the new one that differs here.
#[test]
fn hb3_the_impl_again_replaces_its_own_implementation() {
    let first = format!("{TYPES}{}{}{USE}", functor("f"), impl_box("f"));
    let expected = accepted(&first);
    let mut legs = Legs::default();
    for con in ["f", "h"] {
        legs.run(con, || {
            let mut tc = accepted(&first);
            turn(&mut tc, &functor("h")).expect("the same interface");
            staged_turn_in(&tc, "test", &impl_box(con))
                .unwrap_or_else(|(message, _)| panic!("{message}"));
            turn(&mut tc, &impl_box(con)).expect("the `impl` again");
            assert_one_implementation(&tc, &expected, "test");
        });
    }
    legs.finish();
}

// spec: spec/05-definitions.md §5.4.4 — HB4: the trait in one module, renamed,
// and the `impl` in another, checked again from its text.
#[test]
fn hb4_an_implementation_in_another_module_reads_the_renamed_trait() {
    let of = |con: &str| {
        let mut tc = tc_with_prims();
        turn_in(&mut tc, "lib", &functor(con)).expect("the trait");
        tc.set_current_module(ModuleFullPath::from("test"));
        seed_glob_import(&mut tc, &ModuleFullPath::from("lib"));
        turn(&mut tc, &format!("{TYPES}{}{USE}", impl_box("f")))
            .unwrap_or_else(|message| panic!("{con}: {message}"));
        tc
    };
    assert_one_implementation(&of("h"), &of("f"), "lib");
}
