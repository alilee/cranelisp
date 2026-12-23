//! Rows OD1–OD15 of `design/typecheck/traits.md` §7.0.7: no verdict depends on
//! the order in which the drain takes its work, and no program is accepted at
//! a type that a later decision contradicts.

use std::collections::HashSet;

use cranelisp_types::{CranelispError, FQTraitName, ModuleFullPath, Span, Type, TypeId};

use crate::checker::TypeCheckEnv;
use crate::program::ModuleCheckAccumulator;
use crate::program::dispatch_test_support::*;
use crate::program::test_support::symbol_names_containing;

/// Types, traits, and the implementations and definitions no row permutes.
const TRAITS: &str = "(deftype (Box a) (Bx [:a v]))\n\
     (deftype (Opt a) Nn (Sm [:a v]))\n\
     (deftrait Z (zz [self] 7))\n\
     (deftrait R (zed [] self))\n\
     (deftrait D (dd [self] primitives/Int))\n\
     (deftrait (Lookup [e]) (lk [self] e))\n\
     (deftrait Gen (gg [self] primitives/Int))\n\
     (deftrait Q (qq [self] (Opt b)))\n\
     (deftrait Bm (bm [self] (Box :R b)))\n";
const IMPLS: &str = "(impl Z primitives/Int)\n\
     (impl R primitives/Int (defn zed [] 5))\n\
     (impl D primitives/Int (defn dd [self] self))\n\
     (impl D (Box a) (defn dd [self] 7))\n\
     (impl D (Opt a) (defn dd [self] 8))\n\
     (impl Lookup primitives/Int (defn lk [self] self))\n\
     (defn use-str [:primitives/String s] (primitives/str-len s))\n";

/// `bb` is a family whose `Int` clause leaves work that stays generic behind
/// the copy (traits §7.0.7, "The world of the rows").
const IMPL_B: &str = "(defn bb ([:primitives/Int x] (gen2 (Bx (zed)))) ([:primitives/Bool x] 4))";
const OV: &str = "(defn ov ([:primitives/Int x] x) ([:primitives/Bool x] 9))";
const OV1: &str = "(defn ov1 ([:(Box primitives/Int) x] 1) ([:primitives/String x] \"s\"))";
const PICK: &str = "(defn pick ([:primitives/Int x] x) ([:primitives/Int x :primitives/Int y] y))";
const LOOK: &str = "(defn look [:(Lookup e) x] (lk x))";
const C2: &str = "(defn c2 [] (bb (ov 3)))";
const GEN2: &str = "(defn gen2 ([x] x) ([x y] x))";
const C3: &str = "(defn c3 [] (gen2 Nn))";
const OVO: &str = "(defn ovo ([:(Opt primitives/Int) x] 1) ([:primitives/String x] \"s\"))";

fn permutations(forms: &[String]) -> Vec<Vec<String>> {
    if forms.is_empty() {
        return vec![Vec::new()];
    }
    (0..forms.len())
        .flat_map(|first| {
            let mut rest = forms.to_vec();
            let head = rest.remove(first);
            permutations(&rest).into_iter().map(move |mut tail| {
                tail.insert(0, head.clone());
                tail
            })
        })
        .collect()
}

/// The shared forms `forms` does not place itself.
fn unplaced(forms: &[&str]) -> String {
    [IMPL_B, OV, OV1, PICK, LOOK, C2, GEN2]
        .iter()
        .filter(|shared| !forms.contains(shared))
        .map(|shared| format!("{shared}\n"))
        .collect()
}

/// Every order of `forms` with types and traits first, and one with them last.
fn orders(forms: &[&str]) -> Vec<String> {
    let shared = unplaced(forms);
    let owned: Vec<String> = forms.iter().map(ToString::to_string).collect();
    let mut out: Vec<String> = permutations(&owned)
        .into_iter()
        .map(|order| format!("{TRAITS}{IMPLS}{shared}{}\n", order.join("\n")))
        .collect();
    out.push(format!("{}\n{shared}{IMPLS}{TRAITS}", owned.join("\n")));
    out
}

/// What one order of a program gives, for comparison with the others.
fn verdict(source: &str) -> Result<crate::checker::TestFixture, (String, String)> {
    let mut tc = crate::program::test_support::tc_with_prims();
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    match tc.check_program_self(&forms) {
        Ok(_) => Ok(tc),
        Err(error) => {
            let span = error.span();
            let at = source
                .get(span.start as usize..span.end as usize)
                .unwrap_or("<no source>")
                .to_string();
            Err((error.message().to_string(), at))
        }
    }
}

/// Accepted in every order, with `checks` true of each and each definition in
/// `published` given one type.
fn accepts(
    legs: &mut Legs,
    label: &str,
    forms: &[&str],
    published: &[(&str, &str)],
    checks: impl Fn(&crate::checker::TestFixture),
) {
    legs.run(label, || {
        for source in orders(forms) {
            let tc = verdict(&source)
                .unwrap_or_else(|(message, at)| panic!("refused at `{at}`: {message}\n{source}"));
            assert_every_view_is_dispatched(label, &tc);
            for (name, ty) in published {
                assert_eq!(scheme(&tc, name).ty.to_string(), *ty, "{name}\n{source}");
            }
            checks(&tc);
        }
    });
}

/// Refused in every order with one message that names each of `names`, inside
/// the form that holds `within`.
fn refuses(legs: &mut Legs, label: &str, forms: &[&str], within: &str, names: &[&str]) {
    legs.run(label, || {
        let mut first: Option<String> = None;
        for source in orders(forms) {
            let Err((message, at)) = verdict(&source) else {
                panic!("accepted:\n{source}");
            };
            for name in names {
                assert!(message.contains(name), "names {name}: {message}\n{source}");
            }
            assert!(
                !message.contains("internal") && !message.contains("ambiguous"),
                "an ordinary refusal: {message}\n{source}"
            );
            assert!(
                within.contains(&at),
                "located in `{within}`, not `{at}`: {message}"
            );
            let first = first.get_or_insert_with(|| message.clone());
            assert_eq!(*first, message, "one message in every order\n{source}");
        }
    });
}

const MISMATCH: &[&str] = &["String", "Int"];
const U_INT: &str = "(Fn [] Int)";

/// `use_` consumed as an `Int` and, in the twin, as a `String`.
fn int_and_twin(legs: &mut Legs, label: &str, forms: &[&str], use_: &str) {
    let good = format!("(defn u [] (primitives/add-i64 1 {use_}))");
    let bad = format!("(defn u [] (use-str {use_}))");
    let with = |u: &str| -> Vec<String> {
        forms
            .iter()
            .map(ToString::to_string)
            .chain([u.to_string()])
            .collect()
    };
    let forms = with(&good);
    let forms: Vec<&str> = forms.iter().map(String::as_str).collect();
    accepts(legs, label, &forms, &[("u", U_INT)], |_| {});
    let forms = with(&bad);
    let forms: Vec<&str> = forms.iter().map(String::as_str).collect();
    refuses(legs, &format!("{label}, twin"), &forms, &bad, MISMATCH);
}

/// The same for a use whose result is a `(Box Int)`.
fn box_and_twin(legs: &mut Legs, label: &str, forms: &[&str], use_: &str) {
    let good = format!("(defn u [] (match {use_} [(Bx w) (primitives/add-i64 w 0)]))");
    let bad = format!("(defn u [] (match {use_} [(Bx w) (primitives/str-len w)]))");
    let mut all = forms.to_vec();
    all.push(&good);
    accepts(legs, label, &all, &[("u", U_INT)], |_| {});
    all.pop();
    all.push(&bad);
    refuses(legs, &format!("{label}, twin"), &all, &bad, MISMATCH);
}

// spec: spec/03-types.md §3.5.2, §3.10; spec/05-definitions.md §5.1.2 — OD1: a
// definition's result waits for the decision that its users' copies wait for.
#[test]
fn od1_a_result_that_waits_with_a_copy_is_not_discharged_first() {
    let mut legs = Legs::default();
    let d = "(defn d [] (ov1 (c2)))";
    int_and_twin(&mut legs, "d", &[IMPL_B, OV1, C2, d], "(d)");
    accepts(
        &mut legs,
        "published",
        &[OV, OV1, C2, d],
        &[("d", U_INT)],
        |_| {},
    );
    // `c3`'s variable is held by a call that stays generic, so `c3`'s use in
    // `d` is discharged as generic work while `d`'s own use waits.
    let d = "(defn d [] (ovo (c3)))";
    int_and_twin(
        &mut legs,
        "held by generic work",
        &[GEN2, OVO, C3, d],
        "(d)",
    );
    legs.finish();
}

// spec: spec/03-types.md §3.5.2, §3.10; spec/05-definitions.md §5.1.2;
// spec/07-traits.md §7.1.5 — OD2: the same through one and two more
// definitions, and in each other kind of body.
#[test]
fn od2_the_same_verdict_through_more_definitions_and_in_every_body() {
    let mut legs = Legs::default();
    let d = "(defn d [] (ov1 (c2)))";
    int_and_twin(
        &mut legs,
        "one more",
        &[IMPL_B, C2, d, "(defn d1 [] (d))"],
        "(d1)",
    );
    int_and_twin(
        &mut legs,
        "two more",
        &[C2, d, "(defn d1 [] (d))", "(defn d2 [] (d1))"],
        "(d2)",
    );
    let clause = "(defn d ([:primitives/Int n] (ov1 (c2))) ([:primitives/Bool n] 0))";
    int_and_twin(&mut legs, "clause", &[OV1, C2, clause], "(d 1)");
    let forms = [OV1, C2, clause, "(defn u [] (d 1))"];
    accepts(&mut legs, "the clause itself", &forms, &[], |tc| {
        assert!(
            symbol_names_containing(tc, "(test/d").is_empty()
                && symbol_names_containing(tc, "test/d#").is_empty(),
            "no instance of `d`: {:?}",
            symbol_names_containing(tc, "test/d")
        );
    });
    for (label, declared, implemented) in [
        (
            "written method",
            "(deftrait M (mm [self] 8))",
            "(impl M primitives/Int (defn mm [self] (ov1 (c2))))",
        ),
        (
            "inherited default",
            "(deftrait M (mm [self] (ov1 (c2))))",
            "(impl M primitives/Int)",
        ),
        (
            "default, methods in order",
            "(deftrait M (mn [self] :(Box primitives/Int) (c2)) (mm [self] (ov1 (mn self))))",
            "(impl M primitives/Int)",
        ),
        (
            "default, methods reversed",
            "(deftrait M (mm [self] (ov1 (mn self))) (mn [self] :(Box primitives/Int) (c2)))",
            "(impl M primitives/Int)",
        ),
    ] {
        int_and_twin(&mut legs, label, &[C2, declared, implemented], "(mm 1)");
    }
    legs.finish();
}

// spec: spec/05-definitions.md §5.1.2; spec/03-types.md §3.5.2 — OD3: a clause
// whose own type waits is called once it is settled.
#[test]
fn od3_a_clause_whose_type_waits_is_called_when_it_settles() {
    let mut legs = Legs::default();
    let ovz = "(defn ovz ([:primitives/Int n] (bb (ov 3))) ([:primitives/Bool n] 4))";
    let good = "(defn u [] (match (ovz 1) [(Bx w) (primitives/add-i64 w 0)]))";
    let forms = [OV, ovz, IMPL_B, good];
    accepts(
        &mut legs,
        "a drained result",
        &forms,
        &[("u", U_INT)],
        |_| {},
    );
    let bad = "(defn u [] (use-str (ovz 1)))";
    let forms = [OV, ovz, IMPL_B, bad];
    refuses(
        &mut legs,
        "a drained result, twin",
        &forms,
        bad,
        &["String", "Box"],
    );
    // A trait's method still selects late: the result its declaration gives
    // is a `Box` of what the selected method decides.
    let bm = "(impl Bm primitives/Int (defn bm [self] (Bx (zed))))";
    let ovm = "(defn ovz ([:primitives/Int n] (bm (ov 3))) ([:primitives/Bool n] 4))";
    let good = "(defn u [] (match (ovz 1) [(Bx w) (primitives/add-i64 w 0)]))";
    accepts(
        &mut legs,
        "a drained result, a trait's method",
        &[OV, ovm, bm, good],
        &[("u", U_INT)],
        |_| {},
    );
    let bad = "(defn u [] (use-str (ovz 1)))";
    refuses(
        &mut legs,
        "a drained result, a trait's method, twin",
        &[OV, ovm, bm, bad],
        bad,
        &["String", "Box"],
    );
    let mk = "(defn mk ([:primitives/Int x] Nn) ([:primitives/Bool x] Nn))";
    let ovn = "(defn ovn ([:primitives/Int n] (mk n)) ([:primitives/Bool n] (mk n)))";
    let good = "(defn u [] (match (ovn 1) [Nn 0 (Sm v) (primitives/add-i64 v 0)]))";
    let bad = "(defn u [] (use-str (ovn 1)))";
    accepts(
        &mut legs,
        "a nullary constructor",
        &[mk, ovn, good],
        &[("u", U_INT)],
        |tc| assert!(!symbol_names_containing(tc, "ovn").is_empty()),
    );
    refuses(
        &mut legs,
        "a nullary constructor, twin",
        &[mk, ovn, bad],
        bad,
        &["String", "Opt"],
    );
    let ovx = "(defn ovx ([:primitives/Int n x] (let [k (gen2 x)] 3)) ([:primitives/Bool n x] 4))";
    int_and_twin(
        &mut legs,
        "a generic inner call",
        &[GEN2, ovx],
        "(ovx 1 \"s\")",
    );
    // `qq`'s variable is released only at the drain's close, so the instance
    // of `g` that selects it is made there.
    let qq = "(impl Q (Box a) (defn qq [self] (gen2 Nn)))";
    let g = "(defn g ([x] (match (qq x) [Nn 0 (Sm v) (primitives/add-i64 v 0)])) ([x y] 0))";
    int_and_twin(
        &mut legs,
        "an instance made at the close",
        &[GEN2, qq, g],
        "(g (Bx 3))",
    );
    legs.finish();
}

// spec: spec/05-definitions.md §5.1.2; spec/03-types.md §3.10 — OD4: an
// instance whose body reads an undecided type is made after the decision.
#[test]
fn od4_an_instance_is_not_made_from_an_undecided_type() {
    let mut legs = Legs::default();
    let ovz = "(defn ovz ([:primitives/Int n] (zz (ov 3))) ([:primitives/Bool n] 4))";
    for (label, inner) in [
        ("used", "(primitives/add-i64 (ovz 1) 1)"),
        ("unused", "(let [k (ovz 1)] 8)"),
    ] {
        let ovg = format!("(defn ovg ([:primitives/Int n x] {inner}) ([:primitives/Bool n x] 0))");
        int_and_twin(&mut legs, label, &[OV, ovz, &ovg], "(ovg 1 5)");
    }
    let mid = "(defn mid [x] (ovz 1))";
    let ovg = "(defn ovg ([:primitives/Int n x] (primitives/add-i64 (mid x) 1)) ([:primitives/Bool n x] 0))";
    int_and_twin(&mut legs, "two deep", &[ovz, mid, ovg], "(ovg 1 5)");
    // `c5`'s variable is held by generic work, so `(ovo (c5))` is decided only
    // after a generic discharge, and `late` reads its result.
    let late = "(defn late ([x] (primitives/add-i64 (d5) 1)) ([x y] 0))";
    let d5 = "(defn d5 [] (ovo (c3)))";
    int_and_twin(
        &mut legs,
        "decided after a generic discharge",
        &[GEN2, OVO, C3, d5, late],
        "(late \"s\")",
    );
    legs.finish();
}

// spec: spec/03-types.md §3.5.1 — OD7: the uses of one generic result stay
// independent.
#[test]
fn od7_two_uses_of_a_generic_result_stay_independent() {
    let mut legs = Legs::default();
    accepts(
        &mut legs,
        "two types",
        &[
            "(defn make [] Nn)",
            "(defn i [] (match (make) [Nn 0 (Sm v) (primitives/add-i64 v 0)]))",
            "(defn s [] (match (make) [Nn 0 (Sm v) (primitives/str-len v)]))",
            OV,
        ],
        &[("i", U_INT), ("s", U_INT)],
        |tc| assert_eq!(scheme(tc, "make").type_vars.len(), 1),
    );
    legs.finish();
}

// spec: spec/05-definitions.md §5.1.2; spec/03-types.md §3.5.2;
// spec/07-traits.md §7.1.5 — OD8: a parameter an overloaded call decides is
// not the caller's to choose.
#[test]
fn od8_a_parameter_an_overloaded_call_decides_is_withheld() {
    let mut legs = Legs::default();
    let f = "(defn f [x] (pick x))";
    int_and_twin(&mut legs, "a parameter", &[PICK, f], "(f 3)");
    accepts(
        &mut legs,
        "its type",
        &[PICK, f],
        &[("f", "(Fn [Int] Int)")],
        |_| {},
    );
    let fb = "(defn f [x] (let [a (pick x)] (Bx x)))";
    box_and_twin(&mut legs, "a let binding", &[PICK, fb], "(f 3)");
    let bad = "(defn u [] (match (f \"abc\") [(Bx w) (primitives/str-len w)]))";
    refuses(&mut legs, "an argument", &[PICK, fb, bad], bad, MISMATCH);

    let w = "(deftrait W (ww [self :b y] primitives/Int))";
    let ww = "(impl W primitives/Int (defn ww [self y] (pick y)))";
    let used = "(defn u [] (ww 1 \"s\"))";
    refuses(
        &mut legs,
        "a method's own variable",
        &[PICK, w, ww, used],
        ww,
        &["does not conform", "`ww`"],
    );

    for (label, declared, implemented) in [
        ("a written method", w, ww),
        (
            "an inherited default",
            "(deftrait W (ww [self :b y] (pick y)))",
            "(impl W primitives/Int)",
        ),
    ] {
        legs.run(format!("{label}, alone in its turn"), || {
            let mut tc = crate::program::test_support::tc_with_prims();
            turn(&mut tc, PICK).expect("the family's turn");
            // `check_forms` reads a family of an earlier turn from its binding;
            // this fixture carries it over.
            let family = (
                tc.state.overloads.clone(),
                tc.state.resolved_overloads.clone(),
            );
            let mut later = |source: &str| {
                let forms =
                    cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).unwrap())
                        .unwrap();
                tc.state = crate::checker::CheckState::new(tc.state.current_module.clone());
                (tc.state.overloads, tc.state.resolved_overloads) = family.clone();
                tc.check_program_self(&forms)
                    .map(|_| ())
                    .map_err(|error| error.message().to_string())
            };
            later(declared).expect("the trait's turn");
            let message = later(implemented).expect_err("accepted");
            assert!(
                message.contains("does not conform") && message.contains("`ww`"),
                "{message}"
            );
            assert!(message.contains("rigid"), "{message}");
        });
    }

    let wide = "(defn wide ([x] x) ([x :primitives/Int y] x))";
    let g = "(defn g [x] (wide x))";
    accepts(
        &mut legs,
        "a generic clause",
        &[
            wide,
            g,
            "(defn i [] (primitives/add-i64 1 (g 3)))",
            "(defn s [] (primitives/str-len (g \"s\")))",
        ],
        &[("i", U_INT), ("s", U_INT)],
        |_| {},
    );
    let bad = "(defn u [] (use-str (g 3)))";
    refuses(
        &mut legs,
        "a generic clause, twin",
        &[wide, g, bad],
        bad,
        MISMATCH,
    );
    let bad = "(defn u [] (use-str (f \"s\")))";
    refuses(
        &mut legs,
        "a clause that fixes it",
        &[PICK, f, bad],
        bad,
        MISMATCH,
    );
    legs.finish();
}

// spec: spec/07-traits.md §7.8; spec/05-definitions.md §5.1.2 — OD9: a bound
// that fixes a type joins the drain.
#[test]
fn od9_a_bound_decides_its_binding_in_the_drain() {
    let mut legs = Legs::default();
    int_and_twin(
        &mut legs,
        "dispatched on",
        &[OV, LOOK],
        "(dd (look (ov 3)))",
    );
    let h = "(defn h [] (look (ov 3)))";
    int_and_twin(&mut legs, "a result", &[OV, LOOK, h], "(h)");
    // With no trait-method use waiting, only the drain's own normalisation
    // decides the binding.
    legs.run("no other work", || {
        for order in permutations(&[OV, LOOK, h, "(defn h2 [] (h))"].map(String::from)) {
            let source = format!("{TRAITS}{IMPLS}{}\n", order.join("\n"));
            let tc = verdict(&source).unwrap_or_else(|refusal| panic!("{refusal:?}\n{source}"));
            for name in ["h", "h2"] {
                assert_eq!(scheme(&tc, name).ty.to_string(), U_INT, "{name}\n{source}");
            }
        }
    });
    int_and_twin(
        &mut legs,
        "overloaded on",
        &[OV, LOOK],
        "(ov (look (ov 3)))",
    );
    legs.finish();
}

// spec: spec/05-definitions.md §5.1.2 — OD10: a self-call pins a clause for
// every external use, wherever the use is written.
#[test]
fn od10_a_self_call_pins_its_clause_for_every_use() {
    let mut legs = Legs::default();
    for (label, family) in [
        (
            "an earlier clause",
            "(defn fam ([x] x) ([:primitives/Int x y] (fam x)))",
        ),
        (
            "a later clause",
            "(defn fam ([:primitives/Int x y] (fam x)) ([x] x))",
        ),
    ] {
        int_and_twin(&mut legs, label, &[family, OV], "(fam 3)");
        let bad = "(defn u [] (use-str (fam \"s\")))";
        refuses(
            &mut legs,
            &format!("{label}, at another type"),
            &[family, OV, bad],
            bad,
            MISMATCH,
        );
    }
    legs.finish();
}

// spec: spec/05-definitions.md §5.1.2; spec/07-traits.md §7.1.5 — OD12: a
// generic clause and a held method are instantiated from settled types.
#[test]
fn od12_generic_clauses_and_held_methods_are_instantiated() {
    let mut legs = Legs::default();
    let k = "(defn k ([x] (let [j (ov1 (c2))] x)) ([x y] x))";
    accepts(
        &mut legs,
        "a generic clause",
        &[
            OV1,
            C2,
            k,
            "(defn i [] (primitives/add-i64 1 (k 3)))",
            "(defn s [] (primitives/str-len (k \"s\")))",
        ],
        &[("i", U_INT), ("s", U_INT)],
        |_| {},
    );
    let bad = "(defn u [] (use-str (k 3)))";
    refuses(
        &mut legs,
        "a generic clause, twin",
        &[OV1, C2, k, bad],
        bad,
        MISMATCH,
    );
    // A result only the drain releases is each use's own in the instance.
    let mk = "(defn mk ([:primitives/Int x] Nn) ([:primitives/Bool x] Nn))";
    let two = "(defn two ([x] (let [i (match (c4) [Nn 0 (Sm v) (primitives/add-i64 v 0)]) \
               s (match (c4) [Nn 0 (Sm v) (primitives/str-len v)])] x)) ([x y] x))";
    int_and_twin(
        &mut legs,
        "a released result at two types",
        &[mk, "(defn c4 [] (mk 1))", two],
        "(two 3)",
    );
    let held = "(impl Z (Box a) (defn zz [self] (ov 3)))";
    let g = "(defn g ([x] (zz x)) ([x y] 0))";
    let good = "(defn u [] (primitives/add-i64 1 (g (Bx \"s\"))))";
    accepts(
        &mut legs,
        "a held method",
        &[OV, held, g, good],
        &[("u", U_INT)],
        |_| {},
    );
    let bad = "(defn u [] (use-str (g (Bx \"s\"))))";
    refuses(
        &mut legs,
        "a held method, twin",
        &[OV, held, g, bad],
        bad,
        MISMATCH,
    );
    legs.finish();
}

// spec: spec/03-types.md §3.11.1, §3.11.3 — OD11: an ambiguous value is
// refused at the value, in every kind of body.
#[test]
fn od11_an_ambiguous_body_is_refused_in_every_position() {
    let mut legs = Legs::default();
    for (argument, pin) in [
        ("(c2)", ":(Box primitives/Int) "),
        ("(bb 3)", ":(Box primitives/Int) "),
        ("Nn", ":(Opt primitives/Int) "),
    ] {
        for (position, body) in [
            ("definition", "(defn u [] {})"),
            ("clause", "(defn u ([] {}) ([:primitives/Int k] k))"),
            (
                "written method",
                "(deftrait M (mm [self] primitives/Int))\n(impl M primitives/Int (defn mm [self] {}))",
            ),
            (
                "inherited default",
                "(deftrait M (mm [self] {}))\n(impl M primitives/Int)",
            ),
            (
                "generic implementation, used",
                "(impl Gen (Box a) (defn gg [self] {}))\n(defn u [] (gg (Bx 3)))",
            ),
            (
                "generic definition, used",
                "(defn gen [x] {})\n(defn u [] (gen 3))",
            ),
        ] {
            let forms = |argument: &str| -> Vec<String> {
                body.replace("{}", &format!("(dd {argument})"))
                    .lines()
                    .map(ToString::to_string)
                    .chain([C2.to_string(), OV.to_string()])
                    .collect()
            };
            legs.run(format!("{argument}, {position}"), || {
                let forms = forms(argument);
                let forms: Vec<&str> = forms.iter().map(String::as_str).collect();
                for source in orders(&forms) {
                    let Err((message, at)) = verdict(&source) else {
                        panic!("accepted:\n{source}");
                    };
                    assert!(message.contains("ambiguous type"), "{message}\n{source}");
                    assert!(
                        !message.contains("internal") && !message.contains("codegen view"),
                        "{message}\n{source}"
                    );
                    // A generic body's instance is refused at the template.
                    if !position.ends_with(", used") {
                        assert_eq!(at, argument, "{message}\n{source}");
                    }
                    if position == "written method" || position == "inherited default" {
                        assert!(
                            message.contains(
                                "method `mm` of the impl of trait `M` for `primitives/Int`"
                            ),
                            "{message}\n{source}"
                        );
                    }
                }
            });
            let forms = forms(&format!("{pin}{argument}"));
            let forms: Vec<&str> = forms.iter().map(String::as_str).collect();
            let label = format!("{argument}, {position}, annotated");
            accepts(&mut legs, &label, &forms, &[], |_| {});
        }
    }
    // A value whose whole type is the variable: building the code view would
    // refuse it first, in its own words.
    for (label, value) in [
        ("settled at writeback", "(let [r (zed)] 7)"),
        ("settled with the held", "(let [k (gen2 1)] (idp (zed)))"),
    ] {
        for (position, forms) in [
            (
                "written method",
                vec![
                    "(deftrait M (mm [self] primitives/Int))".to_string(),
                    format!("(impl M primitives/Int (defn mm [self] {value}))"),
                ],
            ),
            (
                "inherited default",
                vec![
                    format!("(deftrait M (mm [self] {value}))"),
                    "(impl M primitives/Int)".to_string(),
                ],
            ),
        ] {
            legs.run(format!("a bare variable, {label}, {position}"), || {
                let mut forms: Vec<&str> = forms.iter().map(String::as_str).collect();
                forms.extend([GEN2, "(defn idp [x] 7)"]);
                for source in orders(&forms) {
                    let Err((message, at)) = verdict(&source) else {
                        panic!("accepted:\n{source}");
                    };
                    assert!(
                        message.contains("ambiguous type")
                            && message.contains(
                                "method `mm` of the impl of trait `M` for `primitives/Int`"
                            ),
                        "{message}\n{source}"
                    );
                    assert_eq!(at, "(zed)", "{message}\n{source}");
                }
            });
        }
    }
    for (label, form) in [
        (
            "a resolved call bound by let",
            "(defn u [] (let [r (zz (ov 3))] r))",
        ),
        ("a REPL expression", "(let [r (zz (ov 3))] r)"),
    ] {
        accepts(&mut legs, label, &[form], &[], |_| {});
    }
    legs.finish();
}

const RIGID: &str = "a written type variable is rigid within its definition";

// spec: spec/03-types.md §3.3.2 — OD13: a bounded parameter is the caller's to
// choose, so work that waits for the drain cannot fix it.
#[test]
fn od13_a_waiting_item_cannot_fix_a_bounded_parameter() {
    let mut legs = Legs::default();
    let direct = "(defn f [:D x] (primitives/add-i64 x 0))";
    let (direct, _) = refusal(&format!("{TRAITS}{direct}"));
    assert!(direct.contains(RIGID), "{direct}");
    const KEEP: &str = "(defn keep [:a x :a y] x)";
    const CONV: &str = "(deftrait (Conv [e]) (cv [self :e y] primitives/Int))";
    const CONV_INT: &str = "(impl Conv primitives/Int (defn cv [self :primitives/Int y] y))";
    for (label, form, at) in [
        ("definition", "(defn f [:D x] (pick x))", "(pick x)"),
        ("clause", "(defn f ([:D x] (pick x)) ([x y] 0))", "(pick x)"),
        ("lambda", "(defn f [] (fn [:D x] (pick x)))", "(pick x)"),
        (
            "bound by let",
            "(defn f [:D x] (let [y x] (pick y)))",
            "(pick y)",
        ),
        ("two arguments", "(defn f [:D x] (pick x x))", "(pick x x)"),
        (
            "a use of an undecided definition",
            "(defn f [:D x] (keep x (late)))",
            "late",
        ),
        (
            "the same in a lambda",
            "(defn f [] (fn [:D x] (keep x (late))))",
            "late",
        ),
    ] {
        legs.run(label, || {
            let late = "(defn late [] (ov 3))";
            for source in orders(&[late, KEEP, CONV, CONV_INT, form]) {
                let Err((message, found)) = verdict(&source) else {
                    panic!("accepted:\n{source}");
                };
                assert_eq!(message, direct, "{source}");
                assert_eq!(found, at, "{source}");
            }
        });
    }
    // The direct form contradicts the implementation's binding.
    const FIXED: &str = "is fixed to primitives/Int, but this use fixes it to a ";
    let (bound, _) = refusal(&format!("{TRAITS}{CONV}{CONV_INT}(defn f [:D x] (cv 3 x))"));
    assert!(bound.contains(FIXED), "{bound}");
    for (label, form) in [
        ("a binding", "(defn f [:D x] (cv (ov 3) x))"),
        (
            "a binding in a lambda",
            "(defn f [] (fn [:D x] (cv (ov 3) x)))",
        ),
    ] {
        legs.run(label, || {
            for source in orders(&[CONV, CONV_INT, form]) {
                let Err((message, found)) = verdict(&source) else {
                    panic!("accepted:\n{source}");
                };
                assert!(message.contains(FIXED), "{message}\n{source}");
                assert_eq!(found, "cv", "{source}");
            }
        });
    }
    for user in [
        "(defn u [] (primitives/add-i64 1 (f \"abc\")))",
        "(defn u [] (primitives/add-i64 1 (f 3)))",
    ] {
        legs.run(format!("settled with {user}"), || {
            let with_string = "(impl D primitives/String (defn dd [self] 1))";
            for source in orders(&[with_string, "(defn f [:D x] (pick x))", user]) {
                let Err((message, found)) = verdict(&source) else {
                    panic!("accepted:\n{source}");
                };
                assert_eq!((message.as_str(), found.as_str()), (&*direct, "(pick x)"));
            }
        });
    }
    int_and_twin(
        &mut legs,
        "a generic clause",
        &[GEN2, "(defn f [:D x] (gen2 x))"],
        "(f 3)",
    );
    int_and_twin(
        &mut legs,
        "a generic clause in a lambda",
        &[GEN2, "(defn f [y] ((fn [:D x] (gen2 x)) y))"],
        "(f 3)",
    );
    int_and_twin(&mut legs, "no bound", &["(defn f [x] (pick x))"], "(f 3)");
    legs.finish();
}

// spec: spec/03-types.md §3.10; spec/05-definitions.md §5.1.2 — OD14: calls
// between generic clauses close into a ring, each naming an installed
// instance.
#[test]
fn od14_rings_of_generic_calls_close() {
    let mut legs = Legs::default();
    let ea = "(defn ea ([x] (eb x)) ([x y] x))";
    let eb = "(defn eb ([x] (if true x (ea x))) ([x y] y))";
    let named = |tc: &crate::checker::TestFixture, key: &str| {
        assert!(
            !symbol_names_containing(tc, key).is_empty(),
            "an instance `{key}` is installed"
        );
    };
    ring(&mut legs, "two families", &[ea, eb], "(ea 3)", "", |tc| {
        named(tc, "(test/ea [");
        named(tc, "(test/eb [");
    });
    ring(
        &mut legs,
        "two families, entered at the other",
        &[ea, eb],
        "(eb 3)",
        "",
        |tc| {
            named(tc, "(test/ea [");
        },
    );
    let eb3 = "(defn eb ([x] (ec x)) ([x y] y))";
    let ec = "(defn ec ([x] (if true x (ea x))) ([x y] y))";
    ring(
        &mut legs,
        "three families",
        &[ea, eb3, ec],
        "(ea 3)",
        "",
        |tc| {
            named(tc, "(test/ec [");
        },
    );
    let plain = "(defn eb [x] (if true x (ea x)))";
    for (label, entry) in [
        ("a family and a definition", "(ea 3)"),
        ("from the definition", "(eb 3)"),
    ] {
        ring(&mut legs, label, &[ea, plain], entry, "", |tc| {
            named(tc, "(test/ea [")
        });
    }
    for (label, family) in [
        (
            "two clauses",
            "(defn ea ([x] (ea x x)) ([x y] (if true x (ea x))))",
        ),
        (
            "two clauses, reversed",
            "(defn ea ([x y] (if true x (ea x))) ([x] (ea x x)))",
        ),
    ] {
        ring(&mut legs, label, &[family], "(ea 3)", "", |tc| {
            assert_eq!(symbol_names_containing(tc, "(test/ea [").len(), 2);
        });
    }
    let late = "(defn ea ([x] (if true x (ea (gen2 x)))) ([x y] y))";
    ring(
        &mut legs,
        "an argument known later",
        &[late, GEN2],
        "(ea 3)",
        "",
        |tc| {
            named(tc, "(test/ea [");
        },
    );
    legs.finish();
}

/// `forms`, then a user of `entry` at `Int`, and its twin at `String`,
/// refused in the user or in `within`: a trait method's result that no
/// signature fixes is decided in the instance.
fn ring(
    legs: &mut Legs,
    label: &str,
    forms: &[&str],
    entry: &str,
    within: &str,
    checks: impl Fn(&crate::checker::TestFixture),
) {
    let good = format!("(defn u [] (primitives/add-i64 1 {entry}))");
    accepts(
        legs,
        label,
        &[forms, &[&good]].concat(),
        &[("u", U_INT)],
        checks,
    );
    let bad = format!("(defn u [] (use-str {entry}))");
    refuses(
        legs,
        &format!("{label}, twin"),
        &[forms, &[&bad]].concat(),
        &format!("{bad}{within}"),
        MISMATCH,
    );
}

// spec: spec/05-definitions.md §5.1.2; spec/07-traits.md §7.4.1 — OD15: a
// sibling clause's result that the arguments do not decide is the call's own.
#[test]
fn od15_a_sibling_clause_result_is_read_as_a_copy() {
    let mut legs = Legs::default();
    let none = |_: &crate::checker::TestFixture| {};
    for (label, family) in [
        ("a default", "(defn ea ([x] (ea x x)) ([x y] (zz x)))"),
        (
            "a default, reversed",
            "(defn ea ([x y] (zz x)) ([x] (ea x x)))",
        ),
        (
            "a default, known later",
            "(defn ea ([x] (ea (gen2 x) x)) ([x y] (zz x)))",
        ),
    ] {
        ring(&mut legs, label, &[family, GEN2], "(ea 3)", family, none);
    }
    for (label, clauses) in [
        ("a constructor", "([x] (eq x x)) ([x y] Nn)"),
        ("a constructor, reversed", "([x y] Nn) ([x] (eq x x))"),
        (
            "a constructor, known later",
            "([x] (eq (gen2 x) x)) ([x y] Nn)",
        ),
    ] {
        let family = format!("(defn eq {clauses})");
        let good = "(defn u [] (match (eq 3) [Nn 0 (Sm v) (primitives/add-i64 v 0)]))";
        accepts(
            &mut legs,
            label,
            &[&family, GEN2, good],
            &[("u", U_INT)],
            none,
        );
        let bad = "(defn u [] (use-str (eq 3)))";
        refuses(
            &mut legs,
            &format!("{label}, twin"),
            &[&family, GEN2, bad],
            bad,
            &["String", "Opt"],
        );
    }
    for (label, family) in [
        ("imported", "(defn ea ([x] (ea x x)) ([x y] (zz x)))"),
        (
            "imported, reversed",
            "(defn ea ([x y] (zz x)) ([x] (ea x x)))",
        ),
    ] {
        legs.run(label, || {
            let mut tc = crate::program::test_support::tc_with_prims();
            let lib = format!("{TRAITS}{IMPLS}{family}");
            turn_in(&mut tc, "lib", &lib).expect("the library");
            tc.set_current_module(ModuleFullPath::from("test"));
            crate::program::test_support::seed_specific_import(
                &mut tc,
                &ModuleFullPath::from("lib"),
                &["ea"],
            );
            turn_in(&mut tc, "test", "(defn u [] (primitives/add-i64 1 (ea 3)))")
                .expect("the user");
            assert_every_view_is_dispatched(label, &tc);
            assert_eq!(scheme(&tc, "u").ty.to_string(), U_INT);
            let refused = turn_in(&mut tc, "test", "(defn w [] (primitives/str-len (ea 3)))")
                .expect_err("the twin");
            for name in MISMATCH {
                assert!(refused.contains(name), "{refused}");
            }
        });
    }
    legs.finish();
}

fn var(id: TypeId) -> Type {
    Type::Var(id)
}

/// A fixture with the flexible variables `vars`, each withheld.
fn seeded<const N: usize>() -> (crate::checker::TestFixture, [TypeId; N]) {
    let mut tc = crate::program::test_support::tc_with_prims();
    let vars = std::array::from_fn(|_| tc.env().fresh_var_id().1);
    tc.state.drain_withheld.extend(vars);
    (tc, vars)
}

fn unify(
    tc: &mut crate::checker::TestFixture,
    left: &Type,
    right: &Type,
    at: Span,
) -> Result<(), CranelispError> {
    let env = TypeCheckEnv::new(
        &tc.modules,
        &tc.next_id,
        &tc.module_aliases,
        &tc.prelude_fallback,
    );
    env.unify(
        &mut tc.state,
        crate::checker::Expected(left),
        crate::checker::Actual(right),
        at,
    )
}

fn drained(tc: &mut crate::checker::TestFixture) -> Result<(), CranelispError> {
    let env = TypeCheckEnv::new(
        &tc.modules,
        &tc.next_id,
        &tc.module_aliases,
        &tc.prelude_fallback,
    );
    env.drain_and_discharge(&mut tc.state, &ModuleCheckAccumulator::new())
}

fn obligation(at: u32, copies: &[(TypeId, TypeId)]) -> crate::checker::UseObligation {
    crate::checker::UseObligation {
        by: Vec::new(),
        bound: None,
        span: Span::new(at, at + 1),
        copies: copies.to_vec(),
        renaming: cranelisp_types::Subst::new(),
    }
}

// spec: spec/03-types.md §3.10 — OD5: uses in a cycle are discharged together
// and monomorphic, whatever the order of the list.
#[test]
fn od5_a_cycle_of_uses_shares_its_variables_in_every_order() {
    let mut legs = Legs::default();
    for order in permutations(&["a", "b", "c"].map(String::from)) {
        legs.run(order.join(" then "), || {
            // `a`'s image is the copy `y` takes of `b`, and `b`'s is `x`, the
            // copy of `a`. `p` is in no cycle; `c` reads the cycle.
            let (mut tc, [a, b, c, p, x, y, z, q]) = seeded();
            for (owner, image) in [(a, y), (b, x), (c, x)] {
                unify(&mut tc, &var(owner), &var(image), Span::SYNTHETIC).unwrap();
            }
            for use_ in &order {
                tc.state.use_obligations.push(match use_.as_str() {
                    "a" => obligation(1, &[(a, x), (p, q)]),
                    "b" => obligation(2, &[(b, y)]),
                    _ => obligation(3, &[(c, z)]),
                });
            }
            drained(&mut tc).expect("discharges");
            let of = |id| cranelisp_types::apply(&tc.state.subst, &var(id));
            assert_eq!(of(x), of(y), "the cycle's variables are shared");
            assert_ne!(of(z), of(x), "a use of the cycle has its own");
            assert_ne!(of(q), of(p), "a variable outside the cycle is renamed");
            let settled = |id| matches!(of(id), Type::Var(var) if tc.state.subst.is_settled(var));
            assert!(settled(p), "the owner's variable is settled");
            assert!(tc.state.use_obligations.is_empty());
            assert!(tc.state.drain_withheld.is_empty());
        });
    }
    legs.finish();
}

// spec: spec/03-types.md §3.5.1 — OD6: no binding changes a settled type.
#[test]
fn od6_a_settled_variable_is_bound_by_nothing() {
    let mut legs = Legs::default();
    for (label, renamed) in [("quantified", false), ("renamed", true)] {
        let start = || {
            let (mut tc, [settled, flexible, owner]) = seeded();
            if renamed {
                tc.state.subst.rename_for_discharge(
                    [settled],
                    &cranelisp_types::Subst::new(),
                    || Type::Int,
                );
            } else {
                tc.state.subst.quantify(&var(settled), &HashSet::new());
            }
            (tc, settled, flexible, owner)
        };
        legs.run(format!("{label}, bound by an item"), || {
            let (mut tc, settled, _, owner) = start();
            unify(&mut tc, &var(owner), &Type::Int, Span::SYNTHETIC).unwrap();
            tc.state
                .use_obligations
                .push(obligation(7, &[(owner, settled)]));
            let error = drained(&mut tc).expect_err("a settled type changed");
            assert_eq!(error.message(), crate::unify::SETTLED_TYPE_CHANGED);
            assert_eq!(error.span(), Span::new(7, 8), "located at the item");
        });
        for flexible_first in [true, false] {
            legs.run(format!("{label}, met by a flexible variable"), || {
                let (mut tc, settled, flexible, _) = start();
                let (left, right) = if flexible_first {
                    (flexible, settled)
                } else {
                    (settled, flexible)
                };
                unify(&mut tc, &var(left), &var(right), Span::SYNTHETIC).expect("binds");
                let of = |id| cranelisp_types::apply(&tc.state.subst, &var(id));
                assert_eq!(of(flexible), var(settled));
                assert_eq!(of(settled), var(settled));
            });
        }
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.8 — OD9: two bounds whose receivers become equal
// only through a third's binding decide each other's.
#[test]
fn od9_bounds_are_normalised_to_a_fixed_point() {
    let (mut tc, [r1, r2, result, s]) = seeded();
    for (at, subject, binding) in [
        (1, r1, Type::Int),
        (2, r2, var(result)),
        (3, s, var(r1)),
        (4, s, var(r2)),
    ] {
        tc.state.active_constraints.add(
            subject,
            cranelisp_types::TraitBound {
                trait_name: FQTraitName::new(ModuleFullPath::from("test"), "Lookup".into()),
                binding: Some(binding),
            },
            Span::new(at, at + 1),
        );
    }
    let env = TypeCheckEnv::new(
        &tc.modules,
        &tc.next_id,
        &tc.module_aliases,
        &tc.prelude_fallback,
    );
    assert!(
        env.normalise_bounds(&mut tc.state, Span::SYNTHETIC)
            .unwrap()
    );
    assert_eq!(
        cranelisp_types::apply(&tc.state.subst, &var(result)),
        Type::Int
    );
    assert!(
        !env.normalise_bounds(&mut tc.state, Span::SYNTHETIC)
            .unwrap()
    );
}

/// `P`, whose parameter is what `w1` returns, on `Int` at `Int` and on `Bool`
/// at `String`; `w2` returns `self`, `zself` too, of a trait without one.
const BOUND_WORLD: &str = "(deftype (Box a) (Bx [:a v]))\n\
     (deftype (Pair a b) (Pr [:a l :b r]))\n\
     (deftrait Self1 (zself [self] (let [k 1] self)))\n\
     (impl Self1 primitives/Int)\n\
     (defn need-bool [:primitives/Bool x] 1)\n";
const BOUND_P: &str = "(deftrait (P [a]) (w1 [self] a) (w2 [self] (let [k 1] self)))";
const P_AT_INT: &str = "(impl P primitives/Int (defn w1 [x] 5))";
const P_AT_BOOL: &str = "(impl P primitives/Bool (defn w1 [x] \"abcd\"))";
const ID2: &str = "(defn id2 ([x] x) ([x y] x))";
const G_ID2: &str = "(defn g [:(P b) x] (id2 x))";
const G_W2: &str = "(defn g [:(P b) x] (w2 x))";
const INTERNAL: &str = "internal";

/// `check` on every order of `forms`, after the world and with it last.
fn in_every_order(
    legs: &mut Legs,
    label: &str,
    forms: &[&str],
    check: impl Fn(Result<crate::checker::TestFixture, String>),
) {
    let owned: Vec<String> = forms.iter().map(ToString::to_string).collect();
    let sources = permutations(&owned)
        .into_iter()
        .map(|order| format!("{BOUND_WORLD}{}\n", order.join("\n")))
        .chain([format!("{}\n{BOUND_WORLD}", owned.join("\n"))]);
    for (index, source) in sources.enumerate() {
        legs.run(format!("{label}, order {index}"), || {
            let mut tc = crate::program::test_support::tc_with_prims();
            check(turn(&mut tc, &source).map(|()| tc));
        });
    }
}

/// Accepted in every order, `u` an `Int`.
fn u_is_int(legs: &mut Legs, label: &str, forms: &[&str]) {
    in_every_order(legs, label, forms, |checked| {
        let tc = checked.unwrap_or_else(|message| panic!("refused: {message}"));
        assert_eq!(result_of(&tc, "u"), Type::Int);
    });
}

/// Refused in every order with each of `texts`, and not with an internal one.
fn refused_with(legs: &mut Legs, label: &str, forms: &[&str], texts: &[&str]) {
    in_every_order(legs, label, forms, |checked| {
        let message = checked.err().expect("refused");
        assert!(!message.contains(INTERNAL), "{message}");
        for text in texts {
            assert!(message.contains(text), "`{text}`: {message}");
        }
    });
}

// spec: spec/07-traits.md §7.4.1, §7.1.5 — SR1a: a use of a function whose
// result the drain decides to be a parameter with an open bound is accepted.
#[test]
fn sr1a_an_open_bound_survives_a_result_the_drain_decides() {
    let mut legs = Legs::default();
    let used = "(defn u [] (primitives/add-i64 (g 3) 1))";
    u_is_int(&mut legs, "id2", &[BOUND_P, P_AT_INT, ID2, G_ID2, used]);
    u_is_int(&mut legs, "a default", &[BOUND_P, P_AT_INT, G_W2, used]);
    u_is_int(
        &mut legs,
        "inside a type",
        &[
            BOUND_P,
            P_AT_INT,
            ID2,
            "(defn g [:(P b) x] (Bx (id2 x)))",
            "(defn u [] (match (g 3) [(Bx v) (primitives/add-i64 v 1)]))",
        ],
    );
    u_is_int(
        &mut legs,
        "dropped",
        &[
            BOUND_P,
            P_AT_INT,
            ID2,
            G_ID2,
            "(defn u [] (let [k (g 3)] 1))",
        ],
    );
    u_is_int(
        &mut legs,
        "a plain trait's default",
        &[
            BOUND_P,
            P_AT_INT,
            "(defn g [:Self1 :(P b) x] (zself x))",
            used,
        ],
    );
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1, §7.3.6 — SR1b: two uses at two bindings
// keep one each, and a use's binding stays tied to what `g` returns.
#[test]
fn sr1b_each_use_has_its_own_binding() {
    let mut legs = Legs::default();
    for (label, g) in [
        ("id2", "(defn g [:(P b) x] (Pr (id2 x) (w1 x)))"),
        ("a default", "(defn g [:(P b) x] (Pr (w2 x) (w1 x)))"),
    ] {
        let at_int = "(match (g 3) [(Pr l r) (primitives/add-i64 l r)])";
        let at_bool = "(match (g true) [(Pr l r) (if l (primitives/str-len r) (need-bool l))])";
        u_is_int(
            &mut legs,
            &format!("{label}, both read"),
            &[BOUND_P, P_AT_INT, ID2, g, &format!("(defn u [] {at_int})")],
        );
        u_is_int(
            &mut legs,
            &format!("{label}, two bindings"),
            &[
                BOUND_P,
                &format!("{P_AT_INT}\n{P_AT_BOOL}\n{ID2}"),
                g,
                &format!("(defn u [] (primitives/add-i64 {at_int} {at_bool}))"),
            ],
        );
        refused_with(
            &mut legs,
            &format!("{label}, the binding read as a Bool"),
            &[
                BOUND_P,
                P_AT_INT,
                ID2,
                g,
                "(defn u [] (match (g 3) [(Pr l r) (need-bool r)]))",
            ],
            &["Bool", "Int", "(spec §7.8)"],
        );
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1 — SR1c: a bounded caller publishes a bound
// that holds a variable of its own.
#[test]
fn sr1c_a_bounded_callers_bound_holds_its_own_variable() {
    let mut legs = Legs::default();
    for (label, g) in [("id2", G_ID2), ("a default", G_W2)] {
        in_every_order(
            &mut legs,
            label,
            &[BOUND_P, P_AT_INT, ID2, g, "(defn h [:(P c) y] (g y))"],
            |checked| {
                let tc = checked.unwrap_or_else(|message| panic!("refused: {message}"));
                let [g, h] = ["g", "h"].map(|name| scheme(&tc, name));
                let bounds: Vec<_> = h.constraints.values().flatten().collect();
                let [bound] = bounds[..] else {
                    panic!("one bound: {h:?}");
                };
                let Some(Type::Var(binding)) = bound.binding else {
                    panic!("a variable: {h:?}");
                };
                assert!(h.type_vars.contains(&binding), "its own: {h:?}");
                assert!(!g.type_vars.contains(&binding), "not `g`'s: {g:?} {h:?}");
            },
        );
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1 — SR1c: a late bound whose binding is
// another parameter's variable keeps the two one in the caller's type.
#[test]
fn sr1c_a_late_bound_keeps_its_binding_and_a_parameter_one() {
    let mut legs = Legs::default();
    in_every_order(
        &mut legs,
        "the binding is what `h` returns",
        &[
            BOUND_P,
            "(deftrait Z (zz [self] primitives/Int))",
            ID2,
            "(defn f ([x] (Pr (id2 x) (w1 x))) ([x y] (Pr x y)))",
            "(defn g [x :Z q] (match (f x) [(Pr l r) (if true r q)]))",
            "(defn h [a c] (g a c))",
        ],
        |checked| {
            let tc = checked.unwrap_or_else(|message| panic!("refused: {message}"));
            let h = scheme(&tc, "h");
            let Type::Fn(params, result) = &h.ty else {
                panic!("a function: {h:?}");
            };
            let [Type::Var(a), Type::Var(c)] = params[..] else {
                panic!("two variables: {h:?}");
            };
            assert_eq!(**result, Type::Var(c), "{h:?}");
            let bound = |var: TypeId| {
                let [bound] = &h.constraints[&var][..] else {
                    panic!("one bound: {h:?}");
                };
                (bound.trait_name.name.to_string(), bound.binding.clone())
            };
            assert_eq!(bound(a), ("P".to_string(), Some(Type::Var(c))), "{h:?}");
            assert_eq!(bound(c), ("Z".to_string(), None), "{h:?}");
        },
    );
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1, §7.8 — SR1d: a use at a wrong type is a
// mismatch, and one that fixes the binding to another type has §7.8's text.
#[test]
fn sr1d_a_wrong_use_is_refused_in_its_own_words() {
    let mut legs = Legs::default();
    for (label, g) in [("id2", G_ID2), ("a default", G_W2)] {
        refused_with(
            &mut legs,
            &format!("{label}, the result as a String"),
            &[
                BOUND_P,
                P_AT_INT,
                ID2,
                g,
                "(defn u [] (primitives/str-len (g 3)))",
            ],
            &["type mismatch", "String", "Int"],
        );
        refused_with(
            &mut legs,
            &format!("{label}, another binding"),
            &[
                BOUND_P,
                P_AT_INT,
                ID2,
                g,
                "(defn h [:(P primitives/String) y] (g y))",
                "(defn u [] (h 3))",
            ],
            &["String", "Int", "(spec §7.8)"],
        );
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1; spec/03-types.md §3.10 — SR1e: the bound a
// discharge takes to a use names the use's own copy of its binding, and what a
// cycle shares as it stands. SR1c's late bound shows a wrong name in a
// published type; where the use has the bound from its definition's type too,
// that one hides it.
#[test]
fn sr1e_a_discharged_bound_names_the_uses_own_binding() {
    let mut legs = Legs::default();
    for cycle in [false, true] {
        legs.run(format!("in a cycle: {cycle}"), || {
            let (mut tc, [result, copy, receiver, binding, own, other]) = seeded();
            tc.state.drain_withheld.remove(&own);
            unify(&mut tc, &var(result), &var(receiver), Span::SYNTHETIC).unwrap();
            // Settled, as a parameter is: only its binding can be shared.
            tc.state.subst.quantify(&var(receiver), &HashSet::new());
            let mut use_ = obligation(1, &[(result, copy)]);
            if cycle {
                // The use's copy is in its own image, so the two are shared.
                unify(&mut tc, &var(other), &var(binding), Span::SYNTHETIC).unwrap();
                use_.copies.push((other, binding));
            } else {
                tc.state.drain_withheld.remove(&binding);
                tc.state.subst.quantify(&var(binding), &HashSet::new());
            }
            for named in [binding, other] {
                use_.renaming.insert(named, var(own));
            }
            tc.state.body_constraints.add(
                receiver,
                cranelisp_types::TraitBound {
                    trait_name: FQTraitName::new(ModuleFullPath::from("test"), "P".into()),
                    binding: Some(var(binding)),
                },
                Span::SYNTHETIC,
            );
            tc.state.use_obligations.push(use_);
            drained(&mut tc).expect("discharges");
            let of = |id| cranelisp_types::apply(&tc.state.subst, &var(id));
            let bounds: Vec<Type> = tc
                .state
                .body_constraints
                .all()
                .filter(|(subject, _)| of(**subject) == of(copy))
                .flat_map(|(_, bounds)| bounds.iter().filter_map(|bound| bound.binding.clone()))
                .map(|ty| cranelisp_types::apply(&tc.state.subst, &ty))
                .collect();
            let expected = if cycle { of(binding) } else { of(own) };
            assert_eq!(bounds, [expected]);
        });
    }
    legs.finish();
}

const LATE_IMPLS: &str = "(impl P primitives/Int (defn w1 [x] 5))\n\
     (impl P primitives/Bool (defn w1 [x] \"abcd\"))";
const LATE_P: &str = "(deftrait (P [a]) (w1 [self] a))";
/// `f`'s one-parameter form brings `P` to its caller when it is selected.
const LATE_F: &str = "(defn f ([x] (let [k (w1 x)] (id2 x))) ([x y] x))";
const LATE_G: &str = "(defn g [x] (f x))";
const FIXED: &str = "(spec §7.8)";

/// A trait of containers, a form that supplies a default argument, and what
/// calls it.
const COLL: &str = "(deftrait (Coll [a]) (size [self] primitives/Int) (head [self] a))\n\
     (deftype IntBag (IntBag [:primitives/Int a :primitives/Int b]))\n\
     (deftype Name (Name [:primitives/String s]))";
const COLL_IMPLS: &str = "(impl Coll IntBag (defn size [x] 2) \
       (defn head [x] (match x [(IntBag p q) p])))\n\
     (impl Coll Name (defn size [x] (match x [(Name s) (primitives/str-len s)])) \
       (defn head [x] (match x [(Name s) s])))";
const TOTAL: &str = "(defn total ([xs] (total xs 10)) ([xs n] (primitives/add-i64 n (size xs))))";
const REPORT: &str = "(defn report [xs] (total xs))";

/// The one bound of `name`'s published type, on a variable of its own.
fn one_bound(tc: &crate::checker::TestFixture, name: &str) -> cranelisp_types::TraitBound {
    let scheme = scheme(tc, name);
    let bounds: Vec<_> = scheme.constraints.iter().collect();
    let [(subject, bounds)] = bounds[..] else {
        panic!("one bounded variable: {scheme:?}");
    };
    assert!(scheme.type_vars.contains(subject), "quantified: {scheme:?}");
    let [bound] = &bounds[..] else {
        panic!("one bound: {scheme:?}");
    };
    bound.clone()
}

/// The published type of `name` still quantifies its bound's binding.
fn binding_is_quantified(tc: &crate::checker::TestFixture, name: &str) {
    let bound = one_bound(tc, name);
    let Some(Type::Var(binding)) = bound.binding else {
        panic!("a variable: {bound:?}");
    };
    let scheme = scheme(tc, name);
    assert!(scheme.type_vars.contains(&binding), "{scheme:?}");
}

// spec: spec/07-traits.md §7.4.1, §7.1.5 — LB1: a bound that the drain brings
// to a function gives each of its uses a binding of its own.
#[test]
fn lb1_a_late_bound_gives_each_use_its_own_binding() {
    let mut legs = Legs::default();
    let at_int = "(g 3)";
    let at_bool = "(if (g true) 1 0)";
    for (label, g) in [
        ("bare", LATE_G),
        ("a written variable", "(defn g [:a x] (f x))"),
    ] {
        for (first, second) in [(at_int, at_bool), (at_bool, at_int)] {
            u_is_int(
                &mut legs,
                &format!("{label}, {first} first"),
                &[
                    LATE_P,
                    &format!("{LATE_IMPLS}\n{ID2}"),
                    LATE_F,
                    g,
                    &format!("(defn u [] (primitives/add-i64 {first} {second}))"),
                ],
            );
        }
    }
    refused_with(
        &mut legs,
        "a type with no implementation",
        &[
            LATE_P,
            LATE_IMPLS,
            ID2,
            LATE_F,
            LATE_G,
            "(defn u [] (g \"s\"))",
        ],
        &["String", "P"],
    );
    let report = |u: &str| [COLL, COLL_IMPLS, TOTAL, REPORT, u].map(String::from);
    let one = report("(defn u [] (report (IntBag 3 4)))");
    let two =
        report("(defn u [] (primitives/add-i64 (report (IntBag 3 4)) (report (Name \"abcd\"))))");
    for (label, forms) in [("one use", one), ("two uses", two)] {
        let forms = forms.each_ref().map(String::as_str);
        in_every_order(&mut legs, &format!("report, {label}"), &forms, |checked| {
            let tc = checked.unwrap_or_else(|message| panic!("refused: {message}"));
            assert_eq!(result_of(&tc, "u"), Type::Int);
            binding_is_quantified(&tc, "report");
            staged_turn_in(&tc, "test", "(defn v [] (report (Name \"abcd\")))")
                .expect("the other type, later");
        });
    }
    let first_of = [
        (
            "the Int as a String",
            "(primitives/str-len (first-of (IntBag 3 4)))",
        ),
        (
            "the String as an Int",
            "(primitives/add-i64 1 (first-of (Name \"abcd\")))",
        ),
        (
            "both uses, one read wrongly",
            "(primitives/add-i64 (first-of (IntBag 3 4)) (first-of (Name \"abcd\")))",
        ),
    ];
    for (label, read) in first_of {
        refused_with(
            &mut legs,
            label,
            &[
                COLL,
                COLL_IMPLS,
                "(defn head-or ([xs] (head xs)) ([xs d] d))",
                "(defn first-of [xs] (head-or xs))",
                &format!("(defn u [] {read})"),
            ],
            &["Int", FIXED],
        );
    }
    legs.finish();
}

const SECOND_WORLD: &str = "(deftrait Z (zed [self] primitives/Int))\n\
     (impl Z primitives/Int (defn zed [x] 1))\n\
     (impl Z primitives/Bool (defn zed [x] 1))\n\
     (defn id2 ([x] x) ([x y] x))\n\
     (defn lt [y] (id2 y))\n\
     (defn lt2 [y] (lt y))";

/// The legs of LB2 and LB2b over `body`, the forms that define `name`: its
/// second requirement fixes the binding, wherever it is seen.
fn second_requirement(legs: &mut Legs, label: &str, name: &str, helpers: &[&str], body: &str) {
    for x in [":Z x", "x"] {
        let defined = body.replace("@", x);
        let world = format!("{LATE_P}\n{LATE_IMPLS}\n{SECOND_WORLD}\n(defn lt3 [y] (lt2 y))");
        let with = |use_: &str| -> Vec<String> {
            [world.as_str()]
                .iter()
                .chain(helpers)
                .chain([&defined.as_str(), &use_])
                .filter(|form| !form.is_empty())
                .map(ToString::to_string)
                .collect()
        };
        let label = format!("{label}, [{x}]");
        let alone = with("");
        let alone: Vec<&str> = alone.iter().map(String::as_str).collect();
        in_every_order(legs, &format!("{label}, published"), &alone, |checked| {
            let tc = checked.unwrap_or_else(|message| panic!("refused: {message}"));
            let scheme = scheme(&tc, name);
            let bounds: Vec<_> = scheme
                .constraints
                .values()
                .flatten()
                .filter(|bound| bound.trait_name.name == "P")
                .collect();
            assert!(!bounds.is_empty(), "bounded: {scheme:?}");
            for bound in bounds {
                assert_eq!(bound.binding, Some(Type::Int), "{scheme:?}");
            }
        });
        let good = with(&format!("(defn u [] ({name} 3))"));
        let good: Vec<&str> = good.iter().map(String::as_str).collect();
        u_is_int(legs, &format!("{label}, at Int"), &good);
        for (leg, use_) in [
            ("at Bool", format!("(defn u [] ({name} true))")),
            (
                "h",
                format!("(defn h [:(P primitives/String) y] ({name} y))"),
            ),
        ] {
            let bad = with(&use_);
            let bad: Vec<&str> = bad.iter().map(String::as_str).collect();
            refused_with(legs, &format!("{label}, {leg}"), &bad, &["String"]);
        }
    }
}

// spec: spec/07-traits.md §7.4.1, §7.8 — LB2: a second bound that arrives after
// the first fixes the binding for every use.
#[test]
fn lb2_a_second_late_bound_fixes_the_binding() {
    let mut legs = Legs::default();
    second_requirement(
        &mut legs,
        "sel",
        "g",
        &[
            LATE_F,
            "(defn sel ([a :primitives/Int b] (let [k (primitives/add-i64 (w1 a) b)] (id2 a))) \
               ([a :primitives/String b] (let [k (w1 a)] (id2 a))))",
        ],
        "(defn g [@] (let [m (sel x (lt3 7))] (f x)))",
    );
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1, §7.8 — LB2b: so does a waiting call that
// takes the binding itself.
#[test]
fn lb2b_a_waiting_call_on_the_binding_fixes_it() {
    let mut legs = Legs::default();
    second_requirement(
        &mut legs,
        "sel3",
        "g2",
        &[
            "(defn fp ([x] (Pr (id2 x) (w1 x))) ([x y] (Pr x y)))",
            "(defn sel3 ([:primitives/Int a :primitives/Int b] b) \
               ([:primitives/Int a :primitives/String b] 1))",
        ],
        "(defn g2 [@] (match (fp x) [(Pr l r) (let [m (sel3 r (lt3 7))] l)]))",
    );
    // Through a function of one form no waiting call holds the receiver and
    // the binding together: only the bound joins the two. Each link of `lk3`
    // has a call of its own, so that it is decided no sooner than `fw`.
    second_requirement(
        &mut legs,
        "sel3, through a function",
        "g2",
        &[
            "(defn fp ([x] (Pr (id2 x) (w1 x))) ([x y] (Pr x y)))\n(defn fw [x] (fp x))",
            "(defn sel3 ([:primitives/Int a :primitives/Int b] b) \
               ([:primitives/Int a :primitives/String b] 1))\n\
             (defn lk [y] (id2 (lt3 y)))\n(defn lk2 [y] (id2 (lk y)))\n\
             (defn lk3 [y] (id2 (lk2 y)))",
        ],
        "(defn g2 [@] (match (fw x) [(Pr l r) (let [m (sel3 r (lk3 7))] l)]))",
    );
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1; spec/03-types.md §3.10 — LB3: two late
// bounds, one through two functions, and one in a recursive group.
#[test]
fn lb3_late_bounds_together_in_a_chain_and_in_a_group() {
    let mut legs = Legs::default();
    let both = "(defn u [] (primitives/add-i64 (g 3) (if (g true) 1 0)))";
    let impls = format!("{LATE_IMPLS}\n{ID2}");
    u_is_int(
        &mut legs,
        "two bounds",
        &[
            LATE_P,
            &format!(
                "{impls}\n(deftrait (P2 [a]) (w2b [self] a))\n\
                 (impl P2 primitives/Int (defn w2b [x] \"s\"))\n\
                 (impl P2 primitives/Bool (defn w2b [x] 7))"
            ),
            "(defn f ([x] (let [k (w1 x) j (w2b x)] (id2 x))) ([x y] x))",
            LATE_G,
            both,
        ],
    );
    u_is_int(
        &mut legs,
        "through two functions",
        &[
            LATE_P,
            &impls,
            LATE_F,
            "(defn g2 [x] (f x))\n(defn g [x] (f (g2 x)))",
            both,
        ],
    );
    u_is_int(
        &mut legs,
        "mutual recursion",
        &[
            LATE_P,
            &impls,
            LATE_F,
            "(defn ga [x] (if true (f x) (gb x)))\n(defn gb [x] (if true (f x) (ga x)))",
            "(defn u [] (primitives/add-i64 (ga 3) (if (gb true) 1 0)))",
        ],
    );
    for first in [true, false] {
        legs.run(format!("a cycle, built, {first}"), || {
            // The first use's image is `receiver`, bounded at `y`, the copy of
            // the second, whose image is `x`, the copy of the first.
            let (mut tc, [a, x, b, y, receiver]) = seeded();
            unify(&mut tc, &var(a), &var(receiver), Span::SYNTHETIC).unwrap();
            unify(&mut tc, &var(b), &var(x), Span::SYNTHETIC).unwrap();
            tc.state.body_constraints.add(
                receiver,
                cranelisp_types::TraitBound {
                    trait_name: FQTraitName::new(ModuleFullPath::from("test"), "P".into()),
                    binding: Some(var(y)),
                },
                Span::SYNTHETIC,
            );
            let mut uses = vec![obligation(1, &[(a, x)]), obligation(2, &[(b, y)])];
            if !first {
                uses.reverse();
            }
            tc.state.use_obligations = uses;
            drained(&mut tc).expect("discharges");
            let of = |id| cranelisp_types::apply(&tc.state.subst, &var(id));
            assert_eq!(of(x), of(receiver));
            assert_eq!(of(y), of(x));
            let Type::Var(shared) = of(y) else {
                panic!("a variable");
            };
            assert!(!tc.state.subst.is_settled(shared), "the group's own");
        });
    }
    for rigid in [false, true] {
        legs.run(format!("kept by its owner, rigid: {rigid}"), || {
            // The bound's binding is the use's own copy of `p`; or it is open
            // on a rigid receiver, which reach joins to nothing.
            let (mut tc, [a, x, p, q, receiver, open]) = seeded();
            unify(&mut tc, &var(a), &var(receiver), Span::SYNTHETIC).unwrap();
            let kept = if rigid { open } else { q };
            if rigid {
                tc.state.abstract_vars.insert(receiver);
            }
            tc.state.body_constraints.add(
                receiver,
                cranelisp_types::TraitBound {
                    trait_name: FQTraitName::new(ModuleFullPath::from("test"), "P".into()),
                    binding: Some(var(kept)),
                },
                Span::SYNTHETIC,
            );
            tc.state.use_obligations = vec![obligation(1, &[(a, x), (p, q)])];
            drained(&mut tc).expect("discharges");
            let of = |id| cranelisp_types::apply(&tc.state.subst, &var(id));
            assert_ne!(of(x), of(receiver), "the use has its own receiver");
            let Type::Var(subject) = of(x) else {
                panic!("a variable");
            };
            let bounds = tc.state.body_constraints.all();
            let bindings: Vec<Type> = bounds
                .filter(|(var, _)| **var == subject)
                .flat_map(|(_, bounds)| bounds.iter().filter_map(|bound| bound.binding.clone()))
                .map(|ty| cranelisp_types::apply(&tc.state.subst, &ty))
                .collect();
            assert_eq!(bindings, [of(kept)]);
        });
    }
    legs.finish();
}
