//! Rows BS11 and BS12 of `design/typecheck/traits.md` §3.11, "The cost of one
//! judgement": its work grows with the depth of the type, and what it has kept
//! changes no verdict and no text.

use std::cell::RefCell;

use super::super::{Judgement, Reading, TraitSatisfaction};
use super::*;
use cranelisp_types::{FQTraitName, FQTypeName, TraitName, TypeName};

/// The work of one judgement.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
struct Counts {
    matched: usize,
    asked: usize,
}

thread_local! {
    /// The work of every judgement on this thread, in order. One ends before the
    /// next begins.
    static JUDGEMENTS: RefCell<Vec<Counts>> = const { RefCell::new(Vec::new()) };
}

pub(in crate::traits::target) fn began() {
    JUDGEMENTS.with_borrow_mut(|all| all.push(Counts::default()));
}

pub(in crate::traits::target) fn matched() {
    JUDGEMENTS.with_borrow_mut(|all| all.last_mut().expect("one began").matched += 1);
}

pub(in crate::traits::target) fn asked() {
    JUDGEMENTS.with_borrow_mut(|all| all.last_mut().expect("one began").asked += 1);
}

/// The judgements that `work` makes.
fn judgements(work: impl FnOnce()) -> Vec<Counts> {
    JUDGEMENTS.take();
    work();
    JUDGEMENTS.take()
}

fn nested(depth: usize, level: impl Fn(String) -> String, innermost: &str) -> String {
    (0..depth).fold(innermost.to_string(), |value, _| level(value))
}

fn boxes(depth: usize, innermost: &str) -> String {
    nested(depth, |value| format!("(Bx {value})"), innermost)
}

const EF: &str =
    "(deftrait E (ee [self] primitives/Int))\n(deftrait F (ff [self] primitives/Int))\n";
const SCALARS: &str =
    "(impl E primitives/Int (defn ee [x] 8))\n(impl F primitives/Int (defn ff [x] 8))\n";

/// Two bounds on one payload in each: `E` written, and `F` by the body.
fn branching() -> String {
    format!(
        "{SCALARS}(impl E (Box :E a) (defn ee [x] (match x [(Bx v) (let [k (ff v)] 8)])))\n\
         (impl F (Box :E a) (defn ff [x] (match x [(Bx v) (let [k (ff v)] 8)])))\n"
    )
}

/// The greatest judgement of `uses` over `implemented`, at each depth in rising
/// order: a work that doubles is stopped at the first.
fn assert_work(
    place: Place,
    [declared, implemented]: [&str; 2],
    uses: impl Fn(usize) -> String,
    work: impl Fn(usize) -> [usize; 2],
) {
    for depth in [4, 8, 16, 32] {
        let program = Program::new(declared, implemented, uses(depth));
        let greatest = judgements(|| drop(program.accepted(place)))
            .into_iter()
            .max_by_key(|counts| counts.asked)
            .expect("a judgement");
        assert_eq!(
            [greatest.matched, greatest.asked],
            work(depth),
            "depth {depth}"
        );
    }
}

// spec: spec/03-types.md §3.3.4; spec/07-traits.md §7.3.6 — BS11: the work of
// one judgement is linear in the depth of the type, whatever the bounds that fall
// on one part of it.
#[test]
fn bs11_one_judgement_is_linear_in_the_depth() {
    let g = |depth| format!("{G}(defn u [] (g {}))\n", boxes(depth, "3"));
    let branching = branching();
    let mut legs = Legs::default();
    for place in PLACES {
        legs.run(format!("two bounds on one part, {place:?}"), || {
            assert_work(place, [EF, &branching], g, |n| [2 * n - 1, 4 * n - 1]);
        });
        let one = format!("{SCALARS}(impl E (Box :E a) (defn ee [x] 8))\n");
        legs.run(format!("one trait, {place:?}"), || {
            assert_work(place, [EF, &one], g, |n| [n, n + 1]);
        });
        let crossed = format!(
            "{SCALARS}(impl E (Box :F a) (defn ee [x] 8))\n(impl F (Box :E a) (defn ff [x] 8))\n"
        );
        legs.run(format!("one bound on each part, {place:?}"), || {
            assert_work(place, [EF, &crossed], g, |n| [n, n + 1]);
        });
        let pair = "(match x [(Pr v w) (let [k (ff v) j (ff w)] 8)])";
        let two = format!(
            "{SCALARS}(impl E (P :E a :E b) (defn ee [x] {pair}))\n\
             (impl F (P :E a :E b) (defn ff [x] {pair}))\n"
        );
        let pairs = |depth| {
            let value = nested(depth, |value| format!("(Pr {value} 3)"), "3");
            format!("{G}(defn u [] (g {value}))\n")
        };
        legs.run(format!("two parameters, {place:?}"), || {
            assert_work(place, [EF, &two], pairs, |n| [2 * n - 1, 8 * n - 3]);
        });
        let fk = "(deftrait F (ff [self] primitives/Int))\n(deftrait (K [r]) (kk [self] r))\n";
        let bindings = "(impl F primitives/Int (defn ff [x] 8))\n\
            (impl K primitives/Int (defn kk [x] 8))\n\
            (impl F (Box :F a) (defn ff [x] (match x [(Bx v) (let [k (kk v)] 8)])))\n\
            (impl K (Box :(K r) a) (defn kk [x] (match x [(Bx v) (ff v)])))\n";
        let gf = |depth| format!("(defn g [:F x] 5)\n(defn u [] (g {}))\n", boxes(depth, "3"));
        // A target of this cluster has `K` as written, and again as the method's
        // scheme repeats it with its own `r`; a live one is read from its
        // methods alone.
        let repeated = matches!(place, Before | After);
        legs.run(format!("a bound with a binding, {place:?}"), || {
            assert_work(place, [fk, bindings], gf, |n| {
                [2 * n - 1, if repeated { 5 * n - 2 } else { 4 * n - 1 }]
            });
        });
    }
    legs.run("in a choice", || {
        for depth in [4, 8, 16, 32] {
            let lib = format!("{TYPES}{EF}{branching}");
            let tc = contested_world(
                &lib,
                "(defn pk [:E x] 1)\n",
                "(defn pk [:Other x] \"two\")\n(deftrait Other (oo [self] primitives/Int))\n",
            );
            let use_ = format!("{WHICH}(defn u [] (which (pk {})))\n", boxes(depth, "3"));
            let all = judgements(|| {
                let table = staged_turn_in(&tc, "test", &use_).expect("one candidate");
                assert_eq!(chosen(&table, "u"), "first");
            });
            let greatest = all
                .iter()
                .max_by_key(|counts| counts.asked)
                .expect("a judgement");
            assert_eq!(
                [greatest.matched, greatest.asked],
                [2 * depth - 1, 4 * depth - 1]
            );
        }
    });
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1 — BS11: a direct call mints one instance for
// each level, and each bound of it is one judgement.
#[test]
fn bs11_a_direct_call_judges_twice_for_each_level() {
    for (depth, work) in [(4, [8, 18, 44]), (8, [16, 98, 212]), (32, [64, 1922, 3908])] {
        let used = format!("(defn u [] (ee {}))\n", boxes(depth, "3"));
        let program = Program::new(EF, &branching(), used);
        let mut tc = world(&[(
            "lib",
            &format!("{}{}", program.declared, program.implemented),
        )]);
        seed_glob_import(&mut tc, &module("lib"));
        let all = judgements(|| {
            staged_turn_in(&tc, "test", &program.used).expect("it fits");
        });
        let matched: usize = all.iter().map(|counts| counts.matched).sum();
        let asked: usize = all.iter().map(|counts| counts.asked).sum();
        assert_eq!([all.len(), matched, asked], work, "depth {depth}");
    }
}

// spec: spec/07-traits.md §7.3.6, §7.8 — BS12: a part judged before under another
// trait, another type or another binding is judged again, and the refusal and
// its text are those of the first part that fails.
#[test]
fn bs12_what_a_judgement_keeps_changes_no_verdict() {
    let mut legs = Legs::default();
    let branching = branching();
    for depth in [4, 16] {
        for place in PLACES {
            legs.run(format!("innermost, depth {depth}, {place:?}"), || {
                let call = format!("(g {})", boxes(depth, "true"));
                let used = format!("{G}(defn u [] {call})\n");
                Program::new(EF, &branching, used).refused(
                    place,
                    &requires("E", "primitives/Bool", "E", BOX_A),
                    &call,
                );
            });
        }
    }
    let exact = |of: &str, method: &str, ty: &str| {
        format!("(impl {of} (Box primitives/{ty}) (defn {method} [x] 8))\n")
    };
    let k = "(deftrait (K [r]) (kk [self] r))\n";
    let outer = |a: &str, b: &str| format!("(impl O (P {a} a {b} b) (defn oo [x] 8))\n");
    let o = "(deftrait O (oo [self] primitives/Int))\n";
    let p_ab = "(main/P a b)";
    for (label, declared, implemented, refused, text) in [
        (
            "another trait",
            format!("{EF}{o}"),
            exact("E", "ee", "Int") + &exact("F", "ff", "Bool") + &outer(":E", ":F"),
            "(Pr (Bx 3) (Bx 3))",
            requires("F", BOX_INT, "O", p_ab),
        ),
        (
            "another type",
            format!("{EF}{o}"),
            exact("E", "ee", "Int") + &outer(":E", ":E"),
            "(Pr (Bx 3) (Bx true))",
            requires("E", BOX_BOOL, "O", p_ab),
        ),
        (
            "another binding",
            format!("{k}{o}"),
            exact("K", "kk", "Int") + &outer(":(K primitives/Int)", ":(K primitives/String)"),
            "(Pr (Bx 3) (Bx 3))",
            format!(
                "the impl of trait main/K for {BOX_INT} does not fix its variable to \
                 primitives/String (spec §7.8), which the implementation of `main/O` for \
                 `{p_ab}` requires"
            ),
        ),
    ] {
        for place in PLACES {
            legs.run(format!("{label}, {place:?}"), || {
                let call = format!("(g {refused})");
                let used = format!("(defn g [:O x] 5)\n(defn u [] {call})\n");
                Program::new(&declared, &implemented, used).refused(place, &text, &call);
            });
        }
    }
    legs.run("an open part, asked twice", || {
        let lib = format!("{TYPES}{EF}{}", exact("E", "ee", "Int"));
        let tc = world(&[("lib", &lib)]);
        let of = FQTraitName::new(module("lib"), TraitName::from("E"));
        let boxed = FQTypeName::new(module("lib"), TypeName::from("Box"));
        let open = Type::ADT(boxed, vec![Type::Var(9_999)]);
        let mut judgement = Judgement::new(Reading::Known, &[]);
        for _ in 0..2 {
            assert_eq!(
                tc.env()
                    .judge_bound(&tc.state, &of, None, &open, &mut judgement),
                TraitSatisfaction::Undetermined
            );
        }
    });
    legs.finish();
}
