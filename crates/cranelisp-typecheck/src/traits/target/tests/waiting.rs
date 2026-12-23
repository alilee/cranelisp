//! Rows WE1–WE5, WE7 and WE8 of `design/typecheck/typecheck.md` §5.4: a contested
//! name waits for the implementation that decides it, and one verdict is given
//! for every order of the forms. WE1 is BS7's "below the use"; WE6 and the
//! groups themselves are in `program/order/tests.rs`.

use super::*;

/// Every order of `forms`.
fn orders(forms: &[&str]) -> Vec<String> {
    if forms.is_empty() {
        return vec![String::new()];
    }
    (0..forms.len())
        .flat_map(|first| {
            let mut rest = forms.to_vec();
            let form = rest.remove(first);
            orders(&rest)
                .into_iter()
                .map(move |rest| format!("{form}{rest}"))
        })
        .collect()
}

/// Check `forms` in every order: each decides `uses` as `expected`.
fn assert_one_verdict(
    legs: &mut Legs,
    label: &str,
    [lib, m1, m2]: [&str; 3],
    forms: &[&str],
    uses: &[&str],
    expected: &[&str],
) {
    for order in orders(forms) {
        legs.run(format!("{label}:\n{order}"), || {
            let checked = check_contested(lib, m1, m2, &format!("{WHICH}{order}"));
            assert_eq!(decided(&checked, uses), expected);
        });
    }
}

fn lib() -> String {
    format!("{TYPES}{V}{ER}(deftrait (F [r]) (ff [self] r))\n")
}

const PK_STRING: &str = "(defn pk [:(E primitives/String) x] 1)\n";
const PK_ANY: &str = "(defn pk [:(E r) x] 1)\n";
const PK_SECOND: &str = "(defn pk [x] \"two\")\n";

// spec: spec/08-modules.md §8.6.4; spec/03-types.md §3.5.2 — WE2: an
// implementation that calls the body cannot be waited for. The body stays a
// group of its own, so the implementation uses it at two types; and what only
// that implementation's body would decide leaves the name ambiguous.
#[test]
fn we2_an_implementation_that_calls_the_body_is_not_waited_for() {
    let mut legs = Legs::default();
    let lib = lib();
    let calls = "(impl E primitives/Int (defn ee [x] (if (u true) (u x) 0)))\n";
    for order in orders(&["(defn u [y] (let [k (which (pk true))] y))\n", calls]) {
        legs.run(format!("no implementation:\n{order}"), || {
            check_contested(&lib, PK_ANY, PK_SECOND, &format!("{WHICH}{order}"))
                .map(|_| ())
                .expect("the missing implementation is known from the start");
        });
    }
    let forms = ["(defn u [y] (let [k (which (pk 3))] y))\n", calls];
    let worlds = [&lib, PK_STRING, PK_SECOND];
    assert_one_verdict(
        &mut legs,
        "a binding",
        worlds,
        &forms,
        &["u"],
        &["ambiguous"],
    );
    let adds = "(impl E (Box a) (defn ee [x] (match x [(Bx v) \
                (if (u true) (vv (u v)) 0)])))\n";
    let forms = ["(defn u [y] (let [k (which (pk (Bx true)))] y))\n", adds];
    let worlds = [&lib, PK_ANY, PK_SECOND];
    assert_one_verdict(
        &mut legs,
        "a body's bound",
        worlds,
        &forms,
        &["u"],
        &["ambiguous"],
    );
    legs.finish();
}

// spec: spec/08-modules.md §8.6.4 — WE3: two bodies and two implementations,
// each body waiting for the implementation that calls the other. In every
// order of the four forms the verdict and the choice are the same.
#[test]
fn we3_a_cycle_of_two_bodies_has_one_verdict_in_every_order() {
    let lib = lib();
    let m1 = format!("{PK_STRING}(defn qk [:(F primitives/String) x] 1)\n");
    let m2 = format!("{PK_SECOND}(defn qk [x] \"two\")\n");
    let u1 = |at: &str| format!("(defn u1 [y] (which (pk {at})))\n");
    let u2 = |at: &str| format!("(defn u2 [y] (which (qk {at})))\n");
    let e = "(impl E primitives/Int (defn ee [x] (let [k (u2 x)] 8)))\n";
    let f = "(impl F primitives/Int (defn ff [x] (let [k (u1 x)] 8)))\n";
    let free = "(impl F primitives/Int (defn ff [x] 8))\n";
    let mut legs = Legs::default();
    // At `Int` only the binding decides; at `Bool` the missing implementation.
    for (label, first, second, f, expected) in [
        ("each calls the other", "3", "3", f, vec!["ambiguous"]),
        ("one is known", "3", "true", f, vec!["ambiguous"]),
        (
            "both are known",
            "true",
            "true",
            f,
            vec!["second", "second"],
        ),
        ("no cycle", "3", "3", free, vec!["second", "second"]),
    ] {
        let (first, second) = (u1(first), u2(second));
        let forms = [first.as_str(), second.as_str(), e, f];
        let worlds = [lib.as_str(), m1.as_str(), m2.as_str()];
        assert_one_verdict(&mut legs, label, worlds, &forms, &["u1", "u2"], &expected);
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.3.6; spec/08-modules.md §8.6.4 — WE4: an
// implementation waits for those of the traits that bound its target, so a
// name that waits for the one has what the other decides.
#[test]
fn we4_a_targets_bound_is_waited_for() {
    let lib = format!("{}(deftrait (K [r]) (kk [self] r))\n", lib());
    let mut legs = Legs::default();
    for (at, expected) in [("3", "ambiguous"), ("\"s\"", "second")] {
        let u = format!("(defn u [] (which (pk (Bx {at}))))\n");
        let forms = [
            u.as_str(),
            "(impl E (Box :(K primitives/Int) a) (defn ee [x] 8))\n",
            "(impl K primitives/Int (defn kk [x] x))\n",
            "(impl K primitives/String (defn kk [x] x))\n",
        ];
        let worlds = [lib.as_str(), PK_ANY, PK_SECOND];
        assert_one_verdict(&mut legs, at, worlds, &forms, &["u"], &[expected]);
    }
    legs.finish();
}

// spec: spec/08-modules.md §8.6.4 — WE5: an implementation does not wait for
// itself, whatever its earlier methods have decided.
#[test]
fn we5_an_implementations_own_method_does_not_read_its_binding() {
    let mut legs = Legs::default();
    let lib = format!("{TYPES}{V}(deftrait (E [r]) (ee [self] r) (e2 [self] primitives/Int))\n");
    let [ee, e2] = [
        "(defn ee [x] 8)",
        "(defn e2 [x] (let [k (which (pk 3))] 7))",
    ];
    let other = "(defn other [] 1)\n";
    for methods in [format!("{ee} {e2}"), format!("{e2} {ee}")] {
        let implementation = format!("(impl E primitives/Int {methods})\n");
        let forms = [implementation.as_str(), other];
        let worlds = [lib.as_str(), PK_STRING, PK_SECOND];
        assert_one_verdict(&mut legs, &methods, worlds, &forms, &[], &["ambiguous"]);
        // Nor does it read the one it replaces, which a first turn has not.
        legs.run(format!("replaced: {methods}"), || {
            let mut tc = contested_world(&lib, PK_STRING, PK_SECOND);
            let earlier = "(impl E primitives/Int (defn ee [x] 8) (defn e2 [x] 7))\n";
            turn_in(&mut tc, "test", earlier).expect("the earlier turn");
            let replacing = staged_turn_in(&tc, "test", &format!("{WHICH}{implementation}"));
            assert_eq!(decided(&replacing, &[]), ["ambiguous"]);
        });
    }
    legs.finish();
}

// spec: spec/08-modules.md §8.6.4 — WE7: a candidate of the cluster itself is
// waited for by the bound it writes. One its body adds is not there when the
// order is made, so it decides in no order.
#[test]
fn we7_a_candidate_of_the_cluster_is_read_by_its_written_bound() {
    let lib = format!("{}(defn g [:(E primitives/String) x] 1)\n", lib());
    let mut legs = Legs::default();
    for (label, own, expected) in [
        ("written", PK_STRING, "second"),
        ("inferred", "(defn pk [x] (g x))\n", "ambiguous"),
    ] {
        let forms = [
            "(defn u [] (which (pk 3)))\n",
            own,
            "(impl E primitives/Int (defn ee [x] 8))\n",
        ];
        let worlds = [lib.as_str(), "", PK_SECOND];
        assert_one_verdict(&mut legs, label, worlds, &forms, &["u"], &[expected]);
    }
    legs.finish();
}

// spec: spec/08-modules.md §8.6.5 — WE8: the result of a call to a
// multi-signature function settles after every body, so a binding that is one
// is not known at the choice: ambiguous in every order, and the refusal lists
// the candidates. A type that is written, or a qualified name, decides.
#[test]
fn we8_a_binding_that_settles_late_leaves_the_name_ambiguous() {
    const U1: &str = "(defn u1 [y] (which (pk 3)))\n";
    const U2: &str = "(defn u2 [y] (which (qk 3)))\n";
    const CALL: &str = "(impl E primitives/Int (defn ee [x] (u2 x)))\n";
    const FREE: &str = "(impl F primitives/Int (defn ff [x] 8))\n";
    // Both clauses have one result, so that `u2` gives `E` a binding.
    const FAMILY: &str = "(defn which ([:primitives/Int n] 1) ([:primitives/String s] 22))\n";
    let lib = lib();
    let m1 = format!("{PK_STRING}(defn qk [:(F primitives/String) x] 1)\n");
    let m2 = format!("{PK_SECOND}(defn qk [x] \"two\")\n");
    let mut legs = Legs::default();
    for (label, forms, expected) in [
        (
            "late",
            [U1, U2, CALL, FREE],
            Some("ambiguous bare name 'pk'; surviving declarations: m1/pk, m2/pk;"),
        ),
        (
            "a type on the call",
            [
                U1,
                U2,
                &CALL.replace("(u2 x)", ":primitives/Int (u2 x)"),
                FREE,
            ],
            None,
        ),
        (
            "a type on the body",
            [
                U1,
                &U2.replace("(which", ":primitives/Int (which"),
                CALL,
                FREE,
            ],
            None,
        ),
        (
            "a type on the name",
            [&U1.replace("(pk", ":primitives/String (pk"), U2, CALL, FREE],
            None,
        ),
        (
            "a qualified name",
            [&U1.replace("(pk", "(m2/pk"), U2, CALL, FREE],
            None,
        ),
        (
            "a wrong type on the call",
            [
                U1,
                U2,
                &CALL.replace("(u2 x)", ":primitives/Bool (u2 x)"),
                FREE,
            ],
            Some("type mismatch: expected primitives/Bool, got primitives/Int"),
        ),
    ] {
        for order in orders(&forms) {
            legs.run(format!("{label}:\n{order}"), || {
                let checked = check_contested(&lib, &m1, &m2, &format!("{FAMILY}{order}"));
                match (checked.map(|_| ()), expected) {
                    (Ok(()), None) => {}
                    (Err((message, _)), Some(text)) => {
                        assert!(message.contains(text), "{message}");
                    }
                    (verdict, _) => panic!("{verdict:?}"),
                }
            });
        }
    }
    legs.finish();
}
