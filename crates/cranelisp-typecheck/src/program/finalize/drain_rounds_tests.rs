//! Rows DR1–DR7 of `design/typecheck/traits.md` §7.0.3: a trait-method use
//! whose receiver the cluster's drain decides is dispatched by the drain.

use cranelisp_types::Type;

use crate::program::dispatch_test_support::*;
use crate::program::test_support::symbol_names_containing;

/// `dd` declares its result and differs by receiver; `zz` is an unannotated
/// default; `zed` dispatches on its result; `ov` is overloaded.
const DRAIN_WORLD: &str = "(deftrait D (dd [self] primitives/Int))\n\
     (impl D primitives/Int (defn dd [self] self))\n\
     (impl D primitives/Bool (defn dd [self] 2))\n\
     (deftrait Z (zz [self] 7))\n\
     (impl Z primitives/Int)\n\
     (deftrait R (zed [] self))\n\
     (impl R primitives/Int (defn zed [] 5))\n\
     (deftrait E (ee [:primitives/Int n self] primitives/Int))\n\
     (impl E primitives/Int (defn ee [n self] self))\n\
     (defn ap [f x] (f x))\n\
     (defn use-str [:primitives/String s] (primitives/str-len s))\n\
     (defn ov ([:primitives/Int x] x) ([:primitives/Bool x] 9))\n";

/// The uses of §7.0.3's table, each an `Int`, with the method each names.
const USES: &[(&str, &str, &str)] = &[
    ("saturated", "(dd (ov 3))", "D.dd$primitives/Int$test"),
    (
        "through a definition",
        "(dd (g))",
        "D.dd$primitives/Int$test",
    ),
    (
        "dispatched on the result",
        "(if false (ov 3) (zed))",
        "R.zed$primitives/Int$test",
    ),
    (
        "value, passed",
        "(ap dd (ov 3))",
        "D.dd$primitives/Int$test",
    ),
    (
        "value, bound",
        "(let [g dd] (g (ov 3)))",
        "D.dd$primitives/Int$test",
    ),
    (
        "overload of a dispatch",
        "(ov (zz (ov 3)))",
        "Z.zz$primitives/Int$test",
    ),
];

/// `g` supplies the second use's receiver.
const G: &str = "(defn g [] (ov 3))\n";

fn names(tc: &crate::checker::TestFixture, method: &str) -> bool {
    concrete_views(tc).iter().any(|(_, view)| {
        let mut all = Vec::new();
        carriers(&view.body, &mut all);
        all.iter()
            .any(|carrier| format!("{carrier:?}").contains(method))
    })
}

// spec: spec/07-traits.md §7.4.1; spec/05-definitions.md §5.1.2 — DR1: each
// use is dispatched to its implementation, and its definition is concrete.
#[test]
fn dr1_a_receiver_an_overloaded_call_decides_is_dispatched() {
    let mut legs = Legs::default();
    for (label, use_, method) in USES {
        legs.run(*label, || {
            let tc = accepted(&format!("{DRAIN_WORLD}{G}(defn u [] {use_})"));
            assert_eq!(
                scheme(&tc, "u").ty,
                Type::Fn(vec![], Box::new(Type::Int)),
                "published"
            );
            assert_every_view_is_dispatched(label, &tc);
            assert!(names(&tc, method), "names {method}");
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.1.5, §7.4.1; spec/05-definitions.md §5.1.2 — DR2:
// the drain reaches a use in every kind of body.
#[test]
fn dr2_every_body_kind_is_drained() {
    let mut legs = Legs::default();
    for (label, use_, method) in USES {
        for (body, forms) in [
            ("definition", format!("(defn u [] {use_})")),
            (
                "clause",
                format!("(defn u ([] {use_}) ([:primitives/Int k] k))"),
            ),
            (
                "written method",
                format!(
                    "(deftrait M (mm [self] primitives/Int))\n\
                     (impl M primitives/Int (defn mm [self] {use_}))"
                ),
            ),
            (
                "inherited default",
                format!("(deftrait M (mm [self] {use_}))\n(impl M primitives/Int)"),
            ),
            (
                "instance",
                format!("(defn gen [x] (let [k x] {use_}))\n(defn u [] (gen \"s\"))"),
            ),
            (
                "clause instance",
                format!("(defn gen ([x] (let [k x] {use_})) ([x y] 0))\n(defn u [] (gen \"s\"))"),
            ),
            (
                "generic receiver's method",
                format!(
                    "{BOX}(deftrait M (mm [self] primitives/Int))\n\
                     (impl M (Box a) (defn mm [self] {use_}))\n\
                     (defn u [] (mm (Bx \"s\")))"
                ),
            ),
        ] {
            legs.run(format!("{body}: {label}"), || {
                let tc = accepted(&format!("{DRAIN_WORLD}{G}{forms}"));
                assert_every_view_is_dispatched(label, &tc);
                assert!(names(&tc, method), "names {method}");
            });
        }
    }
    legs.finish();
}

// spec: spec/05-definitions.md §5.1.2, §5.13.1; spec/07-traits.md §7.4.1 —
// DR3: one drain is a fixed point over overloads, dispatches and the uses of
// other definitions, in either form order.
#[test]
fn dr3_chains_settle_in_both_directions() {
    let mut legs = Legs::default();
    for (label, forms) in [
        (
            "overload, dispatch, overload",
            vec!["(defn u [] (ov (zz (ov 3))))"],
        ),
        (
            "dispatch, overload, dispatch",
            vec!["(defn u [] (dd (ov (zz (ov 3)))))"],
        ),
        ("four deep", vec!["(defn u [] (ov (zz (ov (zz (ov 3))))))"]),
        (
            "one intermediate",
            vec!["(defn g [] (zz (ov 3)))", "(defn u [] (dd (ov (g))))"],
        ),
        (
            "two intermediates",
            vec![
                "(defn g [] (zz (ov 3)))",
                "(defn h [] (ov (g)))",
                "(defn u [] (zz (h)))",
            ],
        ),
        (
            "partial between",
            vec!["(defn g [] (ov 3))", "(defn u [] (ov ((ee 1) (g))))"],
        ),
    ] {
        for reversed in [false, true] {
            let mut forms = forms.clone();
            if reversed {
                forms.reverse();
            }
            legs.run(format!("{label}, reversed={reversed}"), || {
                let tc = accepted(&format!("{DRAIN_WORLD}{}", forms.join("\n")));
                assert_eq!(result_of(&tc, "u"), Type::Int);
                assert_every_view_is_dispatched(label, &tc);
            });
        }
    }
    legs.finish();
}

// spec: spec/03-types.md §3.5.2; spec/07-traits.md §7.1.5 — DR4: what the
// drain decides is never quantified, so a caller cannot choose it.
#[test]
fn dr4_a_result_the_drain_decides_is_published_and_checked() {
    let h = "(defn h [] (zz (ov 3)))";
    let h2 = "(defn h [] (zz (g)))\n(defn g [] (ov 3))";
    let family = "(defn h ([] (zz (ov 3))) ([:primitives/Int k] 0))";
    let mut legs = Legs::default();
    for (label, forms) in [("own call", h), ("another definition's", h2)] {
        legs.run(format!("{label}, published"), || {
            let tc = accepted(&format!("{DRAIN_WORLD}{forms}"));
            assert_eq!(scheme(&tc, "h").ty, Type::Fn(vec![], Box::new(Type::Int)));
        });
    }
    for (label, forms) in [
        ("own call", h),
        ("another definition's", h2),
        ("clause", family),
    ] {
        for (order, source) in [
            (
                "caller last",
                format!("{DRAIN_WORLD}{forms}\n(defn u [] (use-str (h)))"),
            ),
            (
                "caller first",
                format!("{DRAIN_WORLD}(defn u [] (use-str (h)))\n{forms}"),
            ),
        ] {
            legs.run(format!("{label}, {order}"), || {
                let (message, span) = refusal(&source);
                assert_string_int_mismatch(label, &message);
                let at = source.find("(use-str (h))").expect("the use") as u32;
                assert!(
                    span.start >= at && span.end <= at + 13,
                    "located at the use ({at}): {span:?} {message}"
                );
            });
        }
    }
    legs.finish();
}

// spec: spec/03-types.md §3.11.3; spec/07-traits.md §7.4.1 — DR5: a result
// the caller chooses stays polymorphic beside unrelated drain work.
#[test]
fn dr5_a_callers_choice_stays_polymorphic() {
    let mut legs = Legs::default();
    for (label, forms) in [
        ("in the cluster", "(defn make [] (zed))\n(defn w [] (ov 3))"),
        ("in the body", "(defn make [] (let [k (ov 3)] (zed)))"),
    ] {
        legs.run(label, || {
            let tc = accepted(&format!(
                "{DRAIN_WORLD}(impl R primitives/String (defn zed [] \"s\"))\n{forms}\n\
                 (defn i [] (primitives/add-i64 1 (make)))\n\
                 (defn s [] (primitives/str-len (make)))"
            ));
            let make = scheme(&tc, "make");
            assert_eq!(make.type_vars.len(), 1, "{make:?}");
            // The variable keeps its bound, which a withheld one would lose.
            assert_eq!(
                make.constraints.get(&make.type_vars[0]).map(Vec::len),
                Some(1),
                "{make:?}"
            );
            assert_every_view_is_dispatched(label, &tc);
            assert_eq!(symbol_names_containing(&tc, "(test/make ").len(), 2);
        });
    }
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1; spec/05-definitions.md §5.1.2 — DR6: what
// the drain refuses keeps its own message and place.
#[test]
fn dr6_refusals_keep_their_message_and_place() {
    let mut legs = Legs::default();
    for (label, use_, at) in [
        ("saturated", "(dd (os 3))", "(dd (os 3))"),
        ("value", "(ap dd (os 3))", "dd"),
        ("partial", "((ee 1) (os 3))", "(ee 1)"),
    ] {
        for (body, forms) in [
            ("definition", format!("(defn u [] {use_})")),
            (
                "method",
                format!(
                    "(deftrait M (mm [self] primitives/Int))\n\
                     (impl M primitives/Int (defn mm [self] {use_}))"
                ),
            ),
        ] {
            legs.run(format!("no impl, {label}, {body}"), || {
                let source = format!(
                    "{DRAIN_WORLD}(defn os ([:primitives/Int x] \"s\") ([:primitives/Bool x] \"t\"))\n{forms}"
                );
                let (message, span) = refusal(&source);
                assert!(message.contains("no impl of trait"), "{message}");
                assert_eq!(
                    body == "method",
                    message.contains("method `mm` does not conform"),
                    "{message}"
                );
                let use_at = source.rfind(use_).expect("the use");
                let start = use_at + use_.find(at).expect("within the use");
                assert_eq!(
                    (span.start as usize, span.end as usize),
                    (start, start + at.len()),
                    "{message}"
                );
            });
        }
    }
    legs.run("ambiguous overload", || {
        let source = format!(
            "{DRAIN_WORLD}(defn loop-forever [] (loop-forever))\n(defn u [] (ov (loop-forever)))"
        );
        let (message, span) = refusal(&source);
        assert_eq!(message, "ambiguous call to 'ov' — 2 matching signatures");
        let at = source.find("(ov (loop-forever))").expect("the call") as u32;
        assert_eq!(span.start, at);
    });
    legs.finish();
}

// spec: spec/07-traits.md §7.4.1 — DR7: the uses that settled before do.
#[test]
fn dr7_controls_are_unchanged() {
    let tc = accepted(&format!("{DRAIN_WORLD}(defn u [] ((ee 1) (ov 3)))"));
    assert_eq!(result_of(&tc, "u"), Type::Int);
    assert_every_view_is_dispatched("partial", &tc);
    let tc = accepted(&format!(
        "{DRAIN_WORLD}(defn f [x] (dd (ov 3)))\n(defn u [] (f true))"
    ));
    assert_eq!(result_of(&tc, "u"), Type::Int);
    assert_every_view_is_dispatched("instance", &tc);
}
