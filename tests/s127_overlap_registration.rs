mod helpers;
use helpers::e2e::{CrOutput, Cranelisp, PreludeVariant};
fn bare() -> Cranelisp {
    Cranelisp::new().with_prelude(PreludeVariant::None)
}
fn text(o: &CrOutput) -> String {
    format!("{}{}", o.stdout, o.stderr)
}
fn run(c: Cranelisp, forms: &str, expr: &str) -> CrOutput {
    c.file(
        "main.cl",
        &format!("{forms}\n(defn main [] (primitives/pure {expr}))\n"),
    )
    .run("main.cl")
    .output()
}
fn rejected(o: &CrOutput) {
    assert_eq!(
        o.status.code(),
        Some(1),
        "unused overlapping pair must be refused: {}",
        text(o)
    );
    assert!(!text(o).contains("codegen error"), "{}", text(o));
}
fn pair(m: &str, n: &str) -> Cranelisp {
    bare().file("m.cl", m).file("n.cl", n)
}
const IMPORT_BOTH: &str = "(import [m [f]])\n(import [n [f]])";

fn check_overlap_unused_pair_refused(mode: &str) {
    let c = bare().file("m.cl", "(defn f [x] 1)\n");
    let o = if mode == "repl" {
        c.stdin("(import [m [f]])\n818181\n(defn f [:primitives/Int x] 2)\n919191\n(f true)\n")
            .output()
    } else {
        let c = c.file("main.cl", "(import [m [f]])\n(defn f [:primitives/Int x] 2)\n(defn main [] (primitives/pure 0))\n");
        if mode == "link" {
            c.link("main.cl")
        } else {
            c.run("main.cl")
        }
        .output()
    };
    if mode == "repl" {
        assert!(
            helpers::e2e::marked_repl_turn(&o)
                .to_lowercase()
                .contains("error"),
            "{}",
            text(&o)
        );
        assert!(
            o.stdout.contains(":primitives/Int 1"),
            "earlier import survives: {}",
            text(&o)
        );
    } else {
        rejected(&o);
    }
}

// spec: spec/08-modules.md §8.6.4 — condition 51, unused pair refused in each mode.
#[test]
fn overlap_unused_pair_refused() {
    check_overlap_unused_pair_refused("run");
}

// spec: spec/08-modules.md §8.6.4 — condition 51, unused pair refused in each mode.
#[test]
fn overlap_unused_pair_refused_link() {
    check_overlap_unused_pair_refused("link");
}

// spec: spec/08-modules.md §8.6.4 — condition 51, unused pair refused in each mode.
#[test]
fn overlap_unused_pair_refused_repl() {
    check_overlap_unused_pair_refused("repl");
}

// spec: spec/08-modules.md §8.6.4 — condition 51, renamed local control.
#[test]
fn overlap_unused_pair_renamed_control() {
    run(
        bare().file("m.cl", "(defn f [x] 1)\n"),
        "(import [m [f]])\n(defn g [:primitives/Int x] 2)",
        "(primitives/add-i64 (f true) (g 0))",
    )
    .assert_exit(3);
}

// spec: spec/08-modules.md §8.6.4 — condition 51, qualified or uniquely selecting uses do not rescue the pair.
#[test]
fn overlap_qualified_uses_do_not_rescue() {
    for extra in ["", "(defn unique [] (f true))"] {
        rejected(&run(
            bare().file("m.cl", "(defn f [x] 1)\n"),
            &format!("(import [m [f]])\n(defn f [:primitives/Int x] 2)\n{extra}"),
            "(primitives/add-i64 (m/f 0) (main/f 0))",
        ));
    }
}

// spec: spec/08-modules.md §8.6.4 — condition 51, two named imports.
#[test]
fn overlap_origin_two_imports() {
    rejected(&run(
        pair(
            "(defn f [:primitives/Int x] 1)",
            "(defn f [:primitives/Int x] 2)",
        ),
        IMPORT_BOTH,
        "0",
    ));
}

// spec: spec/08-modules.md §8.6.4 — condition 51, glob and named import origins.
#[test]
fn overlap_origin_glob_and_named_import() {
    rejected(&run(
        pair(
            "(defn f [:primitives/Int x] 1)",
            "(defn f [:primitives/Int x] 2)",
        ),
        "(import [m [*]])\n(import [n [f]])",
        "0",
    ));
}

// spec: spec/08-modules.md §8.6.4 — condition 51, prelude and unused local.
#[test]
fn overlap_origin_prelude_local() {
    rejected(&run(
        bare().prelude("(defn f [:primitives/Int x] 1)\n"),
        "(defn f [:primitives/Int x] 2)",
        "0",
    ));
}

// spec: spec/08-modules.md §8.6.4 — condition 51, import and export without local definition.
#[test]
fn overlap_origin_import_export() {
    rejected(&run(
        pair(
            "(defn f [:primitives/Int x] 1)",
            "(defn f [:primitives/Int x] 2)",
        ),
        "(import [m [f]])\n(export [n [f]])",
        "0",
    ));
}

// spec: spec/08-modules.md §8.6.4 — condition 51, two trait methods.
#[test]
fn overlap_origin_two_traits() {
    rejected(&run(
        bare(),
        "(deftrait A (render [x] primitives/Int))\n(deftrait B (render [x] primitives/Int))",
        "0",
    ));
}

// spec: spec/08-modules.md §8.6.4 — condition 51, constructor and imported function.
#[test]
fn overlap_origin_constructor_function() {
    rejected(&run(
        bare()
            .file("t.cl", "(deftype Box (Mk [:primitives/Int x]))\n")
            .file("m.cl", "(defn Mk [:primitives/Int n] (t/Mk n))\n"),
        "(import [t [Mk]])\n(import [m [Mk]])",
        "0",
    ));
}

// spec: spec/08-modules.md §8.6.4 — condition 51, renamed-origin controls.
#[test]
fn overlap_origin_renamed_controls() {
    for forms in [
        "(import [m [f]])\n(import [n [g]])",
        "(import [m [*]])\n(import [n [g]])",
        "(import [m [f]])\n(export [n [g]])",
    ] {
        run(
            pair(
                "(defn f [:primitives/Int x] 1)",
                "(defn g [:primitives/Int x] 2)",
            ),
            forms,
            "(primitives/add-i64 (f 0) (g 0))",
        )
        .assert_exit(3);
    }
    run(
        bare().prelude("(defn f [:primitives/Int x] 1)\n"),
        "(defn g [:primitives/Int x] 2)",
        "(primitives/add-i64 (f 0) (g 0))",
    )
    .assert_exit(3);
    run(
        bare(),
        "(deftrait A (render [x] primitives/Int))\n(deftrait B (paint [x] primitives/Int))",
        "42",
    )
    .assert_exit(42);
}

// spec: spec/08-modules.md §8.6.4 — condition 51, trait bounds do not make schemes disjoint.
#[test]
fn overlap_bounds_disregarded() {
    let c = pair(
        "(deftrait Sh (sh [x] primitives/Int))\n(impl Sh primitives/Int (defn sh [x] x))\n(defn f [:Sh x] (sh x))",
        "(deftrait Ot (ot [x] primitives/Int))\n(impl Ot primitives/Bool (defn ot [x] (if x 1 0)))\n(defn f [:Ot x] (ot x))",
    );
    rejected(&run(c, IMPORT_BOTH, "0"));
}

// spec: spec/08-modules.md §8.6.4 — condition 51, trait self against concrete function.
#[test]
fn overlap_bounds_trait_method_function() {
    rejected(&run(
        bare().file("m.cl", "(defn render [:primitives/Int x] x)"),
        "(import [m [render]])\n(deftrait Render (render [x] primitives/Int))",
        "0",
    ));
}

// spec: spec/08-modules.md §8.6.4 — condition 51, inferred disjoint types survive.
#[test]
fn overlap_inferred_disjoint_control() {
    run(
        pair(
            "(defn f [x] (primitives/add-i64 x 1))",
            "(defn f [x] (if x 1 0))",
        ),
        IMPORT_BOTH,
        "(primitives/add-i64 (f 40) (f true))",
    )
    .assert_exit(42);
}

// spec: spec/08-modules.md §8.6.4 — condition 51, dependency must be checked before comparison.
#[test]
fn overlap_inferred_through_dependency() {
    let c = pair(
        "(import [k [helper]])\n(defn f [x] (helper x))",
        "(defn f [x] (primitives/add-i64 x 1))",
    )
    .file("k.cl", "(defn helper [x] (primitives/add-i64 x 1))\n");
    rejected(&run(c, IMPORT_BOTH, "0"));
}

// spec: spec/08-modules.md §8.6.4 — condition 51, unification rather than equality.
#[test]
fn overlap_polymorphic_against_concrete() {
    rejected(&run(
        pair("(defn f [x] x)", "(defn f [:primitives/Int x] 5)"),
        IMPORT_BOTH,
        "0",
    ));
}

// spec: spec/08-modules.md §8.6.4 — condition 51, any constituent pair suffices.
#[test]
fn overlap_any_constituent() {
    let c = pair(
        "(defn f ([:primitives/Int x] 1) ([:primitives/Int x :primitives/Int y] 2))",
        "(defn f ([:primitives/Bool x] 3) ([:primitives/Int x :primitives/Int y] 4))",
    );
    rejected(&run(c, IMPORT_BOTH, "0"));
}

fn check_overlap_any_constituent_disjoint_control(expr: &str, expected: i32) {
    let c = pair(
        "(defn f ([:primitives/Int x] 11) ([:primitives/Int x :primitives/Int y] 2))",
        "(defn f ([:primitives/Bool x] 3) ([:primitives/Bool x :primitives/Bool y] 4))",
    );
    let o = run(c, IMPORT_BOTH, expr);
    assert!(
        !text(&o).to_lowercase().contains("error") && !text(&o).to_lowercase().contains("warning"),
        "no diagnostic: {}",
        text(&o)
    );
    o.assert_exit(expected);
}

// spec: spec/08-modules.md §8.6.4, §8.6.5 — condition 51, disjoint multi-signature candidates select.
#[test]
fn overlap_any_constituent_disjoint_control() {
    check_overlap_any_constituent_disjoint_control("(f 0)", 11);
}

// spec: spec/08-modules.md §8.6.4, §8.6.5 — condition 51, disjoint multi-signature candidates select.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/candidate_selection.rs::candidate_is_compatible found=S127 owner=/dev
#[test]
fn overlap_any_constituent_disjoint_control_int_pair() {
    check_overlap_any_constituent_disjoint_control("(f 0 0)", 2);
}

// spec: spec/08-modules.md §8.6.4, §8.6.5 — condition 51, disjoint multi-signature candidates select.
#[test]
fn overlap_any_constituent_disjoint_control_bool() {
    check_overlap_any_constituent_disjoint_control("(f true)", 3);
}

// spec: spec/08-modules.md §8.6.4, §8.6.5 — condition 51, disjoint multi-signature candidates select.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/candidate_selection.rs::candidate_is_compatible found=S127 owner=/dev
#[test]
fn overlap_any_constituent_disjoint_control_bool_pair() {
    check_overlap_any_constituent_disjoint_control("(f true false)", 4);
}

// spec: spec/08-modules.md §8.6.4 — condition 51, disjoint by argument type and arity.
#[test]
fn overlap_disjoint_candidates_control() {
    run(
        pair(
            "(defn f [:primitives/Int x] 1)",
            "(defn f [:primitives/Bool x] 2)",
        ),
        IMPORT_BOTH,
        "(primitives/add-i64 (f 0) (f true))",
    )
    .assert_exit(3);
    run(
        pair("(defn f [] 23)", "(defn f [:primitives/Int x] x)"),
        IMPORT_BOTH,
        "(primitives/add-i64 (f) (f 19))",
    )
    .assert_exit(42);
}

// spec: spec/08-modules.md §8.6.4 — condition 51, later import rollback.
#[test]
fn overlap_later_import_refused_repl() {
    let o = bare()
        .file("m.cl", "(defn f [:primitives/Int x] 1)\n")
        .stdin("(defn f [:primitives/Int x] 2)\n818181\n(import [m [f]])\n919191\n(f 0)\n")
        .output();
    assert!(
        helpers::e2e::marked_repl_turn(&o)
            .to_lowercase()
            .contains("error")
            && o.stdout.contains(":primitives/Int 2"),
        "{}",
        text(&o)
    );
}

// spec: spec/08-modules.md §8.6.4 — condition 51, redefinition also checks and rolls back.
#[test]
fn overlap_redefinition_refused_repl() {
    let o = bare().file("m.cl", "(defn f [:primitives/Int x] 2)\n").stdin("(import [m [f]])\n(defn f [:primitives/Bool x] 1)\n818181\n(defn f [:primitives/Int x] 3)\n919191\n(f true)\n").output();
    assert!(
        helpers::e2e::marked_repl_turn(&o)
            .to_lowercase()
            .contains("error")
            && o.stdout.contains(":primitives/Int 1"),
        "{}",
        text(&o)
    );
}

// spec: spec/08-modules.md §8.6.4 — condition 51 renamed constructor/function control.
#[test]
fn overlap_origin_constructor_renamed_control() {
    run(
        bare()
            .file("t.cl", "(deftype Box (Mk [:primitives/Int x]))\n")
            .file("m.cl", "(defn Make [:primitives/Int n] (t/Mk n))\n"),
        "(import [t [Mk]])\n(import [m [Make]])",
        "(match (Make 42) [(Mk x) x])",
    )
    .assert_exit(42);
}

// spec: spec/08-modules.md §8.6.4 — condition 51, renamed function beside trait-method control.
#[test]
fn overlap_bounds_trait_method_function_renamed_control() {
    run(bare().file("m.cl", "(defn paint [:primitives/Int x] x)\n"),
        "(import [m [paint]])\n(deftrait Render (render [x] primitives/Int))\n(impl Render primitives/Int (defn render [x] (primitives/add-i64 x 1)))",
        "(primitives/add-i64 (paint 20) (render 21))").assert_exit(42);
}

// spec: spec/08-modules.md §8.6.4 — condition 51, a uniquely selecting bare call cannot rescue the pair.
#[test]
fn overlap_qualified_uses_do_not_rescue_unique_call() {
    rejected(&run(
        bare().file("m.cl", "(defn f [x] 1)\n"),
        "(import [m [f]])\n(defn f [:primitives/Int x] 2)\n(defn unique [] (f true))",
        "(unique)",
    ));
}

// spec: spec/08-modules.md §8.6.4, §8.6.5 — condition 51, two-argument multi-signature direct-call control.
#[test]
fn overlap_any_constituent_disjoint_control_qualified_pair() {
    run(
        pair(
            "(defn f ([:primitives/Int x] 1) ([:primitives/Int x :primitives/Int y] 2))",
            "(defn f ([:primitives/Bool x] 3) ([:primitives/Bool x :primitives/Bool y] 4))",
        ),
        IMPORT_BOTH,
        "(primitives/add-i64 (m/f 0 0) (n/f true false))",
    )
    .assert_exit(6);
}

fn check_multi_signature_candidates(expr: &str, expected: i32) {
    let o = run(
        pair(
            "(defn f ([:primitives/Int x :primitives/Int y] 12) ([:primitives/Int x] 11))",
            "(defn f ([:primitives/Bool x :primitives/Bool y] 14) ([:primitives/Bool x] 13))",
        ),
        IMPORT_BOTH,
        expr,
    );
    assert!(
        !text(&o).to_lowercase().contains("error") && !text(&o).to_lowercase().contains("warning"),
        "no diagnostic: {}",
        text(&o)
    );
    o.assert_exit(expected);
}

// spec: spec/08-modules.md §8.6.5 — T-MSIG, clause order cannot select the candidate.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/candidate_selection.rs::candidate_is_compatible found=S127 owner=/dev
#[test]
fn s127_multi_signature_candidates_select_by_any_clause() {
    check_multi_signature_candidates("(f 0)", 11);
}

// spec: spec/08-modules.md §8.6.5 — T-MSIG, the binary-first sibling still selects.
#[test]
fn s127_multi_signature_candidates_select_by_any_clause_binary() {
    check_multi_signature_candidates("(f 0 0)", 12);
}

// spec: AGENTS.md — Assurance: the refused-turn observer detects only the bracketed turn.
#[test]
fn s127_refused_turn_observer_controls() {
    for (transcript, error) in [
        (
            "Error: earlier\n:primitives/Int 818181\naccepted\n:primitives/Int 919191\nError: later",
            false,
        ),
        (
            ":primitives/Int 818181\nError: refused\n:primitives/Int 919191",
            true,
        ),
    ] {
        assert_eq!(
            helpers::e2e::marked_turn_text(transcript)
                .to_lowercase()
                .contains("error"),
            error
        );
    }
}

fn renamed_pair(disjoint: bool, export: bool, expr: &str) -> CrOutput {
    let c = pair(
        "(defn f [:primitives/Int x] 42)",
        if disjoint {
            "(defn g [:primitives/Bool x] 42)"
        } else {
            "(defn g [:primitives/Int x] 43)"
        },
    );
    let forms = "[m [(f h)] n [(g h)]]";
    if export {
        run(
            c.file("x.cl", &format!("(export {forms})")),
            "(import [x [h]])",
            expr,
        )
    } else {
        run(c, &format!("(import {forms})"), expr)
    }
}

// spec: spec/08-modules.md §8.6.4 — condition 51, compare exposed names after import renaming, even unused.
#[test]
fn s127_overlap_renamed_import_refused() {
    rejected(&renamed_pair(false, false, "7"));
}

// spec: spec/08-modules.md §8.6.4 — condition 51, compare exposed names after export renaming, even unused.
#[test]
fn s127_overlap_renamed_export_refused() {
    rejected(&renamed_pair(false, true, "7"));
}

// spec: spec/08-modules.md §8.6.4, §8.6.5 — disjoint renamed declarations remain selectable on both routes.
#[test]
fn s127_overlap_renamed_disjoint_control() {
    for export in [false, true] {
        for expr in ["(h 0)", "(h true)"] {
            let o = renamed_pair(true, export, expr);
            assert!(
                !text(&o).to_lowercase().contains("error")
                    && !text(&o).to_lowercase().contains("warning"),
                "no diagnostic: {}",
                text(&o)
            );
            o.assert_exit(42);
        }
    }
}

// spec: repl/spec/04-self-documentation.md §4.1.11; spec/08-modules.md §8.6.5 — lookup lists admitted candidates, use still selects or refuses ambiguity.
#[test]
fn s127_lookup_lists_admitted_candidates_and_unconstrained_use_is_ambiguous() {
    let o = bare()
        .file("a.cl", "(defn f [:primitives/Int x] x)")
        .file("c.cl", "(defn f [:primitives/String x] x)")
        .stdin("(import [a [f] c [f]])\n818181\nf\n(f 1)\n(f \"x\")\n919191\n(let [g f] 0)\n")
        .output();
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let admitted = helpers::e2e::marked_repl_turn(&o);
    for line in [
        ":(Fn [primitives/Int] primitives/Int) a/f ; defn",
        ":(Fn [primitives/String] primitives/String) c/f ; defn",
        ":primitives/Int 1",
        ":primitives/String \"x\"",
    ] {
        assert!(
            admitted.lines().any(|l| l.trim_end().ends_with(line)),
            "required {line}: {}",
            text(&o)
        );
    }
    assert!(
        !admitted.to_lowercase().contains("error")
            && !admitted.to_lowercase().contains("ambig")
            && !admitted.to_lowercase().contains("warning"),
        "clean lookup and calls: {admitted}"
    );
    let refused = o.stdout.split_once(":primitives/Int 919191").unwrap().1;
    for word in ["ambiguous", "a/f", "c/f"] {
        assert!(
            refused.contains(word),
            "ambiguous use names {word}: {}",
            text(&o)
        );
    }
    assert!(
        !refused.contains(":primitives/Int 0"),
        "ambiguous use produces no value: {}",
        text(&o)
    );
}

fn diagnostic(t: &str, spelling: &str, declarations: &[&str]) {
    assert!(
        !t.contains(":primitives/Int "),
        "refused form must print no value: {t}"
    );
    let mut missing = Vec::new();
    for token in std::iter::once(spelling)
        .chain(declarations.iter().copied())
        .chain(std::iter::once("overlap"))
    {
        if !t.contains(token) {
            missing.push(token);
        }
    }
    assert!(
        missing.is_empty(),
        "overlap diagnostic missing {missing:?}: {t}"
    );
}
fn overlap_message(mode: &str) {
    let c = bare().file("m.cl", "(defn f [x] 7)\n");
    let o = if mode == "repl" {
        c.stdin("(import [m [f]])\n818181\n(defn f [:primitives/Int x] 2)\n919191\n(primitives/add-i64 1 2)\n").output()
    } else {
        let c = c.file("main.cl", "(import [m [f]])\n(defn f [:primitives/Int x] 2)\n(defn main [] (primitives/pure 7))\n");
        if mode == "link" {
            c.link("main.cl").output()
        } else {
            c.run("main.cl").output()
        }
    };
    let t = if mode == "repl" {
        helpers::e2e::marked_repl_turn(&o).to_string()
    } else {
        text(&o)
    };
    diagnostic(
        &t,
        "f",
        &["m/f", if mode == "repl" { "user/f" } else { "main/f" }],
    );
    if mode == "repl" {
        assert_eq!(o.status.code(), Some(0), "{}", text(&o));
        let later = o.stdout.split_once(":primitives/Int 919191").unwrap().1;
        assert!(
            later.contains(":primitives/Int 3")
                && !later.to_lowercase().contains("error")
                && !later.to_lowercase().contains("warning"),
            "{}",
            text(&o)
        );
    } else {
        rejected(&o);
    }
}
// spec: spec/08-modules.md §8.6.4 — refusal names contested spelling, both declarations and overlap.
#[test]
fn overlap_diagnostic_names_spelling_and_both_declarations() {
    overlap_message("run");
}
// spec: spec/08-modules.md §8.6.4 — linked compile has the same diagnostic.
#[test]
fn overlap_diagnostic_names_spelling_and_both_declarations_link() {
    overlap_message("link");
}
// spec: spec/08-modules.md §8.6.4 — REPL refusal has the same diagnostic; later input succeeds.
#[test]
fn overlap_diagnostic_names_spelling_and_both_declarations_repl() {
    overlap_message("repl");
}
// spec: spec/08-modules.md §8.6.4 — renamed imports report canonical declarations.
#[test]
fn overlap_diagnostic_names_canonical_not_local() {
    let o = renamed_pair(false, false, "7");
    diagnostic(&text(&o), "h", &["m/f", "n/g"]);
    rejected(&o);
}
// spec: spec/08-modules.md §8.6.4 — diagnostic excludes the disjoint candidate.
#[test]
fn overlap_diagnostic_names_only_the_overlapping_pair_neg() {
    let o = run(
        pair(
            "(defn f [:primitives/Int x] 7)",
            "(defn f [:primitives/Int x] 8)",
        )
        .file("k.cl", "(defn f [:primitives/Bool x] 9)\n"),
        "(import [k [f]])\n(import [m [f]])\n(import [n [f]])",
        "7",
    );
    let t = text(&o);
    diagnostic(&t, "f", &["m/f", "n/f"]);
    assert!(
        !t.contains("k/f"),
        "disjoint candidate is not part of refusal: {t}"
    );
    rejected(&o);
}
fn origin_message(origin: &str) {
    let (c, forms, spelling, names) = match origin {
        "prelude" => (
            bare().prelude("(defn f [:primitives/Int x] 7)\n"),
            "(defn f [:primitives/Int x] 8)",
            "f",
            vec!["prelude/f", "main/f"],
        ),
        "trait" => (
            bare(),
            "(deftrait A (render [x] primitives/Int))\n(deftrait B (render [x] primitives/Int))",
            "render",
            vec!["main/A.render", "main/B.render"],
        ),
        "constructor" => (
            bare()
                .file("t.cl", "(deftype Box (Mk [:primitives/Int x]))\n")
                .file("m.cl", "(defn Mk [:primitives/Int n] (t/Mk n))\n"),
            "(import [t [Mk]])\n(import [m [Mk]])",
            "Mk",
            vec!["t/Box.Mk", "m/Mk"],
        ),
        _ => unreachable!(),
    };
    let o = run(c, forms, "7");
    diagnostic(&text(&o), spelling, &names);
    rejected(&o);
}
// spec: spec/08-modules.md §8.6.4 — prelude declaration named by home module.
#[test]
fn overlap_diagnostic_origin_legs() {
    origin_message("prelude");
}
// spec: spec/08-modules.md §8.6.4 — trait methods named with their traits.
#[test]
fn overlap_diagnostic_origin_legs_trait() {
    origin_message("trait");
}
// spec: spec/08-modules.md §8.6.4 — constructor named with its type.
#[test]
fn overlap_diagnostic_origin_legs_constructor() {
    origin_message("constructor");
}
// spec: spec/08-modules.md §8.6.4 — disjoint candidates do not produce overlap diagnostics.
#[test]
fn overlap_diagnostic_absent_for_disjoint_pair_control() {
    for (m, n, expr, expected) in [
        (
            "(defn f [:primitives/Int x] 7)",
            "(defn f [:primitives/Bool x] 8)",
            "(primitives/add-i64 (f 0) (f true))",
            15,
        ),
        (
            "(defn f [] 23)",
            "(defn f [:primitives/Int x] x)",
            "(primitives/add-i64 (f) (f 19))",
            42,
        ),
    ] {
        let o = run(pair(m, n), IMPORT_BOTH, expr);
        assert!(
            !text(&o).to_lowercase().contains("overlap")
                && !text(&o).to_lowercase().contains("error")
                && !text(&o).to_lowercase().contains("warning"),
            "{}",
            text(&o)
        );
        o.assert_exit(expected);
    }
}
// spec: spec/08-modules.md §8.6.4 — refused later import names local and imported declarations and preserves continuation.
#[test]
fn overlap_diagnostic_repl_later_import() {
    let o = bare().file("m.cl", "(defn f [:primitives/Int x] 7)\n")
        .stdin("(defn f [:primitives/Int x] 8)\n818181\n(import [m [f]])\n919191\n(primitives/add-i64 1 2)\n").output();
    diagnostic(helpers::e2e::marked_repl_turn(&o), "f", &["m/f", "user/f"]);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    let later = o.stdout.split_once(":primitives/Int 919191").unwrap().1;
    assert!(
        later.contains(":primitives/Int 3")
            && !later.to_lowercase().contains("error")
            && !later.to_lowercase().contains("warning"),
        "{}",
        text(&o)
    );
}

// spec: repl/spec/03-slash-commands.md §3.8; spec/08-modules.md §8.6.4 — canonical names in the allocated origin diagnostics match /sig.
#[test]
fn overlap_diagnostic_canonical_origin_control() {
    for (c, forms, query, name) in [
        (
            bare().prelude("(defn f [:primitives/Int x] 7)\n"),
            "",
            "/sig f",
            "prelude/f",
        ),
        (
            bare(),
            "(deftrait A (render [x] primitives/Int))\n",
            "/sig A.render",
            "user/A.render",
        ),
        (
            bare(),
            "(deftrait B (render [x] primitives/Int))\n",
            "/sig B.render",
            "user/B.render",
        ),
        (
            bare().file("t.cl", "(deftype Box (Mk [:primitives/Int x]))\n"),
            "(import [t [Mk]])\n",
            "/sig Mk",
            "t/Box.Mk",
        ),
    ] {
        let o = c.stdin(&format!("{forms}{query}\n")).output();
        let t = text(&o);
        assert_eq!(o.status.code(), Some(0), "{t}");
        assert!(
            t.contains(name)
                && !t.to_lowercase().contains("error")
                && !t.to_lowercase().contains("warning"),
            "canonical signature {name}: {t}"
        );
    }
}

fn check_family_callee(mode: &str, contest: &str, expr: &str, expected: i32) {
    let n = match contest {
        "value" => "(defn f [:primitives/Bool x] 13)",
        "trait" => "(deftrait F (probe [x] primitives/Int))",
        "none" => "",
        _ => unreachable!(),
    };
    let c = pair(
        "(defn f ([:primitives/Int x] 11) ([:primitives/Int x :primitives/Int y] 12))",
        n,
    )
    .file("a.cl", "(defn g [:primitives/Int x] x)")
    .file("b.cl", "(defn g [:primitives/Bool x] 0)");
    let imports = format!(
        "(import [m [f] a [g] b [g] primitives [lt-i64]])\n{}",
        if contest == "none" {
            ""
        } else if contest == "trait" {
            "(import [n [(F f)]])"
        } else {
            "(import [n [f]])"
        }
    );
    let o = if mode == "repl" {
        c.stdin(&format!("{imports}\n{expr}\n")).output()
    } else {
        run(c, &imports, expr)
    };
    let t = text(&o);
    assert!(
        !t.to_lowercase().contains("error") && !t.to_lowercase().contains("warning"),
        "family call must settle without diagnostics: {t}"
    );
    if mode == "repl" {
        assert_eq!(o.status.code(), Some(0), "{t}");
        o.assert_stdout_contains(&format!(":primitives/Int {expected}\n"));
    } else {
        o.assert_exit(expected);
    }
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn family_callee_with_settling_argument() {
    check_family_callee("run", "none", "(f (g 2))", 11);
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn family_callee_with_settling_argument_repl() {
    check_family_callee("repl", "none", "(f (g 2))", 11);
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn contested_family_callee_with_settling_argument() {
    check_family_callee("run", "value", "(f (g 2))", 11);
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn contested_family_callee_with_settling_argument_repl() {
    check_family_callee("repl", "value", "(f (g 2))", 11);
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn contested_family_callee_with_settling_argument_binary() {
    check_family_callee("run", "value", "(f (g 2) (g 3))", 12);
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn contested_family_callee_with_settling_argument_binary_repl() {
    check_family_callee("repl", "value", "(f (g 2) (g 3))", 12);
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn contested_family_callee_with_settling_argument_bool() {
    check_family_callee("run", "value", "(f (lt-i64 (g 2) 3))", 13);
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn contested_family_callee_with_settling_argument_bool_repl() {
    check_family_callee("repl", "value", "(f (lt-i64 (g 2) 3))", 13);
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn contested_family_callee_with_match_argument() {
    check_family_callee("run", "value", "(f (match (g 2) [x x]))", 11);
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn contested_family_callee_with_match_argument_repl() {
    check_family_callee("repl", "value", "(f (match (g 2) [x x]))", 11);
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn family_callee_uncontested_argument_control() {
    check_family_callee("run", "value", "(f 2)", 11);
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn family_callee_uncontested_argument_control_repl() {
    check_family_callee("repl", "value", "(f 2)", 11);
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn family_callee_only_value_candidate() {
    check_family_callee("run", "trait", "(f (g 2))", 11);
}

// spec: spec/08-modules.md §8.6.5 — family selection retains the call's argument constraints.
#[test]
fn family_callee_only_value_candidate_repl() {
    check_family_callee("repl", "trait", "(f (g 2))", 11);
}

fn cluster_siblings(mode: &str, reverse: bool, renamed: bool) -> CrOutput {
    let function = if renamed { "w" } else { "v" };
    let ty = "(deftype Box [:primitives/Int v])";
    let fun = format!("(defn {function} [x] 99)");
    let forms = if reverse {
        format!("{fun}\n{ty}")
    } else {
        format!("{ty}\n{fun}")
    };
    if mode == "repl" {
        bare()
            .stdin(&format!(
                "818181\n(begin\n{forms}\n)\n919191\n{}\n",
                if renamed {
                    "(w true)"
                } else {
                    "(primitives/add-i64 2 3)"
                }
            ))
            .output()
    } else {
        let c = bare().file(
            "main.cl",
            &format!(
                "{forms}\n(defn main [] (primitives/pure {}))\n",
                if renamed { "(w true)" } else { "7" }
            ),
        );
        if mode == "link" {
            if renamed {
                c.link_then_run("main.cl").output()
            } else {
                c.link("main.cl").output()
            }
        } else {
            c.run("main.cl").output()
        }
    }
}

fn declaration_span(message: &str, input: &str, declarations: &[&str]) -> bool {
    ::regex::Regex::new(r"(\d+)\.\.(\d+)")
        .unwrap()
        .captures_iter(message)
        .any(|span| {
            let start: usize = span[1].parse().unwrap();
            let end: usize = span[2].parse().unwrap();
            start < end
                && declarations.iter().any(|declaration| {
                    let offset = input.find(declaration).unwrap();
                    offset <= start && end <= offset + declaration.len()
                })
        })
}

// spec: repl/spec/05-error-presentation.md §5.1 — location observer accepts either declaration and rejects synthetic or neighboring spans.
#[test]
fn overlap_repl_location_observer_controls() {
    let ty = "(deftype Box [:primitives/Int v])";
    let fun = "(defn v [x] 99)";
    for input in [
        format!("(begin\n{ty}\n{fun}\n)"),
        format!("(begin\n{fun}\n{ty}\n)"),
    ] {
        for declaration in [ty, fun] {
            let offset = input.find(declaration).unwrap();
            assert!(declaration_span(
                &format!(
                    "Error: type error at {offset}..{}: overlap",
                    offset + declaration.len()
                ),
                &input,
                &[ty, fun]
            ));
            assert!(!declaration_span(
                &format!(
                    "Error: type error at {}..{}: overlap",
                    offset - 1,
                    offset + declaration.len()
                ),
                &input,
                &[ty, fun]
            ));
        }
        for wrong in [
            "Error: overlap at 0..0",
            "Error: overlap at 1..4",
            "Error: overlap at 99..100",
            "Error: overlap at 9..8",
            "Error: overlap",
        ] {
            assert!(!declaration_span(wrong, &input, &[ty, fun]), "{wrong}");
        }
    }
}

fn check_cluster_siblings_refused(mode: &str, reverse: bool) {
    let o = cluster_siblings(mode, reverse, false);
    let t = if mode == "repl" {
        helpers::e2e::marked_repl_turn(&o).to_string()
    } else {
        text(&o)
    };
    let home = if mode == "repl" { "user" } else { "main" };
    let lines = if mode == "repl" { [2, 3] } else { [1, 2] };
    let error = t.to_lowercase().find("error");
    let message = error.map_or("", |start| {
        let line_start = t[..start].rfind('\n').map_or(0, |newline| newline + 1);
        &t[line_start..]
    });
    let located = if mode == "repl" {
        let ty = "(deftype Box [:primitives/Int v])";
        let fun = "(defn v [x] 99)";
        let input = if reverse {
            format!("(begin\n{fun}\n{ty}\n)")
        } else {
            format!("(begin\n{ty}\n{fun}\n)")
        };
        declaration_span(message, &input, &[ty, fun])
    } else {
        lines.iter().any(|line| {
            message.contains(&format!(":{line}:")) || message.contains(&format!("{line} |"))
        })
    };
    let clauses = [
        (error.is_some(), "unused siblings refused"),
        (message.contains("overlap"), "overlap prevents registration"),
        (message.contains(&format!("{home}/v")), "ordinary v named"),
        (
            message.contains(&format!("{home}/Box.v")),
            "accessor Box.v named",
        ),
        (located, "location on one of the two declarations"),
        (
            !t.contains(":primitives/Int "),
            "refused cluster prints no value",
        ),
        (
            o.status.code() == Some(if mode == "repl" { 0 } else { 1 }),
            "process status",
        ),
        (!text(&o).contains("codegen error"), "no codegen failure"),
    ];
    let missing: Vec<_> = clauses
        .iter()
        .filter(|(ok, _)| !ok)
        .map(|(_, clause)| *clause)
        .collect();
    assert!(
        missing.is_empty(),
        "{mode}, reverse={reverse}: failed clauses {missing:?}\n{}",
        text(&o)
    );
    if mode == "repl" {
        let later = o.stdout.split_once(":primitives/Int 919191").unwrap().1;
        assert!(
            later.contains(":primitives/Int 5"),
            "session continues after refusal: {}",
            text(&o)
        );
    }
}

// spec: spec/08-modules.md §8.6.4 — unused cluster siblings overlap independently of declaration order.
#[test]
fn overlap_cluster_siblings_refused() {
    check_cluster_siblings_refused("run", false);
}

// spec: spec/08-modules.md §8.6.4 — unused cluster siblings overlap independently of declaration order.
#[test]
fn overlap_cluster_siblings_refused_link() {
    check_cluster_siblings_refused("link", false);
}

// spec: spec/08-modules.md §8.6.4 — unused cluster siblings overlap independently of declaration order.
#[test]
fn overlap_cluster_siblings_refused_repl() {
    check_cluster_siblings_refused("repl", false);
}

// spec: spec/08-modules.md §8.6.4 — unused cluster siblings overlap independently of declaration order.
#[test]
fn overlap_cluster_siblings_either_order() {
    check_cluster_siblings_refused("run", true);
}

// spec: spec/08-modules.md §8.6.4 — unused cluster siblings overlap independently of declaration order.
#[test]
fn overlap_cluster_siblings_either_order_link() {
    check_cluster_siblings_refused("link", true);
}

// spec: spec/08-modules.md §8.6.4 — unused cluster siblings overlap independently of declaration order.
#[test]
fn overlap_cluster_siblings_either_order_repl() {
    check_cluster_siblings_refused("repl", true);
}

// spec: spec/08-modules.md §8.6.4 — renaming the function removes the sibling overlap.
#[test]
fn overlap_cluster_siblings_renamed_control() {
    for reverse in [false, true] {
        let o = cluster_siblings("run", reverse, true);
        let t = text(&o);
        assert!(
            !t.to_lowercase().contains("error") && !t.to_lowercase().contains("warning"),
            "{t}"
        );
        o.assert_exit(99);
    }
}

// spec: spec/08-modules.md §8.6.4 — renaming the function removes the sibling overlap.
#[test]
fn overlap_cluster_siblings_renamed_control_link() {
    for reverse in [false, true] {
        let o = cluster_siblings("link", reverse, true);
        let t = text(&o);
        assert!(
            !t.to_lowercase().contains("error") && !t.to_lowercase().contains("warning"),
            "{t}"
        );
        o.assert_exit(99);
    }
}

// spec: spec/08-modules.md §8.6.4 — renaming the function removes the sibling overlap.
#[test]
fn overlap_cluster_siblings_renamed_control_repl() {
    for reverse in [false, true] {
        let o = cluster_siblings("repl", reverse, true);
        let t = text(&o);
        assert!(
            !t.to_lowercase().contains("error") && !t.to_lowercase().contains("warning"),
            "{t}"
        );
        o.assert_exit(0)
            .assert_stdout_contains(":primitives/Int 99\n");
    }
}

// spec: spec/08-modules.md §8.6.4 — diagnostic observer: disjoint comparison preserves unrelated generalisation.
// spec: repl/spec/03-slash-commands.md §3.8 — observe the published scheme via /sig.
#[test]
fn overlap_comparison_leaves_schemes_unchanged() {
    let mut signatures = Vec::new();
    for pair in [
        "",
        "(deftype Box [:primitives/Int v])\n(defn v [:primitives/Int x] 99)",
    ] {
        let o = bare()
            .stdin(&format!(
                "(begin\n{pair}\n(defn id2 [x] x))\n818181\n/sig id2\n919191\n"
            ))
            .output();
        let t = text(&o);
        assert_eq!(o.status.code(), Some(0), "{t}");
        assert!(
            !t.to_lowercase().contains("error") && !t.to_lowercase().contains("warning"),
            "observer fixture must settle: {t}"
        );
        let turn = helpers::e2e::marked_repl_turn(&o);
        let signature = turn
            .lines()
            .find_map(|line| {
                line.find(":(Fn")
                    .map(|start| line[start..].trim().to_string())
            })
            .expect("/sig id2 must print a function signature");
        assert!(signature.contains("user/id2"), "{t}");
        signatures.push(signature);
    }
    assert_eq!(
        signatures[0], signatures[1],
        "diagnostic observer: disjoint cluster comparison changed id2's scheme"
    );
}
