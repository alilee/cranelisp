mod helpers;
use helpers::e2e::{CrOutput, Cranelisp, PreludeVariant, marked_repl_turn};

fn bare() -> Cranelisp {
    Cranelisp::new().with_prelude(PreludeVariant::None)
}
fn text(o: &CrOutput) -> String {
    format!("{}{}", o.stdout, o.stderr)
}
fn program(c: Cranelisp, forms: &str, expr: &str, mode: &str) -> CrOutput {
    if mode == "repl" {
        c.stdin(&format!("{forms}\n818181\n{expr}\n919191\n"))
            .output()
    } else {
        let c = c.file(
            "main.cl",
            &format!("{forms}\n(defn main [] (primitives/pure {expr}))\n"),
        );
        if mode == "run" {
            c.run("main.cl")
        } else {
            c.link_then_run("main.cl")
        }
        .output()
    }
}
fn value_clause(
    code: Option<i32>,
    turn: &str,
    diagnostics: &str,
    mode: &str,
    expected: i32,
) -> Result<(), &'static str> {
    let lower = diagnostics.to_lowercase();
    if lower.contains("error") || lower.contains("warning") || lower.contains("stack exhausted") {
        return Err("no diagnostic");
    }
    if mode == "repl" {
        if code != Some(0) {
            return Err("session survives");
        }
        if !turn.lines().any(|l| {
            l.trim_end()
                .ends_with(&format!(":primitives/Int {expected}"))
        }) {
            return Err("required value");
        }
    } else if code != Some(expected) {
        return Err("required value");
    }
    Ok(())
}
fn value(o: &CrOutput, mode: &str, expected: i32) {
    let t = text(o);
    // Check diagnostics before reading sentinels: a crashed session may not close the turn.
    let turn = if mode == "repl" && !t.to_lowercase().contains("error") {
        marked_repl_turn(o)
    } else {
        &t
    };
    assert_eq!(
        value_clause(o.status.code(), turn, &t, mode, expected),
        Ok(()),
        "status={:?}; expected={expected}; {t}",
        o.status.code()
    );
}
fn refusal_clause(code: Option<i32>, turn: &str, mode: &str) -> Result<(), &'static str> {
    for (holds, clause) in [
        (
            code == Some(if mode == "repl" { 0 } else { 1 }),
            "refusal status",
        ),
        (turn.to_lowercase().contains("error"), "refusal diagnostic"),
        (
            !turn.contains("Verifier errors"),
            "no invalid call reaches verifier",
        ),
        (
            !turn.contains("undefined function: f"),
            "refusal must not name local f",
        ),
        (turn.contains("m/f"), "refusal names carrier m/f"),
        (
            !turn.contains("m/f$") && !turn.contains("m/f@"),
            "no instance key in refusal",
        ),
        (
            !turn.lines().any(|l| {
                let result = l.rsplit_once("> ").map_or(l, |(_, result)| result);
                result.trim_start().starts_with(':')
            }),
            "refused turn has no value",
        ),
    ] {
        if !holds {
            return Err(clause);
        }
    }
    Ok(())
}

// This fence accepts a located refusal until typecheck mints the instance.
fn keyed_call(mode: &str, arity: bool) {
    let imported = if arity {
        "(defn f [x y] 41)"
    } else {
        "(defn f [:(primitives/Vec a) x] (primitives/vec-len x))"
    };
    let local = if arity {
        "(defn f [:primitives/Int x] 2)"
    } else {
        "(defn f [:primitives/Int x] (primitives/add-i64 x 100))"
    };
    let expr = if arity { "(f true false)" } else { "(f [1 2])" };
    let o = program(
        bare().file("m.cl", imported),
        &format!("(import [m [f]])\n{local}"),
        expr,
        mode,
    );
    let t = text(&o);
    let turn = if mode == "repl" {
        marked_repl_turn(&o)
    } else {
        &t
    };
    if turn.to_lowercase().contains("error") {
        assert_eq!(refusal_clause(o.status.code(), turn, mode), Ok(()), "{t}");
    } else {
        value(&o, mode, if arity { 41 } else { 2 });
    }
}

// spec: spec/08-modules.md §8.6.5; repl/spec/05-error-presentation.md §5.5 — C-KEYED-CALL, value or carrier-named refusal.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_direct_call found=S127 owner=/dev
#[test]
fn s127_keyed_miss_call_never_runs_another_function() {
    keyed_call("run", false);
}

// spec: spec/08-modules.md §8.6.5; repl/spec/05-error-presentation.md §5.5 — C-KEYED-CALL, value or carrier-named refusal.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_direct_call found=S127 owner=/dev
#[test]
fn s127_keyed_miss_call_never_runs_another_function_link() {
    keyed_call("link", false);
}

// spec: spec/08-modules.md §8.6.5; repl/spec/05-error-presentation.md §5.5 — C-KEYED-CALL, value or carrier-named refusal.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_direct_call found=S127 owner=/dev
#[test]
fn s127_keyed_miss_call_never_runs_another_function_repl() {
    keyed_call("repl", false);
}

// spec: spec/08-modules.md §8.6.5; repl/spec/05-error-presentation.md §5.5 — C-KEYED-CALL, arity cannot fall through to a local.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_direct_call found=S127 owner=/dev
#[test]
fn s127_keyed_miss_call_arity_never_runs_another_function() {
    keyed_call("run", true);
}

fn host_import(name: &str) {
    let o = program(
        bare(),
        &format!("(defn {name} [v] (primitives/discover-tests v))"),
        &format!("(primitives/vec-len ({name} []))"),
        "repl",
    );
    value(&o, "repl", 0);
}

// spec: repl/spec/16-test-discovery.md §16.3; spec/05-definitions.md §5.1 — C-IMPORT-NAME, a legal user name cannot capture a host import.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_extern_call found=S127 owner=/dev
#[test]
fn s127_host_import_named_like_unit_function_repl() {
    host_import("discover-tests");
}

// spec: repl/spec/16-test-discovery.md §16.3; spec/05-definitions.md §5.1 — C-IMPORT-NAME renamed control.
#[test]
fn s127_host_import_renamed_control_repl() {
    host_import("wrapper-dt");
}

fn intrinsic_name(mode: &str, name: &str, other_signature: bool) {
    // vec-push-grow is a catalog intrinsic with two I64 parameters and I64 result.
    // The matching signature is essential: a different signature only tests refusal.
    let params = if other_signature {
        ":primitives/Int a"
    } else {
        ":primitives/Int a :primitives/Int b"
    };
    let forms = format!("(defn {name} [{params}] 0)");
    let mut expr = "[1 2]".to_string();
    for n in 3..=11 {
        expr = format!("(primitives/vec-push {expr} {n})");
    }
    let o = program(
        bare(),
        &forms,
        &format!("(primitives/vec-len {expr})"),
        mode,
    );
    value(&o, mode, 11);
}

// spec: spec/05-definitions.md §5.1; spec/04-expressions.md §4.6 — C-IMPORT-NAME, intrinsic and unit names stay distinct.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_extern_call found=S127 owner=/dev
#[test]
fn s127_unit_function_named_like_intrinsic() {
    intrinsic_name("run", "vec-push-grow", false);
}

// spec: spec/05-definitions.md §5.1; spec/04-expressions.md §4.6 — C-IMPORT-NAME, intrinsic and unit names stay distinct.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_extern_call found=S127 owner=/dev
#[test]
fn s127_unit_function_named_like_intrinsic_link() {
    intrinsic_name("link", "vec-push-grow", false);
}

// spec: spec/05-definitions.md §5.1; spec/04-expressions.md §4.6 — C-IMPORT-NAME, intrinsic and unit names stay distinct.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_extern_call found=S127 owner=/dev
#[test]
fn s127_unit_function_named_like_intrinsic_repl() {
    intrinsic_name("repl", "vec-push-grow", false);
}

// spec: spec/05-definitions.md §5.1; spec/04-expressions.md §4.6 — C-IMPORT-NAME, intrinsic and unit names stay distinct.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_extern_call found=S127 owner=/dev
#[test]
fn s127_unit_function_named_like_intrinsic_other_signature() {
    intrinsic_name("run", "vec-push-grow", true);
}

// spec: spec/05-definitions.md §5.1; spec/04-expressions.md §4.6 — C-IMPORT-NAME, intrinsic and unit names stay distinct.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_extern_call found=S127 owner=/dev
#[test]
fn s127_unit_function_named_like_intrinsic_other_signature_repl() {
    intrinsic_name("repl", "vec-push-grow", true);
}

// spec: spec/05-definitions.md §5.1; spec/04-expressions.md §4.6 — C-IMPORT-NAME, intrinsic and unit names stay distinct.
#[test]
fn s127_unit_function_intrinsic_renamed_control() {
    intrinsic_name("run", "wrapper-ctl", false);
}

// spec: spec/05-definitions.md §5.1; spec/04-expressions.md §4.6 — C-IMPORT-NAME, intrinsic and unit names stay distinct.
#[test]
fn s127_unit_function_intrinsic_renamed_control_link() {
    intrinsic_name("link", "wrapper-ctl", false);
}

// spec: spec/05-definitions.md §5.1; spec/04-expressions.md §4.6 — C-IMPORT-NAME, intrinsic and unit names stay distinct.
#[test]
fn s127_unit_function_intrinsic_renamed_control_repl() {
    intrinsic_name("repl", "wrapper-ctl", false);
}

// spec: AGENTS.md — Assurance: each unbuilt refusal clause detects its planted violation and accepts its absence.
#[test]
fn s127_keyed_refusal_clause_detection() {
    let sound = "Error: cannot compile m/f with argument :primitives/Int";
    for mode in ["run", "link", "repl"] {
        let code = Some(if mode == "repl" { 0 } else { 1 });
        assert_eq!(refusal_clause(code, sound, mode), Ok(()));
        for (status, turn, clause) in [
            (Some(42), sound, "refusal status"),
            (None, sound, "refusal status"),
            (code, "m/f", "refusal diagnostic"),
            (
                code,
                "Error: m/f Verifier errors",
                "no invalid call reaches verifier",
            ),
            (
                code,
                "Error: m/f undefined function: f",
                "refusal must not name local f",
            ),
            (code, "Error: cannot compile f", "refusal names carrier m/f"),
            (
                code,
                "Error: cannot compile m/f$Int",
                "no instance key in refusal",
            ),
            (
                code,
                "Error: cannot compile m/f@Int",
                "no instance key in refusal",
            ),
            (
                code,
                "Error: cannot compile m/f\n1+0ms; user> :primitives/Int 2",
                "refused turn has no value",
            ),
        ] {
            assert_eq!(
                refusal_clause(status, turn, mode),
                Err(clause),
                "{mode}: {turn}"
            );
            assert_eq!(refusal_clause(code, sound, mode), Ok(()));
        }
    }
}

// spec: AGENTS.md — Assurance: value clauses reject wrong values, diagnostic-bearing values, refused compilations and signals.
#[test]
fn s127_call_value_clause_detection() {
    for expected in [0, 2, 11, 41] {
        let turn = format!("1+0ms; user> :primitives/Int {expected}\n");
        assert_eq!(
            value_clause(Some(0), &turn, &turn, "repl", expected),
            Ok(())
        );
        assert_eq!(
            value_clause(Some(0), ":primitives/Int 111", "", "repl", expected),
            Err("required value")
        );
        assert_eq!(
            value_clause(None, &turn, "", "repl", expected),
            Err("session survives")
        );
        for diagnostic in ["Error: refused", "warning: refused", "stack exhausted"] {
            assert_eq!(
                value_clause(Some(0), &turn, diagnostic, "repl", expected),
                Err("no diagnostic")
            );
        }
        for mode in ["run", "link"] {
            assert_eq!(value_clause(Some(expected), "", "", mode, expected), Ok(()));
            assert_eq!(
                value_clause(Some(1), "", "", mode, expected),
                Err("required value")
            );
            assert_eq!(
                value_clause(None, "", "", mode, expected),
                Err("required value")
            );
            assert_eq!(
                value_clause(Some(expected), "", "Error: refused", mode, expected),
                Err("no diagnostic")
            );
        }
    }
}
