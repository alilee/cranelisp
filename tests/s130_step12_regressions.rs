//! UH1 and ND1: selected helpers and distinct reads at a shared call span.
mod helpers;
#[path = "helpers/s130.rs"]
mod s130_evidence;
use helpers::e2e::{CrOutput, Cranelisp, PreludeVariant};
use std::collections::BTreeMap;

const ND_CONFLICT: &str = "impl of trait `P` for `user/Box`: method `w1` does not conform: trait `user/P` on `(user/Box primitives/Int)` is fixed to primitives/String, but this use fixes it to primitives/Int (spec §7.8)";
struct Case {
    name: &'static str,
    program: &'static str,
    expected: &'static str,
    repeats: usize,
}
const CASES: &[Case] = &[
    Case {
        name: "uh1-unselected-closed",
        program: include_str!("fixtures/s130-step12/uh1-unselected-closed.source"),
        expected: "undetermined",
        repeats: 1,
    },
    Case {
        name: "uh1-qualified-callee",
        program: include_str!("fixtures/s130-step12/uh1-qualified-callee.source"),
        expected: "undetermined",
        repeats: 1,
    },
    Case {
        name: "uh1-unused-without-bound",
        program: include_str!("fixtures/s130-step12/uh1-unused-without-bound.source"),
        expected: "undetermined",
        repeats: 1,
    },
    Case {
        name: "uh1-selected",
        program: include_str!("fixtures/s130-step12/uh1-selected.source"),
        expected: "answer:0",
        repeats: 1,
    },
    Case {
        name: "uh1-selected-string",
        program: include_str!("fixtures/s130-step12/uh1-selected-string.source"),
        expected: "answer:5",
        repeats: 1,
    },
    Case {
        name: "uh1-selected-int",
        program: include_str!("fixtures/s130-step12/uh1-selected-int.source"),
        expected: "uh-conflict",
        repeats: 1,
    },
    Case {
        name: "uh1-renamed-import",
        program: include_str!("fixtures/s130-step12/uh1-renamed-import.source"),
        expected: "undetermined",
        repeats: 1,
    },
    Case {
        name: "nd1-conflict",
        program: include_str!("fixtures/s130-step12/nd1-conflict.source"),
        expected: "nd-conflict",
        repeats: 30,
    },
    Case {
        name: "nd1-valid",
        program: include_str!("fixtures/s130-step12/nd1-valid.source"),
        expected: "answer:0",
        repeats: 30,
    },
    Case {
        name: "nd1-caller",
        program: include_str!("fixtures/s130-step12/nd1-caller.source"),
        expected: "answer:5",
        repeats: 30,
    },
    Case {
        name: "nd1-conflict-reversed",
        program: include_str!("fixtures/s130-step12/nd1-conflict-reversed.source"),
        expected: "nd-conflict",
        repeats: 30,
    },
    Case {
        name: "nd1-valid-reversed",
        program: include_str!("fixtures/s130-step12/nd1-valid-reversed.source"),
        expected: "answer:0",
        repeats: 30,
    },
    Case {
        name: "nd1-caller-reversed",
        program: include_str!("fixtures/s130-step12/nd1-caller-reversed.source"),
        expected: "answer:5",
        repeats: 30,
    },
    Case {
        name: "nd1-separate-calls",
        program: include_str!("fixtures/s130-step12/nd1-separate-calls.source"),
        expected: "split-conflict",
        repeats: 30,
    },
    Case {
        name: "nd1-gs10-nested",
        program: include_str!("fixtures/s130-step12/nd1-gs10-nested.source"),
        expected: "answer:1",
        repeats: 30,
    },
];

fn project(program: &str) -> Cranelisp {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("m.cl", "(defn h [a b] 0)\n")
        .user(program)
        .cli_flag("--no-agent")
        .cli_flag("--no-color")
        .env("CRANELISP_NO_LENIENT", "1")
        .expects_exit_without_reading_stdin()
        .timeout(std::time::Duration::from_secs(20))
}
fn capture(program: &str, mode: &str) -> CrOutput {
    // Link requires its cache machinery; each project starts in a new empty directory.
    let cr = if mode == "link" {
        project(program)
    } else {
        project(program).cli_flag("--no-cache")
    };
    match mode {
        "repl" => cr.stdin("(main)\n919191\n/quit\n").output(),
        "run" => cr.run("user.cl").output(),
        "link" => {
            let out = cr.link("user.cl").output();
            if out.status.success() {
                let mut linked = out
                    .run_executable(
                        &format!("user{}", std::env::consts::EXE_SUFFIX),
                        std::time::Duration::from_secs(20),
                        4 * 1024 * 1024 * 1024,
                    )
                    .expect("run linked step12 case");
                linked.stdout.insert_str(0, &out.stdout);
                linked.stderr.insert_str(0, &out.stderr);
                linked
            } else {
                out
            }
        }
        _ => unreachable!(),
    }
}
fn verdict(out: &CrOutput, mode: &str) -> String {
    let text = s130_evidence::text(out);
    if text.contains("does not determine") {
        "undetermined".into()
    } else if text.contains("(spec §7.8)") {
        "binding-conflict".into()
    } else if text.contains("type mismatch") {
        "type-mismatch".into()
    } else if s130_evidence::clean(&text) {
        if mode == "repl" {
            "accepted".into()
        } else {
            format!("answer:{:?}", out.status.code())
        }
    } else {
        "other-refusal".into()
    }
}
fn matches(out: &CrOutput, mode: &str, expected: &str) -> bool {
    let text = s130_evidence::text(out);
    if let Some(n) = expected.strip_prefix("answer:") {
        let n = n.parse::<i32>().unwrap();
        return s130_evidence::clean(&text)
            && out.status.code() == Some(if mode == "repl" { 0 } else { n })
            && (mode != "repl"
                || (s130_evidence::value(&text, n) && s130_evidence::value(&text, 919191)));
    }
    let diagnostic = match expected {
        "undetermined" => text.contains("does not determine"),
        "nd-conflict" => text.lines().any(|line| line.ends_with(ND_CONFLICT)),
        "uh-conflict" => text.contains("trait `user/P` on `primitives/Int` is fixed to primitives/String, but this use fixes it to primitives/Int (spec §7.8)"),
        "split-conflict" => (text.contains("type mismatch") || text.contains("(spec §7.8)")) && text.contains("primitives/Int") && text.contains("primitives/String"),
        _ => unreachable!(),
    };
    diagnostic
        && out.status.code() == Some(if mode == "repl" { 0 } else { 1 })
        && !text.contains("internal")
        && !text.contains("panicked")
        && !out.tmp_exists("user")
}
fn cell(prefix: &str) {
    let mut failures = Vec::new();
    for case in CASES.iter().filter(|c| c.name.starts_with(prefix)) {
        for mode in ["repl", "run", "link"] {
            let mut counts = BTreeMap::new();
            let mut passed = 0;
            for run in 0..case.repeats {
                let out = capture(case.program, mode);
                let verdict = verdict(&out, mode);
                *counts.entry(verdict.clone()).or_insert(0usize) += 1;
                let ok = matches(&out, mode, case.expected);
                passed += usize::from(ok);
                eprintln!(
                    "CAPTURE {} {mode} {run} ok={ok} verdict={verdict} status={:?}\nSTDOUT\n{}\nSTDERR\n{}\nEND_CAPTURE",
                    case.name,
                    out.status.code(),
                    out.stdout,
                    out.stderr
                );
            }
            eprintln!(
                "COUNTS {} {mode} passed={passed}/{} {counts:?}",
                case.name, case.repeats
            );
            if passed != case.repeats || counts.len() != 1 {
                failures.push(format!(
                    "{} {mode}: {passed}/{} {counts:?}",
                    case.name, case.repeats
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// spec: spec/07-traits.md §7.3.6, §7.8; spec/08-modules.md §8.6.5 — an unselected closed helper cannot determine a binding; a selected one can.
// QA: tests/plan/s130-evidence-delta.md §13.213 UH1. Family-clause case held for Q-0102; no assertion.
// defect: class=silent-accept locus=crates/cranelisp-typecheck/src/program/order.rs found=S130 owner=/dev
#[test]
fn uh1_only_selected_closed_helper_determines() {
    cell("uh1-");
}

// spec: spec/07-traits.md §7.3.6, §7.4.1, §7.8 — each distinct receiver read counts, independently of argument order; nested reads terminate.
// QA: tests/plan/s130-evidence-delta.md §13.213 ND1.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/dispatch.rs::meet_impl_binding found=S130 owner=/dev
#[test]
fn nd1_distinct_reads_same_span_have_one_verdict() {
    cell("nd1-");
}

// spec: spec/07-traits.md §7.3.6, §7.8 — the selected helper publishes String, and a later conflicting Int use is refused.
#[test]
fn uh1_selected_helper_later_turns() {
    let c = CASES.iter().find(|c| c.name == "uh1-selected").unwrap();
    let out = project(c.program)
        .stdin("(w1 3 \"s\")\n(w1 3 4)\n919191\n/quit\n")
        .output();
    let text = s130_evidence::text(&out);
    assert!(
        s130_evidence::value(&text, 5) && matches(&out, "repl", "uh-conflict"),
        "{text}"
    );
}
