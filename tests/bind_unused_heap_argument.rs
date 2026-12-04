//! U-19: an inline bind continuation must release its unused heap argument.
//! Intake: tests/plan/s123-evidence-delta.md §3.10, carried to S124.
//! Filing: sprints/actions/ACT-1050-inline-bind-continuation-unused-heap-argument-leak-intake.md.
//! The lambda-body type-loss mechanism remains provisional.

mod helpers;

use helpers::marginal::{Child, MarginalPair};

#[derive(Clone, Copy, Debug)]
enum Mode {
    Run,
    Link,
    Repl,
}

fn child(body: &str, mode: Mode, moves_off: bool) -> Child {
    let program = format!(
        "(import [primitives [*]])\n\
         (defn k [v] (primitives/pure 49))\n\
         (defn main [] {body})\n"
    );
    let c = match mode {
        Mode::Run => Child::new(&program),
        Mode::Link => Child::new(&program).link_then_run(),
        Mode::Repl => Child::repl(&format!("{program}(main)\n")),
    }
    .env("CRANELISP_RC_DEC_CHECK", "1");
    if moves_off {
        c.env("CRANELISP_NO_OWNERSHIP", "1")
    } else {
        c
    }
}

fn check(subject: &str, payload: &str, mode: Mode, moves_off: bool) {
    let control =
        format!("(let [k (fn [v] (primitives/pure 49))] (bind (primitives/pure {payload}) k))");
    let m = MarginalPair::new(
        &format!("U-19 {mode:?} moves_off={moves_off}: {subject}"),
        child(&control, mode, moves_off),
        child(subject, mode, moves_off),
    )
    .measure();
    eprintln!("{}", m.report());
    for half in [m.control(), m.subject()] {
        let expected_exit = if matches!(mode, Mode::Repl) { 0 } else { 49 };
        assert_eq!(
            half.exit_code(),
            Some(expected_exit),
            "{}\n{}",
            m.report(),
            half.stderr
        );
        if matches!(mode, Mode::Repl) {
            assert!(
                half.stdout.contains(":primitives/Int 49"),
                "{}",
                half.stdout
            );
        }
    }
    m.assert_balanced("U-19: binding the same continuation must not change heap release");
}

// spec: spec/12-runtime.md §12.3.1 — unreachable bind arguments are freed.
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S123 owner=/dev fixed=S124/32e434dc
#[test]
fn unused_heap_argument_is_released_run_moves_on() {
    check(
        "(bind (primitives/pure [49]) (fn [v] (primitives/pure 49)))",
        "[49]",
        Mode::Run,
        false,
    );
}

// spec: spec/12-runtime.md §12.3.1 — unreachable bind arguments are freed.
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S123 owner=/dev fixed=S124/32e434dc
#[test]
fn nested_unused_heap_argument_is_released_run_moves_on() {
    check(
        "(bind (primitives/pure [[49]]) (fn [v] (primitives/pure 49)))",
        "[[49]]",
        Mode::Run,
        false,
    );
}

// spec: spec/12-runtime.md §12.3.1 — used and named continuations release once.
#[test]
fn used_and_named_continuations_balance_run_moves_on() {
    check(
        r##"(bind (primitives/pure [49]) (fn [v] (primitives/pure (match (vec-get v 0) [primitives/None -91 (primitives/Some observed) observed]))))"##,
        "[49]",
        Mode::Run,
        false,
    );
    check("(bind (primitives/pure [49]) k)", "[49]", Mode::Run, false);
}

// spec: spec/12-runtime.md §12.3.1 — unreachable bind arguments are freed.
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S123 owner=/dev fixed=S124/32e434dc
#[test]
fn unused_heap_argument_is_released_run_moves_off() {
    check(
        "(bind (primitives/pure [49]) (fn [v] (primitives/pure 49)))",
        "[49]",
        Mode::Run,
        true,
    );
}

// spec: spec/12-runtime.md §12.3.1 — unreachable bind arguments are freed.
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S123 owner=/dev fixed=S124/32e434dc
#[test]
fn nested_unused_heap_argument_is_released_run_moves_off() {
    check(
        "(bind (primitives/pure [[49]]) (fn [v] (primitives/pure 49)))",
        "[[49]]",
        Mode::Run,
        true,
    );
}

// spec: spec/12-runtime.md §12.3.1 — used and named continuations release once.
#[test]
fn used_and_named_continuations_balance_run_moves_off() {
    check(
        r##"(bind (primitives/pure [49]) (fn [v] (primitives/pure (match (vec-get v 0) [primitives/None -91 (primitives/Some observed) observed]))))"##,
        "[49]",
        Mode::Run,
        true,
    );
    check("(bind (primitives/pure [49]) k)", "[49]", Mode::Run, true);
}

// spec: spec/12-runtime.md §12.3.1 — unreachable bind arguments are freed.
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S123 owner=/dev fixed=S124/32e434dc
#[test]
fn unused_heap_argument_is_released_link_moves_on() {
    check(
        "(bind (primitives/pure [49]) (fn [v] (primitives/pure 49)))",
        "[49]",
        Mode::Link,
        false,
    );
}

// spec: spec/12-runtime.md §12.3.1 — unreachable bind arguments are freed.
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S123 owner=/dev fixed=S124/32e434dc
#[test]
fn nested_unused_heap_argument_is_released_link_moves_on() {
    check(
        "(bind (primitives/pure [[49]]) (fn [v] (primitives/pure 49)))",
        "[[49]]",
        Mode::Link,
        false,
    );
}

// spec: spec/12-runtime.md §12.3.1 — used and named continuations release once.
#[test]
fn used_and_named_continuations_balance_link_moves_on() {
    check(
        r##"(bind (primitives/pure [49]) (fn [v] (primitives/pure (match (vec-get v 0) [primitives/None -91 (primitives/Some observed) observed]))))"##,
        "[49]",
        Mode::Link,
        false,
    );
    check("(bind (primitives/pure [49]) k)", "[49]", Mode::Link, false);
}

// spec: spec/12-runtime.md §12.3.1 — unreachable bind arguments are freed.
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S123 owner=/dev fixed=S124/32e434dc
#[test]
fn unused_heap_argument_is_released_link_moves_off() {
    check(
        "(bind (primitives/pure [49]) (fn [v] (primitives/pure 49)))",
        "[49]",
        Mode::Link,
        true,
    );
}

// spec: spec/12-runtime.md §12.3.1 — unreachable bind arguments are freed.
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S123 owner=/dev fixed=S124/32e434dc
#[test]
fn nested_unused_heap_argument_is_released_link_moves_off() {
    check(
        "(bind (primitives/pure [[49]]) (fn [v] (primitives/pure 49)))",
        "[[49]]",
        Mode::Link,
        true,
    );
}

// spec: spec/12-runtime.md §12.3.1 — used and named continuations release once.
#[test]
fn used_and_named_continuations_balance_link_moves_off() {
    check(
        r##"(bind (primitives/pure [49]) (fn [v] (primitives/pure (match (vec-get v 0) [primitives/None -91 (primitives/Some observed) observed]))))"##,
        "[49]",
        Mode::Link,
        true,
    );
    check("(bind (primitives/pure [49]) k)", "[49]", Mode::Link, true);
}

// spec: spec/12-runtime.md §12.3.1 — unreachable bind arguments are freed.
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S123 owner=/dev fixed=S124/32e434dc
#[test]
fn unused_heap_argument_is_released_repl_moves_on() {
    check(
        "(bind (primitives/pure [49]) (fn [v] (primitives/pure 49)))",
        "[49]",
        Mode::Repl,
        false,
    );
}

// spec: spec/12-runtime.md §12.3.1 — unreachable bind arguments are freed.
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S123 owner=/dev fixed=S124/32e434dc
#[test]
fn nested_unused_heap_argument_is_released_repl_moves_on() {
    check(
        "(bind (primitives/pure [[49]]) (fn [v] (primitives/pure 49)))",
        "[[49]]",
        Mode::Repl,
        false,
    );
}

// spec: spec/12-runtime.md §12.3.1 — used and named continuations release once.
#[test]
fn used_and_named_continuations_balance_repl_moves_on() {
    check(
        r##"(bind (primitives/pure [49]) (fn [v] (primitives/pure (match (vec-get v 0) [primitives/None -91 (primitives/Some observed) observed]))))"##,
        "[49]",
        Mode::Repl,
        false,
    );
    check("(bind (primitives/pure [49]) k)", "[49]", Mode::Repl, false);
}

// spec: spec/12-runtime.md §12.3.1 — unreachable bind arguments are freed.
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S123 owner=/dev fixed=S124/32e434dc
#[test]
fn unused_heap_argument_is_released_repl_moves_off() {
    check(
        "(bind (primitives/pure [49]) (fn [v] (primitives/pure 49)))",
        "[49]",
        Mode::Repl,
        true,
    );
}

// spec: spec/12-runtime.md §12.3.1 — unreachable bind arguments are freed.
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S123 owner=/dev fixed=S124/32e434dc
#[test]
fn nested_unused_heap_argument_is_released_repl_moves_off() {
    check(
        "(bind (primitives/pure [[49]]) (fn [v] (primitives/pure 49)))",
        "[[49]]",
        Mode::Repl,
        true,
    );
}

// spec: spec/12-runtime.md §12.3.1 — used and named continuations release once.
#[test]
fn used_and_named_continuations_balance_repl_moves_off() {
    check(
        r##"(bind (primitives/pure [49]) (fn [v] (primitives/pure (match (vec-get v 0) [primitives/None -91 (primitives/Some observed) observed]))))"##,
        "[49]",
        Mode::Repl,
        true,
    );
    check("(bind (primitives/pure [49]) k)", "[49]", Mode::Repl, true);
}

fn s124_two_step_bind_balance(mode: Mode, moves_off: bool) {
    let control = "(let [k2 (fn [w] (primitives/pure 49)) k1 (fn [v] (bind (primitives/pure [2]) k2))] (bind (primitives/pure [1]) k1))";
    let subject = "(bind (primitives/pure [1]) (fn [v] (bind (primitives/pure [2]) (fn [w] (primitives/pure 49)))))";
    let m = MarginalPair::new(
        "T-1050-a two rewritten continuations",
        child(&control, mode, moves_off),
        child(subject, mode, moves_off),
    )
    .measure();
    for half in [m.control(), m.subject()] {
        assert_eq!(
            half.exit_code(),
            Some(if matches!(mode, Mode::Repl) { 0 } else { 49 }),
            "{}",
            half.stderr
        );
        if matches!(mode, Mode::Repl) {
            assert!(
                half.stdout.contains(":primitives/Int 49"),
                "{}",
                half.stdout
            );
        }
    }
    m.assert_balanced("both ignored heap payloads must be released");
}

// spec: spec/12-runtime.md §12.3.1 — T-1050-a
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S124 owner=/dev fixed=S124/32e434dc
#[test]
fn s124_1050_two_steps_run_moves_on() {
    s124_two_step_bind_balance(Mode::Run, false);
}

// spec: spec/12-runtime.md §12.3.1 — T-1050-a
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S124 owner=/dev fixed=S124/32e434dc
#[test]
fn s124_1050_two_steps_run_moves_off() {
    s124_two_step_bind_balance(Mode::Run, true);
}

// spec: spec/12-runtime.md §12.3.1 — T-1050-a
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S124 owner=/dev fixed=S124/32e434dc
#[test]
fn s124_1050_two_steps_link_moves_on() {
    s124_two_step_bind_balance(Mode::Link, false);
}

// spec: spec/12-runtime.md §12.3.1 — T-1050-a
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S124 owner=/dev fixed=S124/32e434dc
#[test]
fn s124_1050_two_steps_link_moves_off() {
    s124_two_step_bind_balance(Mode::Link, true);
}

// spec: spec/12-runtime.md §12.3.1 — T-1050-a
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S124 owner=/dev fixed=S124/32e434dc
#[test]
fn s124_1050_two_steps_repl_moves_on() {
    s124_two_step_bind_balance(Mode::Repl, false);
}

// spec: spec/12-runtime.md §12.3.1 — T-1050-a
// defect: class=node-span-collision locus=src/bind_chain_analysis.rs::make_bind found=S124 owner=/dev fixed=S124/32e434dc
#[test]
fn s124_1050_two_steps_repl_moves_off() {
    s124_two_step_bind_balance(Mode::Repl, true);
}
