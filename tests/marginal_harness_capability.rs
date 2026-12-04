//! Capability fence for `tests/helpers/marginal.rs` — the marginal-balance
//! harness (S118 Branch-F closure; `sprints/SPRINT.md` §Notes 2026-07-26).
//!
//! METHOD §2.2: **an instrument is unverified until it is proven to detect.**
//! The marginal harness now carries four baseline cells whose GREEN is the
//! sprint's evidence that `conj`, the int-accumulator control, and the M3 clean
//! child leak nothing. That evidence is only worth what this file proves:
//!
//!  1. a leak of ONE block on the subject side shows up as a marginal residual
//!     of exactly one — the harness cannot subtract a real defect away;
//!  2. two identical children read exactly zero — the harness does not
//!     manufacture a marginal out of run-to-run noise;
//!  3. the ambient stdlib-session term (FIXME 0889) that the retrofitted cells
//!     subtract is
//!     **deterministic run-to-run**, so it cancels exactly rather than
//!     approximately. This is the load-bearing precondition of the whole
//!     approach: a wandering ambient term would turn every marginal cell into
//!     noise with a plausible-looking number attached.
//!
//! The injected leak in (1) is the closed M3 detection-proof plant
//! (`CRANELISP_TEST_FAULTS=s116-detection-proof-v1`, `CRANELISP_TEST_FAULT=M3Leak`
//! — `design/intrinsics/diagnostic-modes.md` §7.2/§7.3), armed on the SUBJECT
//! child only. It suppresses exactly one production dealloc discharge, which is
//! the smallest leak the allocator can express — so this fence pins the
//! harness's resolution at one block, not at "some visible amount".
//!
//! No live compiler behaviour is asserted here, so this file cannot expire when
//! someone else's change lands: (1) is a plant, (2) is a tautology the harness
//! must honour, and (3) is stated as equality between two runs rather than
//! against any particular ambient number.

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::marginal::{Child, MarginalPair};

/// Trivial program; the mini-prelude children below compile in milliseconds.
const TRIVIAL: &str = "(import [primitives [pure]])\n\
     (defn main [] (primitives/pure 0))\n";

/// A one-module library tree with nothing in it but an empty prelude — the
/// cheapest possible child that still exercises the full `--run` path.
fn mini_child() -> Child {
    Child::new(TRIVIAL).lib_file("prelude.cl", "")
}

// The harness must surface a ONE-BLOCK leak on the subject side. Control and
// subject are byte-identical children; the subject additionally arms the M3
// plant, which suppresses exactly one dealloc discharge. A harness that
// normalised, rounded, or otherwise absorbed the difference would read 0 here
// and every marginal cell in the suite would be worthless.
// spec: (harness capability fence — no single spec §) — the normative statements
//       are `sprints/METHOD.md` §2.2 (an instrument is unverified until proven to
//       detect) and `design/intrinsics/diagnostic-modes.md` §7.2 (the closed
//       plant protocol).
#[test]
fn marginal_harness_detects_a_single_injected_leak_in_the_subject() {
    let m = MarginalPair::new(
        "one suppressed dealloc discharge, injected by the M3 plant",
        mini_child(),
        mini_child()
            .env("CRANELISP_TEST_FAULTS", "s116-detection-proof-v1")
            .env("CRANELISP_TEST_FAULT", "M3Leak"),
    )
    .measure();

    assert_eq!(
        m.residual(),
        1,
        "the marginal harness MUST surface a one-block leak on the subject side. \
         The M3 plant suppresses exactly one dealloc, so the marginal residual is \
         exactly 1; a 0 here means the harness cannot see a real leak and every \
         cell built on it is a false green.\n{}",
        m.report()
    );
    assert_eq!(
        m.allocs(),
        0,
        "the plant suppresses a DEALLOC, so the marginal must be visible on the \
         dealloc side alone — a marginal alloc here means the plant changed what \
         the child does, not just what it frees.\n{}",
        m.report()
    );
}

// The other polarity: identical children must read exactly zero. A harness that
// drifted — leaking harness-side state between the two spawns, reusing a cache,
// inheriting ambient environment differently on the two sides — would show a
// spurious non-zero marginal and turn every retrofitted cell RED for a reason
// that has nothing to do with the compiler.
// spec: (harness capability fence — no single spec §) — `sprints/METHOD.md` §2.2.
#[test]
fn marginal_harness_reads_zero_for_identical_children() {
    let m = MarginalPair::new("nothing at all", mini_child(), mini_child()).measure();
    assert_eq!(
        m.residual(),
        0,
        "identical children MUST produce a zero marginal.\n{}",
        m.report()
    );
    assert_eq!(
        (m.allocs(), m.deallocs()),
        (0, 0),
        "identical children MUST agree on both counters, not merely on their \
         difference — a compensating pair of drifts is still drift.\n{}",
        m.report()
    );
}

// The precondition the four retrofitted baseline cells rest on: the ambient
// stdlib-prelude residual (FIXME 0889 — 1143 allocations at S118, 46
// unclassified at S122) is the SAME number in two independent children, so
// subtracting it is exact rather than approximate. Stated as equality between
// the two runs, not against any particular number, so it survives each change
// to that residual unchanged (both sides simply become balanced when it goes).
//
// This is the one cell here that pays for two full stdlib children; it is worth
// it, because if this equality ever fails then `ms_p8_conj_leak` and
// `intrinsics_m3_detection_s116` are measuring noise and their greens mean
// nothing.
// spec: (harness capability fence — no single spec §) — `sprints/METHOD.md` §2.2;
//       the ambient term is `tests/plan/s118-test-plan.md` §2.5 / FIXME 0889.
#[test]
fn marginal_harness_cancels_the_ambient_prelude_residual_deterministically() {
    let stdlib_child = || Child::new(TRIVIAL).use_workspace_stdlib_for_stdlib_conformance_only();
    let m = MarginalPair::new(
        "two identical full-stdlib children",
        stdlib_child(),
        stdlib_child(),
    )
    .measure();

    assert_eq!(
        m.control().residual(),
        m.subject().residual(),
        "the ambient prelude-load residual MUST be identical in two independent \
         children, or it cannot be cancelled by subtraction and every marginal \
         cell over a stdlib child is measuring noise.\n{}",
        m.report()
    );
    assert_eq!(
        m.residual(),
        0,
        "identical stdlib children MUST produce a zero marginal.\n{}",
        m.report()
    );
}

// spec: AGENTS.md §Assurance — C-5: the linked marginal instrument still detects one block.
#[test]
fn linked_marginal_instrument_detects_one_block_and_identical_control_is_zero() {
    let child = || mini_child().link_then_run();
    let control = MarginalPair::new("linked identical children", child(), child()).measure();
    assert_eq!(
        (control.allocs(), control.deallocs()),
        (0, 0),
        "{}",
        control.report()
    );
    let planted = MarginalPair::new(
        "linked one-block plant",
        child(),
        child()
            .env("CRANELISP_TEST_FAULTS", "s116-detection-proof-v1")
            .env("CRANELISP_TEST_FAULT", "M3Leak"),
    )
    .measure();
    assert_eq!(planted.residual(), 1, "{}", planted.report());
    assert_eq!(planted.allocs(), 0, "{}", planted.report());
}

// spec: AGENTS.md §Assurance — refused children cannot establish allocator balance.
#[test]
fn marginal_harness_rejects_a_pair_of_compiler_refusals() {
    let refused = || Child::new("(defn main [] (primitives/pure (primitives/add-i64 true 1)))");
    let failure = std::panic::catch_unwind(|| {
        MarginalPair::new("planted compiler refusal", refused(), refused())
            .measure()
            .assert_balanced("refused programs never ran");
    })
    .expect_err("a refused pair must fail even when its counters balance");
    let message = failure
        .downcast_ref::<String>()
        .map(String::as_str)
        .or_else(|| failure.downcast_ref::<&str>().copied())
        .unwrap_or("");
    assert!(message.contains("error diagnostic"), "{message}");
    MarginalPair::new("valid control after refusal", mini_child(), mini_child())
        .measure()
        .assert_balanced("valid children still balance");
}

// spec: AGENTS.md §Assurance — refused REPL children cannot establish allocator balance.
#[test]
fn marginal_harness_rejects_a_pair_of_repl_refusals() {
    for input in [
        "(primitives/add-i64 true 1)\n",
        "(primitives/add-i64\ntrue 1)\n",
    ] {
        let refused = || Child::repl(input);
        let failure = std::panic::catch_unwind(|| {
            MarginalPair::new("planted REPL refusal", refused(), refused())
                .measure()
                .assert_balanced("refused turns never ran");
        })
        .expect_err("refused REPL children must fail even when counters balance");
        let message = failure.downcast_ref::<String>().expect("diagnostic panic");
        assert!(
            message.contains("error diagnostic") && message.contains("Error: type error"),
            "{message}"
        );
    }
    let valid = || Child::repl("(primitives/add-i64 20 22)\n");
    let pair = MarginalPair::new("valid REPL control", valid(), valid()).measure();
    assert!(pair.control().stdout.contains(":primitives/Int 42"));
    assert!(pair.subject().stdout.contains(":primitives/Int 42"));
    pair.assert_balanced("valid REPL children still balance");
}

// spec: AGENTS.md §Assurance — valid printed Error text cannot invalidate balance.
#[test]
fn marginal_harness_accepts_declared_printed_error_text() {
    let turns = "(platform stdio)\n(import [platform.stdio [print]])\n(print \"Error: example\")\n";
    let child = || Child::repl(turns).printed_error_lines(&["Error: example"]);
    let pair = MarginalPair::new("declared REPL printed text", child(), child()).measure();
    assert!(pair.control().stdout.contains("Error: example"));
    pair.assert_balanced("program output is valid");
    let program = "(platform stdio)\n(import [platform.stdio [print]])\n(defn main [] (print \"Error: example\"))";
    let pair = MarginalPair::new(
        "batch printed text",
        Child::new(program),
        Child::new(program),
    )
    .measure();
    assert_eq!(pair.control().stdout.trim(), "Error: example");
    pair.assert_balanced("batch stdout is program output");
}

// spec: AGENTS.md §Assurance — declared prints need independent turn completion.
#[test]
fn marginal_harness_rejects_diagnostic_substituted_for_declared_print() {
    let turns = "(primitives/add-i64 true 1)\n(primitives/add-i64 20 22)\n";
    let refused = helpers::e2e::Cranelisp::new().repl().stdin(turns).output();
    let diagnostic = helpers::e2e::repl_output_lines(&refused.stdout)
        .into_iter()
        .find(|line| line.starts_with("Error: type error"))
        .expect("planted type refusal");
    assert!(refused.stdout.contains(":primitives/Int 42"));
    let child = || Child::repl(turns).printed_error_lines(&[&diagnostic]);
    let failure = std::panic::catch_unwind(|| {
        MarginalPair::new("diagnostic replacing print", child(), child()).measure();
    })
    .expect_err("a refused pair cannot pass by declaring its diagnostic as output");
    let message = failure.downcast_ref::<String>().expect("diagnostic panic");
    assert!(message.contains("completion evidence"), "{message}");
}
