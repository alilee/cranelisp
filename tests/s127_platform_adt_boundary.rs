//! Audit probes: tests/plan/s127-evidence-delta.md §19.65 item 1.
//! Defect classes are provisional; QA must attribute the failures and name owners.
mod helpers;
use helpers::e2e::{CrOutput, Cranelisp, PreludeVariant};
use std::os::unix::process::ExitStatusExt;

const TYPES: &str = include_str!("../platforms/adt-probe/probe.cl");

fn probe(body: &str) -> CrOutput {
    let source = format!(
        "(platform adt-probe)\n\
         (import [platform.adt-probe [tag-borrowed tag-captured make-red make-tint named-number boxed-number]])\n\
         (import [probe [Shade Red Tint Named Boxed]])\n\
         (defn main [] {body})\n"
    );
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .use_workspace_platforms()
        .file("probe.cl", TYPES)
        .user(&source)
        .env("CRANELISP_NO_LENIENT", "1")
        .env("CRANELISP_RC_STATS", "1")
        .run("user.cl")
        .output()
}

fn require_result(out: &CrOutput, expected: i32) {
    println!(
        "exit: {:?}; signal: {:?}\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        out.status.signal(),
        out.stdout,
        out.stderr
    );
    assert!(
        !out.stderr.contains("error:") && !out.stderr.contains("failed to load"),
        "probe must reach execution, not a build/load failure: {}",
        out.stderr
    );
    assert_eq!(
        out.status.code(),
        Some(expected),
        "expected clean exit {expected}; status {:?}\nstdout:\n{}\nstderr:\n{}",
        out.status,
        out.stdout,
        out.stderr
    );
}

fn require_balance(out: &CrOutput) {
    let line = out
        .stderr
        .lines()
        .rev()
        .find(|s| s.contains("[RC_STATS]"))
        .expect("host ledger must be present");
    let field = |key: &str| -> u64 {
        line.split_whitespace()
            .find_map(|s| s.strip_prefix(key).and_then(|n| n.parse().ok()))
            .expect("ledger counter")
    };
    assert_eq!(
        field("allocs="),
        field("deallocs="),
        "host ledger must balance:\n{}",
        out.stderr
    );
}

// spec: spec/12-runtime.md §12.1.4; design/arch/platform-interface.md §5.5.2 — a nullary sum argument retains its tag.
// defect: class=scalar-as-pointer locus=crates/cranelisp-platform/src/adt.rs found=S127 owner=/arch
#[test]
fn nullary_argument_tag_read() {
    require_result(&probe("(tag-borrowed Red)"), 0);
}

// spec: spec/12-runtime.md §12.1.4 — data variant control; intentionally no release/ledger assertion.
#[test]
fn data_argument_tag_read() {
    require_result(&probe("(tag-borrowed (Tint 5))"), 1);
}

// spec: spec/12-runtime.md §12.1.4; §12.3.1 — consuming capture accepts a nullary sum argument.
// defect: class=scalar-as-pointer locus=crates/cranelisp-platform/src/adt.rs found=S127 owner=/arch
#[test]
fn nullary_argument_released_by_capture() {
    let out = probe("(tag-captured Red)");
    require_result(&out, 0);
    require_balance(&out);
}

// spec: spec/12-runtime.md §12.3.1 — scalar-field variant capture control.
#[test]
fn data_argument_released_by_capture() {
    let out = probe("(tag-captured (Tint 5))");
    require_result(&out, 1);
    require_balance(&out);
}

// spec: spec/12-runtime.md §12.1.4; §12.3.1 — constructed nullary result selects Red and is released.
// defect: class=scalar-as-pointer locus=crates/cranelisp-platform/src/adt.rs found=S127 owner=/arch
#[test]
fn nullary_result_constructed_by_platform() {
    let out = probe(
        "(primitives/bind (make-red 0) (fn [s] (primitives/pure (match s [Red 0 (Tint v) 91]))))",
    );
    require_result(&out, 0);
    require_balance(&out);
}

// spec: spec/12-runtime.md §12.1.4; §12.3.1 — constructed data result control selects Tint with its payload.
#[test]
fn data_result_constructed_by_platform() {
    let out = probe(
        "(primitives/bind (make-tint 5) (fn [s] (primitives/pure (match s [Red 91 (Tint v) v]))))",
    );
    require_result(&out, 5);
    require_balance(&out);
}

// spec: spec/12-runtime.md §12.3.1 — releasing the last parent reference releases its string child.
// defect: class=rc-miscount locus=crates/cranelisp-platform/src/lib.rs::dec_rc found=S127 owner=/arch
#[test]
fn last_owned_parent_with_string_child_released() {
    let out = probe("(named-number (Named (primitives/str-concat \"heap\" \"child\") 7))");
    require_result(&out, 7);
    require_balance(&out);
}

// spec: spec/12-runtime.md §12.3.1 — releasing the last parent reference releases its ADT child transitively.
// defect: class=rc-miscount locus=crates/cranelisp-platform/src/lib.rs::dec_rc found=S127 owner=/arch
#[test]
fn last_owned_parent_with_adt_child_released() {
    let out = probe("(boxed-number (Boxed (Named (primitives/str-concat \"heap\" \"child\") 7)))");
    require_result(&out, 7);
    require_balance(&out);
}

// spec: spec/12-runtime.md §12.3.1 — program-side destruction of the same parent is the control.
#[test]
fn parent_with_heap_child_dropped_in_program() {
    let out = probe(
        "(primitives/pure (match (Named (primitives/str-concat \"heap\" \"child\") 7) [(Named label n) n]))",
    );
    require_result(&out, 7);
    require_balance(&out);
}
