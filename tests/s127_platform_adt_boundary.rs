//! Audit probes: tests/plan/s127-evidence-delta.md §19.65 item 1.
//! S128 additions: tests/plan/s128-evidence-delta.md §6.2, cells 1–9 and 14–17.
mod helpers;
use helpers::e2e::{CrOutput, Cranelisp, PreludeVariant};
use std::os::unix::process::ExitStatusExt;

const TYPES: &str = include_str!("../platforms/adt-probe/probe.cl");

const NAMED: &str = "(named-number (Named (primitives/str-concat \"heap\" \"child\") 7))";
const APPLIED: &str = "(Just (Named (primitives/str-concat \"heap\" \"child\") 7))";

fn source(body: &str) -> String {
    format!(
        "(platform adt-probe)\n\
         (import [platform.adt-probe [tag-borrowed tag-captured make-red make-tint named-number boxed-number tone-of inner-after-outer maybe-number ghost-number]])\n\
         (import [probe [Shade Red Tint Named Boxed Tone Bright Muted Dark Painted Inner Outer Maybe Nothing Just]])\n\
         (defn main [] {body})\n"
    )
}

fn probe_builder(body: &str) -> Cranelisp {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .use_workspace_platforms()
        .file("probe.cl", TYPES)
        .user(&source(body))
        .env("CRANELISP_NO_LENIENT", "1")
        .env("CRANELISP_RC_STATS", "1")
}

fn probe(body: &str) -> CrOutput {
    probe_builder(body).run("user.cl").output()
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

fn residual(stderr: &str) -> i64 {
    let line = stderr
        .lines()
        .rev()
        .find(|s| s.contains("[RC_STATS]"))
        .expect("host ledger must be present");
    let field = |key: &str| -> u64 {
        line.split_whitespace()
            .find_map(|s| s.strip_prefix(key).and_then(|n| n.parse().ok()))
            .expect("ledger counter")
    };
    field("allocs=") as i64 - field("deallocs=") as i64
}

fn require_balance(out: &CrOutput) {
    let stderr = out.linked_stderr.as_deref().unwrap_or(&out.stderr);
    assert_eq!(residual(stderr), 0, "host ledger must balance:\n{stderr}");
}

// spec: spec/12-runtime.md §12.1.4; design/arch/platform-interface.md §5.5.2 — a nullary sum argument retains its tag.
// defect: class=scalar-as-pointer locus=crates/cranelisp-platform/src/adt.rs found=S127 owner=/dev fixed=S128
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
// defect: class=scalar-as-pointer locus=crates/cranelisp-platform/src/adt.rs found=S127 owner=/dev fixed=S128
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
// defect: class=scalar-as-pointer locus=crates/cranelisp-platform/src/adt.rs found=S127 owner=/dev fixed=S128
#[test]
fn nullary_result_constructed_by_platform() {
    let out = probe(
        "(primitives/bind (make-red 0) (fn [s] (primitives/pure (match s [Red 0 (Tint v) 91]))))",
    );
    require_result(&out, 0);
    require_balance(&out);
}

// spec: spec/12-runtime.md §12.1.4; §12.3.1; spec/10-io.md §10.10.3 — constructed data result control selects Tint with its payload.
#[test]
fn data_result_constructed_by_platform() {
    let out = probe(
        "(primitives/bind (make-tint 5) (fn [s] (primitives/pure (match s [Red 91 (Tint v) v]))))",
    );
    require_result(&out, 5);
    require_balance(&out);
}

// spec: spec/12-runtime.md §12.3.1; spec/10-io.md §10.10.3 — releasing the last parent reference releases its string child.
// defect: class=rc-miscount locus=crates/cranelisp-platform/src/lib.rs::dec_rc found=S127 owner=/dev fixed=S128
#[test]
fn last_owned_parent_with_string_child_released() {
    let out = probe("(named-number (Named (primitives/str-concat \"heap\" \"child\") 7))");
    require_result(&out, 7);
    require_balance(&out);
}

// spec: spec/12-runtime.md §12.3.1; spec/10-io.md §10.10.3 — releasing the last parent reference releases its ADT child transitively.
// defect: class=rc-miscount locus=crates/cranelisp-platform/src/lib.rs::dec_rc found=S127 owner=/dev fixed=S128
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

// spec: design/arch/platform-interface.md §5.6 — TB-1, cell 1.
#[test]
fn nullary_field_owned_through_parent() {
    require_result(&probe("(tone-of (Painted Dark 7))"), 2);
}

// spec: design/arch/platform-interface.md §5.6 — TB-1, cell 2, data control.
#[test]
fn data_field_owned_through_parent() {
    require_result(&probe("(tone-of (Painted (Bright 8) 7))"), 0);
}

// spec: spec/10-io.md §10.10.3; design/arch/platform-interface.md §5.7 — HR-1, cell 3.
#[test]
fn last_owned_parent_with_string_child_released_link() {
    let out = probe_builder(NAMED).link_then_run("user.cl").output();
    assert!(out.linked_stderr.is_some(), "linked executable must run");
    require_result(&out, 7);
    require_balance(&out);
}

// spec: spec/10-io.md §10.10.3; design/arch/platform-interface.md §5.7 — HR-1, cell 4.
#[test]
fn last_owned_parent_with_adt_child_released_link() {
    let out = probe_builder(
        "(boxed-number (Boxed (Named (primitives/str-concat \"heap\" \"child\") 7)))",
    )
    .link_then_run("user.cl")
    .output();
    assert!(out.linked_stderr.is_some(), "linked executable must run");
    require_result(&out, 7);
    require_balance(&out);
}

// spec: spec/10-io.md §10.10.3; design/arch/platform-interface.md §5.7 — HR-1, cell 5: Inner is in no signature.
#[test]
fn child_owned_past_its_parent_released() {
    let out =
        probe("(inner-after-outer (Outer (Inner (primitives/str-concat \"heap\" \"child\") 7)))");
    require_result(&out, 7);
    require_balance(&out);
}

// spec: spec/10-io.md §10.10.3; design/arch/platform-interface.md §5.5.6 — HR-1, cell 6.
#[test]
fn applied_parent_with_heap_child_released() {
    let out = probe(&format!("(maybe-number {APPLIED})"));
    require_result(&out, 7);
    require_balance(&out);
}

// spec: design/arch/platform-interface.md §5.6; §5.5.6 — TB-1/HR-1, cell 7.
#[test]
fn applied_parent_nullary_variant() {
    let out = probe("(maybe-number (let [n :(Maybe Named) Nothing] n))");
    require_result(&out, 0);
    require_balance(&out);
}

// spec: spec/10-io.md §10.10.3; design/arch/platform-interface.md §5.5.6 — HR-1, cell 8, program-side control.
#[test]
fn applied_parent_dropped_in_program() {
    let out = probe(&format!(
        "(primitives/pure (match {APPLIED} [Nothing 91 (Just child) (match child [(Named label n) n])]))"
    ));
    require_result(&out, 7);
    require_balance(&out);
}

// spec: design/platform/platform.md §4.5 — an unknown schema key ends inside the platform.
#[test]
fn unknown_release_key_ends_the_process() {
    let out = probe("(ghost-number (Named (primitives/str-concat \"heap\" \"child\") 7))");
    helpers::e2e::assert_no_compiler_refusal(&out.stderr);
    println!("status: {:?}\n{}\n{}", out.status, out.stdout, out.stderr);
    assert_eq!(
        out.status.signal(),
        Some(6),
        "unknown key must abort: {}",
        out.stderr
    );
    assert_eq!(out.status.code(), None);
    let lines: Vec<_> = out
        .stderr
        .lines()
        .filter(|l| l.contains("probe/Ghost"))
        .collect();
    assert_eq!(lines.len(), 1, "one key diagnostic: {}", out.stderr);
    assert!(
        lines[0].contains("probe/Named"),
        "known keys absent: {}",
        out.stderr
    );
    assert!(!out.stdout.contains("43"), "constant must not be printed");
}

// spec: spec/10-io.md §10.10.3; design/arch/platform-interface.md §5.5.6 — HR-1, cell 14.
#[test]
fn applied_parent_with_heap_child_released_link() {
    let out = probe_builder(&format!("(maybe-number {APPLIED})"))
        .link_then_run("user.cl")
        .output();
    assert!(out.linked_stderr.is_some(), "linked executable must run");
    require_result(&out, 7);
    require_balance(&out);
}

// spec: spec/10-io.md §10.10.3; design/arch/platform-interface.md §5.7 — HR-1, cell 15.
#[test]
fn last_owned_parent_released_on_warm_run() {
    let first = probe_builder(NAMED).run("user.cl").output();
    require_result(&first, 7);
    let warm = first
        .run_again()
        .use_workspace_platforms()
        .env("CRANELISP_NO_LENIENT", "1")
        .env("CRANELISP_RC_STATS", "1")
        .env("CRANELISP_MODULE_TRACE", "1")
        .run("user.cl")
        .output();
    require_result(&warm, 7);
    assert!(
        warm.stderr
            .contains("module-trace: cache hit (.meta valid) for probe"),
        "must restore probe: {}",
        warm.stderr
    );
    require_balance(&warm);
}

// spec: spec/10-io.md §10.10.3; design/arch/platform-interface.md §5.7 — HR-1, cell 16.
#[test]
fn repl_parent_release_survives_entry_rebuild() {
    use helpers::e2e::Stage;
    let run = |body: &str| {
        probe_builder(body).staged_output(&[
            Stage::Line("(main)"),
            Stage::Line("/sh printf '\\n;; rebuild\\n' >> user.cl"),
            Stage::Line("(main)"),
            Stage::Line("/quit"),
        ])
    };
    let control = run(
        "(primitives/pure (match (Named (primitives/str-concat \"heap\" \"child\") 7) [(Named label n) n]))",
    );
    let subject = run(NAMED);
    for out in [&control, &subject] {
        assert!(
            out.status.success(),
            "session must exit cleanly: status {:?}\n{}\n{}",
            out.status,
            out.stdout,
            out.stderr
        );
        assert!(!out.stdout.contains("error:"), "{}", out.stdout);
        assert_eq!(
            out.stdout.matches(":primitives/Int 7").count(),
            2,
            "two calls return 7: {}",
            out.stdout
        );
        assert!(
            out.stdout.contains("[updated:"),
            "entry must rebuild: {}",
            out.stdout
        );
    }
    assert_eq!(
        residual(&subject.stderr) - residual(&control.stderr),
        0,
        "marginal parent release must balance\nsubject: {}\ncontrol: {}",
        subject.stderr,
        control.stderr
    );
}

// spec: design/arch/platform-interface.md §5.7; design/int/io-integration.md §2.7 — HR-1, cell 17, macro safety fence.
#[test]
fn release_in_macro_clause_ends_naming_key() {
    let entry = source("(primitives/pure (seven))");
    let entry = entry.replace("(defn main", "(defmacro seven ([] (let [io (named-number (Named (primitives/str-concat \"heap\" \"child\") 7))] (quote 7))))\n(defn main");
    let out = probe_builder("(primitives/pure 0)")
        .user(&entry)
        .run("user.cl")
        .output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "must stop in macro clause, not return 7: status {:?}\n{}\n{}",
        out.status,
        out.stdout,
        out.stderr
    );
    assert!(
        out.stderr.contains("probe/Named"),
        "key must be named: {}",
        out.stderr
    );
    assert!(
        !out.stdout.contains(":primitives/Int 7"),
        "macro must not return 7"
    );
}

fn sum_platform_builder(body: &str) -> Cranelisp {
    let program = format!(
        "(platform adt-probe)\n(import [platform.adt-probe [pure-red pure-tint make-big-1024 wide-tag make-wide-1024]])\n(import [probe [Shade Red Tint Wide Big]])\n(defn main [] {body})\n"
    );
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .use_workspace_platforms()
        .file("probe.cl", TYPES)
        .user(&program)
        .env("CRANELISP_NO_LENIENT", "1")
        .env("CRANELISP_RC_STATS", "1")
}

// spec: spec/10-io.md §10.10.3
#[test]
fn platform_pure_tag_payload_matched() {
    let out = sum_platform_builder(
        "(primitives/bind (pure-red 0) (fn [s] (primitives/pure (match s [Red 7 (Tint v) 91]))))",
    )
    .run("user.cl")
    .output();
    require_result(&out, 7);
    require_balance(&out);
}

// spec: spec/10-io.md §10.10.3
#[test]
fn platform_pure_block_payload_matched() {
    let out = sum_platform_builder(
        "(primitives/bind (pure-tint 7) (fn [s] (primitives/pure (match s [Red 91 (Tint v) v]))))",
    )
    .run("user.cl")
    .output();
    require_result(&out, 7);
    require_balance(&out);
}

// spec: spec/05-definitions.md §5.2.4
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn platform_builds_fieldless_tag_at_1024() {
    let out = sum_platform_builder("(primitives/bind (make-big-1024 0) (fn [s] (primitives/pure (match s [probe/Big.C1024 7 _ 91]))))").run("user.cl").output();
    require_result(&out, 7);
}

// spec: spec/05-definitions.md §5.2.4
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn platform_reads_fieldless_value_of_unfit_type() {
    let out = sum_platform_builder("(primitives/bind (wide-tag probe/Wide.C1024) (fn [tag] (primitives/pure (if (primitives/eq-i64 tag 1024) 7 91))))").run("user.cl").output();
    require_result(&out, 7);
    require_balance(&out);
}

// spec: spec/05-definitions.md §5.2.4
#[test]
fn platform_reads_data_value_of_unfit_type() {
    let out = sum_platform_builder("(primitives/bind (wide-tag (probe/Wide.D 5)) (fn [tag] (primitives/pure (if (primitives/eq-i64 tag 1025) 7 91))))").run("user.cl").output();
    require_result(&out, 7);
}

// spec: spec/05-definitions.md §5.2.4
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn platform_builds_fieldless_value_of_unfit_type() {
    let out = sum_platform_builder("(primitives/bind (make-wide-1024 0) (fn [s] (primitives/pure (match s [probe/Wide.C1024 7 (probe/Wide.D v) v _ 91]))))").run("user.cl").output();
    require_result(&out, 7);
    require_balance(&out);
}

// spec: spec/05-definitions.md §5.2.4
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn platform_builds_fieldless_value_of_unfit_type_link() {
    let out = sum_platform_builder("(primitives/bind (make-wide-1024 0) (fn [s] (primitives/pure (match s [probe/Wide.C1024 7 (probe/Wide.D v) v _ 91]))))").link_then_run("user.cl").output();
    assert!(
        out.linked_stderr.is_some(),
        "linked executable must run: {}",
        out.stderr
    );
    require_result(&out, 7);
    require_balance(&out);
}
