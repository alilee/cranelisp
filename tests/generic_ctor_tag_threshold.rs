//! Regression cells: tests/plan/s128-evidence-delta.md §18.5 and §19.1; open defect ACT-1141.
mod helpers;
use helpers::e2e::{CrOutput, Cranelisp, PreludeVariant};
use std::fmt::Write;
use std::os::unix::process::ExitStatusExt;

fn source(ordinal: usize, disposal_only: bool) -> String {
    let mut program = String::from("(deftype (Big a)");
    for i in 0..=1024 {
        write!(program, " C{i}").unwrap();
    }
    program.push_str(" (D [:a v]))\n");
    if disposal_only {
        program.push_str("(defn ignore [:(Big primitives/Int) b] 7)\n");
        writeln!(
            program,
            "(defn main [] (primitives/pure (ignore C{ordinal})))"
        )
        .unwrap();
    } else {
        writeln!(
            program,
            "(defn tell [:(Big primitives/Int) b] (match b [C{ordinal} 7 (D v) v _ 91]))"
        )
        .unwrap();
        writeln!(
            program,
            "(defn main [] (primitives/pure (tell C{ordinal})))"
        )
        .unwrap();
    }
    program
}

fn probe(ordinal: usize, disposal_only: bool) -> Cranelisp {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .user(&source(ordinal, disposal_only))
        .env("CRANELISP_NO_LENIENT", "1")
}

fn require_seven(out: &CrOutput) {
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
        Some(7),
        "expected clean exit 7; status {:?}; signal {:?}\nstdout:\n{}\nstderr:\n{}",
        out.status,
        out.status.signal(),
        out.stdout,
        out.stderr
    );
}

// spec: spec/05-definitions.md §5.2.4
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn nullary_constructor_at_1024_matches_run() {
    require_seven(&probe(1024, false).run("user.cl").output());
}

// spec: spec/05-definitions.md §5.2.4
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn nullary_constructor_at_1024_matches_link() {
    let out = probe(1024, false).link_then_run("user.cl").output();
    assert!(out.linked_stderr.is_some(), "linked executable must run");
    require_seven(&out);
}

// spec: spec/05-definitions.md §5.2.4
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn nullary_constructor_at_1024_disposed_without_match() {
    require_seven(&probe(1024, true).run("user.cl").output());
}

// spec: spec/05-definitions.md §5.2.4
#[test]
fn nullary_constructor_at_1023_matches_run_control() {
    require_seven(&probe(1023, false).run("user.cl").output());
}

fn fieldless_type() -> String {
    let mut declaration = String::from("(deftype (Big a)");
    for i in 0..=1024 {
        write!(declaration, " C{i}").unwrap();
    }
    declaration.push_str(")\n");
    declaration
}

fn fieldless_source(ordinal: usize) -> String {
    format!(
        "{}(defn pick [] :(Big primitives/Int) C{ordinal})\n\
         (defn same [:(Big primitives/Int) b] b)\n",
        fieldless_type()
    )
}

fn display_probe(ordinal: usize) -> CrOutput {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .user(&fieldless_source(ordinal))
        .env("CRANELISP_NO_LENIENT", "1")
        .repl()
        .stdin("(pick)\n")
        .output()
}

fn require_constructor_display(out: &CrOutput, ordinal: usize) {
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
    assert!(
        out.status.success(),
        "expected clean REPL exit; status {:?}; signal {:?}",
        out.status,
        out.status.signal()
    );
    assert!(
        out.stdout
            .contains(&format!(":(user/Big primitives/Int) Big.C{ordinal}")),
        "expected qualified type and constructor name:\n{}",
        out.stdout
    );
}

fn trace_probe(ordinal: usize) -> CrOutput {
    let program = format!(
        "{}(defn main [] (primitives/pure\n\
           (match (trace (same C{ordinal}))\n\
             [(primitives/TraceCall name params result children nanos)\n\
               (if (primitives/str-eq result \"Big.C{ordinal}\") 7 91)])))\n",
        fieldless_source(ordinal)
    );
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .user(&program)
        .env("CRANELISP_NO_LENIENT", "1")
        .run("user.cl")
        .output()
}

fn platform_tag_probe(ordinal: usize) -> CrOutput {
    // Existing platform consumers share the schema; generate this boundary's
    // large declaration here rather than depending on its on-disk spelling.
    let types = include_str!("../platforms/adt-probe/probe.cl");
    let (other_types, _) = types.split_once("(deftype (Big a)").unwrap();
    let types = format!("{other_types}{}", fieldless_type());
    let program = format!(
        "(platform adt-probe)\n\
         (import [platform.adt-probe [big-tag]])\n\
         (import [probe [Big C{ordinal}]])\n\
         (defn main [] (primitives/bind (big-tag C{ordinal})\n\
           (fn [tag] (primitives/pure (if (primitives/eq-i64 tag {ordinal}) 7 91)))))\n"
    );
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .use_workspace_platforms()
        .file("probe.cl", &types)
        .user(&program)
        .env("CRANELISP_NO_LENIENT", "1")
        .run("user.cl")
        .output()
}

// spec: spec/12-runtime.md §12.9.4
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn fieldless_generic_constructor_at_1024_displays_repl() {
    require_constructor_display(&display_probe(1024), 1024);
}

// spec: spec/12-runtime.md §12.9.4
#[test]
fn fieldless_generic_constructor_at_1023_displays_repl_control() {
    require_constructor_display(&display_probe(1023), 1023);
}

// spec: spec/12-runtime.md §12.9.5
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn fieldless_generic_constructor_at_1024_trace_result() {
    require_seven(&trace_probe(1024));
}

// spec: spec/12-runtime.md §12.9.5
#[test]
fn fieldless_generic_constructor_at_1023_trace_result_control() {
    require_seven(&trace_probe(1023));
}

// spec: spec/05-definitions.md §5.2.4
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn fieldless_generic_constructor_at_1024_platform_tag_read() {
    require_seven(&platform_tag_probe(1024));
}

// spec: spec/05-definitions.md §5.2.4
#[test]
fn fieldless_generic_constructor_at_1023_platform_tag_read_control() {
    require_seven(&platform_tag_probe(1023));
}
