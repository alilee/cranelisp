//! Regression cells: tests/plan/s128-evidence-delta.md §18.5 and §19.1; open defect ACT-1141.
mod helpers;
use helpers::e2e::{CrOutput, Cranelisp, PreludeVariant};
use helpers::marginal::{Child, Instrument, Marginal, MarginalPair};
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

// spec: spec/04-expressions.md §4.2.1; spec/05-definitions.md §5.2.4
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

// spec: spec/05-definitions.md §5.2.3; spec/12-runtime.md §12.9.4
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

fn unfit_declaration() -> String {
    source(3, false)
        .split_once("(defn tell")
        .unwrap()
        .0
        .to_string()
}

fn run_program(program: &str) -> CrOutput {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .env("CRANELISP_NO_LENIENT", "1")
        .user(program)
        .run("user.cl")
        .output()
}

fn measured_main(label: &str, common: &str, main: &str, expected: i32, linked: bool) -> Marginal {
    let control = format!("{common}(defn main [] (primitives/pure {expected}))\n");
    let subject = format!("{common}(defn main [] {main})\n");
    let child = |program: &str| {
        let c = Child::new(program).env("CRANELISP_NO_LENIENT", "1");
        if linked { c.link_then_run() } else { c }
    };
    let pair = MarginalPair::new(label, child(&control), child(&subject))
        .instrument(Instrument::RcStats)
        .measure();
    println!("{}", pair.report());
    assert_eq!(
        pair.control().exit_code(),
        Some(expected),
        "{}",
        pair.report()
    );
    assert_eq!(
        pair.subject().exit_code(),
        Some(expected),
        "{}",
        pair.report()
    );
    pair.assert_balanced(label);
    pair
}

// spec: spec/04-expressions.md §4.2.1; spec/05-definitions.md §5.2.4
#[test]
fn unfit_type_low_constructor_matches_run() {
    require_seven(&probe(3, false).run("user.cl").output());
}

// spec: spec/05-definitions.md §5.2.4
#[test]
fn unfit_type_data_constructor_matches_run() {
    let program = source(3, false)
        .replace("(tell C3)", "(tell (D 7))")
        .replace("[C3 7", "[C3 91");
    require_seven(&run_program(&program));
}

fn unfit_balance(linked: bool) {
    let common = format!(
        "{}(defn tell [:(Big primitives/Int) b] (match b [C1024 2 C3 3 (D v) v _ 91]))\n(defn ignore [:(Big primitives/Int) b] 1)\n",
        unfit_declaration()
    );
    measured_main(
        "unfit field-less match and discard",
        &common,
        "(primitives/pure (primitives/add-i64 (primitives/add-i64 (tell C1024) (tell C3)) (primitives/add-i64 (ignore C1024) (tell (D 1)))))",
        7,
        linked,
    );
}

// spec: spec/12-runtime.md §12.1.4; spec/05-definitions.md §5.2.4; spec/12-runtime.md §12.3.1
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn unfit_type_fieldless_values_balance_run() {
    unfit_balance(false);
}

// spec: spec/05-definitions.md §5.2.4; spec/12-runtime.md §12.3.1
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn unfit_type_fieldless_values_balance_link() {
    unfit_balance(true);
}

// spec: spec/05-definitions.md §5.2.4; spec/12-runtime.md §12.3.1
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn unfit_type_fieldless_child_released_through_parent() {
    let common = format!(
        "{}(deftype (Box a) (Box [:a v]))\n(defn ignore [:(Box (Big primitives/Int)) b] 7)\n",
        unfit_declaration()
    );
    measured_main(
        "field-less child released with parent",
        &common,
        "(primitives/pure (ignore (Box C1024)))",
        7,
        false,
    );
}

// spec: spec/05-definitions.md §5.2.4; spec/12-runtime.md §12.3.1
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn unfit_type_fieldless_value_shared_twice() {
    let common = format!(
        "{}(deftype (Pair a) (Pair [:a left :a right]))\n(defn tell [:(Big primitives/Int) b] (match b [C1024 3 (D v) v _ 91]))\n(defn both [:(Pair (Big primitives/Int)) p] (match p [(Pair a b) (primitives/add-i64 (tell a) (tell b))]))\n",
        unfit_declaration()
    );
    measured_main(
        "shared field-less value",
        &common,
        "(primitives/pure (let [c C1024] (both (Pair c c))))",
        6,
        false,
    );
}

// spec: spec/12-runtime.md §12.9.4
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn unfit_type_fieldless_value_displays_repl() {
    let program = format!(
        "{}(defn low [] :(Big primitives/Int) C3)\n(defn pick [] :(Big primitives/Int) C1024)\n",
        unfit_declaration()
    );
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .user(&program)
        .env("CRANELISP_NO_LENIENT", "1")
        .stdin("(low)\n(pick)\n")
        .output();
    helpers::e2e::assert_no_compiler_refusal(&out.stderr);
    println!("status: {:?}\n{}\n{}", out.status, out.stdout, out.stderr);
    assert!(
        out.stdout.contains(":(user/Big primitives/Int) Big.C3"),
        "{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":(user/Big primitives/Int) Big.C1024"),
        "{}",
        out.stdout
    );
    out.assert_ok();
}

// spec: spec/12-runtime.md §12.9.5
// defect: class=tag-range-overflow locus=crates/cranelisp-types/src/adt_build.rs::constructor-tag-assignment found=S128 owner=/arch
#[test]
fn unfit_type_fieldless_value_trace_result() {
    let program = format!(
        "{}(defn same [:(Big primitives/Int) b] b)\n(defn main [] (primitives/pure (match (trace (same C1024)) [(primitives/TraceCall name params result children nanos) (if (primitives/str-eq result \"Big.C1024\") 7 91)])))\n",
        unfit_declaration()
    );
    require_seven(&run_program(&program));
}

// spec: spec/05-definitions.md §5.2.3
#[test]
fn fieldless_only_type_at_1024_matched_and_dropped_in_parent() {
    let program = format!(
        "{}(deftype (Box a) (Box [:a v]))\n(defn tell [:(Big primitives/Int) b] (match b [C1024 7 _ 91]))\n(defn open [:(Box (Big primitives/Int)) b] (match b [(Box v) (tell v)]))\n(defn main [] (primitives/pure (open (Box C1024))))\n",
        fieldless_type()
    );
    require_seven(&run_program(&program));
}

fn fitting_common() -> String {
    format!(
        "{}(defn tell [:(Fit primitives/Int) b] (match b [C1023 7 (D v) v _ 91]))\n",
        unfit_declaration()
            .replace(" C1024", "")
            .replace("Big", "Fit")
    )
}

// spec: spec/12-runtime.md §12.1.4; spec/appendix-c-nfr.md §C.6.2
#[test]
fn fieldless_at_1023_of_fitting_type_does_not_allocate() {
    let pair = measured_main(
        "fitting field-less constructor",
        &fitting_common(),
        "(primitives/pure (tell C1023))",
        7,
        false,
    );
    assert_eq!(pair.allocs(), 0, "{}", pair.report());
}

// spec: spec/appendix-c-nfr.md §C.6.2
#[test]
fn data_constructor_of_fitting_type_allocates() {
    let pair = measured_main(
        "fitting data constructor counter control",
        &fitting_common(),
        "(primitives/pure (tell (D 7)))",
        7,
        false,
    );
    assert!(pair.allocs() >= 1, "{}", pair.report());
}

// spec: spec/appendix-c-nfr.md §C.6.2
#[test]
fn scalar_operations_do_not_allocate() {
    let common = "(defn scalar [:primitives/Int x] (if (primitives/lt-i64 (primitives/add-i64 x 1) 10) (primitives/sub-i64 x 1) 91))\n";
    let pair = measured_main(
        "scalar arithmetic comparison and conditional",
        common,
        "(primitives/pure (scalar 8))",
        7,
        false,
    );
    assert_eq!(pair.allocs(), 0, "{}", pair.report());
}
