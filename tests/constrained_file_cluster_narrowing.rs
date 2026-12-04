mod helpers;
use helpers::e2e::{Cranelisp, PreludeVariant};

fn file_cluster_float_repl(int_use: bool) {
    let source = format!(
        "(defn g [:a x] (+ x x))\n{}",
        if int_use {
            "(defn int-use [] (g 3))\n"
        } else {
            ""
        }
    );
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::TestStandard)
        .user(&source)
        .cli_flag("--no-cache")
        .stdin("(g 1.5)\n")
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains(":primitives/Float 3.0"),
        "file-checked constrained g accepts Float and gives 3.0 (Int use={int_use}):\n{}\n{}",
        out.stdout,
        out.stderr
    );
}

fn file_cluster_float_run(int_use: bool) {
    let source = format!(
        "(defn g [:a x] (+ x x))\n{}(defn main [] (primitives/pure (if (primitives/eq-f64 (g 1.5) 3.0) 0 1)))\n",
        if int_use {
            "(defn int-use [] (g 3))\n"
        } else {
            ""
        }
    );
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::TestStandard)
        .file("main.cl", &source)
        .cli_flag("--no-cache")
        .run("main.cl")
        .output();
    assert_eq!(
        out.status.code(),
        Some(0),
        "--run must accept g at Float and observe exactly 3.0 (Int use={int_use}):\n{}\n{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/03-types.md §3.3.2; spec/05-definitions.md §5.13.1 — T-NARROW, a caller cannot narrow the file's constrained scheme.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck found=S125 owner=/dev — provisional: cluster generalisation
#[test]
fn s125_t_narrow_file_int_use_preserves_float_repl() {
    file_cluster_float_repl(true);
}

// spec: spec/03-types.md §3.3.2; spec/05-definitions.md §5.13.1 — T-NARROW without the Int caller.
#[test]
fn s125_t_narrow_file_without_int_use_float_repl_control() {
    file_cluster_float_repl(false);
}

// spec: spec/03-types.md §3.3.2; spec/05-definitions.md §5.13.1 — T-NARROW also applies under --run.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck found=S125 owner=/dev — provisional: cluster generalisation
#[test]
fn s125_t_narrow_file_int_use_preserves_float_run() {
    file_cluster_float_run(true);
}

// spec: spec/03-types.md §3.3.2; spec/05-definitions.md §5.13.1 — T-NARROW --run without the Int caller.
#[test]
fn s125_t_narrow_file_without_int_use_float_run_control() {
    file_cluster_float_run(false);
}

fn same_caller_two_types(imported: bool) -> Cranelisp {
    let constrained = "(defn g [x] (+ x x))\n";
    let caller = "(defn main [] (primitives/pure
        (if (primitives/eq-i64 (g 3) 6)
            (if (primitives/eq-f64 (g 1.5) 3.0) 0 2)
            1)))\n";
    let compiler = Cranelisp::new()
        .with_prelude(PreludeVariant::TestStandard)
        .cli_flag("--no-cache");
    if imported {
        compiler
            .file("constrained.cl", constrained)
            .user(&format!("(import [constrained [g]])\n{caller}"))
    } else {
        compiler.user(&format!("{constrained}{caller}"))
    }
}

// Both calls must remain in main: one instantiation per calling definition
// would repair the S125 cells while still rejecting this program (§30.4).
// spec: spec/03-types.md §3.3.2; spec/05-definitions.md §5.13.1 — one file-loaded caller instantiates a constrained function at Int and Float.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck found=S125 owner=/dev — provisional: cluster generalisation
#[test]
fn s126_t_narrow_same_caller_int_and_float_repl() {
    same_caller_two_types(false)
        .stdin("(main)\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 0");
}

// spec: spec/03-types.md §3.3.2; spec/05-definitions.md §5.13.1 — imported control changes only the constrained function's module.
#[test]
fn s126_t_narrow_same_caller_int_and_float_repl_imported_control() {
    same_caller_two_types(true)
        .stdin("(main)\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 0");
}

// spec: spec/03-types.md §3.3.2; spec/05-definitions.md §5.13.1 — one batch caller instantiates a constrained function at Int and Float.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck found=S125 owner=/dev — provisional: cluster generalisation
#[test]
fn s126_t_narrow_same_caller_int_and_float_run() {
    same_caller_two_types(false)
        .run("user.cl")
        .output()
        .assert_ok();
}

// spec: spec/03-types.md §3.3.2; spec/05-definitions.md §5.13.1 — batch control moves only the constrained function into an imported module.
#[test]
fn s126_t_narrow_same_caller_int_and_float_run_imported_control() {
    same_caller_two_types(true)
        .run("user.cl")
        .output()
        .assert_ok();
}
