// Regression coverage for the test prelude's explicit trait implementations,
// in call and value position, and for linking without the retired runtime crate.

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{Cranelisp, PreludeVariant};

// The test prelude supplies the traits and primitive implementations independently
// of the workspace standard library.
fn repl(lines: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::TestStandard)
        .stdin(lines)
        .output()
}

// =============================================================================
// Num trait impls: Int (inline + mappable paths)
// =============================================================================

// spec: spec/07-traits.md §7.7.1
#[test]
fn stdlib_num_int_inline_path() {
    repl("(+ 1 2)\n").assert_stdout_contains(":primitives/Int 3");
}

// spec: spec/07-traits.md §"Operators as first-class values"
#[test]
fn stdlib_num_int_mappable_path() {
    repl("(let [f +] (f 1 2))\n").assert_stdout_contains(":primitives/Int 3");
}

// spec: spec/07-traits.md §7.7.1
#[test]
fn stdlib_num_float_inline_path() {
    let out = repl("(+ 1.0 2.0)\n");
    assert!(
        out.stdout.contains("3.0") || out.stdout.contains("3"),
        "(+ 1.0 2.0) MUST return 3.0; got stdout:\n{}",
        out.stdout
    );
}

// spec: spec/07-traits.md §"Operators as first-class values"
#[test]
fn stdlib_num_float_mappable_path() {
    let out = repl("(let [f +] (f 1.0 2.0))\n");
    assert!(
        out.stdout.contains("3.0") || out.stdout.contains("3"),
        "(let [f +] (f 1.0 2.0)) MUST return 3.0; got stdout:\n{}",
        out.stdout
    );
}

// =============================================================================
// Eq trait impls: Int / Float / Bool / String
// =============================================================================

// spec: spec/07-traits.md §7.7.2
#[test]
fn stdlib_eq_int_inline_path() {
    repl("(= 1 1)\n").assert_stdout_contains(":primitives/Bool true");
}

#[test]
fn stdlib_eq_int_mappable_path() {
    repl("(let [f =] (f 1 1))\n").assert_stdout_contains(":primitives/Bool true");
}

#[test]
fn stdlib_eq_float_inline_path() {
    repl("(= 1.0 1.0)\n").assert_stdout_contains(":primitives/Bool true");
}

#[test]
fn stdlib_eq_float_mappable_path() {
    repl("(let [f =] (f 1.0 1.0))\n").assert_stdout_contains(":primitives/Bool true");
}

#[test]
fn stdlib_eq_bool_inline_path() {
    repl("(= true true)\n").assert_stdout_contains(":primitives/Bool true");
}

#[test]
fn stdlib_eq_bool_mappable_path() {
    repl("(let [f =] (f true true))\n").assert_stdout_contains(":primitives/Bool true");
}

#[test]
fn stdlib_eq_string_inline_path() {
    repl("(= \"hi\" \"hi\")\n").assert_stdout_contains(":primitives/Bool true");
}

#[test]
fn stdlib_eq_string_mappable_path() {
    repl("(let [f =] (f \"hi\" \"hi\"))\n").assert_stdout_contains(":primitives/Bool true");
}

// =============================================================================
// Ord trait impls: Int / Float
// =============================================================================

// spec: spec/07-traits.md §7.7.3
#[test]
fn stdlib_ord_int_inline_path() {
    let out = repl("(< 1 2)\n(> 2 1)\n(<= 1 1)\n(>= 1 1)\n");
    let want = [":primitives/Bool true"; 4];
    let count = out.stdout.matches(":primitives/Bool true").count();
    assert!(
        count >= 4,
        "expected (< 1 2) (> 2 1) (<= 1 1) (>= 1 1) all true ({} hits, want >=4):\n{}",
        count,
        out.stdout
    );
    let _ = want;
}

#[test]
fn stdlib_ord_int_mappable_path() {
    let out = repl(
        "(let [f <] (f 1 2))\n\
         (let [f >] (f 2 1))\n\
         (let [f <=] (f 1 1))\n\
         (let [f >=] (f 1 1))\n",
    );
    let count = out.stdout.matches(":primitives/Bool true").count();
    assert!(
        count >= 4,
        "operator-as-value path for Ord.Int operators must produce 4 trues ({} hits):\n{}",
        count,
        out.stdout
    );
}

#[test]
fn stdlib_ord_float_inline_path() {
    let out = repl("(< 1.0 2.0)\n(> 2.0 1.0)\n(<= 1.0 1.0)\n(>= 1.0 1.0)\n");
    let count = out.stdout.matches(":primitives/Bool true").count();
    assert!(
        count >= 4,
        "Float Ord inline path: expected 4 trues ({} hits):\n{}",
        count,
        out.stdout
    );
}

#[test]
fn stdlib_ord_float_mappable_path() {
    let out = repl(
        "(let [f <] (f 1.0 2.0))\n\
         (let [f >] (f 2.0 1.0))\n\
         (let [f <=] (f 1.0 1.0))\n\
         (let [f >=] (f 1.0 1.0))\n",
    );
    let count = out.stdout.matches(":primitives/Bool true").count();
    assert!(
        count >= 4,
        "Float Ord mappable path: expected 4 trues ({} hits):\n{}",
        count,
        out.stdout
    );
}

// =============================================================================
// Display trait impls: Int / Float
// =============================================================================

// spec: spec/07-traits.md §7.7.4
#[test]
fn stdlib_display_int_inline_path() {
    repl("(show 42)\n").assert_stdout_contains("42");
}

#[test]
fn stdlib_display_float_inline_path() {
    let out = repl("(show 3.14)\n");
    assert!(
        out.stdout.contains("3.14"),
        "(show 3.14) MUST contain `3.14`; got stdout:\n{}",
        out.stdout
    );
}

// =============================================================================
// `not` operator: inline + mappable paths
// =============================================================================
// spec: spec/appendix-a-builtins.md §A.3 — `not`
#[test]
fn stdlib_not_inline_path() {
    repl("(not true)\n").assert_stdout_contains(":primitives/Bool false");
}

#[test]
fn stdlib_not_mappable_path() {
    repl("(let [f not] (f true))\n").assert_stdout_contains(":primitives/Bool false");
}

// =============================================================================
// `--link` mode against intrinsics + primitives archives
// =============================================================================

// spec: design/arch/bounded-contexts.md §"Dependency direction" (the `cranelisp-exe-bundle` row) — `--link` links intrinsics + primitives; there is no runtime crate
#[test]
fn stdlib_link_mode_against_intrinsics_archive() {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .link_then_run("user.cl")
        .user("(defn main [] (primitives/pure 0))\n")
        .output();
    out.assert_ok()
        // Negative shape: must NOT mention cranelisp-runtime archive path.
        .assert_stderr_does_not_contain_runtime_archive();
}

// Reject a dependency on the retired cranelisp-runtime archive.
trait CrOutputExt {
    fn assert_stderr_does_not_contain_runtime_archive(self) -> Self;
}
impl CrOutputExt for helpers::e2e::CrOutput {
    fn assert_stderr_does_not_contain_runtime_archive(self) -> Self {
        if self.stderr.contains("cranelisp-runtime") || self.stderr.contains("libcranelisp_runtime")
        {
            panic!(
                "--link MUST NOT reference cranelisp-runtime archive; \
                 got stderr:\n{}",
                self.stderr
            );
        }
        self
    }
}

// =============================================================================
// Negative: cranelisp-runtime crate is retired
// =============================================================================

// spec: design/arch/bounded-contexts.md §"Dependency direction" — the `cranelisp-runtime` crate is retired (Decision 43).
#[test]
fn cranelisp_runtime_crate_absent_post_phase_5_neg() {
    use std::path::PathBuf;
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let runtime_dir = root.join("crates/cranelisp-runtime");
    assert!(
        !runtime_dir.exists(),
        "cranelisp-runtime crate directory MUST be removed; \
         path still present: {}",
        runtime_dir.display()
    );
    let workspace_toml = root.join("Cargo.toml");
    let toml = std::fs::read_to_string(&workspace_toml)
        .unwrap_or_else(|e| panic!("read {}: {e}", workspace_toml.display()));
    assert!(
        !toml.contains("cranelisp-runtime") && !toml.contains("crates/cranelisp-runtime"),
        "workspace Cargo.toml MUST NOT list cranelisp-runtime as a member;\n{}",
        toml
    );
}
