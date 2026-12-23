// build_confidence.rs — Sprint-close release gate + mode-equivalence subset
// (Sprint 64 Wave 2 Batch 10 + Wave 2.5 reshape)
//
// Per `qa.md §"Working build requirement"` and
// the [current mode-canonicalisation guidance](plan/PLAN.md#mode-canonicalisation--repl-is-the-canonical-surface-for-language-conformance). This file carries TWO roles:
//
// 1. Smoke set — a handful of tests verifying each user-visible CLI surface
//    actually boots: REPL banner, `--run` exit, `--link` produces an
//    executable. One test per surface, NOT a coverage matrix.
//
// 2. Mode-equivalence subset — a curated set of language-feature
//    representative tests run through all six mode×cache permutations
//    (REPL fresh / REPL cached / `--run` fresh / `--run` cached /
//    `--link` fresh / `--link` cached). Each test asserts equivalent
//    observable behaviour across all 6 permutations. This is the empirical
//    validation of pipeline-v4 single-pipeline convergence (Principles 11–13;
//    Decisions 22, 25, 41).
//
// Detail-level language conformance lives in `spec_*.rs`; this file is
// release-gate signal + convergence-validation signal in one place.

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{Cranelisp, PreludeVariant, run_through_all_modes};

// =============================================================================
// PART A — Smoke set (one per CLI surface)
// =============================================================================

// spec: repl/spec.md §6.2 (Startup Banner) + §0.1 (REPL Mode) — REPL emits a
// banner on start and exits cleanly on stdin EOF.
#[test]
fn smoke_binary_starts_repl_and_exits_on_eof() {
    Cranelisp::new()
        .repl()
        .stdin("")
        .output()
        .assert_ok()
        .assert_stdout_contains("cranelisp REPL");
}

// spec: spec/05-definitions.md §5.1 — `defn main` is the entry point;
// `main`'s i64 return value becomes the process exit code (--run path).
#[test]
fn smoke_run_zero_arg_main_exits_zero() {
    Cranelisp::new()
        .run("user.cl")
        .user("(import [primitives [pure]]) (defn main [] (primitives/pure 0))")
        .output()
        .assert_exit(0);
}

// spec: spec/05-definitions.md §5.1 — `defn main`'s i64 return value
//   becomes the process exit code under --run. Companion to
//   `smoke_run_zero_arg_main_exits_zero` covering a non-zero exit code.
//   The audit's marginal-call DUPLICATE-IN-LEGACY for #57
//   (`batch_main_nonzero_exit_code`) was promoted to GAP-COVER per
//   user's "additional tests are ok in marginal calls" guidance — the
//   --run-only-mode-with-non-zero-Int main angle is not asserted by
//   `smoke_link_then_run_executable_matches_run_exit` (which uses --link)
//   nor by `mode_equiv_primitive_arithmetic` (which exits 3 across all 6
//   modes). This test exercises just the --run path with the canonical
//   42 exit code.
//
// (carry: legacy/sprint23.rs::batch_main_nonzero_exit_code)
#[test]
fn smoke_run_main_returns_int_propagates_as_exit_code() {
    Cranelisp::new()
        .run("user.cl")
        .user("(import [primitives [pure]]) (defn main [] (primitives/pure 42))")
        .output()
        .assert_exit(42);
}

// spec: design/backend/executable-generation.md §3 (End-to-End Flow) — `--link
// main.cl` emits an executable next to the source; running it produces the
// same exit code as `--run` would (per repl/spec.md §0.2.1 Link Mode).
#[test]
fn smoke_link_then_run_executable_matches_run_exit() {
    Cranelisp::new()
        .link_then_run("user.cl")
        .user(
            "(import [primitives [add-i64 pure]]) (defn main [] (primitives/pure (add-i64 30 12)))",
        )
        .output()
        .assert_exit(42);
}

// spec: design/backend/module-caching.md §10 (Edge Cases — Prelude caching) —
// cache directory exists under project root after a successful build.
#[test]
fn smoke_run_warms_project_root_cache() {
    let out = Cranelisp::new()
        .run("user.cl")
        .user("(import [primitives [pure]]) (defn main [] (primitives/pure 0))")
        .output()
        .assert_ok();
    assert!(
        out.tmp_exists(".cranelisp-cache"),
        "cache must materialise after a successful --run; tmpdir={}",
        out.tmpdir.display()
    );
}

// =============================================================================
// PART B — Mode-equivalence subset
// =============================================================================
//
// Each test below feeds ONE program through `run_through_all_modes()` and
// asserts all 6 permutations agree. The subset covers one representative
// per language-feature class (per the [current mode-canonicalisation guidance](plan/PLAN.md#mode-canonicalisation--repl-is-the-canonical-surface-for-language-conformance)).
// When a permutation diverges, that's a parity defect — the
// failing test is the durable record (parity rule); a FIXME against the
// owning skill is filed; the fix is out-of-sprint.

// =============================================================================
// B.1 — Helper-test sanity (validates the helper itself)
// =============================================================================

// spec: spec/05-definitions.md §5.1 — a zero-arg main returning Int via the
// default exit path. Validates the harness assembles all 6 permutations
// correctly for the trivial case before more interesting programs.
#[test]
fn mode_equiv_constant_main() {
    run_through_all_modes(
        "(import [primitives [pure]]) (defn main [] (primitives/pure 0))",
        PreludeVariant::None,
    )
    .assert_all_equal(0);
}

// spec: spec/appendix-a-builtins.md — primitive arithmetic returns the
// expected value across all permutations. No prelude needed.
#[test]
fn mode_equiv_primitive_arithmetic() {
    run_through_all_modes(
        "(import [primitives [add-i64 pure]]) (defn main [] (primitives/pure (add-i64 1 2)))",
        PreludeVariant::None,
    )
    .assert_all_equal(3);
}

// =============================================================================
// B.2 — Language-feature class representatives
// =============================================================================

// spec: spec/07-traits.md §7.1 — Num trait operator dispatch (arithmetic).
#[test]
fn mode_equiv_arithmetic_via_operators() {
    run_through_all_modes(
        "(defn main [] (primitives/pure (+ 1 2)))",
        PreludeVariant::TestStandard,
    )
    .assert_all_equal(3);
}

// spec: spec/06-pattern-matching.md — match on Option (ADT + pattern match
// in one fixture).
#[test]
fn mode_equiv_adt_option_match() {
    run_through_all_modes(
        "(defn main [] (primitives/pure (match (Some 7) [(Some x) (if (= x 7) 0 1) None 2])))",
        PreludeVariant::TestStandard,
    )
    .assert_all_equal(0);
}

// spec: spec/06-pattern-matching.md — nested pattern match (Result wrapping
// Int — exercises constructor dispatch within match).
// spec: spec/03-types.md §3.11.1 — `(Ok 42)` is `(Result Int b)` with phantom
// `Err`-payload var `b`; under the tightened full-concreteness verdict the
// unpinned phantom is ambiguous (strict, no phantom exemption). Pinned in value
// position via a `let` binding `:(Result Int String) (Ok 42)` (the match
// scrutinee position has a separate parse bug, FIXME 0389), then matched on the
// bound var. Mode-equivalence across REPL/--run/--link is preserved.
#[test]
fn mode_equiv_pattern_match_nested() {
    run_through_all_modes(
        "(deftype (Result a e) (Ok [:a val]) (Err [:e err]))\n(defn main [] (primitives/pure (let [r :(Result Int String) (Ok 42)] (match r [(Ok x) x (Err _) -1]))))",
        PreludeVariant::TestStandard,
    )
    .assert_all_equal(42);
}

// spec: spec/07-traits.md §7.1 — Eq trait dispatch on Int equality.
#[test]
fn mode_equiv_trait_eq_dispatch() {
    run_through_all_modes(
        "(defn main [] (primitives/pure (if (= 1 1) 0 1)))",
        PreludeVariant::TestStandard,
    )
    .assert_all_equal(0);
}

// spec: spec/08-modules.md §8.2 — qualified import + cross-module call.
// The mode-equivalence helper does not currently support multi-file
// fixtures (single-program shape), so this representative checks
// import-from-primitives instead, which exercises the same import +
// resolution machinery in single-file form.
#[test]
fn mode_equiv_module_import_resolves() {
    run_through_all_modes(
        "(import [primitives [add-i64 sub-i64 pure]]) (defn main [] (primitives/pure (sub-i64 (add-i64 10 5) 3)))",
        PreludeVariant::None,
    )
    .assert_all_equal(12);
}

// spec: spec/09-macros.md §9.5 — user-defined macro expands and runs
// identically across all permutations. Validates macro expansion lands the
// same through the REPL form-by-form scheduler and the batch driver.
// (Avoids dependence on stdlib `cond`/`when` etc.; uses an inline defmacro
// so the test stands on its own.)
// defect: class=carrier-loss locus=src/process_form/macro_clause.rs::cache-restored-macro-clause-executable-carrier found=S117 owner=/dev
#[test]
fn mode_equiv_macro_user_defined() {
    run_through_all_modes(
        "(import [primitives [add-i64 pure]]) \
         (defmacro twice [x] `(add-i64 ~x ~x)) \
         (defn main [] (primitives/pure (twice 21)))",
        PreludeVariant::None,
    )
    .assert_all_equal(42);
}

// spec: spec/10-io.md §10.4 — IO `pure` primitive wraps a value. Exercises
// the IO/effect path identically across all permutations. (Uses a single
// `pure` to avoid dependence on stdlib `do`.)
#[test]
fn mode_equiv_io_pure_primitive() {
    run_through_all_modes(
        "(import [primitives [pure]]) (defn main [] (primitives/pure 7))",
        PreludeVariant::None,
    )
    .assert_all_equal(7);
}

// spec: spec/04-expressions.md §4.x — let binding + arithmetic. Common
// Spec Section 4 expression shape; converges across all surfaces.
#[test]
fn mode_equiv_let_binding() {
    run_through_all_modes(
        "(defn main [] (primitives/pure (let [x 10 y 5] (- x y))))",
        PreludeVariant::TestStandard,
    )
    .assert_all_equal(5);
}

// spec: spec/04-expressions.md §4.x — if / else expression evaluates the
// taken branch. Different selection on different surfaces would surface
// here as a divergence.
#[test]
fn mode_equiv_if_else_branching() {
    run_through_all_modes(
        "(defn main [] (if (< 5 10) 1 0))",
        PreludeVariant::TestStandard,
    )
    .assert_all_equal(1);
}

// =============================================================================
// PART C — Performance budgets (Wave 5.6 file 6 e2e.rs chunk-1 GAP-COVER)
//
// Per `repl/spec.md §7.1` (startup ≤ 500ms) and §7.2 (simple eval ≤ 50ms).
// These are e2e budgets measured at the subprocess boundary. The §7.2
// observation includes startup + eval + exit in one wall-clock window;
// the legacy test used a generous 2000ms ceiling to absorb subprocess
// overhead. We follow the same convention.
//
// Both tests rely on `CrOutput::elapsed` populated by the harness from
// the wrapping `Instant::elapsed()` around the spawn-and-capture cycle.
// =============================================================================

// spec: repl/spec.md §7.1 — REPL startup latency budget (≤ 500ms from
// invocation to first prompt).
//
// RELOCATED S81 (FIXME 0326) to `benches/startup_latency.rs` (criterion,
// release-mode). The end-to-end subprocess wall-clock window under a
// `cargo nextest run` DEBUG build (process spawn + dynamic-linker resolution
// + tempfile creation + EOF teardown) inflates beyond the in-process spec
// budget — observed ~640ms — so this was previously a permanent `#[ignore]`
// that contributed measurement noise rather than a regression signal. The
// spec property holds in interactive use; it is now observed where it is
// meaningful: a release-mode criterion benchmark. Run with
// `cargo build --release && cargo bench --bench startup_latency`. No nextest
// happy-path test replaces it (a debug-build subprocess timing assertion is
// inherently flaky).

// spec: repl/spec.md §7.2 — Simple expression evaluation latency budget
// (≤ 50ms from Enter to result). Subprocess overhead inflates the
// wall-clock window; we follow the legacy convention of a generous 2000ms
// ceiling for the full startup+eval+exit cycle.
// (carry: legacy/e2e.rs::e2e_s7_2_simple_eval_under_50ms)
#[test]
fn perf_simple_eval_latency_under_2000ms() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .stdin("(add-i64 1 2)\n")
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "simple eval `(add-i64 1 2)` MUST produce `:primitives/Int 3`; got:\n{}",
        out.stdout
    );
    assert!(
        out.elapsed.as_millis() < 2000,
        "simple eval cycle took {}ms; spec §7.2 budget is 50ms (legacy \
         e2e ceiling 2000ms accommodates subprocess overhead)",
        out.elapsed.as_millis()
    );
}

// spec: repl/spec.md §7.4 — REPL SHOULD bound display output for large
// values (Large Output, SHOULD-level). A 1000-element Vec literal MUST
// NOT produce unbounded stdout; we assert a generous 64 KB ceiling.
//
// Per the chunk-3 audit and the legacy comment: full expansion of 1000
// ints is ~4 KB (well under the ceiling); the assertion's purpose is to
// catch a regression where output becomes truly unbounded (1M elements
// would otherwise flood the terminal). Loose ceiling preserved as-is —
// SHOULD-level coverage; failing-not-ignored discipline does not apply.
// When /int adds truncation + indicator, this assertion can tighten.
// (carry: legacy/e2e.rs::e2e_s7_4_large_vec_output_is_bounded)
#[test]
fn repl_large_vec_output_bounded_under_64kb() {
    let nums: Vec<String> = (0..1000).map(|i| i.to_string()).collect();
    let vec_lit = format!("[{}]\n", nums.join(" "));
    let stdin = format!("(import [primitives [*]])\n{vec_lit}");
    let out = Cranelisp::new().repl().stdin(&stdin).output();
    assert!(
        out.stdout.len() < 64 * 1024,
        "repl/spec.md §7.4: REPL SHOULD bound large-output size; got {} bytes",
        out.stdout.len()
    );
}

// spec: design/int/s130-src-defects.md §26 — detection proof through the ordinary builder, both streams and a nonmatching internal diagnostic.
#[test]
fn s130_concrete_instance_output_check_detection_proof() {
    use std::panic::{AssertUnwindSafe, catch_unwind};
    for stream in ["stdout", "stderr"] {
        let result = catch_unwind(AssertUnwindSafe(|| {
            Cranelisp::new()
                .with_prelude(PreludeVariant::None)
                .stdin(&format!(
                    "/sh printf 'internal: the demand for instance'{}\n/quit\n",
                    if stream == "stderr" { " >&2" } else { "" }
                ))
                .output();
        }));
        let panic = result.expect_err("planted refusal must trip the builder");
        let message = panic
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| panic.downcast_ref::<&str>().copied())
            .unwrap_or("");
        assert!(
            message.contains("source program reached the concrete-instance refusal"),
            "wrong failure for {stream}: {message}"
        );
        eprintln!("GREEN detection proof {stream}: {message}");
    }
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin("/sh printf 'internal: another state'\n777\n/quit\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 777");
}
