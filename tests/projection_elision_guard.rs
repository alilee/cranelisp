//! Projection lifetime and counting guards under uniform reference counting.
//!
//! Fixtures cover direct, wrapped, returned and stored Vec projections, a
//! projection retained across COW, and a function used through a closure value.
//! Output is compared with moves off (`CRANELISP_NO_OWNERSHIP=1`); repeated
//! crossings must have iteration-independent allocation imbalance. The COW
//! witness also runs with freed-memory perturbation to expose a premature free.
//! These assertions observe values and lifetime, not a particular elision.

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::Cranelisp;

fn run_program(src: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .run("user.cl")
        .user(src)
        .env_remove("CRANELISP_NO_OWNERSHIP")
        .output()
}

fn run_program_ownership_off(src: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .run("user.cl")
        .user(src)
        .env("CRANELISP_NO_OWNERSHIP", "1")
        .output()
}

fn assert_output_matches_ownership_off(src: &str, context: &str) -> helpers::e2e::CrOutput {
    let on = run_program(src);
    helpers::e2e::assert_no_compiler_refusal(&on.stderr);
    let off = run_program_ownership_off(src);
    helpers::e2e::assert_no_compiler_refusal(&off.stderr);
    assert_eq!(
        on.status.code(),
        off.status.code(),
        "[{context}] exit code diverged ON vs analysis-OFF \
         (moves changed observable behaviour — uniform counting §2.1)\n\
         ON stdout:\n{}\nON stderr:\n{}\nOFF stdout:\n{}\nOFF stderr:\n{}",
        on.stdout,
        on.stderr,
        off.stdout,
        off.stderr
    );
    assert_eq!(
        on.stdout, off.stdout,
        "[{context}] stdout diverged ON vs analysis-OFF (moves changed \
         observable output — uniform counting §2.1)"
    );
    on
}

fn assert_exit_value(out: helpers::e2e::CrOutput, value: i64) -> helpers::e2e::CrOutput {
    let expected = (value % 256) as i32;
    match out.status.code() {
        Some(c) if c == expected => out,
        other => panic!(
            "expected exit {expected} (= {value} mod 256), got {other:?}\nstdout:\n{}\nstderr:\n{}",
            out.stdout, out.stderr
        ),
    }
}

fn rc_imbalance(stderr: &str) -> i64 {
    helpers::e2e::assert_no_compiler_refusal(stderr);
    let line = stderr
        .lines()
        .find(|l| l.contains("[RC_STATS]"))
        .unwrap_or_else(|| panic!("no [RC_STATS] line on stderr: {stderr}"));
    let field = |k: &str| -> i64 {
        line.split_whitespace()
            .find_map(|tok| tok.strip_prefix(&format!("{k}=")))
            .and_then(|v| v.parse().ok())
            .unwrap_or_else(|| panic!("no {k}= field in RC_STATS line: {line}"))
    };
    field("allocs") - field("deallocs")
}

fn assert_iteration_independent_imbalance(template: &str, context: &str) {
    let measure = |n: i64| {
        let out = Cranelisp::new()
            .run("user.cl")
            .user(&template.replace("{N}", &n.to_string()))
            .env("CRANELISP_RC_STATS", "1")
            .env_remove("CRANELISP_NO_OWNERSHIP")
            .output();
        let out = assert_exit_value(out, n * 5);
        rc_imbalance(&out.stderr)
    };
    let small = measure(50);
    let large = measure(1000);
    let delta = (large - small).abs();
    assert!(
        delta <= 2,
        "[{context}] alloc/dealloc imbalance scales with iteration count \
         (N=50 → {small}, N=1000 → {large}) — a per-crossing leak or \
         double-free at projection consumption (uniform counting §1)"
    );
}

// Direct access and scalar/temporary/let ownership are covered by
// robust_primitive_results::s126_vget_{string,int}_direct_* and
// s126_vget_string_some_balance; fresh Option nodes have no elision decision.

const ESCAPE_RETURN_TEMPLATE: &str = "(import [primitives [*]])\n\
    (defn get0 [v] (match (vec-get v 0) [None \"FAILURE\" (Some text) text]))\n\
    (defn spin [:Int n :Int acc v]\n\
    \x20 (if (eq-i64 n 0) acc\n\
    \x20   (let [text (get0 v)] (if (str-eq text \"FAILURE\") -91 (spin (sub-i64 n 1) (add-i64 acc (str-len text)) v)))))\n\
    (defn main [] (primitives/pure (spin {N} 0 [\"hello\" \"bb\"])))\n";

// spec: design/backend/uniform-counting.md §1 — Returned elements survive repeated function crossings.
#[test]
fn owned_element_returned_survives_sustained() {
    let src = ESCAPE_RETURN_TEMPLATE.replace("{N}", "1000");
    let out = assert_output_matches_ownership_off(&src, "escape-return");
    assert_exit_value(out, 1000 * 5);
}

// spec: design/backend/uniform-counting.md §1 — Returned elements are consumed exactly once at each crossing.
#[test]
fn owned_element_returned_balance_iteration_independent() {
    assert_iteration_independent_imbalance(ESCAPE_RETURN_TEMPLATE, "escape-return");
}

const ESCAPE_STORE_TEMPLATE: &str = r##"(import [primitives [*]])
(defn spin [:Int n :Int acc v]
  (if (eq-i64 n 0) acc
    (match (vec-get v 0) [None -92 (Some text)
      (match (vec-get (vec-push [] text) 0) [None -91 (Some observed)
        (spin (sub-i64 n 1) (add-i64 acc (str-len observed)) v)])])))
(defn main [] (primitives/pure (spin {N} 0 ["hello" "bb"])))
"##;

// spec: design/backend/uniform-counting.md §1 — Stored elements stay live and balance independently of iteration count.
#[test]
fn owned_element_stored_into_vec_survives_sustained() {
    let src = ESCAPE_STORE_TEMPLATE.replace("{N}", "500");
    let out = assert_output_matches_ownership_off(&src, "escape-store");
    assert_exit_value(out, 500 * 5);
    assert_iteration_independent_imbalance(ESCAPE_STORE_TEMPLATE, "escape-store");
}

const SPRINT61_SRC: &str = r##"(import [primitives [*]])
(defn probe []
  (let [v ["aa" "bbb"]]
    (match (vec-get v 0) [None -91 (Some e)
      (match (vec-set v 0 "cccc") [None -92 (Some w)
        (match (vec-get w 0) [None -93 (Some observed)
          (add-i64 (str-len e) (str-len observed))])])])))
(defn main [] (primitives/pure (probe)))
"##;

// spec: spec/12-runtime.md §12.3.1 — An independently owned projection keeps its old value across root COW.
#[test]
fn owned_element_cow_release_root_then_use() {
    let out = assert_output_matches_ownership_off(SPRINT61_SRC, "sprint61 cow-release");
    assert_exit_value(out, 2 + 4);
}

// spec: spec/12-runtime.md §12.3.1 — The pre-COW element survives even when freed memory is poisoned.
#[test]
fn owned_element_cow_release_under_malloc_perturb() {
    Cranelisp::new()
        .run("user.cl")
        .user(SPRINT61_SRC)
        .env("MALLOC_PERTURB_", "165")
        .env_remove("CRANELISP_NO_OWNERSHIP")
        .output()
        .assert_exit(2 + 4);
}

const FN_AS_VALUE_TEMPLATE: &str = "(import [primitives [*]])\n\
    (defn get0 [v] (match (vec-get v 0) [None \"FAILURE\" (Some text) text]))\n\
    (defn apply-it [f v] (f v))\n\
    (defn spin [:Int n :Int acc v]\n\
    \x20 (if (eq-i64 n 0) acc\n\
    \x20   (let [text (apply-it get0 v)] (if (str-eq text \"FAILURE\") -91 (spin (sub-i64 n 1) (add-i64 acc (str-len text)) v)))))\n\
    (defn main [] (primitives/pure (spin {N} 0 [\"hello\" \"bb\"])))\n";

// spec: design/backend/uniform-counting.md §3.3 — A function-value wrapper forwards owned arguments and returns a live element.
#[test]
fn function_value_returned_element_returns_element() {
    let src = FN_AS_VALUE_TEMPLATE.replace("{N}", "1000");
    let out = assert_output_matches_ownership_off(&src, "fn-as-value ProjectionOf wrapper");
    assert_exit_value(out, 1000 * 5);
}

// spec: design/backend/uniform-counting.md §3.3 — The function-value wrapper does not add per-crossing imbalance.
#[test]
fn function_value_returned_element_balance_iteration_independent() {
    assert_iteration_independent_imbalance(
        FN_AS_VALUE_TEMPLATE,
        "fn-as-value ProjectionOf wrapper",
    );
}

fn assert_projection_failure_distinct(template: &str, iterations: i64, from: &str, to: &str) {
    let valid = template.replace("{N}", &iterations.to_string());
    let src = valid.replace(from, to);
    assert_ne!(src, valid);
    let out = run_program(&src);
    helpers::e2e::assert_no_compiler_refusal(&out.stderr);
    let failure = std::panic::catch_unwind(|| assert_exit_value(out, iterations * 5));
    assert!(
        failure.is_err(),
        "a projection failure cancelled into the success exit byte: {from}"
    );
    assert_exit_value(run_program(&valid), iterations * 5);
}

// spec: AGENTS.md §Assurance — a failed returned projection remains visible.
#[test]
fn returned_projection_failure_stays_distinguishable() {
    assert_projection_failure_distinct(
        ESCAPE_RETURN_TEMPLATE,
        1000,
        "(get0 v)",
        "(get0 (if (le-i64 n 128) [] v))",
    );
}

// spec: AGENTS.md §Assurance — a failed function-value projection remains visible.
#[test]
fn function_value_projection_failure_stays_distinguishable() {
    assert_projection_failure_distinct(
        FN_AS_VALUE_TEMPLATE,
        1000,
        "(apply-it get0 v)",
        "(apply-it get0 (if (le-i64 n 128) [] v))",
    );
}

// spec: AGENTS.md §Assurance — a failed stored projection remains visible.
#[test]
fn stored_projection_failure_stays_distinguishable() {
    assert_projection_failure_distinct(
        ESCAPE_STORE_TEMPLATE,
        500,
        "(vec-get v 0)",
        "(if (eq-i64 n 161) None (vec-get v 0))",
    );
}
