//! S103 Phase-5 Stage-1 — increment-II (the write path): the reuse-token +
//! ownership QA-first set.
//!
//! Plan: `tests/plan/s103-test-plan.md` §1.1 (F2v witness + L-C3 reuse fence +
//! reuse counter smoke + R5 soundness-couple
//! negative fence), §1.5 (the `(map inc (map dec v))` chaining witness). Spine:
//! `design/arch/ownership-inference.md` §6.3/§7 (R5 mechanism), §7 (write path);
//! backend half `design/backend/ownership-codegen.md` §6 (reuse tokens),
//! §6.3 (a reuse fired on a non-unique value is heap corruption), §7.1/§7.2
//! (R5 flattening, one-word bound); typecheck half
//! `design/typecheck/ownership-inference.md` §7 (result_unique chaining,
//! eligibility-vs-permission).
//!
//! **Draft-time polarity** (probed against HEAD 2026-07-05; the write path has
//! not landed):
//!   GREEN (load-bearing when the mechanism lands — a mechanism that corrupts a
//!     shared value, diverges the toggle, or leaks fails these):
//!     l_c3_reuse_on_shared_value_other_ref_unchanged        (leg i)
//!     l_c3_reuse_on_shared_value_sustained                  (leg i sustained)
//!     l_c3_reuse_on_off_differential_identical_values       (leg iii)
//!     l_c3_reuse_heap_balance_iteration_independent          (leg iv)
//!     robust_primitive_results::s126_vset_linear_reuse_and_copy_control (leg v)
//!     reuse_counter_family_present_reads_zero_pre_mechanism
//!     r5_soundness_couple_unflattened_two_ctor_not_copy_moded
//!     chaining_map_inc_map_dec_values_correct
//!     single_ctor / vec_set value-use cells (vec_query_value_use.rs L-M1)
//!   RED (flip when the named mechanism lands, per §6 flip protocol):
//!     l_c3_reuse_on_unique_value_reuse_hit_fires             (leg ii)
//!     reuse_hit_nonzero_when_unique_vec_mutated_in_place
//!     chaining_map_inc_map_dec_two_in_place_passes
//!     chaining_toggle_off_allocates_intermediate (differential twin)
//!   RED (defect DISCOVERED at drafting — the guard is the record, owner
//!     /backend, the ownership use-counting / COW-eligibility seam §6.3):
//!     l_c3_pure_ssa_alias_vec_set_preserves_value_semantics (pure `(let [w v])`
//!       alias not counted as a use ⇒ in-place mutation corrupts the alias;
//!       exit 198 vs correct 109)
//!
//! Free-standing: every fixture is `(import [primitives [*]])` + inline helpers;
//! zero stdlib dependency (root AGENTS.md §Stdlib separation).

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::Cranelisp;

// =============================================================================
// Helpers
// =============================================================================

/// Run a free-standing program in `--run` mode; return the capture.
fn run_program(src: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new().run("user.cl").user(src).output()
}

/// Run with an explicit ownership-toggle polarity (`env_remove` for OFF, since
/// the toggle is presence-gated) so legs hold under the ambient-polarity L-B2(i)
/// suite run.
fn run_with_ownership(src: &str, no_ownership: bool) -> helpers::e2e::CrOutput {
    let c = Cranelisp::new().run("user.cl").user(src);
    let c = if no_ownership {
        c.env("CRANELISP_NO_OWNERSHIP", "1")
    } else {
        c.env_remove("CRANELISP_NO_OWNERSHIP")
    };
    c.output()
}

/// Run with `CRANELISP_RC_STATS=1`; return the capture.
fn run_with_rc_stats(src: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .run("user.cl")
        .user(src)
        .env("CRANELISP_RC_STATS", "1")
        .output()
}

/// Extract an integer field `k` from the single `[RC_STATS]` line. The landed
/// S102 H2 grammar (`crates/cranelisp-intrinsics/src/rc.rs::rc_stats_line`):
/// `[RC_STATS] rc_inc=N rc_dec=N allocs=N deallocs=N reuse_hit=N
/// reuse_miss=N rc_nonatomic=N rc_atomic=N`.
fn rc_field(stderr: &str, k: &str) -> i64 {
    helpers::e2e::assert_no_compiler_refusal(stderr);
    let line = stderr
        .lines()
        .find(|l| l.contains("[RC_STATS]"))
        .unwrap_or_else(|| panic!("no [RC_STATS] line on stderr:\n{stderr}"));
    line.split_whitespace()
        .find_map(|tok| tok.strip_prefix(&format!("{k}=")))
        .and_then(|v| v.parse().ok())
        .unwrap_or_else(|| panic!("no {k}= field in RC_STATS line: {line}"))
}

/// Assert exit code equals `value % 256` (batch `main` returns `pure Int`).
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

/// The balance leg: run `template` (contains `{N}`) at N=50 and N=1000 with
/// RC_STATS and assert the alloc/dealloc imbalance is ITERATION-INDEPENDENT — a
/// per-iteration leak scales with N (delta ≥ 950 at this spread); a fixed
/// baseline does not. Bar |delta| ≤ 2, mirroring
/// `ownership_fences.rs::assert_iteration_independent_imbalance` (the at-exit
/// stats-print race is N-independent and bounded ±1; a real leak fails every
/// pair). Best-of-3, re-measuring only the ambiguous case.
fn assert_iteration_independent_imbalance(template: &str, context: &str, per_iteration: i64) {
    let measure = || {
        let small = {
            let o = assert_exit_value(
                run_with_rc_stats(&template.replace("{N}", "50")),
                50 * per_iteration,
            );
            rc_field(&o.stderr, "allocs") - rc_field(&o.stderr, "deallocs")
        };
        let large = {
            let o = assert_exit_value(
                run_with_rc_stats(&template.replace("{N}", "1000")),
                1000 * per_iteration,
            );
            rc_field(&o.stderr, "allocs") - rc_field(&o.stderr, "deallocs")
        };
        (small, large, (large - small).abs())
    };
    let mut best = measure();
    for _ in 0..2 {
        if best.2 <= 2 {
            break;
        }
        let next = measure();
        if next.2 < best.2 {
            best = next;
        }
    }
    let (small, large, delta) = best;
    assert!(
        delta <= 2,
        "[{context}] alloc/dealloc imbalance scales with iteration count \
         (N=50 → {small}, N=1000 → {large}, best-of-3 delta {delta}) — a \
         per-iteration leak (reuse-fence balance leg, s103 plan §1.1 leg iv)"
    );
}

// =============================================================================
// L-C3 — the reuse-corruption fence (qa plan §1.1; backend §6.3). A reuse token
// fired on a NON-UNIQUE value is heap corruption; the fence guards that the
// reuse mechanism can only fire when it is sound. Five legs.
// =============================================================================

// spec: design/backend/ownership-codegen.md §6.3 — L-C3 leg (i): a `vec-set` on
// a SHARED value (rc>1) MUST copy-on-write, leaving the OTHER reference
// unchanged. If a reuse token wrongly fires on the shared buffer, the aliased
// reference observes the mutation (corruption). The second reference is minted
// through `(id v)` so it is a genuine retained owning reference (rc>1) — a pure
// SSA alias `(let [w v] ...)` is mis-analysed today (see the discovered-defect
// guard below). GREEN at draft (conservative COW copies the shared source);
// LOAD-BEARING when reuse tokens land — the primary correctness precondition for
// II-G2/G3/G4.
#[test]
fn l_c3_reuse_on_shared_value_other_ref_unchanged() {
    // `w` retains `v` (rc>1); the vec-set of `v` must NOT reuse the shared
    // buffer. w[0] stays 10; v2[0] is 99 ⇒ 109. A wrong reuse gives 198.
    let out = run_program(
        r##"(import [primitives [*]])
(defn id [x] x)
(defn probe []
  (let [v [10 20 30]
        w (id v)
        v2 (vec-set v 0 99)]
    (match (vec-get w 0) [primitives/None -91 (primitives/Some left_value) (match (match v2 [None None (Some owned_vec_1) (vec-get owned_vec_1 0)]) [primitives/None -91 (primitives/Some observed) (add-i64 left_value observed)])])))
(defn main [] (primitives/pure (probe)))
"##,
    );
    assert_exit_value(out, 10 + 99);
}

// spec: design/backend/ownership-codegen.md §6.3 — L-C3 leg (i) sustained: the
// shared-source COW invariant under 1000 crossings (a threshold-delayed
// corruption would surface here). Each iteration re-retains and re-mutates; the
// retained read must stay the original value every time. GREEN at draft.
#[test]
fn l_c3_reuse_on_shared_value_sustained() {
    let out = run_program(
        r##"(import [primitives [*]])
(defn id [x] x)
(defn spin [:Int n :Int acc]
  (if (eq-i64 n 0) acc
    (let [v [10 20 30]
          w (id v)
          v2 (vec-set v 0 99)]
      (match (match v2 [None None (Some owned_vec_1) (vec-get owned_vec_1 0)]) [primitives/None -91 (primitives/Some left_value) (match (vec-get w 0) [primitives/None -91 (primitives/Some observed) (spin (sub-i64 n 1) (add-i64 acc (sub-i64 left_value observed)))])]))))
(defn main [] (primitives/pure (spin 1000 0)))
"##,
    );
    // Each iteration contributes 99 - 10 = 89; 1000 * 89 = 89000; mod 256 = 168.
    assert_exit_value(out, 1000 * 89);
}

// spec: spec/12-runtime.md §12.2 — vec VALUE SEMANTICS: `vec-set` returns a NEW
// vec; a distinct binding aliasing the source MUST observe the source's ORIGINAL
// element after the set. DEFECT DISCOVERED AT S103 DRAFTING (failing-not-ignored;
// this guard is the record — no FIXME per
// memory/feedback_no_fixme_with_failing_test.md): a PURE SSA alias
// `(let [w v] ...)` is NOT counted as a second use of `v`, so `(vec-set v 0 99)`
// mutates in place and the aliased `w` reads the corrupted 99 — exit 198 instead
// of the correct 109. The retained-alias shape `(let [w (id v)] ...)` (leg i
// above) and a second direct use of `v` both COW correctly (109); ONLY the pure
// SSA alias mis-analyses (probed 2026-07-05). This is exactly the L-C3
// heap-corruption class — a mutation on a value that is in fact shared. Owner
// /backend (the ownership use-counting / COW-eligibility seam, backend §6.3).
#[test]
fn l_c3_pure_ssa_alias_vec_set_preserves_value_semantics() {
    let out = run_program(
        r##"(import [primitives [*]])
(defn probe []
  (let [v [10 20 30]
        w v
        v2 (vec-set v 0 99)]
    (match (vec-get w 0) [primitives/None -91 (primitives/Some left_value) (match (match v2 [None None (Some owned_vec_1) (vec-get owned_vec_1 0)]) [primitives/None -91 (primitives/Some observed) (add-i64 left_value observed)])])))
(defn main [] (primitives/pure (probe)))
"##,
    );
    // Value semantics: w[0] MUST stay 10 (109). Today: 198 (in-place corruption).
    assert_exit_value(out, 10 + 99);
}

// spec: design/backend/ownership-codegen.md §6.1 — L-C3 leg (ii): on a UNIQUE
// value (rc==1) the reuse token is permitted to fire (mutate in place) and the
// dropped token feeds the next alloc. RED at draft: `reuse_hit` is a hardcoded
// `0` placeholder (rc.rs §H2 note "gain a writer when reuse lands") — no reuse
// path exists yet. Flips GREEN when reuse tokens land: a fresh unique vec
// mutated in a tight loop registers reuse hits. The VALUE leg is green today
// (correctness); the counter leg is the discriminator.
#[test]
fn l_c3_reuse_on_unique_value_reuse_hit_fires() {
    let out = run_with_rc_stats(
        r##"(import [primitives [*]])
(defn build [v i n]
  (if (eq-i64 i n) v (build (vec-push v i) (add-i64 i 1) n)))
(defn churn [v i n]
  (if (eq-i64 i n) (Some v) (match (vec-get v i) [None None (Some previous)
     (match (vec-set v i (add-i64 previous 1)) [None None (Some next)
       (churn next (add-i64 i 1) n)])])))
(defn main []
  (let [v (build [] 0 64)
        w (churn v 0 64)]
    (primitives/pure (match (match w [None None (Some owned_vec_1) (vec-get owned_vec_1 0)]) [primitives/None -91 (primitives/Some observed) observed]))))
"##,
    );
    // Value leg (green today): w[0] = 0 + 1 = 1.
    let out = assert_exit_value(out, 1);
    // Counter leg (RED until reuse lands): a unique-vec in-place churn must
    // register reuse hits once the mechanism fires.
    let hits = rc_field(&out.stderr, "reuse_hit");
    assert!(
        hits > 0,
        "reuse tokens (backend §6) are owed at increment II (/backend, B3): an \
         in-place churn of a unique vec must register reuse_hit>0; got \
         reuse_hit={hits} (placeholder `0`, rc.rs §H2). stderr:\n{}",
        out.stderr
    );
}

// spec: tests/plan/s100-ownership-verification.md §3.1 — L-C3 leg (iii): the
// on/off differential — the reuse mechanism (part of the ownership analysis
// gated by CRANELISP_NO_OWNERSHIP) must produce IDENTICAL observable values
// whether on (default) or off. A reuse that corrupts would diverge the two.
// GREEN at draft; load-bearing when reuse fires.
#[test]
fn l_c3_reuse_on_off_differential_identical_values() {
    let src = r##"(import [primitives [*]])
(defn build [v i n]
  (if (eq-i64 i n) v (build (vec-push v (mul-i64 i 3)) (add-i64 i 1) n)))
(defn churn [v i n]
  (if (eq-i64 i n) (Some v) (match (vec-get v i) [None None (Some previous)
     (match (vec-set v i (add-i64 previous 7)) [None None (Some next)
       (churn next (add-i64 i 1) n)])])))
(defn main []
  (let [v (build [] 0 32) w (churn v 0 32)]
    (primitives/pure (match (match w [None None (Some owned_vec_2) (vec-get owned_vec_2 5)]) [primitives/None -91 (primitives/Some left_value) (match (match w [None None (Some owned_vec_1) (vec-get owned_vec_1 31)]) [primitives/None -91 (primitives/Some observed) (add-i64 left_value observed)])]))))
"##;
    let on = run_with_ownership(src, false);
    let off = run_with_ownership(src, true);
    assert_eq!(
        on.status.code(),
        off.status.code(),
        "reuse on/off differential: ownership-toggle changed the value \
         (on {:?} != off {:?}); reuse tokens must be observationally invisible \
         (off-ABI, function-local — spine §3.5). on-stderr:\n{}\noff-stderr:\n{}",
        on.status.code(),
        off.status.code(),
        on.stderr,
        off.stderr
    );
    // Concrete value: w[5] = 15+7 = 22; w[31] = 93+7 = 100 ⇒ 122.
    assert_exit_value(on, 122);
}

// spec: tests/plan/s100-ownership-verification.md §3.2 — L-C3 leg (iv): the
// heap-balance leg — an in-place mutation of a uniquely-threaded vec must not
// leak (the mutate branch — v is the sole owner at each `vec-set`, written with
// a fresh value, no live read-borrow of the same slot). Imbalance
// iteration-independent. GREEN at draft (probed 2026-07-05: allocs==deallocs).
// LOAD-BEARING when reuse tokens land — a token that fails to release the
// displaced buffer fails here. (The COW *copy* branch's 0474 leak — source live
// after the set — has its own dedicated guards in
// tests/vec_cow_value_use_leak.rs; this fence guards the mutate/unique path the
// reuse tokens optimize.) ASan leg: tests/scripts/asan/, at B3 wave gates.
#[test]
fn l_c3_reuse_heap_balance_iteration_independent() {
    let template = r##"(import [primitives [*]])
(defn build [v i n]
  (if (eq-i64 i n) v (build (vec-push v i) (add-i64 i 1) n)))
(defn churn [v i n]
  (if (eq-i64 i n) (Some v) (match (vec-set v i 0) [None None (Some next)
     (churn next (add-i64 i 1) n)])))
(defn spin [:Int k :Int acc]
  (if (eq-i64 k 0) acc
    (let [w (churn (build [] 0 16) 0 16)]
      (match (match w [None None (Some owned_vec_1) (vec-get owned_vec_1 0)]) [primitives/None -91 (primitives/Some observed) (spin (sub-i64 k 1) (add-i64 acc observed))]))))
(defn main [] (primitives/pure (spin {N} 0)))
"##;
    assert_iteration_independent_imbalance(template, "L-C3 reuse", 0);
}

// No-copy mutation is observed by
// robust_primitive_results::s126_vset_linear_reuse_and_copy_control.
// Allocation count includes one fresh Some node per successful update.

// =============================================================================
// Reuse hit/miss counter smoke (qa plan §1.1 — against the LANDED S102 H2
// RC_STATS grammar; the counters exist and read 0 pre-mechanism).
// =============================================================================

// spec: design/backend/ownership-codegen.md §13.2 — the H2 grammar's reuse
// counter FAMILY is present and reads 0 before the mechanism fires (the
// placeholder honesty rc.rs §H2 pins). GREEN at draft.
#[test]
fn reuse_counter_family_present_reads_zero_pre_mechanism() {
    let out = run_with_rc_stats(
        r##"(import [primitives [*]])
(defn main [] (primitives/pure (match (vec-get [1 2 3] 0) [primitives/None -91 (primitives/Some observed) observed])))
"##,
    );
    let line = out
        .stderr
        .lines()
        .find(|l| l.contains("[RC_STATS]"))
        .unwrap_or("")
        .to_string();
    assert!(
        line.contains("reuse_hit=") && line.contains("reuse_miss="),
        "the landed H2 RC_STATS grammar carries the reuse_hit/reuse_miss counter \
         family; line: {line}"
    );
    assert_eq!(
        rc_field(&out.stderr, "reuse_hit"),
        0,
        "reuse_hit must read 0 before the reuse mechanism lands (placeholder honesty)"
    );
    assert_eq!(rc_field(&out.stderr, "reuse_miss"), 0);
}

// spec: design/backend/ownership-codegen.md §6.5 — the reuse counter moves once
// the mechanism fires: an in-place unique-vec mutation registers a non-zero
// reuse_hit. RED at draft (hardcoded 0). Companion to
// `l_c3_reuse_on_unique_value_reuse_hit_fires` (that one also pins the value);
// this one is the minimal counter-movement smoke.
#[test]
fn reuse_hit_nonzero_when_unique_vec_mutated_in_place() {
    let out = run_with_rc_stats(
        r##"(import [primitives [*]])
(defn build [v i n]
  (if (eq-i64 i n) v (build (vec-push v i) (add-i64 i 1) n)))
(defn churn [v i n]
  (if (eq-i64 i n) (Some v) (match (vec-set v i 0) [None None (Some next)
     (churn next (add-i64 i 1) n)])))
(defn main [] (primitives/pure (match (churn (build [] 0 128) 0 128) [None -91 (Some owned_vec_1) (vec-len owned_vec_1)])))
"##,
    );
    let hits = rc_field(&out.stderr, "reuse_hit");
    assert!(
        hits > 0,
        "an in-place churn of a unique vec must register reuse_hit>0 once the \
         reuse mechanism lands (/backend, B3); got {hits}. stderr:\n{}",
        out.stderr
    );
}

// spec: design/arch/ownership-inference.md §6.3 — R5 soundness-couple NEGATIVE
// fence: a shape that LOOKS Copy-eligible but is NOT flattened (two-ctor per
// §7.1 — F2's `Cell`) must NOT be moded/treated `Copy`. If a Copy-moded-but-
// unflattened param slips through, its incs are wrongly skipped → missing-inc
// UAF. Sustained-use + heap-balance guards that: values stay correct across
// 1000 crossings AND the imbalance is iteration-independent. GREEN at draft
// (nothing flattens); LOAD-BEARING when R5 lands — the guard the
// `value_layout` single-source predicate cannot be by-passed.
#[test]
fn r5_soundness_couple_unflattened_two_ctor_not_copy_moded() {
    // Two-ctor Cell in a vec, projected + re-read after the root is copied —
    // the missing-inc UAF would surface as a wrong cell value or a crash.
    let template = r##"(import [primitives [*]])
(deftype Cell (Given [:Int value]) (Solved [:Int solved-value]))
(defn cval [c] (match c [(Given v) v  (Solved v) v]))
(defn spin [:Int n :Int acc v]
  (if (eq-i64 n 0) acc
    (let [w (vec-set v 0 (Solved 7))]
      (match (match w [None None (Some owned_vec_1) (vec-get owned_vec_1 0)]) [primitives/None -91 (primitives/Some left)
        (match (vec-get v 1) [primitives/None -92 (primitives/Some right)
          (spin (sub-i64 n 1) (add-i64 acc (add-i64 (cval left) (cval right))) v)])]))))
(defn main [] (primitives/pure (spin {N} 0 [(Given 3) (Given 4)])))
"##;
    let out = run_program(&template.replace("{N}", "1000"));
    // w[0] = Solved 7 (7); v[1] stays Given 4 (4) — the aliased original is
    // never mutated. 1000 * (7 + 4) = 11000; mod 256 = 248.
    assert_exit_value(out, 1000 * (7 + 4));
    assert_iteration_independent_imbalance(template, "R5 negative fence (two-ctor)", 11);
}

// =============================================================================
// The chaining witness (qa plan §1.5, II-G2 companion): the fused
// `(map inc (map dec v))` pipeline as TWO IN-PLACE PASSES, ZERO INTERMEDIATE
// ALLOCATION (typecheck §7.2 success metric = proof chaining). `map`/`inc`/`dec`
// are defined inline (free-standing); `map` maps by in-place-eligible `vec-set`.
// =============================================================================

/// The chaining fixture: `mapf` maps a fn over a vec by `vec-set` in place (so a
/// UNIQUE input can be mutated without reallocating); `(mapf inc (mapf dec v))`
/// is the fused pipeline whose inner result is a fresh unique vec the outer pass
/// can reuse. `{N}` sizes the vec.
const CHAIN_SRC: &str = r##"(import [primitives [*]])
(defn inc [x] (add-i64 x 1))
(defn dec [x] (sub-i64 x 1))
(defn map-go [f v i n]
  (if (eq-i64 i n) (Some v)
    (match (vec-get v i) [None None (Some x)
      (match (vec-set v i (f x)) [None None (Some next)
        (map-go f next (add-i64 i 1) n)])])))
(defn mapf [f v] (map-go f v 0 (vec-len v)))
(defn build [v i n]
  (if (eq-i64 i n) v (build (vec-push v i) (add-i64 i 1) n)))
(defn main []
  (let [v (build [] 0 {N})]
    (primitives/pure (match (match (match (mapf dec v) [None None (Some inner) (mapf inc inner)]) [None None (Some owned_vec_1) (vec-get owned_vec_1 3)]) [primitives/None -91 (primitives/Some observed) observed]))))
"##;

// spec: design/typecheck/ownership-inference.md §7.2 — the chaining pipeline's
// VALUE correctness (GREEN at draft): `(mapf inc (mapf dec v))` leaves each
// element unchanged (+1 then −1), so element 3 reads 3. Guards that the fused
// pipeline is semantically transparent regardless of the reuse decision.
#[test]
fn chaining_map_inc_map_dec_values_correct() {
    let out = run_program(&CHAIN_SRC.replace("{N}", "64"));
    assert_exit_value(out, 3);
}

// spec: design/typecheck/ownership-inference.md §7.2 — the II-G2 chaining
// witness: the fused pipeline runs as TWO IN-PLACE PASSES with ZERO
// intermediate allocation — the inner `mapf`'s unique result is REUSED by the
// outer pass (reuse_hit fires; no fresh vec is minted for the composition). RED
// at draft (reuse_hit hardcoded 0). Flips when `result_unique` chaining +
// reuse tokens land.
#[test]
fn chaining_map_inc_map_dec_two_in_place_passes() {
    let out = run_with_rc_stats(&CHAIN_SRC.replace("{N}", "64"));
    let hits = rc_field(&out.stderr, "reuse_hit");
    assert!(
        hits > 0,
        "the fused `(mapf inc (mapf dec v))` pipeline must run as two in-place \
         passes (the inner unique result reused by the outer pass — reuse_hit>0) \
         once result_unique chaining + reuse tokens land (typecheck §7.2, \
         /backend + /typecheck B1/B2); got reuse_hit={hits}. stderr:\n{}",
        out.stderr
    );
}

// spec: design/typecheck/ownership-inference.md §7.2 — the differential twin:
// with the ownership analysis OFF (CRANELISP_NO_OWNERSHIP), the pipeline cannot
// prove uniqueness, so each `vec-set` on the shared vec COW-copies — the
// composition allocates strictly MORE than the reuse-enabled run.
//
// RE-HOMED TO /typecheck (S103 Wave-3b gate; FIXME 0528). This test stays RED —
// it is the EXPECTED increment-II-boundary deferral, NOT a backend regression,
// and NOT a RED beyond the known set. The II-B2 backend half is COMPLETE: reuse
// tokens + `reuse_hit`/`reuse_miss` are live, and the static-proof check-elision
// reads `unique_static` off the fresh-producing node and elides the dynamic
// rc==1 probe when the proof holds (verified: `(vec-set [10 20 30] 0 99)` takes
// the proof-elided in-place arm — see the proof-elided fence below). The backend
// CANNOT flip this test: the missing precondition is a TYPECHECK
// uniqueness-PRESERVATION analysis (unique-in ⇒ unique-out). `map-go`'s base case
// `(if (eq-i64 i n) v …)` returns the PARAM `v` (not a fresh RHS), so
// `result_unique = false`; the inner `(mapf dec v)` gets no `unique_static`, the
// chaining proof never propagates, and both `map-go` first-iteration `vec-set`s
// COW-copy IDENTICALLY on and off ⇒ `on < off` never holds. Root cause + the
// proposed `result_unique` param-preservation extension: FIXME
// design/arch/fixmes/0528-result-unique-param-preservation.md. Kept
// failing-not-ignored (NO #[ignore]) — the failing test IS the trigger for 0528
// (per memory/feedback_no_fixme_with_failing_test: the test + the FIXME coexist
// only because 0528's resolution is a genuinely-testless typecheck design
// change; NOT double-counted as backend-owed).
#[test]
fn chaining_toggle_off_allocates_intermediate() {
    let src = CHAIN_SRC.replace("{N}", "64");
    let on = {
        let o = Cranelisp::new()
            .run("user.cl")
            .user(&src)
            .env("CRANELISP_RC_STATS", "1")
            .env_remove("CRANELISP_NO_OWNERSHIP")
            .output();
        rc_field(&o.stderr, "allocs")
    };
    let off = {
        let o = Cranelisp::new()
            .run("user.cl")
            .user(&src)
            .env("CRANELISP_RC_STATS", "1")
            .env("CRANELISP_NO_OWNERSHIP", "1")
            .output();
        rc_field(&o.stderr, "allocs")
    };
    assert!(
        on < off,
        "reuse tokens must make the ownership-ON run allocate strictly fewer \
         than the analysis-OFF run for the fused chaining pipeline (the toggle-off \
         conservative path COW-copies each pass): on allocs={on}, off allocs={off}. \
         RED until reuse tokens land (differential twin, qa plan §1.5)."
    );
}

// =============================================================================
// The PROOF-ELIDED reuse fence (§6.4 MUST — S103 Wave-3b /review gate condition 1).
//
// All the L-C3 fences above drive the DYNAMIC rc==1 token path (Var/param-rooted
// vecs threaded through recursion — the `elide_rc_check = false` arm). This group
// covers the STATIC PROOF-ELIDED path: a directly-fresh `(vec-set [1 2 3] 0 9)`
// whose vec node carries `unique_static = Some(true)` fires `elide_rc_check` —
// the static proof SKIPS the dynamic rc==1 check and takes the in-place/reuse arm
// UNCONDITIONALLY. Per §6.4 this arm is **UAF-critical**: eliding the rc==1 probe
// on a value the proof got wrong is the §6.3 heap-corruption class one layer worse
// — there is NO dynamic backstop. §6.4 phrases the fence obligation as a MUST for
// exactly this reason. These are GREEN (the mechanism is delivered + sound per
// /review); they are the durable regression guard for the elided UAF surface.
//
// Probed 2026-07-05: `(vec-set [10 20 30] 0 99)` ⇒ value 99, reuse_hit=1
// reuse_miss=0, allocs==deallocs (the proof-elided in-place arm); the aliased
// shape `(let [v [..] w (id v) v2 (vec-set v 0 99)])` ⇒ reuse_hit=0 reuse_miss=1
// (COW — elision NOT taken, v is rc>1), value 109 (the retained ref unchanged).
// =============================================================================

// spec: design/backend/ownership-codegen.md §6.4 — proof-elided VALUE leg
// (vec-set): a directly-fresh literal `(vec-set [10 20 30] 0 99)` is proven
// unique (`unique_static = Some(true)`), so the dynamic rc==1 check is elided and
// the in-place arm is taken unconditionally. The elided mutation MUST produce the
// right value — index 0 reads 99. The reuse counters discriminate the ELIDED
// path from the dynamic COW path: reuse_hit>0 (the in-place/reuse arm fired) and
// reuse_miss==0 (no copy). If the proof-elision were mis-emitted (took the copy
// arm, or corrupted the buffer) this fails on value or on the counter split.
#[test]
fn elided_proof_fresh_vec_set_value_correct() {
    let out = run_with_rc_stats(
        r##"(import [primitives [*]])
(defn main [] (primitives/pure (match (match (vec-set [10 20 30] 0 99) [primitives/None primitives/None (primitives/Some updated) (vec-get updated 0)]) [primitives/None -91 (primitives/Some observed) observed])))
"##,
    );
    let hits = rc_field(&out.stderr, "reuse_hit");
    let misses = rc_field(&out.stderr, "reuse_miss");
    assert!(
        hits > 0,
        "a directly-fresh proof-elided `(vec-set [10 20 30] 0 99)` MUST take the \
         in-place/reuse arm (reuse_hit>0 — the static `unique_static=Some(true)` \
         proof elides the rc==1 check, §6.4); got reuse_hit={hits}. stderr:\n{}",
        out.stderr
    );
    assert_eq!(
        misses, 0,
        "the proof-elided arm takes the in-place path unconditionally — no copy \
         (reuse_miss==0); got reuse_miss={misses}. stderr:\n{}",
        out.stderr
    );
    assert_exit_value(out, 99);
}

// spec: design/backend/ownership-codegen.md §6.4 — proof-elided VALUE leg
// (vec-push): the §6.4 MUST covers vec-push too. A directly-fresh
// `(vec-push [10 20 30] 99)` is proven unique, elides the rc==1 check, and grows
// in place; the appended element reads back at index 3. Same reuse-counter
// discriminator (reuse_hit>0, reuse_miss==0) confirms the elided grow arm fired.
#[test]
fn elided_proof_fresh_vec_push_value_correct() {
    let out = run_with_rc_stats(
        r##"(import [primitives [*]])
(defn main [] (primitives/pure (match (vec-get (vec-push [10 20 30] 99) 3) [primitives/None -91 (primitives/Some observed) observed])))
"##,
    );
    let hits = rc_field(&out.stderr, "reuse_hit");
    let misses = rc_field(&out.stderr, "reuse_miss");
    assert!(
        hits > 0,
        "a directly-fresh proof-elided `(vec-push [10 20 30] 99)` MUST take the \
         in-place grow/reuse arm (reuse_hit>0, §6.4); got reuse_hit={hits}. \
         stderr:\n{}",
        out.stderr
    );
    assert_eq!(
        misses, 0,
        "proof-elided grow: no copy (reuse_miss==0); stderr:\n{}",
        out.stderr
    );
    assert_exit_value(out, 99);
}

const FRESH_UPDATE_TEMPLATE: &str = r##"(import [primitives [*]])
(defn spin [:Int n :Int acc]
  (if (eq-i64 n 0) acc
    (match (vec-set [10 20 30] 0 99) [None -91 (Some updated)
      (match (vec-get updated 0) [None -92 (Some x)
        (spin (sub-i64 n 1) (add-i64 acc x))])])) )
(defn main [] (primitives/pure (spin {N} 0)))
"##;

// spec: design/backend/ownership-codegen.md §6.4 — proof-elided HEAP-BALANCE leg:
// the elided in-place path must not leak. Each iteration produces a fresh literal
// `[10 20 30]` and proof-elides the `(vec-set … 0 99)` (allocate → mutate in
// place → free); allocs==deallocs, and the imbalance is ITERATION-INDEPENDENT (a
// per-iteration leak on the elided path would scale with N). Probed: N=50 → 51/51,
// N=1000 → 1001/1001, reuse_hit scales with N (the elided arm fires each pass).
#[test]
fn elided_proof_fresh_heap_balance_iteration_independent() {
    let template = FRESH_UPDATE_TEMPLATE;
    assert_exit_value(run_program(&template.replace("{N}", "1000")), 99000);
    assert_iteration_independent_imbalance(template, "proof-elided fresh vec-set", 99);
}

// spec: design/backend/ownership-codegen.md §6.4 — proof-elided ALIASING NEGATIVE:
// the proof-elision MUST fire ONLY on genuinely-fresh/unique nodes. A fresh
// literal that is RETAINED by a second owning reference (`w = (id v)`, rc>1) is
// NOT proven unique at the `(vec-set v 0 99)` site (`unique_static = Some(false)`
// / `None`), so the dynamic rc==1 check is NOT elided and the op COW-copies — the
// retained `w` observes the ORIGINAL element. Value MUST be 10 + 99 = 109 (the
// aliased reference unchanged); a wrong reuse-on-shared would give 198. The
// counter split pins the mechanism CHOSE COW: reuse_hit==0, reuse_miss>0. This is
// the exact UAF surface §6.4 flags — the proof-elided arm has no dynamic backstop,
// so we fence that it is not taken where a second reference exists. (`(id v)`
// mints a genuine retained ref; the pure-SSA-alias `(let [w v])` shape is a
// separate known-defect guard — `l_c3_pure_ssa_alias_vec_set_preserves_value_semantics`.)
#[test]
fn elided_proof_not_taken_on_aliased_value_neg() {
    let out = run_with_rc_stats(
        r##"(import [primitives [*]])
(defn id [x] x)
(defn probe []
  (let [v [10 20 30]
        w (id v)
        v2 (vec-set v 0 99)]
    (match (vec-get w 0) [primitives/None -91 (primitives/Some left_value) (match (match v2 [None None (Some owned_vec_1) (vec-get owned_vec_1 0)]) [primitives/None -91 (primitives/Some observed) (add-i64 left_value observed)])])))
(defn main [] (primitives/pure (probe)))
"##,
    );
    let hits = rc_field(&out.stderr, "reuse_hit");
    let misses = rc_field(&out.stderr, "reuse_miss");
    assert_eq!(
        hits, 0,
        "the proof-elision MUST NOT fire on a value with a second owning reference \
         (rc>1 via `(id v)`): reuse_hit must be 0 (COW, not elided in-place); got \
         reuse_hit={hits}. A proof-elided reuse on a shared buffer is the §6.4 \
         UAF class. stderr:\n{}",
        out.stderr
    );
    assert!(
        misses > 0,
        "the shared-value `vec-set` must take the COW copy arm (reuse_miss>0); got \
         reuse_miss={misses}. stderr:\n{}",
        out.stderr
    );
    // Value semantics: the retained `w` reads the ORIGINAL 10; v2[0] is 99 ⇒ 109.
    assert_exit_value(out, 10 + 99);
}

const S124_D4_HEADER: &str = "(import [primitives [*]])\n(import [macros [SCons SNil]])\n(deftype Box [:Int value])\n(deftype Wrap [:Box box :Int guard])\n(defn unbox [b] (match b [(Box n) n]))\n(defn observe [:Box b] (add-i64 1 (unbox b)))\n(defn scalar [:Int n] (add-i64 n 1))\n(deftype Two [:Int a :Int b])\n(defn observe2 [:Two t] (match t [(Two a b) (add-i64 a b)]))\n";

fn s124_d4(position: &str, mode: &str) {
    let expr = match position {
        "vec" => "(vec-get [(Box 2000) (Box 17)] 0)",
        "field" => "(match (Wrap (Box 2000) 17) [(Wrap b guard) b])",
        "capture" => "(let [b (Box 2000) f (fn [n] (if (eq-i64 n 0) b (Box n)))] (f 0))",
        "trace" => {
            "(match (trace (observe (Box 2000))) [(TraceCall n p r c ns) (check-trace c \"shapes/observe\" \"(Box 2000)\" \"2001\")])"
        }
        "trace_small" => {
            "(match (trace (observe (Box 3))) [(TraceCall n p r c ns) (check-trace c \"shapes/observe\" \"(Box 3)\" \"4\")])"
        }
        "trace_two_control" => {
            "(match (trace (observe2 (Two 2000 17))) [(TraceCall n p r c ns) (check-trace c \"shapes/observe2\" \"(Two 2000 17)\" \"2017\")])"
        }
        "trace_control" => {
            "(match (trace (scalar 2000)) [(TraceCall n p r c ns) (check-trace c \"shapes/scalar\" \"2000\" \"2001\")])"
        }
        "result" => "(Box 2000)",
        _ => unreachable!(),
    };
    let body = if position == "result" {
        expr.to_owned()
    } else if position == "vec" {
        format!("(match {expr} [None -91 (Some box) (unbox box)])")
    } else {
        format!("(unbox {expr})")
    };
    let checker = if position.starts_with("trace") {
        r#"(defn check-trace [frames expected-name argument result]
          (match frames [SNil (Box -4) (SCons frame rest)
            (match frame [(TraceCall n p r c ns)
              (if (str-eq n expected-name)
                (match p [SNil (Box -1) (SCons h t)
                  (if (str-eq h argument) (if (str-eq r result) (Box 2000) (Box -2)) (Box -3))])
                (check-trace rest expected-name argument result))])]))"#
    } else {
        ""
    };
    let program = format!(
        "(import [primitives [*]])\n(import [macros [SCons SNil]])\n(import [shapes [*]])\n{checker}\n(defn main [] (primitives/pure {body}))\n"
    );
    // Import the traced callee to avoid ACT-1039's same-module omission.
    let cr = Cranelisp::new()
        .file("shapes.cl", S124_D4_HEADER)
        .env("CRANELISP_NO_LENIENT", "1")
        .env("CRANELISP_RC_STATS", "1")
        .env("CRANELISP_RC_DEC_CHECK", "1")
        .linked_environment(&[
            ("CRANELISP_RC_STATS", "1"),
            ("CRANELISP_RC_DEC_CHECK", "1"),
            ("CRANELISP_NO_LENIENT", "1"),
        ]);
    let out = match mode {
        "run" => cr.file("p.cl", &program).run("p.cl").output(),
        "link" => cr.file("p.cl", &program).link_then_run("p.cl").output(),
        "repl" => {
            let observation = if position == "vec" {
                body.clone()
            } else {
                format!("(unbox {expr})")
            };
            cr.stdin(&format!("{program}(main)\n{expr}\n{observation}\n"))
                .output()
        }
        _ => unreachable!(),
    };
    let diag = format!("status={:?}\n{}{}", out.status, out.stdout, out.stderr);
    assert!(
        !diag.contains("Error:") && !diag.contains("error:"),
        "{position}/{mode}: {diag}"
    );
    if mode == "repl" {
        assert!(out.status.success(), "{diag}");
        assert!(
            (if position == "vec" {
                out.stdout.contains("primitives/Option shapes/Box")
                    && out.stdout.contains("(Box 2000)")
            } else {
                out.stdout.contains(":shapes/Box (Box 2000)")
            }) && out.stdout.contains(":primitives/Int 2000"),
            "{diag}"
        );
    } else {
        let expected = if position == "result" { 0 } else { 2000 % 256 };
        assert_eq!(
            out.status.code(),
            Some(expected),
            "{position}/{mode}: {diag}"
        );
    }
    let stderr = if mode == "link" {
        out.linked_stderr.as_deref().expect("linked execution")
    } else {
        &out.stderr
    };
    assert_eq!(
        rc_field(stderr, "allocs"),
        rc_field(stderr, "deallocs"),
        "{position}/{mode}: {stderr}"
    );
}

// spec: spec/12-runtime.md §12.3.1; repl/spec/01-display-format.md §1.5 — T-D4 vec, run
#[test]
fn s124_d4_vec_run() {
    s124_d4("vec", "run");
}

// spec: spec/12-runtime.md §12.3.1; repl/spec/01-display-format.md §1.5 — T-D4 vec, link
#[test]
fn s124_d4_vec_link() {
    s124_d4("vec", "link");
}

// spec: spec/12-runtime.md §12.3.1; repl/spec/01-display-format.md §1.5 — T-D4 vec, repl
#[test]
fn s124_d4_vec_repl() {
    s124_d4("vec", "repl");
}

// spec: spec/12-runtime.md §12.3.1; repl/spec/01-display-format.md §1.5 — T-D4 field, run
#[test]
fn s124_d4_field_run() {
    s124_d4("field", "run");
}

// spec: spec/12-runtime.md §12.3.1; repl/spec/01-display-format.md §1.5 — T-D4 field, link
#[test]
fn s124_d4_field_link() {
    s124_d4("field", "link");
}

// spec: spec/12-runtime.md §12.3.1; repl/spec/01-display-format.md §1.5 — T-D4 field, repl
#[test]
fn s124_d4_field_repl() {
    s124_d4("field", "repl");
}

// spec: spec/12-runtime.md §12.3.1; repl/spec/01-display-format.md §1.5 — T-D4 capture, run
#[test]
fn s124_d4_capture_run() {
    s124_d4("capture", "run");
}

// spec: spec/12-runtime.md §12.3.1; repl/spec/01-display-format.md §1.5 — T-D4 capture, link
#[test]
fn s124_d4_capture_link() {
    s124_d4("capture", "link");
}

// spec: spec/12-runtime.md §12.3.1; repl/spec/01-display-format.md §1.5 — T-D4 capture, repl
#[test]
fn s124_d4_capture_repl() {
    s124_d4("capture", "repl");
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-D4-t trace, run
// defect: class=display-envelope-mirror locus=crates/cranelisp-intrinsics/src/trace_format.rs::render_adt found=S124 owner=/dev fixed=S124/441e31ea
#[test]
fn s124_d4_trace_run() {
    s124_d4("trace", "run");
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-D4-t trace, link
// defect: class=display-envelope-mirror locus=crates/cranelisp-intrinsics/src/trace_format.rs::render_adt found=S124 owner=/dev fixed=S124/441e31ea
#[test]
fn s124_d4_trace_link() {
    s124_d4("trace", "link");
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-D4-t trace, repl
// defect: class=display-envelope-mirror locus=crates/cranelisp-intrinsics/src/trace_format.rs::render_adt found=S124 owner=/dev fixed=S124/441e31ea
#[test]
fn s124_d4_trace_repl() {
    s124_d4("trace", "repl");
}

// spec: spec/12-runtime.md §12.3.1; repl/spec/01-display-format.md §1.5 — T-D4 result, run
#[test]
fn s124_d4_result_run() {
    s124_d4("result", "run");
}

// spec: spec/12-runtime.md §12.3.1; repl/spec/01-display-format.md §1.5 — T-D4 result, link
#[test]
fn s124_d4_result_link() {
    s124_d4("result", "link");
}

// spec: spec/12-runtime.md §12.3.1; repl/spec/01-display-format.md §1.5 — T-D4 result, repl
#[test]
fn s124_d4_result_repl() {
    s124_d4("result", "repl");
}

// spec: spec/04-expressions.md §4.12.3 — T-D4 scalar trace control
#[test]
fn s124_d4_trace_control_run() {
    s124_d4("trace_control", "run");
}

// spec: spec/04-expressions.md §4.12.3 — T-D4 scalar trace control
#[test]
fn s124_d4_trace_control_link() {
    s124_d4("trace_control", "link");
}

// spec: spec/04-expressions.md §4.12.3 — T-D4 scalar trace control
#[test]
fn s124_d4_trace_control_repl() {
    s124_d4("trace_control", "repl");
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-D4-t small
// defect: class=display-envelope-mirror locus=crates/cranelisp-intrinsics/src/trace_format.rs::render_adt found=S124 owner=/dev fixed=S124/441e31ea
#[test]
fn s124_d4_trace_small_run() {
    s124_d4("trace_small", "run");
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-D4-t small
// defect: class=display-envelope-mirror locus=crates/cranelisp-intrinsics/src/trace_format.rs::render_adt found=S124 owner=/dev fixed=S124/441e31ea
#[test]
fn s124_d4_trace_small_link() {
    s124_d4("trace_small", "link");
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-D4-t small
// defect: class=display-envelope-mirror locus=crates/cranelisp-intrinsics/src/trace_format.rs::render_adt found=S124 owner=/dev fixed=S124/441e31ea
#[test]
fn s124_d4_trace_small_repl() {
    s124_d4("trace_small", "repl");
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-D4-t two_control
#[test]
fn s124_d4_trace_two_control_run() {
    s124_d4("trace_two_control", "run");
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-D4-t two_control
#[test]
fn s124_d4_trace_two_control_link() {
    s124_d4("trace_two_control", "link");
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-D4-t two_control
#[test]
fn s124_d4_trace_two_control_repl() {
    s124_d4("trace_two_control", "repl");
}

// spec: AGENTS.md §Assurance — a failed update cannot cancel into the success exit byte.
#[test]
fn fresh_update_failure_stays_distinguishable() {
    let src = FRESH_UPDATE_TEMPLATE.replace("{N}", "1000").replace(
        "(vec-set [10 20 30] 0 99)",
        "(if (eq-i64 n 146) None (vec-set [10 20 30] 0 99))",
    );
    let out = run_program(&src);
    helpers::e2e::assert_no_compiler_refusal(&out.stderr);
    let failure = std::panic::catch_unwind(|| assert_exit_value(out, 99000));
    assert!(
        failure.is_err(),
        "a failed update was indistinguishable from 99000"
    );
    assert_exit_value(
        run_program(&FRESH_UPDATE_TEMPLATE.replace("{N}", "1000")),
        99000,
    );
}
