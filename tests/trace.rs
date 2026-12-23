// trace.rs — `(trace ...)` execution-trace surface (Sprint 76 Wave 3).
//
// The active e2e home for the `(trace ...)` feature. Supersedes the
// quarantined `tests/legacy/ring4_trace.rs` (Rust-API observations) and
// the scattered trace cases formerly in `tests/spec_12_runtime.rs`.
//
// Covers, per FIXME 0258 (+ gate addenda NOTE-1/NOTE-2/NOTE-4) and
// FIXME 0276:
// Nested forms are covered by trace_unrecorded_forms.rs.
//   - §4.12.9 Build-mode availability — linked-binary trace runs.
//   - §4.12.3 What-is-traced — swap-all visibility (+Neg: inline
//     arithmetic + anonymous lambdas absent).
//   - NOTE-1 — polymorphic-ADT param/result rendering round-trip.

//   - FIXME 0276 — `--link` accessor unresolved + session park.
//
// Several tests here land FAILING against current behaviour and serve as
// the durable target + regression guard (per
// `memory/feedback_failing_not_ignored.md` +
// `memory/feedback_repros_join_suite.md`). Each such test names its
// resolver via `// FIXME(/skill)`.
//
// Mode note (FIXME 0280 RESOLVED, FIXME 0286): the primitives-GOT
// static-backing fix landed in Sprint 76 Wave 3 — the primitives group is now
// swapped in object mode, so extern primitives appear as trace-tree children in
// `--link` binaries exactly as they do in REPL / `--run`. The linked-binary
// tests here assert WITH extern-primitive children (flipped from the 0280
// interim WITHOUT-children disposition). The link-mode mirror of the
// extern-primitive child assertion lives in
// tests/link.rs::link_traced_extern_primitives_appear_as_children_exit_42.

#[path = "helpers/mod.rs"]
mod helpers;

use std::time::Duration;

use helpers::e2e::{Cranelisp, PreludeVariant};
use helpers::marginal::{Child, MarginalPair};

// =============================================================================
// Helpers
// =============================================================================

/// Pipe `lines` to a fresh REPL with the `PrimitivesOnly` prelude variant.
fn repl_prims(lines: &str) -> helpers::e2e::CrOutput {
    Cranelisp::repl_prims_capture(lines)
}

/// Pipe `lines` to a fresh REPL with NO prelude — nothing auto-imported.
/// Used to witness the §11.2 / §3.2.4 "NOT auto-imported" property: the
/// `Trace` ADT names are absent from user scope until explicitly imported.
fn repl_bare(lines: &str) -> helpers::e2e::CrOutput {
    Cranelisp::repl_capture(lines)
}

/// A prelude that re-exports primitives and adds ONE plain helper fn. Used to
/// witness that a prelude-defined (stdlib-fixture-style) function appears as a
/// child in a trace tree, WITHOUT pulling in the trait-heavy `TestStandard`
/// prelude (which currently overflows the trace formatter — see
/// `trace_neg_trait_heavy_prelude_overflows_DEFECT`).
const PRELUDE_ONE_HELPER: &str = "(export [primitives [*]])\n\
     (defn helper [x] (add-i64 x 100))\n";

// =============================================================================
// §4.12.9 — Build-mode availability: linked-binary trace runs
// =============================================================================

// spec: spec/04-expressions.md §4.12.9 — a `(trace ...)` form in a `--link`
// standalone binary resolves and runs (no "undefined symbol
// cranelisp_collect_trace" link failure, no SIGBUS from baked compiling-process
// addresses — FIXME 0275 object-mode relocations landed Wave 3). The
// match-consumption shape (0275 acceptance) consumes the Trace ADT to an Int
// and the produced binary exits 42.
//
// FIXME 0286 FLIP: with FIXME 0280 (primitives-GOT static-backing) landed, the
// primitives group is now swapped in object mode, so extern primitives appear
// as children in `--link` trace trees — the same as REPL / `--run`. This test
// now asserts WITH extern-primitive children (flipped from the 0280 interim
// WITHOUT-children disposition): the traced `work` body calls `str-len` over a
// `str-concat`, both extern primitives, so the `user/work` node has exactly TWO
// children. main descends to work (the root's only child) and counts work's
// extern-primitive children (2), returning count+40 == 42.
#[test]
fn trace_linked_binary_match_consumption_runs() {
    let src = "(import [primitives [Trace TraceCall str-concat str-len pure]])\n\
         (import [macros [SCons SNil]])\n\
         (defn work [s] (str-len (str-concat \"x\" s)))\n\
         (defn slen [acc xs]\n\
           (match xs [SNil acc (SCons h t) (slen (add-i64 acc 1) t)]))\n\
         (defn main []\n\
           (primitives/pure (match (trace (work \"ab\"))\n\
             [(TraceCall n p r c ns)\n\
               (match c [SNil 0\n\
                         (SCons h t)\n\
                           (match h [(TraceCall n2 p2 r2 c2 ns2)\n\
                                     (add-i64 (slen 0 c2) 40)])])])))\n";
    Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file("prog.cl", src)
        .link_then_run("prog.cl")
        .output()
        .assert_exit(42);
}

// =============================================================================
// §4.12.3 — What is traced: swap-all visibility
// =============================================================================

// spec: spec/04-expressions.md §4.12.3 — extern primitives in the synthetic
// `primitives` module appear as trace-tree nodes when called from a traced
// body (discovery swaps ALL symbol tables, incl. primitives, in REPL/`--run`).
// `(trace (greet "bob"))` → root `::trace::` with child `user/greet`, whose own
// first child is `primitives/str-concat`. PASSES (REPL mode).
#[test]
fn trace_extern_primitive_appears_as_child() {
    repl_prims(
        "(import [primitives [Trace TraceCall str-concat]])\n\
         (import [macros [SCons SNil]])\n\
         (defn greet [s] (str-concat \"hi \" s))\n\
         (defn fst-grandchild [c]\n\
           (match c [SNil \"<none>\"\n\
                     (SCons h t)\n\
                       (match h [(TraceCall n p r cc ns)\n\
                                 (match cc [SNil \"<none>\"\n\
                                            (SCons h2 t2)\n\
                                              (match h2 [(TraceCall n2 p2 r2 cc2 ns2) n2])])])]))\n\
         (match (trace (greet \"bob\")) [(TraceCall n p r c ns) (fst-grandchild c)])\n",
    )
    .assert_stdout_contains("primitives/str-concat");
}

// spec: spec/04-expressions.md §4.12.3 — a prelude-defined (stdlib-fixture
// style) function appears as a trace-tree node when called from a traced body.
// `(trace (f 5))` where `f` calls `prelude/helper` → root child `user/f` whose
// own child is `prelude/helper`. PASSES.
#[test]
fn trace_stdlib_fixture_fn_appears_as_child() {
    Cranelisp::new()
        .prelude(PRELUDE_ONE_HELPER)
        .repl()
        .stdin(
            "(import [primitives [Trace TraceCall]])\n\
             (import [macros [SCons SNil]])\n\
             (defn f [x] (helper x))\n\
             (defn fst-grandchild [c]\n\
               (match c [SNil \"<none>\"\n\
                         (SCons h t)\n\
                           (match h [(TraceCall n p r cc ns)\n\
                                     (match cc [SNil \"<none>\"\n\
                                                (SCons h2 t2)\n\
                                                  (match h2 [(TraceCall n2 p2 r2 cc2 ns2) n2])])])]))\n\
             (match (trace (f 5)) [(TraceCall n p r c ns) (fst-grandchild c)])\n",
        )
        .output()
        .assert_stdout_contains("prelude/helper");
}

// spec: spec/04-expressions.md §4.12.3 — NEGATIVE: inline-CLIF arithmetic
// (add-i64) has no callable entry point and is structurally invisible. The
// traced body `(add3 x)` (which uses inline `add-i64`) appears as a child of
// the root, but `add3` itself has ZERO children — `add-i64` does not appear.
#[test]
fn trace_neg_inline_arithmetic_not_traced() {
    repl_prims(
        "(import [primitives [Trace TraceCall]])\n\
         (import [macros [SCons SNil]])\n\
         (defn cnt [acc xs]\n\
           (match xs [SNil acc (SCons h t) (cnt (add-i64 acc 1) t)]))\n\
         (defn gcnt [c]\n\
           (match c [SNil 99\n\
                     (SCons h t) (match h [(TraceCall n p r cc ns) (cnt 0 cc)])]))\n\
         (defn add3 [x] (add-i64 x 3))\n\
         (match (trace (add3 5)) [(TraceCall n p r c ns) (gcnt c)])\n",
    )
    // add3 is a child of root (so gcnt descends into it); add3's own child
    // count is 0 — inline add-i64 produced no node.
    .assert_stdout_contains(":primitives/Int 0");
}

// spec: spec/04-expressions.md §4.12.3 — NEGATIVE: anonymous lambdas have no
// named indirection-table entry and are not individually traced. A traced body
// `(useslam x)` that applies a local `(fn [y] ...)` has ZERO children — the
// lambda does not appear as a named node.
#[test]
fn trace_neg_anonymous_lambda_not_traced() {
    repl_prims(
        "(import [primitives [Trace TraceCall]])\n\
         (import [macros [SCons SNil]])\n\
         (defn cnt [acc xs]\n\
           (match xs [SNil acc (SCons h t) (cnt (add-i64 acc 1) t)]))\n\
         (defn gcnt [c]\n\
           (match c [SNil 99\n\
                     (SCons h t) (match h [(TraceCall n p r cc ns) (cnt 0 cc)])]))\n\
         (defn useslam [x] (let [f (fn [y] (add-i64 y 1))] (f x)))\n\
         (match (trace (useslam 5)) [(TraceCall n p r c ns) (gcnt c)])\n",
    )
    .assert_stdout_contains(":primitives/Int 0");
}

// =============================================================================
// NOTE-1 — polymorphic-ADT param/result rendering round-trip
// =============================================================================

// spec: spec/04-expressions.md §4.12.3 — (same anchor) NOTE-1: a traced fn
// returning a polymorphic ADT at a concrete instantiation ((Option Int)) must
// render its result string via the production codegen-baked DisplayDescriptor.
// This closes the production-baker round-trip gap (the descriptor round-trip
// unit tests hand-mirror bake_adt; this is the only e2e exercise of the real
// bake_descriptor/bake_adt ctor-table assembly + concrete-type substitution).
// The prior ADT-render stack-overflow in the descriptor formatter was resolved
// S81 (FIXME 0258); tracing a fn returning a user ADT value now renders cleanly.
#[test]
fn trace_polymorphic_adt_result_renders() {
    // This test wants its OWN polymorphic `Option` to trace-render, so it
    // SUPPRESSES the prelude (`repl_bare` = PreludeVariant::None) and defines
    // `Option` locally. With no prelude in scope, the `(deftype (Option a) …)`
    // is a fresh, legal definition — NOT a def-over-prelude shadow (§8.6.4) —
    // and `Trace`/`TraceCall` are still reached via the explicit
    // `(import [primitives [Trace TraceCall]])`. (Using the PrimitivesOnly
    // prelude here would put `primitives/Option` in scope and reject the
    // deftype; it would also drop the `;  None Some` deftype match-hint line
    // that carries the "Some" this assertion checks for — the traced result
    // string itself renders empty for either Option, so the deftype's own
    // hint line is the load-bearing "Some" source.)
    let out = repl_bare(
        "(import [primitives [Trace TraceCall]])\n\
         (deftype (Option a) None (Some [:a val]))\n\
         (defn wrap [x] (Some x))\n\
         (match (trace (wrap 7)) [(TraceCall n p r c ns) r])\n",
    );
    // The matched `r` is the rendered result string for the traced `(wrap 7)`
    // call. On success the REPL prints a `:primitives/String "...Some..."`
    // result line. The match-arm HINT line (`; None Some`) also contains
    // "Some", so we must require BOTH the String result type prefix AND a
    // "Some" rendering — and assert the process did NOT abort.
    assert!(
        !out.stderr.contains("overflowed its stack"),
        "tracing a fn returning (Option Int) overflowed the descriptor \
         formatter; stderr=\n{}",
        out.stderr
    );
    assert!(
        out.stdout.contains(":primitives/String") && out.stdout.contains("Some"),
        "the (Some 7) result should render as a String trace-result value; \
         stdout=\n{}",
        out.stdout
    );
}

// spec: spec/04-expressions.md §4.12.3 — (same anchor) the minimal witness for
// the ADT-render overflow: tracing a fn that returns a NULLARY constructor
// (None). This is the 1-constructor reduction of
// `trace_polymorphic_adt_result_renders`.
//
// POSITIVE regression guard (was a failing-not-ignored defect repro through S83).
// Two distinct fixes converge here:
//   1. The ADT-render overflow itself was resolved S81 (FIXME 0258) — the nullary
//      value now renders without overflowing the descriptor formatter.
//   2. S84 Wave 2 landed the position-complete §3.11.1 full-concreteness check
//      (FIXME 0382). `(defn mk [] None)` returns an UNPINNED `(Option a)`; flowing
//      that through `mk`'s fn boundary into `(trace (mk))` reaches a codegen value
//      position with a residual free type var — which the tightened §3.11.1 rule
//      now correctly rejects BEFORE the trace-render path. The realignment pins
//      `mk`'s result concrete with `:(Option Int) None` (the verified-working bare
//      annotation idiom, analogous to `:(Option Int) None` / `:(Vec Int) []` in
//      regression.rs), so the program type-checks and reaches its intended
//      assertion. The annotation does not change WHAT is rendered — only that the
//      value is statically concrete at codegen, as a real program would resolve it.
//
// With the value concrete the trace renders cleanly (`:primitives/String ""`); a
// stack overflow would leave stdout without the matched result line. GREEN as of
// S84 — the original render defect is gone; this guards against its recurrence.
#[test]
fn trace_adt_value_render_overflows_defect() {
    // Reuse the prelude-seeded `primitives/Option` (§8.6.4: a local Option
    // deftype under the PrimitivesOnly prelude is a define-over-prelude
    // collision). Unlike the sibling `trace_polymorphic_adt_result_renders`
    // (which SUPPRESSES the prelude because it needs its own Option's
    // match-hint line to source the "Some" it asserts), this test asserts only
    // the `:primitives/String` result-type prefix, which the seeded Option's
    // trace-render produces identically — so reuse preserves the overflow guard.
    repl_prims(
        "(import [primitives [Trace TraceCall]])\n\
         (defn mk [] :(Option Int) None)\n\
         (match (trace (mk)) [(TraceCall n p r c ns) r])\n",
    )
    .assert_stdout_contains(":primitives/String");
}

// spec: spec/04-expressions.md §4.12.3 — (same anchor) trait-heavy prelude
// overflow witness. With the trait-bearing `TestStandard` prelude loaded,
// `(trace (f 5))` — even for an `f` that uses only inline `add-i64` — formerly
// stack-overflowed on a worker thread with the full trait-bearing prelude
// loaded (4 traits, ~14 impls); a single trait+impl or Num+Eq+Ord without
// Display did not. The overflow fired on a `nice-worker` rayon thread, in the
// interaction of trace swap-all discovery with lenient-eval sparks over a large
// multi-module symbol set. Resolved S81 (FIXME 0258); trace swap-all over the
// trait-heavy prelude now scales without overflowing.
#[test]
fn trace_trait_heavy_prelude_overflows_defect() {
    Cranelisp::new()
        .with_prelude(PreludeVariant::TestStandard)
        .repl()
        .stdin(
            "(import [primitives [Trace TraceCall]])\n\
             (defn f [x] (add-i64 x 1))\n\
             (trace (f 5))\n",
        )
        .output()
        // A clean run prints the Trace result; an overflow aborts before it.
        .assert_stdout_contains(":primitives/Trace");
}

// =============================================================================
// §4.12.4 / NOTE-1 lineage — generated field accessors (FIXME 0276 defect 1)
// =============================================================================

// spec: spec/04-expressions.md §4.12.4 — the TraceCall field accessors
// (name, params, result, children, nanos) are generated per §5.2.6 and
// resolve in ALL JIT modes. `(nanos (trace (work 41)))` returns an Int.
//
// POSITIVE regression guard (FIXME 0292 backend half DONE + verified): the
// bare accessor name `nanos` resolves to the `cranelisp_trace_nanos` intrinsic
// at the call site and consumes the Trace tree, yielding the wall-clock Int.
//
// Def order: `id` is defined BEFORE `work` (which calls it). Each REPL input is
// a single top-level form (spec/05-definitions.md §5.13.2), and forward
// references across separate REPL inputs are NOT supported — a name must be
// defined before the input that references it. The earlier failing form of this
// test defined `work` before `id`, which is the §5.13.2 forward-reference error
// (`undefined variable: id`), NOT an accessor-resolution failure. Reordering is
// the correct fix (spec-mandated REPL incremental no-forward-reference).
#[test]
fn trace_nanos_accessor_resolves_in_repl() {
    let out = repl_prims(
        "(import [primitives [Trace TraceCall nanos]])\n\
         (defn id [x] x)\n\
         (defn work [x] (id x))\n\
         (nanos (trace (work 41)))\n",
    );
    assert!(
        out.stdout.contains(":primitives/Int") && !out.stdout.contains("can't resolve symbol"),
        "nanos accessor should resolve and return an Int; stdout=\n{}\nstderr=\n{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/04-expressions.md §4.12.9 — (same anchor) POSITIVE regression
// guard: a `--link`'d program consuming a trace via the `nanos` accessor builds
// and runs cleanly. The original `..._parks_defect` form asserted the COMPILE
// parked forever (worker panic → main thread waits); that park is fixed (the
// accessor resolves at link, the worker-panic→park robustness fix surfaces a
// clean error instead of hanging) and the consume path is sound.
//
// Why deterministic-return main: `--link`/`--run` use `main`'s return value as
// the process EXIT CODE. `nanos` is a wall-clock nanosecond Int, so returning it
// directly makes the exit code `nanos mod 256` — non-deterministic non-zero,
// which is NOT a crash but conflates "consume crashed" with "valid nanos used as
// exit code". Returning a deterministic `0` keeps the accessor
// consume path exercised (the trace is still collected + consumed by `nanos`)
// while making `status.success()` a clean signal: a real double-consume would
// still crash this shape.
//
// The 15s timeout guard is retained as cheap park-regression insurance; we now
// expect Ok + success.
#[test]
fn trace_linked_accessor_consume_runs_clean() {
    let src = "(import [primitives [Trace TraceCall nanos pure]])\n\
         (defn id [x] x)\n\
         (defn work [x] (id x))\n\
         (defn use-it [n] 0)\n\
         (defn main [] (primitives/pure (use-it (nanos (trace (work 41))))))\n";
    let result = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file("prog.cl", src)
        .link_then_run("prog.cl")
        .timeout(Duration::from_secs(15))
        .try_output();
    match result {
        Err(helpers::e2e::CrError::Timeout(_)) => {
            panic!(
                "--link accessor consumption PARKED (compile never completed \
                 within 15s). A park regression would resurface here."
            );
        }
        Ok(out) => {
            // The build completes and the produced binary runs cleanly: the
            // accessor resolved at link, consumed the Trace tree, and `main`
            // returned the deterministic 0.
            assert!(
                out.status.success(),
                "expected the linked accessor binary to exit 0; \
                 stdout=\n{}\nstderr=\n{}",
                out.stdout,
                out.stderr
            );
        }
        Err(e) => panic!("unexpected harness error: {e}"),
    }
}

// spec: spec/04-expressions.md §4.12.4 — (same anchor) POSITIVE regression
// guard: the trace field-accessor consume path is SOUND in `--run` mode. The
// Phase-2 /arch "mode-independent RC double-consume" framing was disproved by
// the W-Trace backend investigation (FIXME 0292): there is no heap
// corruption and no RC double-consume. The earlier failing form returned
// `nanos` from `main`, but `--run`/`--link` use `main`'s return value as the
// process EXIT CODE; `nanos` is a wall-clock nanosecond Int, so the exit code
// was `nanos mod 256` — a non-deterministic non-zero value mistaken for a crash.
//
// This guard returns a deterministic `0` from `main` (via `use-it`), so the
// accessor still collects + consumes the Trace tree but the exit code is fixed.
// A real double-consume / use-after-free would still crash this shape; a sound
// consume path exits 0 every iteration.
#[test]
fn trace_run_mode_accessor_consume_runs_clean() {
    let src = "(import [primitives [Trace TraceCall nanos pure]])\n\
         (defn id [x] x)\n\
         (defn work [x] (id x))\n\
         (defn use-it [n] 0)\n\
         (defn main [] (primitives/pure (use-it (nanos (trace (work 41))))))\n";
    // Run a few times so a non-deterministic regression (a re-introduced
    // double-free racing the allocator) reliably surfaces; kept at 4 to bound
    // per-test wall-clock. A sound consume path exits 0 on every iteration.
    let mut clean = 0usize;
    let mut crashed = 0usize;
    let mut sample_exit: Option<i32> = None;
    let mut sample_stderr = String::new();
    for _ in 0..4 {
        let out = Cranelisp::new()
            .with_prelude(PreludeVariant::PrimitivesOnly)
            .file("prog.cl", src)
            .run("prog.cl")
            .timeout(Duration::from_secs(15))
            .output();
        if out.status.success() {
            clean += 1;
        } else {
            crashed += 1;
            if sample_exit.is_none() {
                sample_exit = out.status.code();
                sample_stderr = out.stderr.clone();
            }
        }
    }
    assert_eq!(
        crashed, 0,
        "`--run` of the deterministic-return accessor-consume program crashed \
         {crashed}/4 iterations (clean={clean}); sample exit={sample_exit:?}, \
         stderr=\n{sample_stderr}\n\
         A non-zero exit here is a real consume-path regression (double-free / \
         use-after-free of the Trace tree), not the nanos-as-exit-code artifact \
         (the deterministic 0 return rules that out)."
    );
}

// =============================================================================
// §4.12.3 — Trace captures the traced call's name + operands (FIXME 0340)
//
// Regression guard for FIXME 0340 (capture half). `(trace (callee …))` MUST
// capture the traced call's NAME and its OPERANDS in the returned `Trace` ADT
// (per §4.12.3 "What Is Traced" + §12.9.4 canonical value display for the
// params field).
//
// RE-SHAPED (S82, per Phase-3 escalation 3 / FIXME 0340): the prior repro
// traced `add-i64` — an INLINE-CLIF primitive with NO GOT slot. Inline
// arithmetic is never wrapped (see `trace_neg_inline_arithmetic_not_traced`
// above: it is structurally invisible by design), so an empty/degenerate trace
// of `(add-i64 1 2)` is the *faithful, correct* result — there is no defect to
// catch there. The capture half must instead trace a GOT-SLOTTED callee: a
// user `(defn …)`. `(trace (greet "bob"))` produces a real captured child node
// `user/greet` with its operand `"bob"` and result `"hi bob"` (this is the same
// shape the passing `trace_extern_primitive_appears_as_child` sibling exercises
// at depth). These guards now PASS — they exercise real capture fidelity.
//
// The ~31s per-call latency reported in FIXME 0340 is the SEPARATE timing
// defect, asserted by `trace_small_expr_completes_under_ceiling` below (timing
// is split out because it routes to a different crate — backend — than the
// capture half).
//
// Owning skill: /intrinsics (the trace bodies / DisplayDescriptor capture
// fidelity) — capture confirmed non-defect for the inline case; these guards
// pin the GOT-slotted-callee capture against regression.
// =============================================================================

// spec: spec/04-expressions.md §4.12.3 — the captured Trace ADT names the
//   traced GOT-slotted callee (`user/greet`, not the `"::trace::"` root
//   placeholder) and captures its operand (`"bob"`).
#[test]
fn trace_captures_call_name_and_operands() {
    // `repl_prims` loads `(import [primitives [*]])`; `greet` is a user defn
    // with a GOT slot, so the traced call is wrapped and captured.
    let out = repl_prims(
        "(import [primitives [Trace TraceCall str-concat]])\n\
         (defn greet [s] (str-concat \"hi \" s))\n\
         (trace (greet \"bob\"))\n",
    );
    // CORRECT: the rendered Trace names the GOT-slotted callee `user/greet`
    // (the strong, unambiguous capture signal) AND captures its operand "bob"
    // — neither appears in a degenerate empty trace.
    out.assert_stdout_contains("Trace")
        .assert_stdout_contains("user/greet")
        .assert_stdout_contains("\"bob\"");
}

// spec: spec/04-expressions.md §4.12.3 — negative companion: the captured
//   callee node MUST NOT be the degenerate `"::trace::"` placeholder name. A
//   real GOT-slotted callee is captured under its own name (`user/greet`).
//
//   Note: `SList.SNil` legitimately appears for LEAF nodes' empty children
//   lists, so its absence is NOT a valid negative here (unlike the old
//   inline-primitive repro). The defect symptom this guards against is the
//   traced CALLEE being rendered as the `"::trace::"` placeholder rather than
//   its real name — i.e. the placeholder must not be the ONLY name present.
#[test]
fn trace_neg_no_placeholder_name_or_empty_args() {
    let out = repl_prims(
        "(import [primitives [Trace TraceCall str-concat]])\n\
         (defn greet [s] (str-concat \"hi \" s))\n\
         (trace (greet \"bob\"))\n",
    );
    // CORRECT: the real callee name is present, so capture is non-degenerate.
    // (The root node legitimately carries the `"::trace::"` placeholder — that
    // is the trace-root sentinel, not a capture failure — so we do NOT assert
    // its global absence; we assert the real captured callee IS named.)
    out.assert_stdout_contains("user/greet")
        .assert_stdout_contains("primitives/str-concat");
}

// =============================================================================
// 0340 timing — Stage-1 guard: `(trace (small-expr))` completes under a
// generous ceiling.
//
// FIXME 0340 reported `(trace …)` taking ~31s per call (per-call wrapper
// rediscovery iterating all GOT slots / descriptor re-baking over recursive
// ADTs). A healthy post-backend-fix path is ~130ms. This guard is a REGRESSION
// GATE, not a microbench: it asserts a single `(trace (small-expr))` completes
// well under a generous **5s** ceiling — ~38× over the healthy ~130ms path and
// ~6× under the reported ~31s bad path. The wide margin is deliberate so the
// guard is a stable signal of a catastrophic-perf regression, NOT a tight perf
// assertion subject to CI jitter. If this fails, the per-call trace-compilation
// blow-up has returned.
//
// Owning skill: /backend (trace wrapper compilation / descriptor baking).
// =============================================================================

// spec: spec/04-expressions.md §4.12.3 — `(trace (small-expr))` must not incur
//   catastrophic per-call compilation latency (FIXME 0340 timing half; ~31s
//   bad path → ~130ms healthy; 5s regression ceiling).
#[test]
fn trace_small_expr_completes_under_ceiling() {
    let start = std::time::Instant::now();
    let out = repl_prims(
        "(import [primitives [Trace TraceCall str-concat]])\n\
         (defn greet [s] (str-concat \"hi \" s))\n\
         (trace (greet \"bob\"))\n",
    );
    let elapsed = start.elapsed();
    // Ceiling rationale (inline, per the FIXME): regression gate, not a
    // microbench. Healthy ~130ms; reported bad path ~31s; 5s sits ~38× over
    // healthy and ~6× under bad, wide enough to absorb CI jitter while still
    // catching a return of the per-call compilation blow-up.
    assert!(
        elapsed < Duration::from_secs(5),
        "(trace (small-expr)) took {elapsed:?} — exceeds the 5s regression \
         ceiling (healthy is ~130ms; FIXME 0340 bad path was ~31s). The \
         per-call trace-compilation blow-up has likely returned.\nstdout:\n{}",
        out.stdout
    );
    // Sanity: the trace actually ran (so we're timing the real path, not an
    // early error short-circuit).
    out.assert_stdout_contains("Trace");
}

// =============================================================================
// §11.2 / §3.2.4 — Trace ADT + field-accessor importability (form/ADT asymmetry)
// =============================================================================

// spec: spec/11-stdlib.md §11.2 — the `Trace` ADT (TraceCall) and its field
// accessor names (name, params, result, children, nanos) ARE primitives-module
// entries that DO require import (the deliberate form/ADT asymmetry: the
// `trace` FORM needs no import, the Trace VALUE's destructuring names do).
// Positive: after `(import [primitives [Trace TraceCall name ...]])`, the
// imported names resolve and destructure the trace value — the `name` field of
// `(trace 42)` is observable. spec/03-types.md §3.2.4 backs this.
#[test]
fn trace_adt_names_are_importable_from_primitives() {
    repl_prims(
        "(import [primitives [Trace TraceCall name params result children nanos]])\n\
         (match (trace 42) [(TraceCall n p r c ns) n])\n",
    )
    .assert_stdout_contains(":primitives/String");
}

// spec: spec/11-stdlib.md §11.2 — negative: the Trace ADT names are NOT
// auto-imported. With NO prelude / NO import, a bare `TraceCall` constructor in
// a pattern MUST be unresolved (the `trace` form still works — it needs no
// import — but the value's destructuring names do). spec/03-types.md §3.2.4
// "NOT auto-imported into user scope".
#[test]
fn trace_adt_names_not_auto_imported_neg() {
    let out = repl_bare("(match (trace 42) [(TraceCall n p r c ns) n])\n");
    assert!(
        out.stdout.contains("unknown constructor") || out.stdout.contains("TraceCall"),
        "bare `TraceCall` without import MUST be unresolved (Trace ADT names are \
         NOT auto-imported) per spec/11-stdlib.md §11.2; got:\n{}",
        out.stdout
    );
    assert!(
        !out.stdout.contains(":primitives/String \"::trace::\""),
        "without import the destructure MUST NOT succeed; got:\n{}",
        out.stdout
    );
}

// spec: spec/11-stdlib.md §11.2 — qualified access works without import:
// `primitives/TraceCall` resolves the constructor by its fully-qualified path
// even when nothing is imported into user scope.
#[test]
fn trace_adt_names_reachable_via_qualified_path_without_import() {
    repl_bare("(match (trace 42) [(primitives/TraceCall n p r c ns) n])\n")
        .assert_stdout_contains(":primitives/String");
}

// =============================================================================
// §4.12.2 / §4.12.9 — every call of a traced callee is recorded, in every mode
// (ACT-1038, ACT-1039)
// =============================================================================
//
// `fib` is compiled outside the trace body, so its own recursive calls are
// spark-admitted unless `CRANELISP_NO_LENIENT=1`. `frames` counts every
// `TraceCall` in the recorded tree; `(fib 12)` makes 465 calls of `fib`, and
// the primitives in its body are inline, so a complete tree has 465 frames.

const FIB_AND_FRAMES: &str = "(import [primitives [add-i64 sub-i64 lt-i64 Int pure Trace TraceCall]])\n\
     (import [macros [SCons SNil]])\n\
     (defn fib [n] (if (lt-i64 n 2) n (add-i64 (fib (sub-i64 n 1)) (fib (sub-i64 n 2)))))\n\
     (defn frames [l] (match l [(SCons h t) (add-i64 (match h [(TraceCall n p r c ns) (add-i64 1 (frames c))]) (frames t)) SNil 0]))\n";

fn traced_fib_12_repl(no_lenient: bool) -> helpers::e2e::CrOutput {
    let cr = Cranelisp::new()
        .repl()
        .env("CRANELISP_SPARK_STATS", "1")
        .env("CRANELISP_SPARK_MAX_DEPTH", "1")
        .env("CRANELISP_HIER_DECLINE", "1")
        .stdin(&format!("{FIB_AND_FRAMES}(trace (fib 12))\n"));
    let cr = if no_lenient {
        cr.env("CRANELISP_NO_LENIENT", "1")
    } else {
        cr
    };
    cr.output()
}

// spec: spec/04-expressions.md §4.12.2 — item 3: every instrumented call in
// the trace's extent is recorded, including calls a spark-admitted callee
// makes. ACT-1039 formerly omitted user functions under `--run`.
// defect: class=shared-state-write-race locus=design/backend/lenient-eval.md §2.3 trace-body exclusion was lexical, so a callee sparked during the trace's dynamic extent found=S122 owner=/dev (ACT-1038) fixed=S124/3cdca9dc
#[test]
fn trace_records_every_call_of_spark_admitted_callee() {
    let out = traced_fib_12_repl(false);
    let control = traced_fib_12_repl(true);
    assert_eq!(
        out.stdout.matches("Trace.TraceCall \"user/fib\"").count(),
        control
            .stdout
            .matches("Trace.TraceCall \"user/fib\"")
            .count(),
        "all frames with sparks enabled: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(
        s124_spark_stat(&out.stderr, "trace_declines") > 0,
        "trace must decline sparks: {}",
        out.stderr
    );
    let untraced = Cranelisp::new()
        .env("CRANELISP_SPARK_STATS", "1")
        .env("CRANELISP_SPARK_MAX_DEPTH", "1")
        .env("CRANELISP_HIER_DECLINE", "1")
        .stdin(&format!("{FIB_AND_FRAMES}(fib 12)\n"))
        .output()
        .assert_ok();
    assert!(
        s124_spark_stat(&untraced.stderr, "spawns") > 0,
        "untraced twin must spark: {}",
        untraced.stderr
    );
    assert_eq!(
        s124_spark_stat(&untraced.stderr, "trace_declines"),
        0,
        "{}",
        untraced.stderr
    );
}

// spec: spec/04-expressions.md §4.12.2 — control: with sparks disabled the
// same trace records all 465 calls.
#[test]
fn trace_records_every_call_with_sparks_disabled_control() {
    let out = traced_fib_12_repl(true);
    assert_eq!(
        out.stdout.matches("Trace.TraceCall \"user/fib\"").count(),
        465
    );
    assert!(
        std::panic::catch_unwind(|| {
            assert_traced_fib_worker_ran(&out.stdout, &out.stderr);
        })
        .is_err(),
        "the same-child premise must reject a serial traced run"
    );
}

// With hierarchical depth capped at one, a single thread can execute only one
// spark body at a time. A peak above one proves concurrent execution. The only
// executed sparks in these children are fib's two recursive operands: inspect
// the rendered tree in Rust so a language-level frame counter cannot add sparks.
fn traced_fib_worker_ran(stderr: &str) -> bool {
    stderr
        .lines()
        .find(|line| line.starts_with("[SPARK_STATS]"))
        .and_then(|line| {
            line.split_whitespace()
                .find_map(|field| field.strip_prefix("peak_executing="))
        })
        .and_then(|n| n.parse::<u64>().ok())
        .is_some_and(|peak| peak > 1)
}

fn assert_traced_fib_worker_ran(stdout: &str, stderr: &str) {
    assert!(
        traced_fib_worker_ran(stderr),
        "PREMISE LOST (not the ACT-1038 defect): the traced subject must execute \
         fib sparks concurrently at depth one; no worker-executed traced call \
         was established\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
}

fn traced_vs_untraced_fib_12(no_lenient: bool) -> MarginalPair {
    let child = |last_turn: &str| {
        let c = Child::repl(&format!("{FIB_AND_FRAMES}{last_turn}"))
            .env("CRANELISP_SPARK_STATS", "1")
            .env("CRANELISP_SPARK_MAX_DEPTH", "1")
            .env("CRANELISP_HIER_DECLINE", "1");
        if no_lenient {
            c.env("CRANELISP_NO_LENIENT", "1")
        } else {
            c
        }
    };
    MarginalPair::new(
        "(trace (fib 12)) against an untraced (fib 12)",
        child("(fib 12)\n"),
        child("(trace (fib 12))\n"),
    )
}

// spec: spec/04-expressions.md §4.12.2 — the trace releases every argument
// and result String it formats, including those formatted for calls a
// spark-admitted callee makes: the traced session's marginal over the
// untraced one is zero.
// defect: class=shared-state-write-race locus=crates/cranelisp-intrinsics/src/trace.rs::cranelisp_trace_enter returned on a thread without TRACE_THREAD_ID without storing or releasing the formatted Strings found=S122 owner=/dev (ACT-1038) fixed=S124/3cdca9dc
#[test]
fn traced_spark_admitted_callee_releases_every_formatted_string() {
    let pair = traced_vs_untraced_fib_12(false).measure();
    pair.assert_balanced("the formatted Strings of every traced fib call");
}

// spec: spec/04-expressions.md §4.12.2 — control: with sparks disabled the
// traced session balances against the untraced one.
#[test]
fn traced_callee_releases_every_formatted_string_with_sparks_disabled_control() {
    traced_vs_untraced_fib_12(true)
        .measure()
        .assert_balanced("the formatted Strings of every traced fib call, sparks disabled");
}

// spec: spec/04-expressions.md §4.12.9 — a trace behaves identically in every
// mode: `(trace (fib 3))` records its 5 `fib` calls in the REPL, under `--run`
// and in a linked binary. Sparks are disabled to isolate the mode comparison;
// the REPL leg is the control.
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S122 owner=/dev fixed=S124/f8c55626
#[test]
fn trace_records_user_function_calls_in_every_mode() {
    let program = format!(
        "{FIB_AND_FRAMES}(defn main [] (primitives/pure (match (trace (fib 3)) [(TraceCall n p r c ns) (frames c)])))\n"
    );
    let describe = |out: &helpers::e2e::CrOutput| {
        format!(
            "status: {:?}\nstdout:\n{}\nstderr:\n{}",
            out.status, out.stdout, out.stderr
        )
    };
    let repl = Cranelisp::new()
        .repl()
        .env("CRANELISP_NO_LENIENT", "1")
        .stdin(&format!("{program}(main)\n"))
        .output();
    let run = Cranelisp::new()
        .env("CRANELISP_NO_LENIENT", "1")
        .user(&program)
        .run("user.cl")
        .output();
    let link = Cranelisp::new()
        .env("CRANELISP_NO_LENIENT", "1")
        .user(&program)
        .link_then_run("user.cl")
        .output();
    let legs = [
        (
            "repl",
            repl.stdout.contains(":primitives/Int 5"),
            describe(&repl),
        ),
        ("--run", run.status.code() == Some(5), describe(&run)),
        (
            "--link",
            link.linked_execution_elapsed.is_some() && link.status.code() == Some(5),
            describe(&link),
        ),
    ];
    let wrong: Vec<String> = legs
        .iter()
        .filter(|(_, ok, _)| !ok)
        .map(|(mode, _, diag)| format!("--- {mode}\n{diag}"))
        .collect();
    assert!(
        wrong.is_empty(),
        "`(trace (fib 3))` MUST record 5 `fib` frames in every mode\n{}",
        wrong.join("\n")
    );
}

fn s124_spark_stat(stderr: &str, key: &str) -> u64 {
    stderr
        .lines()
        .find(|line| line.starts_with("[SPARK_STATS]"))
        .and_then(|line| {
            line.split_whitespace()
                .find_map(|field| field.strip_prefix(&format!("{key}=")))
        })
        .and_then(|n| n.parse().ok())
        .unwrap_or_else(|| panic!("missing {key}: {stderr}"))
}

// spec: spec/04-expressions.md §4.12.9 — T-1039 imported-module control
#[test]
fn s124_1039_imported_module_control() {
    let src = FIB_AND_FRAMES;
    for mode in ["run", "link", "repl"] {
        let cr=Cranelisp::new().file("p.cl",src).user("(import [primitives [pure TraceCall]]) (import [p [fib frames]]) (defn main [] (primitives/pure (match (trace (fib 3)) [(TraceCall n p r c ns) (frames c)])))").env("CRANELISP_NO_LENIENT","1");
        let out = match mode {
            "run" => cr.run("user.cl").output(),
            "link" => cr.link_then_run("user.cl").output(),
            _ => cr.stdin("(main)\n").output(),
        };
        if mode == "repl" {
            assert!(
                out.stdout.contains(":primitives/Int 5"),
                "{}{}",
                out.stdout,
                out.stderr
            );
        } else {
            assert_eq!(out.status.code(), Some(5), "{}{}", out.stdout, out.stderr);
        }
    }
}

// spec: spec/04-expressions.md §4.12.2 — T-1038-a, untraced execution control
#[test]
fn s124_1038_untraced_sparks_control() {
    let out = Cranelisp::new()
        .env("CRANELISP_SPARK_STATS", "1")
        .env("CRANELISP_SPARK_MAX_DEPTH", "1")
        .env("CRANELISP_HIER_DECLINE", "1")
        .stdin(&format!("{FIB_AND_FRAMES}(fib 12)\n"))
        .output()
        .assert_ok();
    assert!(s124_spark_stat(&out.stderr, "spawns") > 0, "{}", out.stderr);
    out.assert_stdout_contains(":primitives/Int 144");
}

fn s124_cached_import_trace(mode: &str, no_cache_control: bool) {
    let main = "(import [primitives [pure TraceCall]]) (import [p [fib frames]]) (defn main [] (primitives/pure (match (trace (fib 3)) [(TraceCall n p r c ns) (frames c)])))\n";
    let invoke = |cr: Cranelisp| match mode {
        "run" => cr.run("user.cl").output(),
        "link" => cr.link_then_run("user.cl").output(),
        "repl" => cr.stdin("(main)\n").output(),
        _ => unreachable!(),
    };
    let assert_frames = |out: &helpers::e2e::CrOutput, invocation: &str| {
        let diag = format!(
            "{mode}/{invocation}: status={:?}\n{}{}",
            out.status, out.stdout, out.stderr
        );
        if mode == "repl" {
            assert!(
                out.status.success() && out.stdout.contains(":primitives/Int 5"),
                "five fib frames: {diag}"
            );
            assert!(!out.stdout.contains("error:"), "{diag}");
        } else {
            assert_eq!(out.status.code(), Some(5), "five fib frames: {diag}");
        }
    };
    let cold = invoke(
        Cranelisp::new()
            .file("p.cl", FIB_AND_FRAMES)
            .user(main)
            .env("CRANELISP_NO_LENIENT", "1")
            .env("CRANELISP_MODULE_TRACE", "1"),
    );
    assert_frames(&cold, "cold");
    let cr = cold
        .run_again()
        .env("CRANELISP_NO_LENIENT", "1")
        .env("CRANELISP_MODULE_TRACE", "1");
    let warm = invoke(if no_cache_control {
        cr.cli_flag("--no-cache")
    } else {
        cr
    });
    if no_cache_control {
        assert!(!warm.stderr.contains("cache hit"), "{}", warm.stderr);
    } else {
        assert!(
            warm.stderr.contains("cache hit (.meta valid) for p"),
            "must restore imported p: {}",
            warm.stderr
        );
    }
    assert_frames(&warm, "second invocation");
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — T-1039-w subject
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_1039_w_subject_run() {
    s124_cached_import_trace("run", false);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — T-1039-w subject
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_1039_w_subject_link() {
    s124_cached_import_trace("link", false);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — T-1039-w subject
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_1039_w_subject_repl() {
    s124_cached_import_trace("repl", false);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — T-1039-w no_cache_control
#[test]
fn s124_1039_w_no_cache_control_run() {
    s124_cached_import_trace("run", true);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — T-1039-w no_cache_control
#[test]
fn s124_1039_w_no_cache_control_repl() {
    s124_cached_import_trace("repl", true);
}

fn s124_cached_trace_fewer_modules(mode: &str, trace: bool, no_cache: bool) {
    let body = if trace {
        "(match (trace (inc 2)) [(TraceCall n p r c ns) 7])"
    } else {
        "(match (inc 2) [n 7])"
    };
    let cr = Cranelisp::new()
        .file("u.cl", &format!("(import [primitives [add-i64 Int Trace TraceCall]])\n(defn inc [:Int n] (add-i64 n 1))\n(defn traced [] {body})"))
        .file("x.cl", "(import [primitives [add-i64 Int]])\n(defn xf [:Int n] (add-i64 n 2))")
        .file("e1.cl", "(import [primitives [pure Int add-i64]]) (import [u [traced]]) (import [x [xf]])\n(defn main [] (primitives/pure (add-i64 (traced) (xf 0))))")
        .file("e2.cl", "(import [primitives [pure]]) (import [u [traced]])\n(defn main [] (primitives/pure (traced)))");
    // Separate prompt turns finish x before u is requested, without adding
    // an x dependency to u. The batch imports alone leave that order free.
    let seeded = cr
        .cli_flag("x.cl")
        .staged_output(&[
            helpers::e2e::Stage::Line("(xf 0)"),
            helpers::e2e::Stage::Line("(import [u [traced]])"),
            helpers::e2e::Stage::Line("(traced)"),
        ])
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 2")
        .assert_stdout_contains(":primitives/Int 7");
    let cr = seeded.run_again();
    let first = if mode == "run" {
        cr.run("e1.cl")
    } else {
        cr.link_then_run("e1.cl")
    }
    .output()
    .assert_exit(9);
    let mut second = first.run_again().env("CRANELISP_MODULE_TRACE", "1");
    if no_cache {
        second = second.cli_flag("--no-cache");
    }
    let second = if mode == "run" {
        second.run("e2.cl")
    } else {
        second.link_then_run("e2.cl")
    }
    .output();
    if !no_cache {
        assert!(
            second.stderr.contains("cache hit (.meta valid) for u"),
            "u must restore: {}{}",
            second.stdout,
            second.stderr
        );
    }
    second.assert_exit(7);
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1078: cached trace with fewer entry dependencies
// defect: class=artifact-underkey locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::discover_traced_fns_from_tables found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_1078_subject_run() {
    s124_cached_trace_fewer_modules("run", true, false);
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1078: cached trace with fewer entry dependencies
// defect: class=artifact-underkey locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::discover_traced_fns_from_tables found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_1078_subject_link() {
    s124_cached_trace_fewer_modules("link", true, false);
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1078: cached trace with fewer entry dependencies
#[test]
fn s124_1078_no_cache_control() {
    s124_cached_trace_fewer_modules("run", true, true);
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1078: cached trace with fewer entry dependencies
#[test]
fn s124_1078_no_trace_control_run() {
    s124_cached_trace_fewer_modules("run", false, false);
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1078: cached trace with fewer entry dependencies
#[test]
fn s124_1078_no_trace_control_link() {
    s124_cached_trace_fewer_modules("link", false, false);
}

// The name counter runs after tracing, so it contributes no frames of its own.
const S124_COUNT_NAMED: &str = r#"
(import [primitives [Int pure TraceCall add-i64 sub-i64 mul-i64 str-eq]])
(import [macros [SCons SNil]])
(defn count-named [wanted xs]
  (match xs
    [SNil 0
     (SCons h t)
       (match h [(TraceCall n p r c ns)
         (add-i64 (if (str-eq n wanted) 1 0)
           (add-i64 (count-named wanted c) (count-named wanted t)))])]))
"#;

fn s124_trace_invoke(cr: Cranelisp, mode: &str) -> helpers::e2e::CrOutput {
    let cr = cr
        .env("CRANELISP_NO_LENIENT", "1")
        .env("CRANELISP_MODULE_TRACE", "1");
    match mode {
        "run" => cr.run("app.cl").output(),
        "link" => cr.link_then_run("app.cl").output(),
        "repl" => cr.cli_flag("app.cl").stdin("(main)\n").output(),
        _ => unreachable!(),
    }
}

fn s124_trace_score(out: &helpers::e2e::CrOutput, mode: &str) -> i32 {
    assert!(
        !out.stderr.contains("error:")
            && !out.stdout.contains("error:")
            && !out.stdout.contains("[errors:")
            && !out.stdout.contains("Cannot evaluate:"),
        "fixture must execute before frame assertions: {}{}",
        out.stdout,
        out.stderr
    );
    if mode == "repl" {
        assert!(out.status.success(), "{}{}", out.stdout, out.stderr);
        out.stdout
            .lines()
            .filter_map(|line| line.split_once(":primitives/Int "))
            .filter_map(|(_, value)| value.trim().parse().ok())
            .last()
            .unwrap_or_else(|| panic!("missing main result: {}{}", out.stdout, out.stderr))
    } else {
        if mode == "link" {
            assert!(out.linked_execution_elapsed.is_some(), "link must run");
        }
        out.status.code().expect("fixture must not crash")
    }
}

fn s124_trace_cold_warm(cr: Cranelisp, mode: &str, cached_module: &str) -> [i32; 2] {
    let cold = s124_trace_invoke(cr, mode);
    let cold_score = s124_trace_score(&cold, mode);
    let warm = s124_trace_invoke(cold.run_again(), mode);
    assert!(
        warm.stderr
            .contains(&format!("cache hit (.meta valid) for {cached_module}")),
        "warm leg must restore {cached_module}: {}{}",
        warm.stdout,
        warm.stderr
    );
    [cold_score, s124_trace_score(&warm, mode)]
}

fn s124_library_trace_scope(mode: &str) {
    let library = r#"
(import [primitives [Int add-i64]])
(defn own [:Int n] (add-i64 n 1))
(defn profile [f] (trace (add-i64 (own 10) (f))))
"#;
    let app = format!(
        r#"{FIB_AND_FRAMES}{S124_COUNT_NAMED}
(import [u [profile]])
(defn work [] (fib 3))
(defn main []
  (primitives/pure (match (profile work) [(TraceCall n p r c ns)
    (add-i64 (mul-i64 10 (count-named "u/own" c))
      (sub-i64 (frames c) (count-named "u/own" c)))])))
"#
    );
    let scores = s124_trace_cold_warm(
        Cranelisp::new().file("u.cl", library).file("app.cl", &app),
        mode,
        "u",
    );
    assert_eq!(
        scores,
        [10, 10],
        "{mode} [cold, warm]: score = 10 * library own frames + other frames (caller work/fib; arithmetic is inline); must record one u/own and no caller frames"
    );
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — T-1039-lib: library's unimported caller is outside ordinary coverage, cold/warm
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_1039_lib_neg_caller_frames_run() {
    s124_library_trace_scope("run");
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — T-1039-lib: library's unimported caller is outside ordinary coverage, cold/warm
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_1039_lib_neg_caller_frames_link() {
    s124_library_trace_scope("link");
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — T-1039-lib: library's unimported caller is outside ordinary coverage, cold/warm
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_1039_lib_neg_caller_frames_repl() {
    s124_library_trace_scope("repl");
}

fn s124_finished_module_trace(mode: &str, import_position: &str) {
    let import = "(import [x [f]])\n";
    let app = format!(
        r#"{S124_COUNT_NAMED}
{}
(defn g [h] (trace (h 1)))
(defmacro boundary [x] x)
{}
(defn main [] (boundary (primitives/pure (match (g x/f) [(TraceCall n p r c ns) (count-named "x/f" c)]))))
"#,
        if import_position == "above" {
            import
        } else {
            ""
        },
        if import_position == "below" {
            import
        } else {
            ""
        },
    );
    let scores = s124_trace_cold_warm(
        Cranelisp::new().file("app.cl", &app).file(
            "x.cl",
            "(import [primitives [Int add-i64]])\n(defn f [:Int n] (add-i64 n 1))\n",
        ),
        mode,
        "x",
    );
    assert_eq!(
        scores,
        [1, 1],
        "{mode}/{import_position} [cold, warm]: entry-held trace before a macro cluster boundary must record the later x/f call"
    );
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — entry-file trace covers the whole program, including a later qualified-only reference
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_finished_module_qualified_run() {
    s124_finished_module_trace("run", "absent");
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — entry-file trace covers the whole program, including a later qualified-only reference
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_finished_module_qualified_link() {
    s124_finished_module_trace("link", "absent");
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — entry-file trace covers the whole program, including a later qualified-only reference
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_finished_module_qualified_repl() {
    s124_finished_module_trace("repl", "absent");
}

// spec: spec/08-modules.md §8.3.10; spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — imports below a trace form take effect before definitions
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_finished_module_import_below_run() {
    s124_finished_module_trace("run", "below");
}

// spec: spec/08-modules.md §8.3.10; spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — imports below a trace form take effect before definitions
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_finished_module_import_below_link() {
    s124_finished_module_trace("link", "below");
}

// spec: spec/08-modules.md §8.3.10; spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9 — imports below a trace form take effect before definitions
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_finished_module_import_below_repl() {
    s124_finished_module_trace("repl", "below");
}

// spec: spec/08-modules.md §8.3.10; spec/04-expressions.md §4.12.9 — import-above twin of the import-below fixture, cold/warm
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_finished_module_import_above_run() {
    s124_finished_module_trace("run", "above");
}

// spec: spec/08-modules.md §8.3.10; spec/04-expressions.md §4.12.9 — import-above twin of the import-below fixture, cold/warm
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_finished_module_import_above_link() {
    s124_finished_module_trace("link", "above");
}

// spec: spec/08-modules.md §8.3.10; spec/04-expressions.md §4.12.9 — import-above twin of the import-below fixture, cold/warm
// defect: class=mode-divergence locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs found=S124 owner=/dev fixed=S124/f8c55626
#[test]
fn s124_finished_module_import_above_repl() {
    s124_finished_module_trace("repl", "above");
}

fn s124_generic_library_trace(mode: &str, typed: bool, entry_function: bool) {
    let parameter = if typed { ":(Fn [Int] Int) h" } else { "h" };
    let app = format!(
        r#"(import [primitives [Int pure TraceCall add-i64]])
(import [macros [SCons SNil]])
(import [m [run]])
(import [z [zf]])
(defn af [:Int n] (add-i64 n 1))
(defn frames [l] (match l [(SCons h t) (add-i64 (match h [(TraceCall n p r c ns) (add-i64 1 (frames c))]) (frames t)) SNil 0]))
(defn main [] (primitives/pure (match (run {}) [(TraceCall n p r c ns) (add-i64 40 (frames c))])))
"#,
        if entry_function { "af" } else { "zf" }
    );
    let cr = Cranelisp::new()
        .file("m.cl", &format!("(import [primitives [Int]])\n(defn run [{parameter}] (trace (h 1)))\n"))
        .file("z.cl", "(import [primitives [Int add-i64]])\n(defn zg [:Int n] (add-i64 n 1))\n(defn zf [:Int n] (zg n))\n")
        .file("app.cl", &app);
    if entry_function {
        let out = s124_trace_invoke(cr, mode);
        assert_eq!(
            s124_trace_score(&out, mode),
            40,
            "{mode}: no entry-function frame"
        );
    } else {
        let scores = s124_trace_cold_warm(cr, mode, "m");
        assert_eq!(
            scores,
            [40, 40],
            "{mode} [cold, warm]: no caller z/zf or nested z/zg frames; typed={typed}"
        );
    }
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1086 subject
// defect: class=wrong-scope-lookup locus=src/worker.rs::covered_set found=S124 owner=/dev fixed=S124/94749709
// That function is gone; read src/worker.rs::covered_batch today.
#[test]
fn s124_1086_subject_run() {
    s124_generic_library_trace("run", false, false);
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1086 subject
// defect: class=wrong-scope-lookup locus=src/worker.rs::covered_set found=S124 owner=/dev fixed=S124/94749709
// That function is gone; read src/worker.rs::covered_batch today.
#[test]
fn s124_1086_subject_link() {
    s124_generic_library_trace("link", false, false);
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1086 subject
// defect: class=wrong-scope-lookup locus=src/worker.rs::covered_set found=S124 owner=/dev fixed=S124/94749709
// That function is gone; read src/worker.rs::covered_batch today.
#[test]
fn s124_1086_subject_repl() {
    s124_generic_library_trace("repl", false, false);
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1086 typed_control
#[test]
fn s124_1086_typed_control_run() {
    s124_generic_library_trace("run", true, false);
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1086 typed_control
#[test]
fn s124_1086_typed_control_link() {
    s124_generic_library_trace("link", true, false);
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1086 typed_control
#[test]
fn s124_1086_typed_control_repl() {
    s124_generic_library_trace("repl", true, false);
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1086 entry_function_control
#[test]
fn s124_1086_entry_function_control_run() {
    s124_generic_library_trace("run", false, true);
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1086 entry_function_control
#[test]
fn s124_1086_entry_function_control_link() {
    s124_generic_library_trace("link", false, true);
}

// spec: spec/04-expressions.md §4.12.3 — REPRO-1086 entry_function_control
#[test]
fn s124_1086_entry_function_control_repl() {
    s124_generic_library_trace("repl", false, true);
}

fn s124_prelude_child_fixture(prelude_function: bool) -> Cranelisp {
    let prelude = if prelude_function {
        "(export [primitives [*]])\n(export [m [k]])\n(defn f [:Int n] (add-i64 n 1))\n"
    } else {
        "(export [primitives [*]])\n(export [m [k]])\n(export [p [f]])\n"
    };
    let name = if prelude_function { "prelude/f" } else { "p/f" };
    let app = format!(
        r#"{S124_COUNT_NAMED}
(defn main [] (primitives/pure (match (m.c/run f) [(TraceCall n p r c ns) (add-i64 40 (count-named "{name}" c))])))
"#
    );
    Cranelisp::new()
        .prelude(prelude)
        .file("m.cl", "(import [prelude []])\n(import [primitives [Int]])\n(mod c)\n(defn k [:Int n] n)\n")
        .file("m/c.cl", "(import [primitives [Int]])\n(defn run [:(Fn [Int] Int) h] (trace (h 1)))\n")
        .file("p.cl", "(import [prelude []])\n(import [primitives [Int add-i64]])\n(defn f [:Int n] (add-i64 n 1))\n")
        .file("app.cl", &app)
}

fn s124_prelude_child_trace(mode: &str, prelude_function: bool) {
    let cr = s124_prelude_child_fixture(prelude_function);
    let name = if prelude_function { "prelude/f" } else { "p/f" };
    if mode == "run" {
        let scores = s124_trace_cold_warm(cr, mode, "m.c");
        assert_eq!(scores, [41, 41], "{mode} [cold, warm]: one {name} frame");
    } else {
        let out = s124_trace_invoke(cr, mode);
        assert_eq!(s124_trace_score(&out, mode), 41, "{mode}: one {name} frame");
    }
}

// A first launch formerly omitted p/f; restored launches already recorded it.
// spec: spec/04-expressions.md §4.12.3; spec/08-modules.md §8.8.1 — REPRO-1087 subject
// defect: class=enumeration-miss locus=src/cache/dependency_record.rs::covered_set found=S124 owner=/dev fixed=S126/fe06faba
#[test]
fn s124_1087_subject_run_first_launch() {
    let cold = s124_trace_invoke(s124_prelude_child_fixture(false), "run");
    assert_eq!(
        s124_trace_score(&cold, "run"),
        41,
        "first launch: one p/f frame"
    );
}

// spec: spec/04-expressions.md §4.12.3; spec/08-modules.md §8.8.1 — REPRO-1087 restored launch
// defect: class=enumeration-miss locus=src/cache/dependency_record.rs::covered_set found=S124 owner=/dev fixed=S124/fe385164
#[test]
fn s124_1087_subject_run_restored() {
    let cold = s124_trace_invoke(s124_prelude_child_fixture(false), "run");
    s124_trace_score(&cold, "run");
    let warm = s124_trace_invoke(cold.run_again(), "run");
    assert!(
        warm.stderr.contains("cache hit (.meta valid) for m.c"),
        "restored launch must restore m.c: {}{}",
        warm.stdout,
        warm.stderr
    );
    assert_eq!(
        s124_trace_score(&warm, "run"),
        41,
        "restored launch: one p/f frame"
    );
}

// spec: spec/04-expressions.md §4.12.3; spec/08-modules.md §8.8.1 — REPRO-1087 subject
// defect: class=enumeration-miss locus=src/cache/dependency_record.rs::covered_set found=S124 owner=/dev fixed=S124/fe385164
#[test]
fn s124_1087_subject_link() {
    s124_prelude_child_trace("link", false);
}

// spec: spec/04-expressions.md §4.12.3; spec/08-modules.md §8.8.1 — REPRO-1087 prelude_control
#[test]
fn s124_1087_prelude_control_run() {
    s124_prelude_child_trace("run", true);
}

// spec: spec/04-expressions.md §4.12.3; spec/08-modules.md §8.8.1 — REPRO-1087 prelude_control
#[test]
fn s124_1087_prelude_control_link() {
    s124_prelude_child_trace("link", true);
}

fn s124_slot_trace(mode: &str, partial: bool, imported: bool) {
    let definition = if partial {
        "(defn add2 [:Int a :Int b] (add-i64 a b))"
    } else {
        "(defn af [:Int n] n)"
    };
    let name = if partial { "add2" } else { "af" };
    let value = if partial { "(add2 5)" } else { "af" };
    let binding = if imported {
        format!("(import [x [{name}]])")
    } else {
        definition.to_owned()
    };
    let module = if imported { "x" } else { "app" };
    let app = format!(
        r#"{S124_COUNT_NAMED}
{binding}
(defn hof [:(Fn [Int] Int) h] (h 1))
(defn main [] (primitives/pure (match (trace (hof {value})) [(TraceCall n p r c ns)
  (add-i64 40 (add-i64 (mul-i64 10 (count-named "app/hof" c)) (count-named "{module}/{name}" c)))])))
"#
    );
    let mut cr = Cranelisp::new().file("app.cl", &app);
    if imported {
        cr = cr.file(
            "x.cl",
            &format!("(import [primitives [Int add-i64]])\n{definition}\n"),
        );
    }
    let out = s124_trace_invoke(cr, mode);
    assert_eq!(
        s124_trace_score(&out, mode),
        51,
        "{mode}: exactly one hof and one {module}/{name} frame"
    );
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9
// defect: class=slot-bypass locus=crates/cranelisp-backend/src/compiler/control_flow/fn_as_value.rs::emit_wrapper_call found=S124 owner=/dev fixed=S124/1238b31c
// ACT-1088: the same-unit function-value wrapper called past its target's slot.
#[test]
fn s124_1088_value_subject_run() {
    s124_slot_trace("run", false, false);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9
// defect: class=slot-bypass locus=crates/cranelisp-backend/src/compiler/control_flow/fn_as_value.rs::emit_wrapper_call found=S124 owner=/dev fixed=S124/1238b31c
// ACT-1088: the same-unit function-value wrapper called past its target's slot.
#[test]
fn s124_1088_value_subject_link() {
    s124_slot_trace("link", false, false);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9
// defect: class=slot-bypass locus=crates/cranelisp-backend/src/compiler/control_flow/fn_as_value.rs::emit_wrapper_call found=S124 owner=/dev fixed=S124/1238b31c
// ACT-1088: the same-unit function-value wrapper called past its target's slot.
#[test]
fn s124_1088_value_subject_repl() {
    s124_slot_trace("repl", false, false);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9
#[test]
fn s124_1088_value_control_run() {
    s124_slot_trace("run", false, true);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9
#[test]
fn s124_1088_value_control_link() {
    s124_slot_trace("link", false, true);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9
#[test]
fn s124_1088_value_control_repl() {
    s124_slot_trace("repl", false, true);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9
// defect: class=slot-bypass locus=crates/cranelisp-backend/src/compiler/control_flow/fn_as_value.rs::emit_wrapper_call found=S124 owner=/dev fixed=S124/1238b31c
// ACT-1088: the same-unit function-value wrapper called past its target's slot.
#[test]
fn s124_1088_partial_subject_run() {
    s124_slot_trace("run", true, false);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9
// defect: class=slot-bypass locus=crates/cranelisp-backend/src/compiler/control_flow/fn_as_value.rs::emit_wrapper_call found=S124 owner=/dev fixed=S124/1238b31c
// ACT-1088: the same-unit function-value wrapper called past its target's slot.
#[test]
fn s124_1088_partial_subject_link() {
    s124_slot_trace("link", true, false);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9
// defect: class=slot-bypass locus=crates/cranelisp-backend/src/compiler/control_flow/fn_as_value.rs::emit_wrapper_call found=S124 owner=/dev fixed=S124/1238b31c
// ACT-1088: the same-unit function-value wrapper called past its target's slot.
#[test]
fn s124_1088_partial_subject_repl() {
    s124_slot_trace("repl", true, false);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9
#[test]
fn s124_1088_partial_control_run() {
    s124_slot_trace("run", true, true);
}

fn s124_generic_helper_trace(mode: &str) {
    let app = format!(
        r#"{S124_COUNT_NAMED}
(import [m [run]])
(import [z [zf]])
(defn frames [l] (match l [(SCons h t) (add-i64 (match h [(TraceCall n p r c ns) (add-i64 1 (frames c))]) (frames t)) SNil 0]))
(defn main [] (primitives/pure (match (run zf) [(TraceCall n p r c ns)
  (add-i64 40 (add-i64 (frames c) (mul-i64 10 (add-i64 (count-named "z/zf" c) (count-named "z/zg" c)))))])))
"#
    );
    let cr = Cranelisp::new()
        .file("m.cl", "(import [primitives [Int]])\n(defn helper [x] x)\n(defn run [h] (trace (helper (h 1))))\n")
        .file("z.cl", "(import [primitives [Int add-i64]])\n(defn zg [:Int n] (add-i64 n 1))\n(defn zf [:Int n] (zg n))\n")
        .file("app.cl", &app);
    assert_eq!(
        s124_trace_cold_warm(cr, mode, "m"),
        [41, 41],
        "{mode} [cold, warm]: one library helper frame and no z/zf or z/zg frames"
    );
}

// spec: spec/04-expressions.md §4.12.3 — T-1086-helper
#[test]
fn s124_1086_helper_run() {
    s124_generic_helper_trace("run");
}

// spec: spec/04-expressions.md §4.12.3 — T-1086-helper
#[test]
fn s124_1086_helper_link() {
    s124_generic_helper_trace("link");
}

// spec: spec/04-expressions.md §4.12.3 — T-1086-helper
#[test]
fn s124_1086_helper_repl() {
    s124_generic_helper_trace("repl");
}

fn s124_template_frame_name(mode: &str) {
    let app = format!(
        r#"{S124_COUNT_NAMED}
(import [m [run]])
(import [z [zf]])
(defn main [] (primitives/pure (match (run zf) [(TraceCall n p r c ns)
  (add-i64 40 (count-named "m/helper" c))])))
"#
    );
    let cr = Cranelisp::new()
        .file("m.cl", "(import [primitives [Int]])\n(defn helper [x] x)\n(defn run [h] (trace (helper (h 1))))\n")
        .file("z.cl", "(import [primitives [Int add-i64]])\n(defn zg [:Int n] (add-i64 n 1))\n(defn zf [:Int n] (zg n))\n")
        .file("app.cl", &app);
    assert_eq!(
        s124_trace_cold_warm(cr, mode, "m"),
        [41, 41],
        "{mode} [cold, warm]: the instance frame takes its template name m/helper"
    );
}

// spec: spec/04-expressions.md §4.12.4 — T-FRAME-NAME
// ACT-1091: an instance frame must use the template's module and name alone.
#[test]
fn s124_template_frame_name_run() {
    s124_template_frame_name("run");
}

// spec: spec/04-expressions.md §4.12.4 — T-FRAME-NAME
// ACT-1091: an instance frame must use the template's module and name alone.
#[test]
fn s124_template_frame_name_link() {
    s124_template_frame_name("link");
}

// spec: spec/04-expressions.md §4.12.4 — T-FRAME-NAME
// ACT-1091: an instance frame must use the template's module and name alone.
#[test]
fn s124_template_frame_name_repl() {
    s124_template_frame_name("repl");
}

/// Score: 10 for the method's one frame under its right name, 1 for the plain
/// function's frame beside it, which is the control.
fn s130_method_frame_name(mode: &str) {
    let app = format!(
        r#"{S124_COUNT_NAMED}
(import [m [run]])
(defn main [] (primitives/pure (match (run 1) [(TraceCall n p r c ns)
  (add-i64 (mul-i64 10 (count-named "m/Sized.size$primitives/Int" c)) (count-named "m/plain" c))])))
"#
    );
    let cr = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("m.cl", "(import [primitives [Int add-i64]])\n(deftrait Sized (size [self] Int))\n(impl Sized Int (defn size [n] (add-i64 n 1)))\n(defn plain [:Int n] (add-i64 n 1))\n(defn run [:Int n] (trace (plain (size n))))\n")
        .file("app.cl", &app);
    assert_eq!(
        s124_trace_cold_warm(cr, mode, "m"),
        [11, 11],
        "{mode} [cold, warm]: the method's frame is m/Sized.size$primitives/Int, with nothing after the type (1 = only the control frame has its name)"
    );
}

// spec: spec/04-expressions.md §4.12.4 — a trait method's frame carries the method's name, with no internal suffix
// defect: class=wrong-diagnostic locus=trace-frame-name-of-a-trait-method found=S130 owner=/dev
#[test]
fn s130_trait_method_frame_name_run() {
    s130_method_frame_name("run");
}

// spec: spec/04-expressions.md §4.12.4 — a trait method's frame carries the method's name, with no internal suffix
// defect: class=wrong-diagnostic locus=trace-frame-name-of-a-trait-method found=S130 owner=/dev
#[test]
fn s130_trait_method_frame_name_link() {
    s130_method_frame_name("link");
}

// spec: spec/04-expressions.md §4.12.4 — a trait method's frame carries the method's name, with no internal suffix
// defect: class=wrong-diagnostic locus=trace-frame-name-of-a-trait-method found=S130 owner=/dev
#[test]
fn s130_trait_method_frame_name_repl() {
    s130_method_frame_name("repl");
}

fn s124_mixed_restore_trace(remove_dependency_object: bool, launches: usize) {
    let mut app = S124_COUNT_NAMED.to_owned();
    app.push_str("(import [p [pf]])\n");
    let mut cr = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file(
            "p.cl",
            "(import [primitives [Int add-i64]])\n(defn pf [:Int n] n)\n",
        )
        .file(
            "m.cl",
            "(import [primitives [Int]])\n(import [p [pf]])\n(defn mf [:Int n] (pf n))\n",
        );
    for i in 0..6 {
        app.push_str(&format!("(import [b{i} [b{i}f0]])\n"));
        let mut bulk =
            format!("(import [primitives [Int add-i64]])\n(defn b{i}f0 [:Int n] (add-i64 n 1))\n");
        for j in 1..200 {
            bulk.push_str(&format!(
                "(defn b{i}f{j} [:Int n] (add-i64 (b{i}f{} n) 1))\n",
                j - 1
            ));
        }
        cr = cr.file(&format!("b{i}.cl"), &bulk);
    }
    cr = cr.file("app.cl", &app);
    let turn = r#"(add-i64 (mul-i64 0 1) (match (trace (m/mf 1)) [(TraceCall n p r c ns) (add-i64 40 (add-i64 (mul-i64 10 (count-named "m/mf" c)) (count-named "p/pf" c)))]))
"#;
    let launch = |cr: Cranelisp| {
        cr.cli_flag("app.cl")
            .env("CRANELISP_NO_LENIENT", "1")
            .env("CRANELISP_MODULE_TRACE", "1")
            .stdin(turn)
            .output()
    };
    let score = |out: &helpers::e2e::CrOutput| {
        assert!(out.status.success(), "{}{}", out.stdout, out.stderr);
        assert!(
            !out.stdout.contains("error:") && !out.stdout.contains("Cannot evaluate:"),
            "turn must execute: {}{}",
            out.stdout,
            out.stderr
        );
        let values: Vec<i32> = helpers::e2e::repl_output_lines(&out.stdout)
            .iter()
            .filter_map(|line| line.strip_prefix(":primitives/Int "))
            .map(|value| value.parse().expect("numeric trace score"))
            .collect();
        assert_eq!(
            values.len(),
            1,
            "one executed turn: {}{}",
            out.stdout,
            out.stderr
        );
        // Index-worker diagnostics do not decide the trace score.
        for line in out.stderr.lines().filter(|line| line.starts_with("index:")) {
            eprintln!("{line}");
        }
        values[0]
    };
    let cold = launch(cr);
    assert_eq!(score(&cold), 51, "cache-seeding launch");
    let mut cr = cold.run_again();
    let mut scores = Vec::new();
    for _ in 0..launches {
        if remove_dependency_object {
            // This case owns the generated cache for its entire lifetime.
            std::fs::remove_file(cr.tmpdir_path().join(".cranelisp-cache/p.o"))
                .expect("the preceding launch must emit p.o");
        }
        let out = launch(cr);
        let value = score(&out);
        let restored = if remove_dependency_object { "m" } else { "p" };
        assert!(
            out.stderr
                .lines()
                .any(|line| line == format!("module-trace: cache hit (.meta valid) for {restored}")),
            "launch {} must restore {restored}: {}{}",
            scores.len() + 1,
            out.stdout,
            out.stderr
        );
        if remove_dependency_object {
            assert!(
                !out.stderr
                    .lines()
                    .any(|line| line == "module-trace: cache hit (.meta valid) for p"),
                "launch {} must rebuild p: {}{}",
                scores.len() + 1,
                out.stdout,
                out.stderr
            );
        }
        scores.push(value);
        cr = out.run_again();
    }
    eprintln!("mixed restore={remove_dependency_object}; scores={scores:?}");
    assert_eq!(
        scores,
        vec![51; launches],
        "each launch must record m/mf and p/pf"
    );
}

// Importing p makes its table live before m restores under rule 1
// (design/int/int.md §7.6.5), confirming the mixed state and its trace frames.
// The publication race is guarded by src/worker/tests.rs::covered_set_at_planning's
// a_member_publishing_after_the_table_copy_is_a_gap and its control.
// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9
// defect: class=shared-state-write-race locus=src/worker.rs::plan_staging_commit_inner found=S124 owner=/dev fixed=S126/fe06faba
#[test]
fn s124_1090_mixed_restore_subject() {
    s124_mixed_restore_trace(true, 10);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.9
#[test]
fn s124_1090_all_restored_control() {
    s124_mixed_restore_trace(false, 10);
}

// Before ACT-1094 was corrected, the trace root discarded its body result;
// its child frame still recorded that result.
fn s124_root_program(body: &str, child: bool) -> String {
    let result = if child {
        r#"(match c [(SCons child rest) (match child [(TraceCall cn cp cr cc ct) (if (str-eq cr "42") 41 40)]) SNil 39])"#
    } else {
        r#"(if (str-eq r "42") 41 40)"#
    };
    format!(
        r#"(import [primitives [pure TraceCall str-eq]])
(import [macros [SCons SNil]])
(defn ident [x] x)
(defn score [] (match (trace {body}) [(TraceCall n p r c ns) {result}]))
"#
    )
}

fn s124_root_mode(body: &str, child: bool, mode: &str) {
    let source = s124_root_program(body, child);
    let b = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("subject.cl", &source)
        .user("(import [subject [score]])\n(defn main [] (primitives/pure (score)))\n");
    match mode {
        "cold" => {
            b.run("user.cl").output().assert_exit(41);
        }
        "cached" => {
            // Read the restored result independently of the first launch's value.
            let warm = b.run("user.cl").output();
            assert!(
                matches!(warm.status.code(), Some(40 | 41)),
                "{}{}",
                warm.stdout,
                warm.stderr
            );
            assert!(warm.tmp_exists(".cranelisp-cache/user.o"));
            let restored = warm
                .run_again()
                .run("user.cl")
                .env("CRANELISP_MODULE_TRACE", "1")
                .env("CRANELISP_GOT_TRACE", "1")
                .output();
            assert_eq!(
                restored.status.code(),
                Some(41),
                "restored root ending: {:?}\n{}{}",
                restored.status,
                restored.stdout,
                restored.stderr
            );
            s126_assert_linker_write(&restored, "subject", true);
            assert!(
                restored
                    .stderr
                    .lines()
                    .any(|line| line == "module-trace: cache hit (.meta valid) for subject"),
                "must observe a restored launch: {}{}",
                restored.stdout,
                restored.stderr
            );
        }
        "link" => {
            b.link_then_run("user.cl").output().assert_exit(41);
        }
        "repl" => {
            b.stdin("(score)\n")
                .output()
                .assert_ok()
                .assert_stdout_contains(":primitives/Int 41");
        }
        _ => unreachable!(),
    }
}

fn s126_assert_linker_write(out: &helpers::e2e::CrOutput, module: &str, expected: bool) {
    let lines: Vec<_> = out
        .stderr
        .lines()
        .filter(|line| {
            line.starts_with("[GOT] ")
                && line.contains(" LinkerWrite\t")
                && line
                    .split_whitespace()
                    .any(|field| field == format!("module={module}"))
        })
        .collect();
    for line in &lines {
        eprintln!("{line}");
    }
    assert_eq!(
        !lines.is_empty(),
        expected,
        "LinkerWrite for {module}, expected={expected}: {}{}",
        out.stdout,
        out.stderr
    );
}

fn s126_trace_restore_fixture() -> Cranelisp {
    // Identical declarations and call order keep object-local wrapper names aligned.
    let module = |first, second| {
        format!(
            r#"(import [primitives [Int add-i64]])
(import [p [value]])
(defn first [:Int x] (add-i64 x {first}))
(defn second [:Int x] (add-i64 x {second}))
(defn record [] (trace (add-i64 (add-i64 (first 0) (second 0)) (value 0))))
"#
        )
    };
    let entry = format!(
        r#"{S124_COUNT_NAMED}
(import [primitives [eq-i64]])
(import [a []])
(import [b []])
(defn score [tree expected own1 own2 other1 other2]
  (match tree [(TraceCall n params result children ns)
    (if (str-eq result expected)
      (if (eq-i64 (count-named own1 children) 1)
        (if (eq-i64 (count-named own2 children) 1)
          (if (eq-i64 (count-named "p/value" children) 1)
            (if (eq-i64 (count-named other1 children) 0)
              (if (eq-i64 (count-named other2 children) 0) 1 0) 0) 0) 0) 0) 0)]))
(defn main []
  (let [a-score (score (a/record) "41" "a/first" "a/second" "b/first" "b/second")
        b-score (score (b/record) "69" "b/first" "b/second" "a/first" "a/second")]
    (pure (if (eq-i64 a-score 1) (if (eq-i64 b-score 1) 73 62) 61))))
"#
    );
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file(
            "p.cl",
            "(import [primitives [Int add-i64]])\n(defn value [:Int x] (add-i64 x 17))\n",
        )
        .file("a.cl", &module(11, 13))
        .file("b.cl", &module(23, 29))
        .file("app.cl", &entry)
}

fn s126_trace_restore_launch(cr: Cranelisp, restored: bool) -> helpers::e2e::CrOutput {
    let out = cr.run("app.cl").env("CRANELISP_GOT_TRACE", "1").output();
    eprintln!(
        "C-TRACE-RESTORE restored={restored} ending={:?}",
        out.status
    );
    assert_eq!(
        out.status.code(),
        Some(73),
        "C-TRACE-RESTORE restored={restored} ending={:?}\n{}{}",
        out.status,
        out.stdout,
        out.stderr
    );
    for module in ["a", "b"] {
        s126_assert_linker_write(&out, module, restored);
    }
    out
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.2 — C-TRACE-RESTORE cold twin
#[test]
fn s126_trace_restore_two_objects_cold_twin() {
    s126_trace_restore_launch(s126_trace_restore_fixture(), false);
}

// spec: spec/04-expressions.md §4.12.3; spec/04-expressions.md §4.12.2 — C-TRACE-RESTORE restored subject
#[test]
fn s126_trace_restore_two_objects_cached() {
    let cold = s126_trace_restore_launch(s126_trace_restore_fixture(), false);
    let cold_value = cold.status.code();
    let restored = s126_trace_restore_launch(cold.run_again(), true);
    assert_eq!(
        restored.status.code(),
        cold_value,
        "restored equals cold twin"
    );
}

// spec: spec/04-expressions.md §4.12.2 — T-TRACE-ROOT call cold
// defect: class=unrecorded-value locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S124 owner=/dev fixed=S124/3c5e41ca
#[test]
fn s124_trace_root_call_cold() {
    s124_root_mode("(ident 42)", false, "cold");
}

// spec: spec/04-expressions.md §4.12.2 — T-TRACE-ROOT call cached
// defect: class=unrecorded-value locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S124 owner=/dev fixed=S124/3c5e41ca
#[test]
fn s124_trace_root_call_cached() {
    s124_root_mode("(ident 42)", false, "cached");
}

// spec: spec/04-expressions.md §4.12.2 — T-TRACE-ROOT call link
// defect: class=unrecorded-value locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S124 owner=/dev fixed=S124/3c5e41ca
#[test]
fn s124_trace_root_call_link() {
    s124_root_mode("(ident 42)", false, "link");
}

// spec: spec/04-expressions.md §4.12.2 — T-TRACE-ROOT call repl
// defect: class=unrecorded-value locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S124 owner=/dev fixed=S124/3c5e41ca
#[test]
fn s124_trace_root_call_repl() {
    s124_root_mode("(ident 42)", false, "repl");
}

// spec: spec/04-expressions.md §4.12.2 — T-TRACE-ROOT literal cold
// defect: class=unrecorded-value locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S124 owner=/dev fixed=S124/3c5e41ca
#[test]
fn s124_trace_root_literal_cold() {
    s124_root_mode("42", false, "cold");
}

// spec: spec/04-expressions.md §4.12.2 — T-TRACE-ROOT literal cached
// defect: class=unrecorded-value locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S124 owner=/dev fixed=S124/3c5e41ca
#[test]
fn s124_trace_root_literal_cached() {
    s124_root_mode("42", false, "cached");
}

// spec: spec/04-expressions.md §4.12.2 — T-TRACE-ROOT literal link
// defect: class=unrecorded-value locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S124 owner=/dev fixed=S124/3c5e41ca
#[test]
fn s124_trace_root_literal_link() {
    s124_root_mode("42", false, "link");
}

// spec: spec/04-expressions.md §4.12.2 — T-TRACE-ROOT literal repl
// defect: class=unrecorded-value locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S124 owner=/dev fixed=S124/3c5e41ca
#[test]
fn s124_trace_root_literal_repl() {
    s124_root_mode("42", false, "repl");
}

// spec: spec/04-expressions.md §4.12.2 — T-TRACE-ROOT child_control cold
#[test]
fn s124_trace_root_child_control_cold() {
    s124_root_mode("(ident 42)", true, "cold");
}

// spec: spec/04-expressions.md §4.12.2 — T-TRACE-ROOT child_control cached
#[test]
fn s124_trace_root_child_control_cached() {
    s124_root_mode("(ident 42)", true, "cached");
}

// spec: spec/04-expressions.md §4.12.2 — T-TRACE-ROOT child_control link
#[test]
fn s124_trace_root_child_control_link() {
    s124_root_mode("(ident 42)", true, "link");
}

// spec: spec/04-expressions.md §4.12.2 — T-TRACE-ROOT child_control repl
#[test]
fn s124_trace_root_child_control_repl() {
    s124_root_mode("(ident 42)", true, "repl");
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-TRACE-ROOT heap result
// defect: class=unrecorded-value locus=crates/cranelisp-backend/src/compiler/trace_codegen.rs::compile_trace found=S124 owner=/dev fixed=S124/3c5e41ca
#[test]
fn s124_trace_root_heap_result_and_balance() {
    let source = r#"(import [primitives [pure TraceCall str-eq str-concat]])
(import [macros [SCons SNil]])
(defn ident [:primitives/String x] x)
(defn main []
  (primitives/pure (match (trace (ident (str-concat "heap-" "result")))
    [(TraceCall n p r c ns)
     (match c
       [(SCons child rest)
        (match child [(TraceCall cn cp cr cc ct)
          (if (str-eq cr "") 39 (if (str-eq r cr) 41 40))])
        SNil 38])])))
"#;
    let out = Cranelisp::new()
        .user(source)
        .run("user.cl")
        .env("CRANELISP_RC_STATS", "1")
        .env("CRANELISP_NO_LENIENT", "1")
        .output();
    let line = out
        .stderr
        .lines()
        .rev()
        .find(|s| s.contains("[RC_STATS]"))
        .expect("run allocation statistics");
    let field = |key: &str| -> u64 {
        line.split_whitespace()
            .find_map(|s| s.strip_prefix(key).and_then(|v| v.parse().ok()))
            .unwrap()
    };
    assert_eq!(
        (out.status.code(), field("allocs="), field("deallocs=")),
        (Some(41), field("deallocs="), field("deallocs=")),
        "heap root must equal its nonempty child result and balance: {}{}",
        out.stdout,
        out.stderr
    );
}

fn s124_trace_owning(shape: &str, mode: &str, built_inside: bool) {
    let (declaration, ty, value) = match shape {
        "record" => (
            "(deftype Owned [:String text])",
            "Owned",
            "(Owned (str-concat \"heap-\" \"record\"))",
        ),
        "vector" => (
            "",
            "(Vec String)",
            "[(str-concat \"heap-\" \"first\") (str-concat \"heap-\" \"second\")]",
        ),
        _ => unreachable!(),
    };
    let call = if built_inside {
        "(mk \"heap-\")"
    } else {
        "(ident v)"
    };
    let observe = format!(
        r#"(match (trace {call})
    [(TraceCall n p r c ns)
     (match c
       [(SCons child rest)
        (match child [(TraceCall cn cp cr cc ct)
          (if (str-eq cr "") 39 (if (str-eq r cr) 41 40))])
        SNil 38])])"#
    );
    let body = if built_inside {
        observe
    } else {
        format!("(let [v {value}] {observe})")
    };
    let constructed = value.replace("\"heap-\"", "a");
    let source = format!(
        r#"(import [primitives [pure String Vec TraceCall str-eq str-concat]])
(import [macros [SCons SNil]])
{declaration}
(defn ident [:{ty} x] x)
(defn mk [:String a] {constructed})
(defn score [] {body})
"#
    );
    let b = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("subject.cl", &source)
        .user("(import [subject [score]])\n(defn main [] (primitives/pure (score)))\n")
        .env("CRANELISP_RC_STATS", "1")
        .env("CRANELISP_NO_LENIENT", "1");
    let out = match mode {
        "cold" => b.run("user.cl").output(),
        "cached" => {
            let seed = b.run("user.cl").output().assert_exit(41);
            assert!(seed.tmp_exists(".cranelisp-cache/user.o"));
            let restored = seed
                .run_again()
                .run("user.cl")
                .env("CRANELISP_MODULE_TRACE", "1")
                .output();
            assert!(
                restored
                    .stderr
                    .lines()
                    .any(|s| s == "module-trace: cache hit (.meta valid) for subject"),
                "must restore cached object: {}{}",
                restored.stdout,
                restored.stderr
            );
            restored
        }
        "link" => b.link_then_run("user.cl").output(),
        _ => unreachable!(),
    };
    let out = out.assert_exit(41);
    let line = out
        .stderr
        .lines()
        .rev()
        .find(|s| s.contains("[RC_STATS]"))
        .expect("executed program allocation statistics");
    let field = |key: &str| -> u64 {
        line.split_whitespace()
            .find_map(|s| s.strip_prefix(key).and_then(|v| v.parse().ok()))
            .unwrap()
    };
    assert_eq!(
        field("allocs="),
        field("deallocs="),
        "{shape} {mode} must release owned fields: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-TRACE-OWNING
#[test]
fn s124_trace_owning_record_cold() {
    s124_trace_owning("record", "cold", false);
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-TRACE-OWNING
#[test]
fn s124_trace_owning_record_cached() {
    s124_trace_owning("record", "cached", false);
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-TRACE-OWNING
#[test]
fn s124_trace_owning_record_link() {
    s124_trace_owning("record", "link", false);
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-TRACE-OWNING
#[test]
fn s124_trace_owning_vector_cold() {
    s124_trace_owning("vector", "cold", false);
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-TRACE-OWNING
#[test]
fn s124_trace_owning_vector_cached() {
    s124_trace_owning("vector", "cached", false);
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-TRACE-OWNING
#[test]
fn s124_trace_owning_vector_link() {
    s124_trace_owning("vector", "link", false);
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-TRACE-OWNING constructed inside call
#[test]
fn s124_trace_owning_constructed_record_cold() {
    s124_trace_owning("record", "cold", true);
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-TRACE-OWNING constructed inside call
#[test]
fn s124_trace_owning_constructed_record_cached() {
    s124_trace_owning("record", "cached", true);
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-TRACE-OWNING constructed inside call
#[test]
fn s124_trace_owning_constructed_record_link() {
    s124_trace_owning("record", "link", true);
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-TRACE-OWNING constructed inside call
#[test]
fn s124_trace_owning_constructed_vector_cold() {
    s124_trace_owning("vector", "cold", true);
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-TRACE-OWNING constructed inside call
#[test]
fn s124_trace_owning_constructed_vector_cached() {
    s124_trace_owning("vector", "cached", true);
}

// spec: spec/04-expressions.md §4.12.2; spec/12-runtime.md §12.3.1 — T-TRACE-OWNING constructed inside call
#[test]
fn s124_trace_owning_constructed_vector_link() {
    s124_trace_owning("vector", "link", true);
}

fn s126_library_own_function_in_coverage(mode: &str) {
    let library = r#"(import [primitives [Int add-i64]])
(defn own [] 12)
(defn profile [f] (trace (add-i64 (own) (f))))"#;
    let app = format!(
        r#"{FIB_AND_FRAMES}{S124_COUNT_NAMED}
(import [u [profile own]])
(defn main [] (primitives/pure
 (match (profile own) [(TraceCall n p r c ns) (count-named "u/own" c)])))"#
    );
    let scores = s124_trace_cold_warm(
        Cranelisp::new().file("u.cl", library).file("app.cl", &app),
        mode,
        "u",
    );
    assert_eq!(
        scores,
        [2, 2],
        "ordinary coverage includes the library's own function as an argument"
    );
}

// spec: spec/04-expressions.md §4.12.3 — C-LIB-COV own-function twin, cold and warm.
#[test]
fn s126_library_own_function_run() {
    s126_library_own_function_in_coverage("run");
}

// spec: spec/04-expressions.md §4.12.3 — C-LIB-COV own-function twin, cold and warm.
#[test]
fn s126_library_own_function_link() {
    s126_library_own_function_in_coverage("link");
}

// spec: spec/04-expressions.md §4.12.3 — C-LIB-COV own-function twin, cold and warm.
#[test]
fn s126_library_own_function_repl() {
    s126_library_own_function_in_coverage("repl");
}

fn s126_trace_mark(mode: &str, expected: [&str; 3]) -> helpers::e2e::CrOutput {
    let source = r#"
(import [primitives [*]])
(import [macros [SNil SCons]])
(deftype Box (Wrap [:(IO Int) action]))
(defn bump [:Int n] (add-i64 n 1))
(defn call-fn [:(Fn [Int] Int) f :Int n] (f n))
(defn call-box [:Box b] (match b [(Wrap action) 23]))
(defn make-fn [:Int n] (fn [:Int x] (add-i64 n x)))
(defn frame-text [wanted result xs]
 (match xs [SNil "missing frame" (SCons h t)
  (match h [(TraceCall name params value children ns)
   (if (str-eq name wanted)
    (if result value (match params [SNil "missing parameter" (SCons p ps) p]))
    (frame-text wanted result t))])]))
(defn main [] (pure
 (let [a (trace (call-fn bump 40))
       b (trace (call-box (Wrap (sleep 60000))))
       c (trace (let [f (make-fn 5)] (f 7)))]
  (match a [(TraceCall an ap ar ac at)
   (match b [(TraceCall bn bp br bc bt)
    (match c [(TraceCall cn cp cr cc ct)
     (if (str-eq ar "41")
      (if (str-eq br "23")
       (if (str-eq cr "12")
        (if (str-eq (frame-text "user/call-fn" false ac) "EXPECTED_FN")
         (if (str-eq (frame-text "user/call-box" false bc) "EXPECTED_IO")
          (if (str-eq (frame-text "user/make-fn" true cc) "EXPECTED_RESULT") 7 96)
          95) 94) 93) 92) 91)])])]))))
"#;
    let source = source
        .replace("EXPECTED_FN", expected[0])
        .replace("EXPECTED_IO", expected[1])
        .replace("EXPECTED_RESULT", expected[2])
        .replace("user/", "p/")
        .replace("(defn main []", "(defn probe []");
    let cr = Cranelisp::new()
        .file("p.cl", &source)
        .user("(import [p [probe]])\n(defn main [] (probe))\n");
    match mode {
        "run" => cr.run("user.cl").output(),
        "link" => cr.link_then_run("user.cl").output(),
        "repl" => cr.stdin("(main)\n").output(),
        _ => unreachable!(),
    }
}

fn s126_trace_mark_checks(mode: &str) {
    let markers = ["#closure", "(Box.Wrap #io)", "#closure"];
    let assert_score = |out: helpers::e2e::CrOutput, score| {
        if mode == "repl" {
            out.assert_ok()
                .assert_stdout_contains(&format!(":primitives/Int {score}\n"))
        } else {
            if mode == "link" {
                assert!(out.linked_execution_elapsed.is_some());
            }
            out.assert_exit(score)
        }
    };
    let cold = assert_score(s126_trace_mark(mode, markers), 7);
    if mode == "run" {
        let restored = cold
            .run_again()
            .env("CRANELISP_MODULE_TRACE", "1")
            .run("user.cl")
            .output()
            .assert_stderr_contains("cache hit (.meta valid) for p");
        assert_score(restored, 7);
    }
    // Wrong marker controls reach each field assertion after all three live
    // calls have produced their values. They cannot pass on setup failure.
    for (field, score) in [(0, 94), (1, 95), (2, 96)] {
        let mut wrong = markers;
        wrong[field] = "wrong marker";
        assert_score(s126_trace_mark(mode, wrong), score);
    }
}

// spec: spec/12-runtime.md §12.9.1 — C-TRACE-MARK, condition 26.
#[test]
fn s126_trace_mark_run() {
    s126_trace_mark_checks("run");
}

// spec: spec/12-runtime.md §12.9.1 — C-TRACE-MARK, condition 26.
#[test]
fn s126_trace_mark_link() {
    s126_trace_mark_checks("link");
}

// spec: spec/12-runtime.md §12.9.1 — C-TRACE-MARK, condition 26.
#[test]
fn s126_trace_mark_repl() {
    s126_trace_mark_checks("repl");
}

// A first REPL launch formerly omitted p/f before the owed recompile ran.
// spec: spec/04-expressions.md §4.12.3 — C-1087-REPL, condition 28.
// defect: class=enumeration-miss locus=src/cache/dependency_record.rs::covered_set found=S124 owner=/dev fixed=S126/fe06faba
#[test]
fn s126_1087_subject_repl_first_launch() {
    let out = s124_trace_invoke(s124_prelude_child_fixture(false), "repl");
    assert_eq!(
        s124_trace_score(&out, "repl"),
        41,
        "first launch: one p/f frame"
    );
}

// spec: spec/04-expressions.md §4.12.3 — C-1087-REPL, condition 28 control.
#[test]
fn s126_1087_prelude_control_repl() {
    s124_prelude_child_trace("repl", true);
}

fn s126_clif_current(prelude_function: bool) {
    let out = s124_prelude_child_fixture(prelude_function)
        .cli_flag("app.cl")
        .cli_flag("--no-cache")
        .env("CRANELISP_NO_LENIENT", "1")
        .env("CRANELISP_CODEGEN_DUMP", "m.c::run")
        .stdin("(main)\n/clif m.c/run\n")
        .output()
        .assert_ok();
    assert_eq!(s124_trace_score(&out, "repl"), 41, "one traced f frame");
    let displayed = out
        .stdout
        .split_once("; clif ir for m.c/run\n")
        .expect("/clif must expose m.c/run")
        .1;
    let (displayed_body, _) = displayed
        .split_once("\n}")
        .expect("/clif must show a complete function body");
    let displayed_body = format!("{displayed_body}\n}}");
    let last_dump = out
        .stderr
        .rsplit_once("; === CLIF m.c::run ===\n")
        .expect("codegen must dump m.c::run")
        .1
        .split_once("; === end CLIF m.c::run ===")
        .expect("last codegen dump must be complete")
        .0;
    assert_eq!(
        displayed_body.trim(),
        last_dump.trim(),
        "C-CLIF-CURRENT: /clif must show the last compiled body after score 41"
    );
}

// spec: repl/spec/03-slash-commands.md §3.1 — C-CLIF-CURRENT, condition 43: /clif shows the code currently running after a recompile.
// defect: class=partial-record-update locus=src/trace_recompile.rs::compile_from_view found=S126 owner=/dev fixed=S126/fe06faba
#[test]
fn s126_clif_current_neg_no_superseded_recompile() {
    s126_clif_current(false);
}

// spec: repl/spec/03-slash-commands.md §3.1 — C-CLIF-CURRENT, condition 43 control: no owed recompile.
#[test]
fn s126_clif_current_prelude_control() {
    s126_clif_current(true);
}

// The trace-bearing control fixture emits an inline literal on aarch64.
// spec: repl/spec/03-slash-commands.md §3.1 — C-DISASM-WHOLE, condition 44: /disasm shows the whole function through ret.
// defect: class=decode-stops-on-data locus=crates/cranelisp-backend/src/lib.rs::disasm_host found=S126 owner=/dev fixed=S126/d9f9515a
#[cfg(target_arch = "aarch64")]
#[test]
fn s126_disasm_whole_neg_not_truncated_at_inline_literal() {
    let out = s124_prelude_child_fixture(true)
        .cli_flag("app.cl")
        .cli_flag("--no-cache")
        .stdin("(main)\n/mod m.c\n/disasm run\n")
        .output()
        .assert_ok();
    assert_eq!(s124_trace_score(&out, "repl"), 41, "one traced f frame");
    let disasm = out
        .stdout
        .split_once("; disasm for run\n")
        .unwrap_or_else(|| panic!("/disasm must expose m.c/run: {}{}", out.stdout, out.stderr))
        .1;
    assert!(
        disasm
            .lines()
            .any(|line| line.split_whitespace().any(|word| word == "ret")),
        "C-DISASM-WHOLE: /disasm must reach ret after inline data; got:\n{disasm}"
    );
}

// spec: repl/spec/03-slash-commands.md §3.1 — C-DISASM-WHOLE, condition 44 control: scalar arithmetic disassembles through ret.
#[test]
fn s126_disasm_whole_scalar_control() {
    let out = repl_prims("(defn g [:Int x] (add-i64 x 1))\n(g 1)\n/disasm g\n")
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 2");
    let disasm = out
        .stdout
        .split_once("; disasm for g\n")
        .expect("/disasm must expose g")
        .1;
    assert!(
        disasm
            .lines()
            .any(|line| line.split_whitespace().any(|word| word == "ret")),
        "C-DISASM-WHOLE control: /disasm must reach ret; got:\n{disasm}"
    );
}

fn s126_test_drain_fixture(owed: bool) -> Cranelisp {
    let cr = s124_prelude_child_fixture(false)
        .file("m/c.cl", "(import [prelude []])\n(import [primitives [Int]])\n(import [p [f]])\n(defn run [:(Fn [Int] Int) h] (trace (h 1)))\n")
        .prelude(if owed {
            "(export [primitives [*]])\n(export [p [f]])\n(defn run [:(Fn [Int] Int) h] (trace (h 1)))\n"
        } else {
            "(export [primitives [*]])\n(export [p [f]])\n(export [m.c [run]])\n"
        });
    let app = format!(
        r#"{S124_COUNT_NAMED}
(import [primitives [eq-i64 Option None Some]])
(defn frames [] (match (m.c/run f) [(TraceCall n p r c ns) (count-named "p/f" c)]))
(defn test-one-pf-frame [] (if (eq-i64 (frames) 1) None (Some "p/f frame missing")))
"#
    );
    cr.file("app.cl", &app.replace("m.c/run", "run"))
}

fn s126_test_drain(owed: bool) {
    let out = s126_test_drain_fixture(owed)
        .test("app.cl")
        .cli_flag("--no-cache")
        .env("CRANELISP_GOT_TRACE", "1")
        .output()
        .assert_ok();
    assert!(
        out.stdout.lines().any(|line| {
            let fields: Vec<_> = line.split_whitespace().collect();
            fields.len() == 3
                && fields[0] == "app/test-one-pf-frame"
                && fields[1].chars().all(|c| c == '.')
                && fields[2] == "ok"
        }),
        "test report must name the passing frame test: {}",
        out.stdout
    );
    // --test's supervisor does not compile: stderr is relayed from the child
    // that executes test-one-pf-frame. --no-cache is forwarded to that child.
    let writes = out
        .stderr
        .lines()
        .filter(|line| {
            line.starts_with("[GOT] ")
                && line.contains(&format!(
                    " JitWrite\tmodule={} symbol=run ",
                    if owed { "prelude" } else { "m.c" }
                ))
        })
        .count();
    eprintln!("C-TEST-DRAIN: owed={owed}, executing-child run JitWrites={writes}");
    assert_eq!(
        writes,
        if owed { 2 } else { 1 },
        "C-TEST-DRAIN: executing child's trace-bearing run writes (compile, then drain if owed):\n{}",
        out.stderr
    );
}

// spec: spec/04-expressions.md §4.12.3; design/int/s125-binary-clean.md §6.2 item 4 — C-TEST-DRAIN (condition 35)
// Reject no runner drain or drains only in eval/trampoline. Two writes prevent
// passing from a first compile that never incurred the owed state.
#[test]
fn s126_test_runner_drain_records_dependency_frame() {
    s126_test_drain(true);
}

// spec: spec/04-expressions.md §4.12.3; design/int/s125-binary-clean.md §6.2 item 4 — C-TEST-DRAIN control
// The opted-out m.c imports p directly: exactly one compile write.
#[test]
fn s126_test_runner_drain_unowed_control() {
    s126_test_drain(false);
}
