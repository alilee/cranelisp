//! S101 Phase-5 stage 1 — R3 redefinition-machinery QA-first set (lanes
//! L-R1–L-R4 of `tests/plan/s100-ownership-verification.md` §3.6/§6.1).
//!
//! Drafted FAILING-FIRST per `memory/feedback_failing_not_ignored.md`: the
//! RED tests below pin the behaviour `repl/spec.md` §18 (landed S101) promises
//! and today's binary does not deliver — the dependent-recompilation
//! transaction, trap stubs for BROKEN symbols, the cascade report, and the
//! type-change-hole cure. They flip green as the S101 `/dev` waves land
//! (typecheck 0470 → backend trap stub → src/ transaction).
//!
//! Draft-time polarity (verified by hand against HEAD 0b0e234 before
//! authoring — every RED shape was probed; crashes are SIGBUS/SIGSEGV):
//!   RED  ×11: L-R1(a)(b)(c)(d)(e×2)(f), L-R2(a), L-R3(b), L-R4(a)(b)
//!   GREEN ×2 pins: L-R2(b) late binding, L-R3(a) no-cascade (vacuous today)
//!
//! ## RESOLVED — S101 Wave 4 (2026-07-03): all 11 RED flipped GREEN
//!
//! The `/dev`(src/) session transaction (fire §13) landed at Wave 4; verified
//! stable at Wave 5 (double-run 3447/0/1 pre-Wave-5-additions). All tests
//! stand as permanent regression guards; `repl/spec.md` §18 rows carry the
//! `[Tested …]` citations. The T1 coherent-stale pins at the bottom carry
//! flip notes (they fail loudly when the full T1 cure lands — deliberate).
//!
//! ## The pre-break VALUE-carrier residue (documented per the Wave-1 brief)
//!
//! L-R1(b)/(c) and L-R2(a) ideally hold a closure/partial VALUE minted before
//! the ABI-changing redefinition and invoke it after. At stage M **no
//! cross-turn value carrier is REPL-reachable**: the language has no top-level
//! value binding (stdlib `def` is a macro expanding to a zero-arg `defn`, so
//! it re-evaluates through a recompiled static caller — the `/repl` Phase-3
//! finding; and stdlib is out of bounds for tests anyway), bare-expression
//! results are printed and dropped, and strand/channel carriers would need
//! effect-concurrency machinery that cannot be driven deterministically
//! across REPL turns from a stdin script. The closest reachable shapes used
//! here instead:
//!   - L-R1(b)/(c): a pre-break-COMPILED zero-arg minting fn (`(defn hold []
//!     g)` / `(defn mkp [] (g2 1))`). The fn-as-value / auto-curry wrapper it
//!     embeds is compiled before the break and targets the broken symbol's
//!     existing GOT slot — the same slot the in-place trap patch must cover,
//!     which is the mechanism §18.5 "every route traps" pins.
//!   - L-R2(a): the by-name/new-world half of §18.7 plus the no-mixed-ABI
//!     coherence fence. The frozen-world half (§18.7 requirement 1: a
//!     pre-break value sees OLD behaviour) is NOT directly assertable at
//!     stage M; its structural witness is L-R5(b) (fresh slot + surviving
//!     hole, `tests/repl_persist_redefine.rs`).
//! Residue: when a cross-turn value carrier exists (session value bindings,
//! or REPL-drivable strand state), add the direct frozen-world test — the
//! old-chain-behaviour assertion of §18.7. Recorded in
//! `tests/plan/s100-ownership-verification.md` §6.1 (drafting-notes addendum).

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{Cranelisp, PreludeVariant};

fn repl_prims(lines: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .stdin(lines)
        .output()
}

/// Count non-overlapping occurrences of `needle` in `hay`.
fn count(hay: &str, needle: &str) -> usize {
    hay.matches(needle).count()
}

// S121 deliberately retires the former trap/BROKEN/recovery acceptance band.
// `tests/plan/s121-test-plan.md` §10.3 names those cells and their disposition:
// guarded publication now refuses an incompatible replacement while the old
// target and callers are still live. The compact GR-1/GR-2 cells at the end of
// this file replace the applicable admission evidence; trap presentation and
// recovery have no replacement because that language behavior no longer exists.

// =============================================================================
// L-R2 — frozen-world vs late-binding (repl/spec.md §18.7, §18.2)
// =============================================================================

// spec: repl/spec.md §18.2 — GREEN PIN: a body-only (signature-preserving)
// redefinition late-binds: closures minted by existing compiled code pick up
// the new body at their next call. Today's prized semantic, pinned so slot
// versioning never eats it. GREEN at draft.
#[test]
fn redefine_body_only_stale_closure_late_binds_new_body() {
    let cap = repl_prims(
        "(defn base [:Int x] (add-i64 x 10))\n\
         (defn c [] (fn [z] (base z)))\n\
         ((c) 2)\n\
         (defn base [:Int x] (add-i64 x 20))\n\
         ((c) 2)\n",
    )
    .assert_ok()
    .assert_stdout_contains(":primitives/Int 12")
    .assert_stdout_contains(":primitives/Int 22");
    // Exactly one old-body result: after the edit the closure must not serve
    // the old body again.
    assert_eq!(
        count(&cap.stdout, ":primitives/Int 12"),
        1,
        "post-edit ((c) 2) must late-bind to the new body (22), not 12; stdout={}",
        cap.stdout
    );
}

// =============================================================================
// L-R3 — summary-diff fast path / cascade report (repl/spec.md §18.2, §18.3)
// =============================================================================

const LR3_BASE: &str = "(defn callee [:Int x] (add-i64 x 1))\n\
                        (defn caller-a [:Int x] (callee x))\n\
                        (defn caller-p [x] (callee x))\n\
                        (defn unrelated [:Int x] (add-i64 x 100))\n";

/// True iff any stdout comment line (`; …` — the cascade-report section
/// format of §18.3) contains the needle. Definition confirmations start with
/// `:` and do not count.
fn any_report_line_contains(stdout: &str, needle: &str) -> bool {
    stdout
        .lines()
        .any(|l| l.trim_start().starts_with(';') && l.contains(needle))
}

// spec: repl/spec.md §18.2 — GREEN PIN (vacuous until the transaction lands,
// stated honestly): a body-only edit prints NO cascade sections and triggers
// no dependent recompiles; callers still work via late binding. Today no
// report machinery exists so the absence legs pass vacuously; the pin becomes
// load-bearing the moment the transaction lands (guards the fast path against
// over-triggering — L-D1 is its latency twin).
#[test]
fn redefine_body_only_neg_no_cascade_report_no_dependent_recompiles() {
    let cap = repl_prims(&format!(
        "{LR3_BASE}(defn callee [:Int x] (add-i64 x 2))\n\
         (caller-a 5)\n"
    ))
    .assert_ok()
    .assert_stdout_contains(":primitives/Int 7"); // late-bound new body
    for needle in ["recompiled", "broken", "caller-a", "caller-p", "unrelated"] {
        assert!(
            !any_report_line_contains(&cap.stdout, needle),
            "body-only edit must print no cascade section naming `{needle}`; stdout={}",
            cap.stdout
        );
    }
}

// =============================================================================
// L-R4 — the latent type-change hole cure (repl/spec.md §18.1) — the sprint's
// own RED witness (spine design/arch/ownership-inference.md §5.2)
// =============================================================================

// =============================================================================
// T1-kind target: concrete fn redefined as a POLYMORPHIC template (the staged
// entry is slot-less) — FIXME 0478's repro, cured memory-safe by FIXME 0479
// =============================================================================

// spec: repl/spec.md §18.1 — coherence guarantee; design/int/session-transaction.md
// §10 T1 (the stage-M per-symbol-precision hole for non-concrete-UserFn targets).
//
// Shape: `f` compiled concrete + slotted; `g` compiled against it; `f` is then
// redefined as `(defn f [x] x)` — the staged entry is a slot-less Polymorphic
// TEMPLATE, so the commit gate classifies OUTSIDE per-symbol precision (T1) and
// no transaction runs. Before the 0479 fix the gate's `callable_got_slot()
// .is_some()` guard skipped the displacement entirely: `live.insert` dropped
// the last `Code` Arc for the old `f` while `g`'s compiled code still loads
// `f`'s (now-orphaned) GOT slot — `(g 5)` was a use-after-free SIGSEGV, exit
// 139 (verified live by /review at S101 Wave 4).
//
// Post-0479 sound behaviour pinned here: the session SURVIVES and `(g 5)` runs
// the FROZEN old chain (`add-i64 5 1` → 6) through the still-populated slot —
// coherent-stale execution, the design §4.3 frozen-world argument.
//
// T1 RESIDUE (deliberately pinned, not cured): semantically the redefinition
// changed `f`, so stale `g` silently answering through the OLD `f` is the
// known stage-M coherence hole for T1-kind targets — the full cure
// (recompile-or-trap for T1 targets) is FIXME 0477's design question. When it
// lands, the `:primitives/Int 6` pin below MUST flip to the cured behaviour
// (recompiled `g` → 5, or a trap with provenance); this test failing at that
// point is the prompt to update it. The concrete → `Overloaded` (multi-sig)
// sibling shape — same mechanism — is guarded by the next test (0478 drain).
// S102 reconciliation: the full cure is ruled OUT of S102 → S103
// (design/int/s102-defect-wave.md §2); the S102 A1 interim cure makes the
// downgrade turn PRINT the §18.1.1 `stale:` section — additive, this pin's
// assertions are unaffected. Acceptance wording for the S103 flip:
// report-or-recompile per §18.1.1's cure note (stale set renders empty).
// S103 FLIPPED (2026-07-06, T1 full cure landed): the end-of-turn reload
// recompiles `g` against the new identity `f`, so the former coherent-stale
// `:primitives/Int 6` pin is now the recompiled value 5 (`f x = x` ⇒ g(5)=5),
// and the `; stale:` section is omitted (nothing is stale after the recompile).
// The old-chain residue is superseded by the cure (design/int/session-
// transaction.md §10 T1 CS-1/2/3).
#[test]
fn concrete_to_polymorphic_change_with_caller_is_rejected() {
    let cap = repl_prims(
        "(defn f [x] (add-i64 x 1))\n\
         (defn g [y] (f y))\n\
         (g 1)\n\
         (defn f [x] x)\n\
         (g 5)\n",
    )
    .assert_ok()
    .assert_stdout_contains(":primitives/Int 2")
    .assert_stdout_contains("cannot redefine user/f")
    .assert_stdout_contains("blocking dependents: user/g")
    .assert_stdout_contains(":primitives/Int 6")
    .assert_stdout_does_not_contain("; stale:");
    drop(cap);
}

// spec: repl/spec.md §18.1 — coherence guarantee; design/int/session-transaction.md
// §10 T1. SIBLING shape (FIXME 0478's named cheap sibling): concrete single-sig
// `f` redefined as a MULTI-SIG (Overloaded) defn — the staged entry is likewise
// spec: repl/spec/18-redefinition.md §18.1–§18.3 — single- and
// multi-signature defns are one callable class, but adding a signature changes
// the whole family's language type. A prior external caller blocks the complete
// candidate before the old single-signature definition is displaced.
#[test]
fn single_to_overload_family_change_with_caller_is_rejected() {
    let cap = repl_prims(
        "(defn f [x] (add-i64 x 1))\n\
         (defn g [y] (f y))\n\
         (g 1)\n\
         (defn f ([:Int x] x) ([:String s] (str-len s)))\n\
         (g 5)\n",
    )
    .assert_ok()
    .assert_stdout_contains(":primitives/Int 2")
    .assert_stdout_contains("cannot redefine user/f")
    .assert_stdout_contains("blocking dependents: user/g")
    .assert_stdout_contains(":primitives/Int 6")
    .assert_stdout_does_not_contain("module error");
    drop(cap);
}

// =============================================================================
// S101 Phase 6a/6b defect-set guards (/qa guard batch, 2026-07-03).
// Four §18 conformance defects surfaced by the 6a/6b proxy exercise, all
// deterministic, all RED-first-verified on the S101 change-set binary.
//   - FIXME 0491: the internal `__expr` eval-wrapper leaks into the cascade
//     report's `broken:` section (both directions — break and revert).
//   - trap presentation format (no FIXME — these guards are the record): the
//     trap surfaces wrapped as `Error: codegen error at 0..0: runtime error:
//     runtime panic: <msg>` instead of §18.5's normative `runtime error:
//     <msg>` presentation.
//   - FIXME 0492 (target /repl — arbitration): `/sig`'s primary line is not
//     fully qualified, diverging from §18.4's "same primary line as bare
//     lookup" MUST. Guard authored against the CURRENT normative §18.4 text;
//     if /repl's arbitration amends the spec instead, re-anchor the expected
//     values here.
//   - FIXME 0486 broken-symbol arm: bare lookup corrupts the introspection
//     source that §18.4 requires /info to include for a broken symbol.
// Resolver for all four fix-side items: /int (report rendering, trap
// presentation, /sig display, bare-lookup source recording).
// =============================================================================

// =============================================================================
// S102 Phase-5 Stage-1 — lane L-U1: unannotated-default siblings + the §18.1.1
// downgrade-report acceptance pair (`tests/plan/s102-test-plan.md` §1.1;
// `tests/plan/coverage-audit-s101.md` §2.4 L-U1).
//
// The at-scale DEFAULT path: unannotated fns generalize, so their
// redefinition takes the §18.1 scope note's reuse-and-patch path (T1,
// design/int/session-transaction.md §10) — no transaction, no cascade, no
// trap. The audit found this path nearly unrepresented (39 concrete
// annotation sites vs ~2 polymorphic-target pins across the redefine lanes).
// The siblings below pin the CURRENT coherent-stale behaviour per transaction
// lane shape (GREEN at draft, probed 2026-07-03 on the CS-A binary), each
// with a flip note naming the cure acceptance; the report pair (RED at draft)
// is the acceptance surface for the S102 A1 interim cure — the §18.1.1
// `stale:` section, worded as a transaction-report line the S103 full cure
// keeps (Principle-8 pin, rendered empty under the cure).
//
// FLIP NOTES (uniform for the siblings): when the full T1 cure lands (S103 —
// end-of-turn-sequenced module reload, session-transaction.md §10; the two
// S101 coherent-stale pins above carry the same note), the stale-old-chain
// pins below MUST flip to the cured behaviour (caller recompiled against the
// new definition, or broken+trapped with provenance) and the §18.1.1 section
// renders empty. A sibling failing at that point is the prompt to update it.
// S103 RECONCILIATION: the cure acceptance surface is the pair at the end of
// this file — `t1_full_cure_recompiles_stale_callers_stale_section_empty`
// (positive: recompiled caller + empty stale section) and
// `t1_full_cure_body_only_edit_still_no_report_no_recompile` (over-trigger
// guard). When the positive one flips green, reconcile every coherent-stale
// pin's disposition in the same change-set.
// =============================================================================

// spec: repl/spec/18-redefinition.md §18.1–§18.2 — a generic-to-concrete
// language-type change is rejected when direct authored dependents exist; the
// sorted blocker list excludes unrelated definitions and the old body remains live.
#[test]
fn generic_to_concrete_change_reports_direct_blockers_and_keeps_old_body() {
    let cap = repl_prims(
        "(defn id [x] x)\n\
         (defn gcall [x] (id (add-i64 x 1)))\n\
         (defn bystander [x] (id x))\n\
         (defn unrelated [:Int x] (add-i64 x 9))\n\
         (gcall 1)\n\
         (defn id [x] (add-i64 x 100))\n\
         (gcall 1)\n\
         (defn newcomer [x] (id x))\n\
         (newcomer 1)\n",
    )
    .assert_ok()
    .assert_stdout_contains("cannot redefine user/id")
    .assert_stdout_contains("blocking dependents: user/bystander, user/gcall")
    .assert_stdout_does_not_contain("; stale:");
    assert_eq!(
        count(&cap.stdout, ":primitives/Int 2"),
        2,
        "the rejected replacement leaves the old generic body live; stdout={}",
        cap.stdout
    );
    let cap = cap
        .assert_stdout_contains(":primitives/Int 1")
        .assert_stdout_does_not_contain(":primitives/Int 102")
        .assert_stdout_does_not_contain(":primitives/Int 101");
    drop(cap);
}

// spec: repl/spec/18-redefinition.md §18.1 — a same-language-type body edit
// late-binds through the existing slot and prints no special redefinition report.
#[test]
fn same_type_body_edit_prints_no_special_report() {
    repl_prims(
        "(defn f [:Int x] (add-i64 x 1))\n\
         (defn g [:Int x] (f x))\n\
         (g 1)\n\
         (defn f [:Int x] (add-i64 x 2))\n\
         (g 1)\n",
    )
    .assert_ok()
    .assert_stdout_contains(":primitives/Int 3") // late-bound new body (§18.2)
    .assert_stdout_does_not_contain("; stale:");
}

// spec: repl/spec/18-redefinition.md §18.1 — a caller-free language-type
// change publishes normally and prints no dependent-redefinition report.
#[test]
fn caller_free_generic_type_change_prints_no_special_report() {
    repl_prims(
        "(defn id [x] x)\n\
         (defn id [x] (add-i64 x 100))\n\
         (id 1)\n",
    )
    .assert_ok()
    .assert_stdout_contains(":primitives/Int 101") // new definition is live by name
    .assert_stdout_does_not_contain("; stale:");
}

// spec: repl/spec.md §18.1 — L-U1 sibling of the trap lane (L-R1). S103 FLIPPED
// (2026-07-06, T1 full cure landed): with an UNANNOTATED generic target `f`
// (template) redefined to a concrete `Int→Int`, the compiled caller `g` (itself
// concrete `Int→Int`) is now RECOMPILED by the end-of-turn reload — the former
// coherent-stale old chain is superseded. The pre-downgrade `(g 1)` prints 2
// (old identity: f(add-i64 1 1)=2); the post-downgrade `(g 1)` prints 52
// (recompiled: f(2)=2+50=52). No trap (module-grain reload, not per-symbol).
#[test]
fn generic_to_concrete_change_with_caller_is_rejected() {
    let cap = repl_prims(
        "(defn f [x] x)\n\
         (defn g [y] (f (add-i64 y 1)))\n\
         (g 1)\n\
         (defn f [x] (add-i64 x 50))\n\
         (g 1)\n",
    )
    .assert_ok()
    .assert_stdout_contains("cannot redefine user/f")
    .assert_stdout_contains("blocking dependents: user/g");
    assert_eq!(count(&cap.stdout, ":primitives/Int 2"), 2);
    let cap = cap.assert_stdout_does_not_contain(":primitives/Int 52");
    drop(cap);
}

// spec: repl/spec.md §18.1 — L-U1 sibling of the cascade lane (L-R3): a T1
// downgrade runs NO transaction — the turn prints no `recompiled:` and no
// `broken:` section (contrast §18.3, which fires only for concrete
// single-sig targets at stage M). GREEN pin. NOTE: deliberately does NOT
// assert absence of the §18.1.1 `stale:` section — that section is the A1
// acceptance (positive pair above) and appears on exactly this turn shape.
#[test]
fn redefine_unannotated_generic_target_no_cascade_sections_sibling() {
    let cap = repl_prims(
        "(defn f [x] x)\n\
         (defn g [y] (f (add-i64 y 1)))\n\
         (g 1)\n\
         (defn f [x] (add-i64 x 50))\n\
         (g 1)\n",
    )
    .assert_ok();
    for needle in ["recompiled", "broken"] {
        assert!(
            !any_report_line_contains(&cap.stdout, needle),
            "a T1 downgrade must not print a `{needle}:` cascade section \
             (no transaction runs at stage M); stdout={}",
            cap.stdout
        );
    }
}

// spec: repl/spec.md §18.1 — L-U1 sibling of the recovery lane (L-R1(e)):
// on the T1 path the user's manual repair works — re-entering the CALLER's
// definition compiles it against the NEW callee, healing the split world by
// hand. GREEN pin (probed: 52 after the re-entry). This is the manual
// counterpart of the §18.6 transactional recovery the full cure extends to
// T1 targets.
#[test]
fn caller_reentry_after_rejected_change_still_targets_old_callee() {
    let cap = repl_prims(
        "(defn f [x] x)\n\
         (defn g [y] (f (add-i64 y 1)))\n\
         (g 1)\n\
         (defn f [x] (add-i64 x 50))\n\
         (defn g [y] (f (add-i64 y 1)))\n\
         (g 1)\n",
    )
    .assert_ok()
    .assert_stdout_contains("cannot redefine user/f")
    .assert_stdout_does_not_contain(":primitives/Int 52");
    assert_eq!(count(&cap.stdout, ":primitives/Int 2"), 2);
    drop(cap);
}

// spec: repl/spec.md §18.1 — L-U1 sibling: the split world in one session.
// After a T1 downgrade, a caller compiled BEFORE the turn keeps the old
// definition while a caller defined AFTER sees the new one — the two answers
// coexist. GREEN pin. S103 note (T1 full cure landed 2026-07-06): this pin
// does NOT flip, unlike its concrete siblings. `g` here is fully generic
// (`∀a. a→a`) — a slot-less TEMPLATE that is never compiled as a concrete
// function; its mono mint `g$Int` is deliberately edge-less (design §4.1), so
// `g` is never a "compiled caller" in the stale set and the end-of-turn reload
// does not touch it. The coherent-stale answer is genuinely correct here (the
// caller was never on a slotted old chain the cure could recompile). Contrast
// `redefine_unannotated_generic_target_caller_keeps_old_chain_sibling`, whose
// `g` is concrete (Int-forced) and DOES flip.
#[test]
fn rejected_generic_change_creates_no_split_world() {
    let cap = repl_prims(
        "(defn f [x] x)\n\
         (defn g [y] (f y))\n\
         (g 1)\n\
         (defn f [x] (add-i64 x 50))\n\
         (defn h [y] (f y))\n\
         (h 1)\n\
         (g 1)\n",
    )
    .assert_ok()
    .assert_stdout_contains("cannot redefine user/f")
    .assert_stdout_does_not_contain(":primitives/Int 51");
    assert_eq!(
        count(&cap.stdout, ":primitives/Int 1\n"),
        3,
        "old and newly compiled callers must both resolve the retained old definition; stdout={}",
        cap.stdout
    );
    let cap = cap.assert_stdout_does_not_contain("is broken by the redefinition");
    drop(cap);
}

// =============================================================================
// S103 Block C — the T1 FULL-CURE acceptance pair (qa plan
// `tests/plan/s103-test-plan.md` §1.4; repl/spec.md §18.1.1 negative-MUST;
// design/int/session-transaction.md §10 T1).
//
// The full cure replaces the S102 interim `stale:` PRINT with an end-of-turn-
// sequenced module reload: the callers the interim report named as `stale:` are
// now RECOMPILED by the end-of-turn transaction, so (per §18.1.1 "omitted when
// nothing is stale") the `stale:` section is omitted entirely AND a previously-
// stale caller called after the turn observes the NEW definition. The cure keeps
// the SAME report section (Principle-8, arch review pin), rendered empty.
//
// Under the cure the S102/S101 coherent-stale pins above
// (redefine_concrete_to_polymorphic_caller_survives_coherent_stale,
// redefine_concrete_to_overloaded_caller_survives_coherent_stale,
// redefine_unannotated_generic_target_caller_keeps_old_chain_sibling,
// redefine_unannotated_split_world_old_and_new_callers_coexist_sibling) FLIP:
// their coherent-stale residue is superseded (caller recompiled) — each already
// carries a flip note; `/qa` reconciles the disposition in the same change-set as
// the cure lands. NONE deleted or weakened (the "permanently-RED test for
// designed behaviour is wrong" ledger ruling: the flip note makes each fail
// loudly exactly when the cure lands, which is the intended signal).
// =============================================================================

// spec: repl/spec/18-redefinition.md §18.1–§18.2 — a blocked language-type
// change leaves the old callee and caller live and performs no dependent
// recompilation or special report.
#[test]
fn rejected_generic_change_does_not_recompile_callers() {
    let cap = repl_prims(
        "(defn id [x] x)\n\
         (defn gcall [x] (id (add-i64 x 1)))\n\
         (gcall 1)\n\
         (defn id [x] (add-i64 x 100))\n\
         (gcall 1)\n",
    )
    .assert_ok()
    .assert_stdout_contains("cannot redefine user/id")
    .assert_stdout_does_not_contain(":primitives/Int 102");
    assert_eq!(count(&cap.stdout, ":primitives/Int 2"), 2);
    let cap = cap
        .assert_stdout_does_not_contain("; stale:")
        .assert_stdout_does_not_contain("recompiled");
    drop(cap);
}

// spec: repl/spec/18-redefinition.md §18.1 — a same-language-type body edit
// patches its existing slot without recompiling dependents or printing a
// stale/recompiled/broken report.
#[test]
fn same_type_body_edit_late_binds_without_recompile_report() {
    let cap = repl_prims(
        "(defn f [:Int x] (add-i64 x 1))\n\
         (defn g [:Int x] (f x))\n\
         (g 1)\n\
         (defn f [:Int x] (add-i64 x 2))\n\
         (g 1)\n",
    )
    .assert_ok()
    .assert_stdout_contains(":primitives/Int 3") // late-bound new body (§18.2)
    .assert_stdout_does_not_contain("; stale:");
    for needle in ["recompiled", "broken"] {
        assert!(
            !any_report_line_contains(&cap.stdout, needle),
            "a body-only edit must not trigger a reload cascade `{needle}:` \
             section (the cure must not over-trigger); stdout={}",
            cap.stdout
        );
    }
    drop(cap);
}

// spec: repl/spec/18-redefinition.md §18.3 — reordering a concrete overload
// family's unchanged signature set is a same-type redefinition. Existing named
// callers of two disjoint signatures must keep their selected bodies.
#[test]
fn overload_family_clause_reorder_preserves_realized_named_callers() {
    let out = Cranelisp::repl_capture(
        "(defn f ([:primitives/String x :primitives/Int y] 7) ([:primitives/Int x :primitives/String y] 42))\n\
         (defn call-string-int [] (f \"s\" 0))\n\
         (defn call-int-string [] (f 0 \"s\"))\n\
         (call-string-int)\n\
         (call-int-string)\n\
         (defn f ([:primitives/Int x :primitives/String y] 42) ([:primitives/String x :primitives/Int y] 7))\n\
         (call-string-int)\n\
         (call-int-string)\n",
    );
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "overload-family reorder must leave the child successful; {details}"
    );
    assert_eq!(
        count(&out.stdout, " user/f ; defn"),
        2,
        "initial definition and replacement must each confirm the complete family; {details}"
    );
    assert_eq!(
        count(
            &out.stdout,
            ":(Fn [primitives/String primitives/Int] primitives/Int) user/f"
        ),
        2,
        "both family confirmations must include the String/Int signature; {details}"
    );
    assert_eq!(
        count(
            &out.stdout,
            ":(Fn [primitives/Int primitives/String] primitives/Int) user/f"
        ),
        2,
        "both family confirmations must include the Int/String signature; {details}"
    );
    assert_eq!(
        count(&out.stdout, ":primitives/Int 7"),
        2,
        "the string/Int caller must select body 7 before and after reorder; {details}"
    );
    assert_eq!(
        count(&out.stdout, ":primitives/Int 42"),
        2,
        "the Int/string caller must select body 42 before and after reorder; {details}"
    );
    for needle in ["; stale:", "recompiled", "broken"] {
        assert!(
            !out.stdout.contains(needle),
            "same-type family reordering must not report dependent recompilation `{needle}`; {details}"
        );
    }
}

// spec: repl/spec/18-redefinition.md §18.3 — control: the already-reordered
// family has the same unambiguous signature-to-body selection in a fresh
// session, without a redefinition transition.
#[test]
fn overload_family_already_reordered_fresh_session_control() {
    let out = Cranelisp::repl_capture(
        "(defn f ([:primitives/Int x :primitives/String y] 42) ([:primitives/String x :primitives/Int y] 7))\n\
         (defn call-string-int [] (f \"s\" 0))\n\
         (defn call-int-string [] (f 0 \"s\"))\n\
         (call-string-int)\n\
         (call-int-string)\n",
    );
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "fresh reordered overload family must leave the child successful; {details}"
    );
    assert_eq!(
        count(&out.stdout, ":primitives/Int 7"),
        1,
        "the fresh string/Int caller must select body 7; {details}"
    );
    assert_eq!(
        count(&out.stdout, ":primitives/Int 42"),
        1,
        "the fresh Int/string caller must select body 42; {details}"
    );
}

// spec: repl/spec/18-redefinition.md §18.3 — reordering a generic overload
// family's unchanged signatures is a same-type redefinition. The replacement
// must publish completely and preserve existing callers of both realized arms.
#[test]
fn generic_overload_family_reorder_preserves_realized_named_callers() {
    let out = Cranelisp::repl_capture(
        "(defn f ([:a x] 7) ([:a x :b y] 42))\n\
         (defn call-one [] (f 0))\n\
         (defn call-two [] (f 0 0))\n\
         (call-one)\n\
         (call-two)\n\
         (defn f ([:a x :b y] 42) ([:a x] 7))\n\
         (call-one)\n\
         (call-two)\n",
    );
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "generic overload-family reorder must leave the child successful; {details}"
    );
    assert!(
        !out.stdout.contains("Error:"),
        "the same-type replacement must be accepted before its callers are reused; {details}"
    );
    assert_eq!(
        count(&out.stdout, " user/f ; defn"),
        2,
        "initial definition and replacement must each confirm the complete generic family; {details}"
    );
    assert_eq!(
        count(&out.stdout, ":(Fn [a] primitives/Int) user/f"),
        2,
        "both family confirmations must include the one-argument generic signature; {details}"
    );
    assert_eq!(
        count(&out.stdout, ":(Fn [a b] primitives/Int) user/f"),
        2,
        "both family confirmations must include the two-argument generic signature; {details}"
    );
    assert_eq!(
        count(&out.stdout, ":primitives/Int 7"),
        2,
        "the realized one-argument caller must return 7 before and after reorder; {details}"
    );
    assert_eq!(
        count(&out.stdout, ":primitives/Int 42"),
        2,
        "the realized two-argument caller must return 42 before and after reorder; {details}"
    );
    for needle in ["; stale:", "recompiled", "broken"] {
        assert!(
            !out.stdout.contains(needle),
            "same-type generic-family reordering must not report a cascade `{needle}`; {details}"
        );
    }
}

// spec: repl/spec/18-redefinition.md §18.3 — control: the already-reordered
// generic family publishes completely and selects both arms in a fresh session.
#[test]
fn generic_overload_family_already_reordered_fresh_session_control() {
    let out = Cranelisp::repl_capture(
        "(defn f ([:a x :b y] 42) ([:a x] 7))\n\
         (defn call-one [] (f 0))\n\
         (defn call-two [] (f 0 0))\n\
         (call-one)\n\
         (call-two)\n",
    );
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "fresh reordered generic family must leave the child successful; {details}"
    );
    assert!(
        !out.stdout.contains("Error:"),
        "fresh reordered generic family must be accepted; {details}"
    );
    assert_eq!(
        count(&out.stdout, " user/f ; defn"),
        1,
        "the fresh session must confirm one complete generic family; {details}"
    );
    assert_eq!(
        count(&out.stdout, ":(Fn [a] primitives/Int) user/f"),
        1,
        "the family confirmation must include the one-argument generic signature; {details}"
    );
    assert_eq!(
        count(&out.stdout, ":(Fn [a b] primitives/Int) user/f"),
        1,
        "the family confirmation must include the two-argument generic signature; {details}"
    );
    assert_eq!(
        count(&out.stdout, ":primitives/Int 7"),
        1,
        "the fresh one-argument caller must return 7; {details}"
    );
    assert_eq!(
        count(&out.stdout, ":primitives/Int 42"),
        1,
        "the fresh two-argument caller must return 42; {details}"
    );
}

// spec: repl/spec/18-redefinition.md §18.1–§18.2 — a macro clause's
// ordinary call edge blocks an incompatible helper replacement, but the
// diagnostic reports the authored macro parent exactly once and never leaks
// its private clause key. QA allocation: tests/plan/s121-test-plan.md GR-6.
#[test]
fn macro_clause_blocker_is_reported_as_its_authored_parent() {
    let cap = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::None)
        .file(
            "helper.cl",
            "(import [macros [*]])\n\
             (defn bump [:Sexp s] (SexpInt 42))\n",
        )
        .file(
            "mac.cl",
            "(import [helper [bump]])\n\
             (defmacro wrap [a] (bump a))\n",
        )
        .stdin(
            "(import [mac [wrap]])\n\
             (wrap 41)\n\
             /mod helper\n\
             (defn bump [:SList s] (SexpInt 99))\n\
             (bump (SexpInt 1))\n\
             /quit\n",
        )
        .output();
    let cap = cap
        .assert_stdout_contains("cannot redefine helper/bump")
        .assert_stdout_contains("blocking dependents: mac/wrap")
        .assert_stdout_contains("mac/wrap")
        .assert_stdout_contains("SexpInt 42")
        .assert_no_internal_artifacts();
    assert_eq!(
        count(&cap.stdout, "mac/wrap"),
        1,
        "multiple private clauses of one macro must deduplicate to its authored parent; stdout:\n{}",
        cap.stdout
    );
    drop(cap);
}

// spec: repl/spec.md §18.8 / §14.4 — the CS-3 error-blocked floor is
// LIFTABLE by repair, never a lockout (the 0489 floor). S103 Wave-4 /review
// FINDING 5 (recovery leg, verified behaviorally per
// feedback_verify_fix_not_symptom_absence — not just absence-of-crash). A T1
// downgrade (generalizing `id` redefined to a CONCRETE `String -> Int`) makes
// the compiled caller `g` (which passes an `Int`) a genuine type mismatch, so
// the module reload FAILS and the turn enters §14.4 error-blocked. The user
// then re-defines `g` as the repair, the block LIFTS, and `g` runs again. This
// exercises the full round-trip: downgrade → reload-fail → block → refuse →
// repair → lift → run — and the session exits cleanly (never a lockout or exit).
#[test]
fn rejected_generic_change_does_not_enter_error_blocked_state() {
    let cap = repl_prims(
        "(defn id [x] x)\n\
         (defn g [:Int y] (id (add-i64 y 1)))\n\
         (g 1)\n\
         (defn id [:String s] (str-len s))\n\
         (g 5)\n\
         (defn g [:Int y] (add-i64 y 100))\n\
         (g 5)\n",
    )
    .assert_ok()
    .assert_stdout_contains("cannot redefine user/id")
    .assert_stdout_contains(":primitives/Int 6")
    .assert_stdout_does_not_contain("has errors");
    let cap = cap.assert_stdout_contains(":primitives/Int 105");
    drop(cap);
}

// =============================================================================
// S103 increment-II — L-S1 session-history preamble grid on the REDEFINITION
// surface (qa plan `tests/plan/s103-test-plan.md` §1.6; FIXME 0499 L-S1). A
// redefinition outcome (body-only late-binding, defn confirmation) MUST be
// invariant to what preceded it in the session — the generalization to the
// surfaces 6a did NOT burn. GREEN-expected; a RED is a real history-sensitivity
// defect. Companion of the repl_introspection.rs L-S1 grid.
// =============================================================================

/// The L-S1 preamble grid (redefinition surface).
const LS1_PREAMBLES: &[(&str, &str)] = &[
    ("empty", ""),
    ("bare_lookup", "add-i64\n"),
    ("expression_turn", "(add-i64 1 2)\n"),
    ("prior_failed_turn", "(undefined-symbol-xyz 1)\n"),
    ("reset", "/reset\n"),
];

/// Run `body` under each preamble (PrimitivesOnly REPL) and assert `needle`
/// appears in stdout regardless of session history.
fn assert_preamble_invariant(body: &str, needle: &str) {
    for (label, pre) in LS1_PREAMBLES {
        let cap = repl_prims(&format!("{pre}{body}"));
        assert!(
            cap.stdout.contains(needle),
            "L-S1 preamble `{label}`: expected `{needle}` in stdout regardless \
             of session history; stdout:\n{}\nstderr:\n{}",
            cap.stdout,
            cap.stderr
        );
    }
}

// spec: repl/spec.md §18.2 — a body-only redefinition late-binds the new body
// regardless of session history (the caller sees the new result).
#[test]
fn ls1_body_only_redefinition_late_binds_invariant_to_session_history() {
    assert_preamble_invariant(
        "(defn f [:Int x] (add-i64 x 1))\n\
         (defn g [:Int x] (f x))\n\
         (g 10)\n\
         (defn f [:Int x] (add-i64 x 2))\n\
         (g 10)\n",
        ":primitives/Int 12",
    );
}

// spec: repl/spec.md §1.3 — a defn confirmation names the qualified symbol
// regardless of session history.
#[test]
fn ls1_defn_confirmation_invariant_to_session_history() {
    assert_preamble_invariant("(defn h [:Int x] (add-i64 x 7))\n", "user/h");
}

// spec: repl/spec.md §18.1 — a fresh definition-and-call answers correctly
// regardless of session history (the coherent-execution baseline).
#[test]
fn ls1_fresh_definition_and_call_invariant_to_session_history() {
    assert_preamble_invariant(
        "(defn k [:Int x] (add-i64 x 5))\n(k 1)\n",
        ":primitives/Int 6",
    );
}

// =============================================================================
// S106 — L-S1 GENERALIZATION to the redefinition/cascade report surface (FIXME
// 0499). Extends the grid to the §18.1.1 downgrade-report shape under the
// {prior failed turn, /reset} preambles, plus the +neg no-`__expr`-noise guard.
// GREEN-expected robustness guards.
// =============================================================================

/// Run `body` under each preamble and assert `needle` is ABSENT from stdout
/// regardless of session history (the negative complement of
/// `assert_preamble_invariant`).
fn assert_preamble_invariant_absent(body: &str, needle: &str) {
    for (label, pre) in LS1_PREAMBLES {
        let cap = repl_prims(&format!("{pre}{body}"));
        assert!(
            !cap.stdout.contains(needle)
                && (needle != "__expr" || !cap.stdout.contains("(expression)")),
            "L-S1 preamble `{label}`: `{needle}` MUST NOT appear regardless of \
             session history; stdout:\n{}\nstderr:\n{}",
            cap.stdout,
            cap.stderr
        );
    }
}

// spec: repl/spec/18-redefinition.md §18.1 — a same-language-type body edit
// late-binds through an existing caller under every session-history preamble.
#[test]
fn ls1_same_type_late_binding_invariant_to_session_history() {
    assert_preamble_invariant(
        "(defn base [:Int x] (add-i64 x 1))\n\
         (defn caller [:Int x] (base x))\n\
         (caller 10)\n\
         (defn base [:Int x] (add-i64 x 100))\n\
         (caller 10)\n",
        ":primitives/Int 110",
    );
}

// spec: repl/spec/18-redefinition.md §18.1 — same-type redefinition produces no
// special report and therefore cannot leak the synthetic `__expr` name.
#[test]
fn ls1_same_type_redefinition_no_expr_noise_neg() {
    assert_preamble_invariant_absent(
        "(defn base [:Int x] (add-i64 x 1))\n\
         (defn caller [:Int x] (base x))\n\
         (caller 10)\n\
         (defn base [:Int x] (add-i64 x 100))\n\
         (caller 10)\n",
        "__expr",
    );
}

// =============================================================================
// S121 guarded publication — the first replacement for the retired dependent-
// recompilation transaction. These cells deliberately distinguish admission
// from compensation: an incompatible proposal is refused while the old world
// is still intact, rather than published and repaired afterward.
// QA allocation: tests/plan/s121-test-plan.md GR-2.
// =============================================================================

// spec: repl/spec/18-redefinition.md §18.1–§18.2 — a settled direct caller
// blocks a language-type-changing replacement. The diagnostic fields are
// ordered, and rejection preserves both the old callee and its caller.
#[test]
fn type_change_with_direct_caller_is_rejected_before_publication() {
    let cap = repl_prims(
        "(defn f [:Int x] (add-i64 x 1))\n\
         (defn z-call [:Int y] (f y))\n\
         (defn a-value [] f)\n\
         (defn transitive [:Int y] (z-call y))\n\
         (defn unrelated [:Int y] (add-i64 y 10))\n\
         (z-call 1)\n\
         (defn f [:String s] (str-len s))\n\
         (f 2)\n\
         (z-call 2)\n",
    );

    let ordered = [
        "cannot redefine user/f",
        "old language type: (Fn [primitives/Int] primitives/Int)",
        "proposed language type: (Fn [primitives/String] primitives/Int)",
        "blocking dependents: user/a-value, user/z-call",
        "retain the old type or introduce a new name",
    ];
    let mut cursor = 0;
    for needle in ordered {
        let Some(relative) = cap.stdout[cursor..].find(needle) else {
            panic!(
                "missing ordered guarded-redefinition field `{needle}`; stdout:\n{}\nstderr:\n{}",
                cap.stdout, cap.stderr
            );
        };
        cursor += relative + needle.len();
    }

    assert_eq!(
        count(&cap.stdout, ":primitives/Int 3"),
        2,
        "both the rejected target's old body and its caller must remain live; stdout:\n{}",
        cap.stdout
    );
    assert!(
        !cap.stdout.contains(":primitives/Int 1"),
        "the rejected String body must never become live; stdout:\n{}",
        cap.stdout
    );
}

// spec: repl/spec/18-redefinition.md §18.2 — direct recursion is not an
// external blocker, whereas a distinct mutually-recursive sibling is.
// QA allocation: tests/plan/s121-test-plan.md GR-3.
#[test]
fn self_edge_does_not_block_but_mutual_sibling_does() {
    let self_only = repl_prims(
        "(defn f [:Int x] (if (eq-i64 x 0) 0 (f (sub-i64 x 1))))\n\
         (defn f [:String s] (str-len s))\n\
         (f \"four\")\n",
    )
    .assert_ok()
    .assert_stdout_contains(":primitives/Int 4")
    .assert_stdout_does_not_contain("blocking dependents:");
    drop(self_only);

    let mutual = repl_prims(
        "(begin\n\
           (defn left [:Int x] (if (eq-i64 x 0) 0 (right (sub-i64 x 1))))\n\
           (defn right [:Int x] (if (eq-i64 x 0) 0 (left (sub-i64 x 1)))))\n\
         (defn left [:String s] (str-len s))\n\
         (left 1)\n",
    )
    .assert_stdout_contains("cannot redefine user/left")
    .assert_stdout_contains("blocking dependents: user/right")
    .assert_stdout_contains(":primitives/Int 0");
    drop(mutual);
}

// spec: repl/spec/18-redefinition.md §18.2 — concrete realizations of one
// generic dependent normalize to its authored definition. Multiple realized
// types therefore cannot duplicate or hide that blocker. QA allocation:
// tests/plan/s121-test-plan.md GR-3.
#[test]
fn generic_realizations_report_one_authored_blocker() {
    let cap = repl_prims(
        "(defn f [:Int x] (add-i64 x 1))\n\
         (defn generic [x] (f 1))\n\
         (generic 1)\n\
         (generic \"two\")\n\
         (defn f [:String s] (str-len s))\n\
         (f 2)\n",
    )
    .assert_stdout_contains("cannot redefine user/f")
    .assert_stdout_contains("blocking dependents: user/generic")
    .assert_stdout_contains(":primitives/Int 3");
    let blocker_line = cap
        .stdout
        .lines()
        .find(|line| line.contains("blocking dependents:"))
        .unwrap_or_default();
    assert_eq!(
        blocker_line.matches("user/generic").count(),
        1,
        "realizations must deduplicate to one authored blocker; line={blocker_line}"
    );
}

// spec: repl/spec/18-redefinition.md §18.1–§18.2 — absent a blocking
// dependent, a language-type-changing replacement publishes normally.
// QA allocation: tests/plan/s121-test-plan.md GR-2.
#[test]
fn caller_free_type_change_publishes() {
    let cap = repl_prims(
        "(defn f [:Int x] (add-i64 x 1))\n\
         (f 1)\n\
         (defn f [:String s] (str-len s))\n\
         (f \"four\")\n",
    )
    .assert_ok()
    .assert_stdout_contains(":primitives/Int 2")
    .assert_stdout_contains(":primitives/Int 4")
    .assert_stdout_does_not_contain("blocking dependents:");
    drop(cap);
}

// spec: repl/spec/18-redefinition.md §18.1, §18.4 — callable and macro
// visibility is immutable in both directions during live redefinition. The
// rejected proposal cannot displace the old definition. QA allocation:
// tests/plan/s121-test-plan.md GR-5.
#[test]
fn live_redefinition_rejects_callable_and_macro_visibility_changes() {
    let cells = [
        (
            "defn public-to-private",
            "(defn f [:Int x] (add-i64 x 1))\n\
             (defn- f [:Int x] (add-i64 x 100))\n\
             (f 1)\n",
            ":primitives/Int 2",
        ),
        (
            "defn private-to-public",
            "(defn- f [:Int x] (add-i64 x 1))\n\
             (defn f [:Int x] (add-i64 x 100))\n\
             (f 1)\n",
            ":primitives/Int 2",
        ),
        (
            "defmacro public-to-private",
            "(defmacro m [x] x)\n\
             (defmacro- m [x] (macros/SexpInt 100))\n\
             (m 2)\n",
            ":primitives/Int 2",
        ),
        (
            "defmacro private-to-public",
            "(defmacro- m [x] x)\n\
             (defmacro m [x] (macros/SexpInt 100))\n\
             (m 2)\n",
            ":primitives/Int 2",
        ),
    ];

    for (label, source, old_result) in cells {
        let cap = repl_prims(source);
        assert!(
            cap.stdout.contains("declaration visibility cannot change")
                && cap.stdout.contains(old_result),
            "{label}: visibility change must be rejected and old definition retained; stdout:\n{}\nstderr:\n{}",
            cap.stdout,
            cap.stderr
        );
        assert!(
            !cap.stdout.contains(":primitives/Int 100"),
            "{label}: rejected definition must never run; stdout:\n{}",
            cap.stdout
        );
    }
}

// spec: repl/spec/18-redefinition.md §18.1 — P-18: a template-only caller blocks a type change.
#[test]
fn template_only_caller_refuses_language_type_change_keeps_prior_callable() {
    let out =
        repl_prims("(defn f [x] x)\n(defn g [x] (f x))\n(defn f [x] (add-i64 x 1))\n(f true)\n")
            .assert_ok();
    out.assert_stdout_contains("cannot redefine user/f")
        .assert_stdout_contains("blocking dependents: user/g")
        .assert_stdout_contains(":primitives/Bool true");
}

// spec: repl/spec/18-redefinition.md §18.1 — P-18 control: no caller admits the change.
#[test]
fn caller_free_language_type_change_is_admitted_control() {
    repl_prims("(defn f [x] x)\n(defn f [x] (add-i64 x 1))\n(f 9)\n")
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 10")
        .assert_stdout_does_not_contain("cannot redefine");
}

// spec: repl/spec/18-redefinition.md §18.2 — P-18: generic body edit reaches compiled caller.
#[test]
fn generic_same_type_body_edit_reaches_compiled_caller() {
    repl_prims("(defn f [x] 7)\n(defn g [] (f 0))\n(g)\n(defn f [x] 42)\n(g)\n")
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 7")
        .assert_stdout_contains(":primitives/Int 42")
        .assert_stdout_does_not_contain("cannot redefine");
}

// spec: repl/spec/18-redefinition.md §18.2 — P-18's concrete twin.
#[test]
fn concrete_same_type_body_edit_reaches_compiled_caller_control() {
    repl_prims("(defn f [:Int x] 7)\n(defn g [] (f 0))\n(g)\n(defn f [:Int x] 42)\n(g)\n")
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 7")
        .assert_stdout_contains(":primitives/Int 42")
        .assert_stdout_does_not_contain("cannot redefine");
}

fn s124_mode_redefinition(kind: &str, moves_off: bool) {
    let (old, changed, same, call, key) = match kind {
        "generic" => (
            "(defn f [v] (let [x (vec-get v 0)] v))",
            "(defn f [:(Vec a) v] :(Vec a) [])",
            "(defn f [v] (let [x (vec-get v 0) w v] w))",
            "f",
            "f",
        ),
        "impl" => (
            "(impl Change String (defn change [v] (str-len v)))",
            "(impl Change String (defn change [v] (str-len (trim v))))",
            "(impl Change String (defn change [v] (let [w v] (str-len w))))",
            "change",
            "Change.change",
        ),
        _ => (
            "(defn f [:(Vec Int) v] v)",
            "(defn f [:(Vec Int) v] [1])",
            "(defn f [:(Vec Int) v] (let [w v] w))",
            "f",
            "f",
        ),
    };
    let prefix = if kind == "impl" {
        "(deftrait Change (change [self] Int))\n"
    } else {
        ""
    };
    let (callers, arg) = if kind == "impl" {
        ("(defn direct [:String v] (change v))\n(defn hold [] change)\n(defn indirect [:String v] (let [k (hold)] (k v)))\n".to_owned(), "\" x \"")
    } else {
        (
            format!(
                "(defn direct [v] (vec-len ({call} v)))\n(defn hold [] {call})\n(defn indirect [v] (let [k (hold)] (vec-len (k v))))\n"
            ),
            "[1 2 3]",
        )
    };
    let calls = format!("(direct {arg})\n(indirect {arg})\n");
    let after_value = if kind == "generic" { 0 } else { 1 };
    let expected_after = format!(":primitives/Int {after_value}");
    let before = format!("(import [primitives [*]])\n{prefix}{old}\n{callers}{calls}");
    let turns = format!("{before}{changed}\n{calls}");
    let cr = Cranelisp::new()
        .env("CRANELISP_OWNERSHIP_TRACE", "1")
        .env("CRANELISP_RC_DEC_CHECK", "1");
    let cr = if moves_off {
        cr.env("CRANELISP_NO_OWNERSHIP", "1")
    } else {
        cr
    };
    let out = cr.stdin(&turns).output().assert_ok();
    assert!(
        !out.stdout.contains("Error:"),
        "redefinition must publish without errors: {}",
        out.stdout
    );
    let witness = if moves_off {
        Some(
            Cranelisp::new()
                .env("CRANELISP_OWNERSHIP_TRACE", "1")
                .stdin(&turns)
                .output(),
        )
    } else {
        None
    };
    let trace = witness.as_ref().unwrap_or(&out);
    let summaries: std::collections::BTreeSet<_> = trace
        .stderr
        .lines()
        .filter(|line| {
            line.split(": modes=").next().is_some_and(|head| {
                let head = head.trim();
                head == key
                    || head.starts_with(&format!("{key}$"))
                    || head.contains(&format!("user/{key} "))
            }) && line.contains(": modes=")
        })
        .map(|line| {
            line.split(": modes=")
                .nth(1)
                .unwrap()
                .split(" spark_ops=")
                .next()
                .unwrap()
        })
        .collect();
    {
        assert!(
            summaries.len() >= 2,
            "premise: different inferred summaries for {key}: {}{}",
            out.stdout,
            out.stderr
        );
    }
    assert!(
        !out.stdout.contains("cannot redefine"),
        "same language type must publish: {}",
        out.stdout
    );
    assert!(
        count(&out.stdout, &expected_after) >= 2,
        "direct and old-compiled value routes must see new body: {}",
        out.stdout
    );
    eprintln!("saved source: {}", out.read_tmp("user.cl"));
    let restart = out
        .run_again()
        .cli_flag("--no-cache")
        .stdin(&calls)
        .output()
        .assert_ok();
    assert!(
        count(&restart.stdout, &expected_after) >= 2,
        "restart agrees: {}",
        restart.stdout
    );
    use helpers::marginal::{Child, MarginalPair};
    let mk = |replacement: &str| {
        let turns = format!("{before}{replacement}\n{calls}");
        let c = Child::repl(&turns).env("CRANELISP_RC_DEC_CHECK", "1");
        if moves_off {
            c.env("CRANELISP_NO_OWNERSHIP", "1")
        } else {
            c
        }
    };
    MarginalPair::new(
        "same-language-type replacement with different inferred modes",
        mk(same),
        mk(changed),
    )
    .measure()
    .assert_balanced("publication must not change release accounting of live callers");
}

// spec: repl/spec/18-redefinition.md §18.1, §18.7 — T-D7 / T-D7-b, old-compiled fn-as-value route
// fixed=S124/7cceedc4 — the same-type mode gate formerly refused this replacement.
#[test]
fn s124_d7_single_moves_on() {
    s124_mode_redefinition("single", false);
}

// spec: repl/spec/18-redefinition.md §18.1, §18.7 — T-D7 / T-D7-b, old-compiled fn-as-value route
// fixed=S124/7cceedc4 — the same-type mode gate formerly refused this replacement.
#[test]
fn s124_d7_single_moves_off() {
    s124_mode_redefinition("single", true);
}

// spec: repl/spec/18-redefinition.md §18.1, §18.7 — T-D7 / T-D7-b, old-compiled fn-as-value route
// fixed=S124/7cceedc4 — the same-type mode gate formerly refused this replacement.
#[test]
fn s124_d7_generic_moves_on() {
    s124_mode_redefinition("generic", false);
}

// spec: repl/spec/18-redefinition.md §18.1, §18.7 — T-D7 / T-D7-b, old-compiled fn-as-value route
// fixed=S124/7cceedc4 — the same-type mode gate formerly refused this replacement.
#[test]
fn s124_d7_generic_moves_off() {
    s124_mode_redefinition("generic", true);
}

// spec: repl/spec/18-redefinition.md §18.1, §18.7 — T-D7 / T-D7-b, old-compiled fn-as-value route
// fixed=S124/7cceedc4 — impl-method fence: this twin already passed before the gate was removed.
#[test]
fn s124_d7_impl_moves_on() {
    s124_mode_redefinition("impl", false);
}

// spec: repl/spec/18-redefinition.md §18.1, §18.7 — T-D7 / T-D7-b, old-compiled fn-as-value route
// fixed=S124/7cceedc4 — impl-method fence: this twin already passed before the gate was removed.
#[test]
fn s124_d7_impl_moves_off() {
    s124_mode_redefinition("impl", true);
}

fn s124_slot_redefinition(loaded: bool) {
    let definitions = "(import [primitives [Int add-i64]])\n\
        (defn af [:Int n] n)\n\
        (defn hof [:(Fn [Int] Int) h] (h 1))\n\
        (defn usev [] (hof af))\n\
        (defn used [] (af 1))\n";
    let calls = "(usev)\n(used)\n(defn af [:Int n] (add-i64 n 100))\n(usev)\n(used)\n";
    let cr = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .env("CRANELISP_NO_LENIENT", "1");
    let cr = if loaded {
        cr.file("app.cl", definitions)
            .cli_flag("app.cl")
            .stdin(calls)
    } else {
        cr.stdin(&format!("{definitions}{calls}"))
    };
    let out = cr.output().assert_ok();
    let values: Vec<_> = helpers::e2e::repl_output_lines(&out.stdout)
        .into_iter()
        .filter_map(|line| {
            line.strip_prefix(":primitives/Int ")
                .and_then(|s| s.parse::<i64>().ok())
        })
        .collect();
    assert_eq!(
        values,
        [1, 1, 101, 101],
        "direct and value routes after replacement: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: repl/spec.md §18
// defect: class=slot-bypass locus=crates/cranelisp-backend/src/compiler/control_flow/fn_as_value.rs::emit_wrapper_call found=S124 owner=/dev fixed=S124/1238b31c
// ACT-1088: the loaded function value kept calling the old body after replacement.
#[test]
fn s124_1088_loaded_value_redefinition_subject() {
    s124_slot_redefinition(true);
}

// spec: repl/spec.md §18
#[test]
fn s124_1088_prompt_value_redefinition_control() {
    s124_slot_redefinition(false);
}

fn s130_capture(forms: &str, expression: &str, mode: &str) -> helpers::e2e::CrOutput {
    let cr = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .env("CRANELISP_NO_LENIENT", "1");
    if mode == "repl" {
        cr.stdin(&format!("{forms}\n{expression}\n/quit\n"))
            .output()
    } else {
        let cr = cr.user(&format!(
            "{forms}\n(defn main [] (primitives/pure {expression}))\n"
        ));
        if mode == "link" {
            cr.link_then_run("user.cl").output()
        } else {
            cr.run("user.cl").output()
        }
    }
}
fn s130_value(out: &helpers::e2e::CrOutput, mode: &str, n: i32) -> bool {
    let text = format!("{}{}", out.stdout, out.stderr);
    !text.to_lowercase().contains("error")
        && if mode == "repl" {
            out.status.success() && out.stdout.contains(&format!(":primitives/Int {n}"))
        } else {
            out.status.code() == Some(n)
        }
}
fn s130_refusal(out: &helpers::e2e::CrOutput, names: &[&str]) -> bool {
    let t = format!("{}{}", out.stdout, out.stderr);
    let diagnostics = t
        .lines()
        .filter(|l| l.to_lowercase().contains("error"))
        .collect::<Vec<_>>()
        .join("\n");
    !diagnostics.is_empty()
        && names.iter().all(|n| {
            if *n == "error" {
                diagnostics.to_lowercase().contains(n)
            } else {
                diagnostics.contains(n)
            }
        })
        && !t.contains("codegen")
}
fn s130_record(errors: &mut Vec<String>, label: &str, ok: bool, out: &helpers::e2e::CrOutput) {
    eprintln!("{label}: {:?}\n{}\n{}", out.status, out.stdout, out.stderr);
    if !ok {
        errors.push(format!(
            "{label}: {:?}\n{}\n{}",
            out.status, out.stdout, out.stderr
        ));
    }
}

// spec: spec/07-traits.md §7.1.6; repl/spec/18-redefinition.md §18.6
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/registry found=S130 owner=/dev
#[test]
fn retrait_renamed_binder_is_accepted() {
    let forms = r#"(deftype (Box a) (Box [:a v]))
(deftrait (Functor f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))
(impl (Functor f) (Functor Box) (defn fmap [g x] (match x [(Box v) (Box (g v))])))
(deftrait (Functor f) (fmap [:(Fn [a] b) g :(f a) x] (f b)))
(deftrait (Functor g) (fmap [:(Fn [a] b) g :(g a) x] (g b)))"#;
    let o = s130_capture(
        forms,
        "(match (fmap (fn [v] (primitives/add-i64 v 1)) (Box 6)) [(Box v) v])",
        "repl",
    );
    assert!(s130_value(&o, "repl", 7), "{}{}", o.stdout, o.stderr);
}

// spec: spec/07-traits.md §7.1.6; repl/spec/18-redefinition.md §18.6
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/registry found=S130 owner=/dev
#[test]
fn retrait_moved_binder_neg() {
    let mut errors = Vec::new();
    for changed in [
        r#"(deftrait (Tw f) (tw [:(f a) x :(Fn [a] b) g] (f a)))"#,
        r#"(deftrait (Tw f) (tw [:(Fn [a] b) g :(f a) x] (f b)))"#,
    ] {
        let o = s130_capture(
            "(deftrait (Tw f) (tw [:(f a) x :(Fn [a] b) g] (f b)))",
            &format!("/sig tw\n{changed}\n/sig tw"),
            "repl",
        );
        let parts: Vec<_> = helpers::regex::compiler::prompt_fragment()
            .split(&o.stdout)
            .collect();
        s130_record(
            &mut errors,
            "changed binder relation refused and original signature retained",
            s130_refusal(&o, &["Tw"])
                && parts.get(2).map(|s| s.trim()) == parts.get(4).map(|s| s.trim()),
            &o,
        );
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/07-traits.md §7.1.6; repl/spec/18-redefinition.md §18.6
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/registry found=S130 owner=/dev
#[test]
fn retrait_changed_parameter_or_result_type_neg() {
    let mut errors = Vec::new();
    for changed in [
        "(deftrait Sz (sz [x :primitives/String n] primitives/Int))",
        "(deftrait Sz (sz [x :primitives/Int n] primitives/Bool))",
        "(deftrait Sz (sz [x :primitives/Int n z] primitives/Int))",
    ] {
        let o = s130_capture(
            &format!(
                "(deftype IB [:primitives/Int v])\n(deftrait Sz (sz [x :primitives/Int n] primitives/Int))\n(impl Sz IB (defn sz [x n] n))\n{changed}"
            ),
            "(sz (IB 1) 5)",
            "repl",
        );
        s130_record(
            &mut errors,
            "refused replacement retains dispatch",
            s130_refusal(&o, &["Sz"]) && o.stdout.contains(":primitives/Int 5"),
            &o,
        );
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/07-traits.md §7.1.6; repl/spec/18-redefinition.md §18.6
// defect: class=partial-record-update locus=crates/cranelisp-typecheck/src/traits/registry found=S130 owner=/dev
#[test]
fn retrait_docstring_updates_live_documentation() {
    let o = s130_capture(
        r#"(deftype IB [:primitives/Int v])
(deftrait Dc "first doc" (dm "m one" [x] primitives/Int))
(impl Dc IB (defn dm [x] 7))
(deftrait Dc "second doc" (dm "m two" [x] primitives/Int))"#,
        "Dc\n/doc Dc\ndm\n(dm (IB 0))",
        "repl",
    );
    let parts: Vec<_> = helpers::regex::compiler::prompt_fragment()
        .split(&o.stdout)
        .collect();
    let tail = parts.get(5..).unwrap_or(&[]).join("\n");
    assert!(
        s130_value(&o, "repl", 7)
            && parts.get(5).is_some_and(|t| t.contains("second doc"))
            && parts.get(6).is_some_and(|t| t.contains("second doc"))
            && tail.contains("m two")
            && !tail.contains("first doc")
            && !tail.contains("m one"),
        "{}",
        o.stdout
    );
}

// spec: spec/07-traits.md §7.1.6; repl/spec/18-redefinition.md §18.6
// defect: class=partial-record-update locus=crates/cranelisp-typecheck/src/traits/registry found=S130 owner=/dev
#[test]
fn retrait_default_body_is_the_template_for_later_impls() {
    let o = s130_capture(
        "(deftype A [:primitives/Int v])\n(deftype Bb [:primitives/Int v])\n(deftrait Dt (dt [x] 1))\n(impl Dt A)\n(deftrait Dt (dt [x] 2))\n(impl Dt Bb)",
        "(dt (Bb 0))\n(dt (A 0))",
        "repl",
    );
    assert!(
        s130_value(&o, "repl", 2) && o.stdout.contains(":primitives/Int 1"),
        "{}{}",
        o.stdout,
        o.stderr
    );
}

#[path = "helpers/s130.rs"]
mod s130_evidence;

// spec: repl/spec/18-redefinition.md §18.1, §18.7 — XM1, all existing realizations in importers follow redefinition.
// defect: class=partial-record-update locus=src/redefine.rs found=S130 owner=/dev
#[test]
fn s130_xm1_redefinition_updates_realizations_in_other_modules() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    for name in [
        "generic-function",
        "generic-impl",
        "two-level",
        "non-generic",
        "unused",
        "editor-save",
    ] {
        let is_impl = name == "generic-impl";
        let old = if is_impl {
            "(deftype (Box a) (Bx [:a v]))\n(deftrait G (gg [self] primitives/Int))\n(impl G (Box a) (defn gg [b] 1))\n"
        } else if name == "non-generic" {
            "(defn f [:primitives/Int x] 1)\n"
        } else {
            "(defn f [x] (let [y x] 1))\n(defn g [x] (f x))\n"
        };
        let new = old.replace(" 1)", " 2)");
        let import = if is_impl {
            "(import [m [Box Bx G gg]])"
        } else if name == "two-level" {
            "(import [m [g]])"
        } else {
            "(import [m [f]])"
        };
        let expr = if is_impl {
            "(gg (Bx 3))"
        } else if name == "two-level" {
            "(g 4)"
        } else {
            "(f 4)"
        };
        let unused = if is_impl {
            "(gg (Bx \"s\"))"
        } else if name == "two-level" {
            "(g \"s\")"
        } else if name == "non-generic" {
            "(f 5)"
        } else {
            "(f \"s\")"
        };
        let change = if is_impl {
            "(impl G (Box a) (defn gg [b] 2))"
        } else if name == "non-generic" {
            "(defn f [:primitives/Int x] 2)"
        } else {
            "(defn f [x] (let [y x] 2))"
        };
        let first = if name == "unused" { "0" } else { expr };
        let o = if name == "editor-save" {
            e::bare().file("m.cl", old).staged_output(&[
                helpers::e2e::Stage::Line(import),
                helpers::e2e::Stage::Line(first),
                helpers::e2e::Stage::Write("m.cl", new.as_bytes()),
                helpers::e2e::Stage::LineUntilOutput("/sh true", "[updated: m.cl]"),
                helpers::e2e::Stage::Line(expr),
                helpers::e2e::Stage::Line(unused),
            ])
        } else {
            e::bare()
                .file("m.cl", old)
                .stdin(&format!(
                    "{import}\n{first}\n/mod m\n{change}\n/mod user\n{expr}\n{unused}\n/quit\n"
                ))
                .output()
        };
        evidence.leg(
            &format!("XM1 {name} setup"),
            e::clean(e::turn(&o, 0))
                && e::value(e::turn(&o, 1), if name == "unused" { 0 } else { 1 }),
            &o,
        );
        let answer_turn = 5;
        let editor_answers: Vec<_> = o
            .stdout
            .split("[updated: m.cl]")
            .nth(1)
            .map(|tail| {
                ::regex::Regex::new(r"\d+\+\d+ms; \S+> ")
                    .unwrap()
                    .split(tail)
                    .filter(|part| part.contains(":primitives/Int"))
                    .collect()
            })
            .unwrap_or_default();
        let used = if name == "editor-save" {
            editor_answers.first().copied().unwrap_or("")
        } else {
            e::turn(&o, answer_turn)
        };
        let unused_answer = if name == "editor-save" {
            editor_answers.get(1).copied().unwrap_or("")
        } else {
            e::turn(&o, answer_turn + 1)
        };
        evidence.leg(
            &format!("XM1 {name} used type"),
            e::clean(used) && e::value(used, 2),
            &o,
        );
        evidence.leg(
            &format!("XM1 {name} unused type"),
            e::clean(unused_answer) && e::value(unused_answer, 2),
            &o,
        );
        let next = e::restart(o, expr);
        evidence.leg(
            &format!("XM1 {name} restart"),
            e::clean(&e::text(&next)) && e::value(&next.stdout, 2),
            &next,
        );
    }
    evidence.finish();
}

// spec: repl/spec/18-redefinition.md §18.6; repl/spec/15-session-persistence.md §15.2.1 — RT1, an inferred interface survives a refused trait replacement.
// defect: class=wrong-accept locus=src/redefine.rs found=S130 owner=/dev
#[test]
fn s130_rt1_retrait_preserves_inferred_interface_and_file() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    for live in [false, true] {
        let setup = format!(
            "(deftrait Z (zz [self] 7)) {}",
            if live {
                "(impl Z primitives/Int) (defn u [] (primitives/add-i64 1 (zz 3)))"
            } else {
                ""
            }
        );
        let expr = if live { "(u)" } else { "0" };
        let o = e::reentry(&setup, expr, "(deftrait Z (zz [self] \"abc\"))", expr);
        evidence.leg(
            &format!("RT1 live={live} setup"),
            e::clean(e::turn(&o, 0)) && e::value(e::turn(&o, 1), if live { 8 } else { 0 }),
            &o,
        );
        evidence.leg(
            &format!("RT1 live={live} refusal"),
            e::turn(&o, 3).to_lowercase().contains("error") && !e::turn(&o, 3).contains("internal"),
            &o,
        );
        evidence.leg(
            &format!("RT1 live={live} retained dispatch"),
            e::value(e::turn(&o, 4), if live { 8 } else { 0 }),
            &o,
        );
        evidence.leg(
            &format!("RT1 live={live} byte-identical"),
            e::preserved(&o),
            &o,
        );
        let next = e::restart(o, expr);
        evidence.leg(
            &format!("RT1 live={live} restart"),
            e::clean(&e::text(&next)) && e::value(&next.stdout, if live { 8 } else { 0 }),
            &next,
        );
        for (name, first, change, expected) in [
            (
                "same-type",
                "(deftrait Z (zz [self] 7))",
                "(deftrait Z (zz [self] 40))",
                41,
            ),
            (
                "renamed-parameter",
                "(deftrait Z (zz [self :a y] 7))",
                "(deftrait Z (zz [self :a w] 7))",
                7,
            ),
        ] {
            let setup = format!(
                "{first} {}",
                if live { "(impl Z primitives/Int)" } else { "" }
            );
            let after = if name == "same-type" {
                "(begin (impl Z primitives/Int) (primitives/add-i64 1 (zz 3)))"
            } else {
                "(begin (impl Z primitives/Int) (zz 3 4))"
            };
            let o = e::reentry(&setup, "0", change, after);
            evidence.leg(
                &format!("RT1 twin {name} live={live}"),
                e::clean(&e::text(&o)) && e::value(e::turn(&o, 4), expected),
                &o,
            );
            let next = e::restart(
                o,
                if name == "same-type" {
                    "(primitives/add-i64 1 (zz 3))"
                } else {
                    "(zz 3 4)"
                },
            );
            evidence.leg(
                &format!("RT1 twin {name} live={live} restart"),
                e::clean(&e::text(&next)) && e::value(&next.stdout, expected),
                &next,
            );
        }
    }
    evidence.finish();
}

const S130_HK_SETUP: &str = "(deftype (Box a) (Bx [:a v])) (deftrait (Fu f) (fm [:(Fn [a] b) g :(f a) x] (f b))) (impl (Fu f) (Fu Box) (defn fm [g x] (match x [(Bx v) (Bx (g v))])))";
const S130_HK_CALL: &str = "(match (fm (fn [v] (primitives/add-i64 v 1)) (Bx 3)) [(Bx v) v])";

// spec: repl/spec/18-redefinition.md §18.6; spec/07-traits.md §7.2 — HK1, an invalid higher-kinded default is refused without a panic.
// defect: class=wrong-diagnostic locus=crates/cranelisp-typecheck/src/traits/registry.rs found=S130 owner=/dev
#[test]
fn s130_hk1_retrait_with_higher_kinded_default_refused_cleanly() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    let change = "(deftrait (Fu f) (fm [:(Fn [a] b) g :(f a) x] x))";
    let control = e::bare().stdin(&format!("{change}\n/quit\n")).output();
    let phrase = "cannot have a default body";
    evidence.leg(
        "HK1 first declaration refusal control",
        e::text(&control).contains(phrase) && !e::text(&control).contains("panicked"),
        &control,
    );
    let o = e::reentry(S130_HK_SETUP, S130_HK_CALL, change, S130_HK_CALL);
    evidence.leg("HK1 setup", e::value(e::turn(&o, 1), 4), &o);
    evidence.leg(
        "HK1 clean refusal",
        e::turn(&o, 3).contains(phrase) && !e::text(&o).contains("panicked"),
        &o,
    );
    evidence.leg("HK1 prior impl", e::value(e::turn(&o, 4), 4), &o);
    evidence.finish();
}

// spec: repl/spec/15-session-persistence.md §15.2.3; repl/spec/18-redefinition.md §18.6 — HK2, saved state remains loadable across a higher-kinded binder rename.
// defect: class=partial-record-update locus=unattributed found=S130 owner=/dev
#[test]
fn s130_hk2_binder_rename_leaves_a_loadable_session() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    let o = e::reentry(
        S130_HK_SETUP,
        S130_HK_CALL,
        "(deftrait (Fu h) (fm [:(Fn [a] b) g :(h a) x] (h b)))",
        S130_HK_CALL,
    );
    // spec/05-definitions.md §5.4.4 permits the renamed constructor binder.
    evidence.leg(
        "HK2 accepted rename",
        e::clean(e::turn(&o, 3)) && e::value(e::turn(&o, 4), 4),
        &o,
    );
    evidence.leg(
        "HK2 saved renamed trait",
        o.read_tmp("user.cl").contains("(Fu h)"),
        &o,
    );
    let next = e::restart(o, S130_HK_CALL);
    evidence.leg(
        "HK2 new session loads and method answers",
        next.status.success() && e::clean(&e::text(&next)) && e::value(&next.stdout, 4),
        &next,
    );
    evidence.finish();
}

fn s130_rt2_leg(kind: &str) {
    use s130_evidence as e;
    if kind == "other-module" {
        let out = e::bare()
            .user("(import [tr [R present]])\n")
            .file("tr.cl", "(deftrait R (present [self] 7))\n")
            .file("m.cl", "(import [tr [R present]])\n(impl R primitives/Int)\n(defn probe [] (present 3))\n")
            .stdin("(m/probe)\n/sh cp user.cl before.cl\n/sh cp tr.cl before-tr.cl\n/mod tr\n(deftrait R (present [self] (primitives/str-len self)))\n(m/probe)\n919191\n/mod\n(m/probe)\n/quit\n")
            .output();
        let mut evidence = e::Evidence::default();
        let setup_ok = e::clean(e::turn(&out, 0)) && e::value(e::turn(&out, 0), 7);
        evidence.leg("RT2 other-module setup", setup_ok, &out);
        if !setup_ok {
            evidence.finish();
            return;
        }
        let t = e::turn(&out, 4);
        let ok = t.to_lowercase().contains("error")
            && t.contains("inherit")
            && t.contains("present")
            && t.contains("Int")
            && t.contains("module")
            && t.contains("m")
            && e::preserved(&out)
            && out.read_tmp("tr.cl") == out.read_tmp("before-tr.cl");
        evidence.leg(
            "RT2 other-module refusal names module and preserves both files",
            ok,
            &out,
        );
        if !ok {
            evidence.finish();
            return;
        }
        let cycle = e::turn(&out, 5);
        evidence.leg(
            "RT2 other-module cycle negative control",
            cycle.contains("circular dependency")
                && cycle.contains("tr -> m -> tr")
                && !cycle.contains("undefined variable"),
            &out,
        );
        evidence.leg(
            "RT2 other-module next-turn control",
            e::clean(e::turn(&out, 6)) && e::value(e::turn(&out, 6), 919191),
            &out,
        );
        evidence.leg(
            "RT2 other-module live copy from entry",
            e::clean(e::turn(&out, 8)) && e::value(e::turn(&out, 8), 7),
            &out,
        );
        let next = e::restart(out, "(m/probe)");
        evidence.leg(
            "RT2 other-module restart",
            e::clean(&e::text(&next)) && e::value(&next.stdout, 7),
            &next,
        );
        evidence.finish();
        return;
    }
    let (helpers, old, new, implementation, call, expected, accepted) = match kind {
        "target" => (
            "",
            "7",
            "(primitives/str-len self)",
            "(impl R primitives/Int)",
            "(present 3)",
            7,
            false,
        ),
        "bound" => (
            "(deftrait Sh (sh [self] primitives/String))",
            "\"opaque\"",
            "(sh self)",
            "(impl R primitives/Bool)",
            "(primitives/str-len (present true))",
            6,
            false,
        ),
        "ambiguous" => (
            "(defn amb [] [])",
            "7",
            "(let [k (amb)] 7)",
            "(impl R primitives/Int)",
            "(present 3)",
            7,
            false,
        ),
        "unending" => (
            "(deftype (Box a) (Bx [:a v])) (deftrait G (gg [self] primitives/Int)) (impl G (Box t) (defn gg [x] (gg (Bx x))))",
            "7",
            "(gg (Bx self))",
            "(impl R primitives/Int)",
            "(present 3)",
            7,
            false,
        ),
        "generic-bound" | "generic-bound-twin" => (
            "(deftype (Box a) (Bx [:a v])) (deftrait Sh (sh [self] primitives/String)) (impl Sh primitives/Bool (defn sh [x] \"b\")) (impl Sh (Box :Sh t) (defn sh [x] (match x [(Bx v) (sh v)])))",
            "\"o\"",
            "(sh self)",
            if kind == "generic-bound" {
                "(impl R (Box t)) (defn caller [] (present (Bx 3)))"
            } else {
                "(impl R (Box :Sh t)) (defn caller [] (present (Bx true)))"
            },
            "(primitives/str-len (caller))",
            1,
            kind == "generic-bound-twin",
        ),
        "override" => (
            "",
            "7",
            "(primitives/str-len self)",
            "(impl R primitives/Int (defn present [x] 9))",
            "(present 3)",
            9,
            true,
        ),
        "all-inherit" => (
            "",
            "7",
            "(primitives/add-i64 self 1)",
            "(impl R primitives/Int)",
            "(present 3)",
            7,
            true,
        ),
        "none" => ("", "7", "(primitives/str-len self)", "", "0", 0, true),
        _ => panic!("unknown RT2 leg"),
    };
    let first = format!("(deftrait R (present [self] {old}))");
    let change = format!("(deftrait R (present [self] {new}))");
    let setup = format!("{helpers}\n{first}\n{implementation}");
    let cr = e::bare().user(&setup);
    let expr = call;
    let out = cr
        .stdin(&format!(
            "{expr}\n/sh cp user.cl before.cl\n{change}\n{expr}\n/quit\n"
        ))
        .output();
    let mut evidence = e::Evidence::default();
    let setup_ok = e::clean(e::turn(&out, 0)) && e::value(e::turn(&out, 0), expected);
    evidence.leg(&format!("RT2 {kind} setup"), setup_ok, &out);
    if !setup_ok {
        evidence.finish();
        return;
    }
    let turn = e::turn(&out, 2);
    let refusal = turn.to_lowercase().contains("error")
        && turn.contains("inherit")
        && turn.contains("present")
        && turn.contains(if kind.starts_with("generic") {
            "Box"
        } else if kind == "bound" {
            "Bool"
        } else {
            "Int"
        })
        && (kind != "generic-bound" || (turn.contains("Sh") && turn.contains("type")));
    let subject_ok = if accepted {
        e::clean(turn)
    } else {
        refusal && e::preserved(&out)
    };
    evidence.leg(
        &format!(
            "RT2 {kind} {}",
            if accepted {
                "accepted"
            } else {
                "refused, named inheritor, unchanged bytes"
            }
        ),
        subject_ok,
        &out,
    );
    if !subject_ok {
        evidence.finish();
        return;
    }
    evidence.leg(
        &format!("RT2 {kind} live copy"),
        e::value(e::turn(&out, 3), expected),
        &out,
    );
    let next_expr = if kind == "all-inherit" {
        "(present 3)"
    } else {
        expr
    };
    let next = e::restart(out, next_expr);
    let next_n = if kind == "all-inherit" { 4 } else { expected };
    evidence.leg(
        &format!("RT2 {kind} restart"),
        e::clean(&e::text(&next)) && e::value(&next.stdout, next_n),
        &next,
    );
    if kind == "all-inherit" {
        let updated = next
            .run_again()
            .stdin("(impl R primitives/Int)\n(present 3)\n/quit\n")
            .output();
        evidence.leg(
            "RT2 all-inherit reentered impl",
            e::clean(&e::text(&updated)) && e::value(&updated.stdout, 4),
            &updated,
        );
    }
    evidence.finish();
}

// spec: repl/spec/18-redefinition.md §18.6 — RT2: target.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S130 owner=/dev
#[test]
fn s130_rt2_target() {
    s130_rt2_leg("target");
}

// spec: repl/spec/18-redefinition.md §18.6 — RT2: bound.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S130 owner=/dev
#[test]
fn s130_rt2_bound() {
    s130_rt2_leg("bound");
}

// spec: repl/spec/18-redefinition.md §18.6 — RT2: other-module.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S130 owner=/dev
#[test]
fn s130_rt2_other_module() {
    s130_rt2_leg("other-module");
}

// spec: repl/spec/18-redefinition.md §18.6; repl/spec/15-session-persistence.md §15.2.3 — RT2: restored inherited-default facts still guard re-entry.
#[test]
fn s130_rt2_other_module_cached_restart_refuses_edit() {
    use s130_evidence as e;
    let warm = e::bare()
        .user("(import [tr [R present]])\n")
        .file("tr.cl", "(deftrait R (present [self] 7))\n")
        .file(
            "m.cl",
            "(import [tr [R present]])\n(impl R primitives/Int)\n(defn probe [] (present 3))\n",
        )
        .stdin("(m/probe)\n/quit\n")
        .output();
    assert!(
        e::clean(&e::text(&warm)) && e::value(&warm.stdout, 7),
        "warm: {}",
        e::text(&warm)
    );
    let out = warm.run_again()
        .env("CRANELISP_MODULE_TRACE", "1")
        .stdin("(m/probe)\n/sh cp tr.cl before-tr.cl\n/mod tr\n(deftrait R (present [self] (primitives/str-len self)))\n/mod\n(m/probe)\n/quit\n")
        .output();
    let mut evidence = e::Evidence::default();
    let restored = ["tr", "m"].iter().all(|module| {
        out.stderr
            .contains(&format!("cache hit (.meta valid) for {module}\n"))
    });
    evidence.leg(
        "RT2 cached restart restores trait and inheritor",
        restored && e::value(e::turn(&out, 0), 7),
        &out,
    );
    let refusal = e::turn(&out, 3);
    evidence.leg(
        "RT2 cached restart refuses same edit from stored form",
        restored
            && refusal.contains("inherit")
            && refusal.contains("present")
            && refusal.contains("primitives/Int")
            && refusal.contains("module `m`")
            && out.read_tmp("tr.cl") == out.read_tmp("before-tr.cl"),
        &out,
    );
    evidence.leg(
        "RT2 cached restart keeps live result",
        e::clean(e::turn(&out, 5)) && e::value(e::turn(&out, 5), 7),
        &out,
    );
    evidence.finish();
}

// spec: repl/spec/18-redefinition.md §18.6 — RT2: override.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S130 owner=/dev
#[test]
fn s130_rt2_override() {
    s130_rt2_leg("override");
}

// spec: repl/spec/18-redefinition.md §18.6 — RT2: all-inherit.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S130 owner=/dev
#[test]
fn s130_rt2_all_inherit() {
    s130_rt2_leg("all-inherit");
}

// spec: repl/spec/18-redefinition.md §18.6 — RT2: none.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S130 owner=/dev
#[test]
fn s130_rt2_none() {
    s130_rt2_leg("none");
}

// spec: repl/spec/18-redefinition.md §18.6 — RT2: ambiguous.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S130 owner=/dev
#[test]
fn s130_rt2_ambiguous() {
    s130_rt2_leg("ambiguous");
}

// spec: repl/spec/18-redefinition.md §18.6 — RT2: unending.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S130 owner=/dev
#[test]
fn s130_rt2_unending() {
    s130_rt2_leg("unending");
}

// spec: repl/spec/18-redefinition.md §18.6 — RT2: generic-bound.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S130 owner=/dev
#[test]
fn s130_rt2_generic_bound() {
    s130_rt2_leg("generic-bound");
}

// spec: repl/spec/18-redefinition.md §18.6 — RT2: generic-bound-twin.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S130 owner=/dev
#[test]
fn s130_rt2_generic_bound_twin() {
    s130_rt2_leg("generic-bound-twin");
}

// spec: repl/spec/18-redefinition.md §18.6 — RT1: narrowing the inferred receiver is a type change even with the same result.
// defect: class=wrong-accept locus=src/redefine.rs found=S130 owner=/dev
#[test]
fn s130_rt1_narrowing_self_is_refused_without_writing() {
    use s130_evidence as e;
    let o = e::reentry(
        "(deftrait R (present [self] (let [k 1] self)))",
        "0",
        "(deftrait R (present [self] (primitives/add-i64 self 1)))",
        "0",
    );
    assert!(e::clean(e::turn(&o, 0)), "setup: {}", e::text(&o));
    let t = e::turn(&o, 3);
    assert!(
        t.to_lowercase().contains("error") && t.contains("type") && e::preserved(&o),
        "RT1 narrowed receiver: {}",
        e::text(&o)
    );
    let next = e::restart(
        o,
        "(begin (impl R primitives/Bool) (if (present true) 1 0))",
    );
    assert!(
        e::clean(&e::text(&next)) && e::value(&next.stdout, 1),
        "restart: {}",
        e::text(&next)
    );
}

// spec: repl/spec/18-redefinition.md §18.6 — RT1: changing applicability with the same fixed result and no inheritors is accepted.
#[test]
fn s130_rt1_same_result_different_applicability_without_inheritor_control() {
    use s130_evidence as e;
    let o = e::reentry(
        "(deftrait R (present [self] (primitives/add-i64 self 1)))",
        "0",
        "(deftrait R (present [self] (primitives/str-len self)))",
        "(begin (impl R primitives/String) (present \"abcd\"))",
    );
    assert!(
        e::clean(&e::text(&o)) && e::value(e::turn(&o, 4), 4),
        "RT1 same result: {}",
        e::text(&o)
    );
    let next = e::restart(o, "(present \"abcd\")");
    assert!(
        e::clean(&e::text(&next)) && e::value(&next.stdout, 4),
        "restart: {}",
        e::text(&next)
    );
}

fn s130_fr1_change(label: &str, old: &str, new: &str, calls: &[(&str, i32)], outside: bool) {
    use s130_evidence as e;
    let caller = if outside || label == "body/reorder" {
        "(defn caller [] (g 3))"
    } else {
        ""
    };
    let concrete_use = if old.contains("a :primitives/Int b") {
        "(g 3 4)"
    } else {
        ""
    };
    let initial = e::bare()
        .stdin(&format!("{old}\n{caller}\n(g 3)\n{concrete_use}\n/quit\n"))
        .output();
    assert!(
        e::clean(&e::text(&initial)) && e::value(&initial.stdout, 3),
        "FR1 setup: {}",
        e::text(&initial)
    );
    let before = initial.read_tmp("user.cl");
    let script = calls
        .iter()
        .map(|(c, _)| format!("{c}\n"))
        .collect::<String>();
    let out = initial
        .run_again()
        .stdin(&format!("{new}\n{script}/quit\n"))
        .output();
    eprintln!("FR1 {label}: {}", e::text(&out));
    if outside {
        assert!(
            out.stdout.contains(FR1_BLOCKED)
                && out.read_tmp("user.cl") == before
                && e::value(&out.stdout, 3),
            "FR1 outside: {}",
            e::text(&out)
        );
        for (index, (_, n)) in calls.iter().enumerate() {
            assert!(
                e::value(e::turn(&out, index + 1), *n),
                "FR1 old family: {}",
                e::text(&out)
            );
        }
        let next = e::restart(out, &script);
        assert!(
            e::clean(&e::text(&next)),
            "FR1 refused restart: {}",
            e::text(&next)
        );
        for (index, (_, n)) in calls.iter().enumerate() {
            assert!(
                e::value(e::turn(&next, index), *n),
                "FR1 refused restart: {}",
                e::text(&next)
            );
        }
        return;
    }
    // Stop this leg at the first refusal; later assertions require acceptance.
    assert!(e::clean(&e::text(&out)), "FR1 {label}: {}", e::text(&out));
    for (index, (_, n)) in calls.iter().enumerate() {
        assert!(
            e::value(e::turn(&out, index + 1), *n),
            "FR1 {label}: {}",
            e::text(&out)
        );
    }
    assert!(
        out.read_tmp("user.cl").contains(new),
        "FR1 saved: {}",
        out.read_tmp("user.cl")
    );
    let next = e::restart(out, &script);
    assert!(e::clean(&e::text(&next)), "FR1 restart: {}", e::text(&next));
    for (index, (_, n)) in calls.iter().enumerate() {
        assert!(
            e::value(e::turn(&next, index), *n),
            "FR1 restart: {}",
            e::text(&next)
        );
    }
    if label == "removed" || label == "plain" {
        let removed_call = if label == "removed" {
            "(g true)"
        } else {
            "(g 3 4)"
        };
        let removed = e::restart(next, removed_call);
        assert!(
            e::text(&removed).to_lowercase().contains("error") && !e::value(&removed.stdout, 3),
            "removed signature remains callable: {}",
            e::text(&removed)
        );
    }
}
const FR1_OLD: &str = "(defn g ([:primitives/Int p] p) ([:primitives/Int a :primitives/Int b] a))";
// spec: repl/spec/18-redefinition.md §18.3 — FR1 caller-free signature change.
// defect: class=wrong-reject locus=src/redefine.rs found=S130 owner=/dev
#[test]
fn s130_fr1_changed() {
    s130_fr1_change(
        "changed",
        FR1_OLD,
        "(defn g ([:primitives/Bool p] 9) ([:primitives/Int a :primitives/Int b] a))",
        &[("(g true)", 9), ("(g 3 4)", 3)],
        false,
    );
}
// spec: repl/spec/18-redefinition.md §18.3 — FR1 added signature.
// defect: class=wrong-reject locus=src/redefine.rs found=S130 owner=/dev
#[test]
fn s130_fr1_added() {
    s130_fr1_change(
        "added",
        FR1_OLD,
        "(defn g ([:primitives/Int p] p) ([:primitives/Int a :primitives/Int b] a) ([:primitives/Bool p] 9))",
        &[("(g true)", 9), ("(g 3)", 3)],
        false,
    );
}
// spec: repl/spec/18-redefinition.md §18.3 — FR1 removed clause, family stays a family.
// defect: class=wrong-reject locus=src/redefine.rs found=S130 owner=/dev
#[test]
fn s130_fr1_removed() {
    s130_fr1_change(
        "removed",
        "(defn g ([:primitives/Int p] p) ([:primitives/Int a :primitives/Int b] a) ([:primitives/Bool p] 9))",
        FR1_OLD,
        &[("(g 3)", 3), ("(g 3 4)", 3)],
        false,
    );
}
// spec: repl/spec/18-redefinition.md §18.3 — FR1 family becomes a plain function.
// defect: class=wrong-reject locus=src/redefine.rs found=S130 owner=/dev
#[test]
fn s130_fr1_plain() {
    s130_fr1_change(
        "plain",
        FR1_OLD,
        "(defn g [:primitives/Int p] p)",
        &[("(g 3)", 3)],
        false,
    );
}
// spec: repl/spec/18-redefinition.md §18.3 — FR1 mixed generic/concrete family.
// defect: class=wrong-reject locus=src/redefine.rs found=S130 owner=/dev
#[test]
fn s130_fr1_mixed() {
    s130_fr1_change(
        "mixed",
        "(defn g ([p] p) ([:primitives/Int a :primitives/Int b] a))",
        "(defn g ([p] p) ([:primitives/Bool a :primitives/Bool b] 9))",
        &[("(g 3)", 3), ("(g true false)", 9)],
        false,
    );
}
// spec: repl/spec/18-redefinition.md §18.3 — FR1 calls within the family do not block.
// defect: class=wrong-reject locus=src/redefine.rs found=S130 owner=/dev
#[test]
fn s130_fr1_sibling() {
    s130_fr1_change(
        "sibling",
        "(defn g ([:primitives/Int p] p) ([:primitives/Int a :primitives/Int b] (g a)))",
        "(defn g ([:primitives/Int p] p) ([:primitives/Bool a :primitives/Bool b] (g 9)))",
        &[("(g true false)", 9)],
        false,
    );
}
// spec: repl/spec/18-redefinition.md §18.1 — FR1 external caller refuses a signature change atomically.
#[test]
fn s130_fr1_outside_control() {
    s130_fr1_change(
        "outside",
        FR1_OLD,
        "(defn g ([:primitives/Bool p] 9) ([:primitives/Int a :primitives/Int b] a))",
        &[("(g 3)", 3), ("(g 3 4)", 3), ("(caller)", 3)],
        true,
    );
}
// spec: repl/spec/18-redefinition.md §18.3 — FR1 unchanged signature set accepts bodies and clause order.
#[test]
fn s130_fr1_body_reorder_control() {
    s130_fr1_change(
        "body/reorder",
        FR1_OLD,
        "(defn g ([:primitives/Int a :primitives/Int b] a) ([:primitives/Int p] 9))",
        &[("(g 3)", 9), ("(caller)", 9)],
        false,
    );
}
// spec: repl/spec/18-redefinition.md §18.3 — FR1 plain signature change control.
#[test]
fn s130_fr1_plain_change_control() {
    s130_fr1_change(
        "plain change",
        "(defn g [:primitives/Int p] p)",
        "(defn g [:primitives/Bool p] 9)",
        &[("(g true)", 9)],
        false,
    );
}
// spec: repl/spec/18-redefinition.md §18.3 — FR1 generic-only growth control.
#[test]
fn s130_fr1_generic_growth_control() {
    s130_fr1_change(
        "generic growth",
        "(defn g ([p] p) ([a b] a))",
        "(defn g ([p] p) ([a b] a) ([a b c] a))",
        &[("(g 3 4 5)", 3)],
        false,
    );
}

// spec: repl/spec/18-redefinition.md §18.1; spec/04-expressions.md §4.7 — FR1 a family called through a lambda value retains its external caller.
#[test]
fn s130_fr1_wrapped_value_caller_control() {
    use s130_evidence as e;
    let o = e::reentry(
        "(defn g ([:primitives/Int p] p) ([:primitives/Int a :primitives/Int b] a)) (defn caller [] (let [f (fn [x] (g x))] (f 3)))",
        "(caller)",
        "(defn g ([:primitives/Bool p] 9) ([:primitives/Int a :primitives/Int b] a))",
        "(caller)\n(g 3)\n(g 3 4)",
    );
    eprintln!("FR1 wrapped-value: {}", e::text(&o));
    assert!(
        e::value(e::turn(&o, 1), 3),
        "FR1 value setup: {}",
        e::text(&o)
    );
    assert!(
        e::turn(&o, 3).contains(FR1_BLOCKED) && e::preserved(&o),
        "FR1 value refusal: {}",
        e::text(&o)
    );
    for index in 4..7 {
        assert!(
            e::value(e::turn(&o, index), 3),
            "FR1 whole family: {}",
            e::text(&o)
        );
    }
}

const FR1_BLOCKED: &str = "cannot redefine user/g; old language type: {(Fn [primitives/Int primitives/Int] primitives/Int), (Fn [primitives/Int] primitives/Int)}; proposed language type: {(Fn [primitives/Bool] primitives/Int), (Fn [primitives/Int primitives/Int] primitives/Int)}; blocking dependents: user/caller; retain the old type or introduce a new name";

// spec: spec/07-traits.md §7.1.5; repl/spec/15-session-persistence.md §15.2.1 — DF8, a called declaration fixes a default independently of implementations.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits found=S130 owner=/dev
#[test]
fn s130_df8_called_default_result_survives_implementation_entry_and_restart() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    for (shape, support, body, implementation, twin, call, answer) in [
        (
            "declared",
            "(deftrait Sh (sh [self] primitives/String))",
            "(sh 3)",
            "(impl Sh primitives/Int (defn sh [x] \"s\"))",
            "\"abcd\"",
            "(primitives/str-len (pr true))",
            4,
        ),
        (
            "narrowed",
            "(deftrait Sh (sh [self] primitives/String))",
            "(let [k (primitives/add-i64 self 1)] (sh self))",
            "(impl Sh primitives/Int (defn sh [x] \"s\"))",
            "\"abcd\"",
            "(primitives/str-len (pr true))",
            4,
        ),
        (
            "boxed",
            "(deftype (Box a) (Bx [:a v]))\n(deftrait Sh (sh [self] primitives/String))",
            "(sh (Bx self))",
            "(impl Sh (Box a) (defn sh [x] \"s\"))",
            "\"abcd\"",
            "(primitives/str-len (pr true))",
            4,
        ),
        (
            "default",
            "(deftrait Y (yy [self] 7))",
            "(yy 3)",
            "(impl Y primitives/Int (defn yy [x] 8))",
            "9",
            "(pr true)",
            9,
        ),
        (
            "bounded-helper",
            "(deftrait Sh (sh [self] primitives/String))\n(defn relay [:Sh x] (sh x))",
            "(relay 3)",
            "(impl Sh primitives/Int (defn sh [x] \"s\"))",
            "\"abcd\"",
            "(primitives/str-len (pr true))",
            4,
        ),
    ] {
        for placement in [
            "absent",
            "before",
            "cluster",
            "after",
            "module-before",
            "module-after",
        ] {
            for wrong in [false, true] {
                let trait_form = format!("(deftrait R (pr [self] {body}))");
                let candidate = format!(
                    "(impl R primitives/Bool (defn pr [x] {}))",
                    if wrong {
                        if shape == "default" { "\"bad\"" } else { "5" }
                    } else {
                        twin
                    }
                );
                let mut cr = e::bare();
                let in_module = placement.starts_with("module-");
                let support_turns = if in_module {
                    cr = cr.file("world.cl", support).file(
                        "implementation.cl",
                        &format!("(import [world [*]])\n{implementation}"),
                    );
                    "(import [world [*]])".to_string()
                } else {
                    support.to_string()
                };
                let impl_turn = if in_module {
                    "(import [implementation [*]])"
                } else {
                    implementation
                };
                let before = if matches!(placement, "before" | "module-before") {
                    format!("{impl_turn}\n")
                } else {
                    String::new()
                };
                let after = if matches!(placement, "after" | "module-after") {
                    format!("{impl_turn}\n")
                } else {
                    String::new()
                };
                let initial = cr
                    .stdin(&format!("{support_turns}\n{before}{trait_form}\n/quit\n"))
                    .output();
                evidence.leg(
                    &format!("DF8 {shape} {placement} wrong={wrong} setup"),
                    initial.status.success() && e::clean(&e::text(&initial)),
                    &initial,
                );
                let saved = initial.read_tmp("user.cl");
                let entry = if placement == "cluster" {
                    format!("(begin {implementation} {candidate})")
                } else {
                    candidate.clone()
                };
                let o = initial
                    .run_again()
                    .stdin(&format!(
                        "{entry}\n818181\n{after}{}\n/quit\n",
                        if wrong { "919191" } else { call }
                    ))
                    .output();
                let candidate_turn = e::turn(&o, 0);
                let ok = if wrong {
                    candidate_turn.contains("does not conform")
                        && candidate_turn.contains("pr")
                        && (candidate_turn.contains(" at ") || candidate_turn.contains("user.cl:"))
                        && !o.read_tmp("user.cl").contains(&candidate)
                        && (placement != "absent" || o.read_tmp("user.cl") == saved)
                } else {
                    e::clean(&e::text(&o)) && e::value(&o.stdout, answer)
                };
                evidence.leg(
                    &format!("DF8 {shape} {placement} wrong={wrong} prompt"),
                    o.status.success()
                        && e::value(&o.stdout, 818181)
                        && ok
                        && (!matches!(placement, "after" | "module-after")
                            || e::clean(e::turn(&o, 2))),
                    &o,
                );
                let restart = e::restart(o, if wrong { "919191" } else { call });
                evidence.leg(
                    &format!("DF8 {shape} {placement} wrong={wrong} restart"),
                    restart.status.success()
                        && e::clean(&e::text(&restart))
                        && e::value(&restart.stdout, if wrong { 919191 } else { answer }),
                    &restart,
                );
                let forms = format!("{support_turns}\n{before}{trait_form}\n{entry}\n{after}");
                let file = e::bare()
                    .file("world.cl", support)
                    .file(
                        "implementation.cl",
                        &format!("(import [world [*]])\n{implementation}"),
                    )
                    .user(&format!(
                        "{forms}\n(defn main [] (primitives/pure {}))",
                        if wrong { "0" } else { call }
                    ))
                    .run("user.cl")
                    .output();
                evidence.leg(
                    &format!("DF8 {shape} {placement} wrong={wrong} file"),
                    if wrong {
                        file.status.code() == Some(1)
                            && e::text(&file).contains("does not conform")
                            && e::text(&file).contains("user.cl:")
                    } else {
                        file.status.code() == Some(answer) && e::clean(&e::text(&file))
                    },
                    &file,
                );
            }
        }
    }
    evidence.finish();
}

// spec: spec/07-traits.md §7.1.5, §7.3 — DF8, an inherited body still needs its called implementation.
#[test]
fn s130_df8_inherited_default_missing_implementation_is_refused() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    for mode in ["run", "link", "begin"] {
        let forms = "(deftrait Sh (sh [self] primitives/String))\n(deftrait R (pr [self] (sh 3)))\n(impl R primitives/Bool)";
        let cr = e::bare();
        let o = match mode {
            "run" => cr
                .user(&format!("{forms}\n(defn main [] (primitives/pure 0))"))
                .run("user.cl")
                .output(),
            "link" => cr
                .user(&format!("{forms}\n(defn main [] (primitives/pure 0))"))
                .link("user.cl")
                .output(),
            _ => cr
                .stdin(&format!("(begin {forms})\n919191\n/quit\n"))
                .output(),
        };
        let t = e::text(&o);
        evidence.leg(
            &format!("DF8 inherited missing {mode}"),
            t.to_lowercase().contains("error")
                && t.contains("Sh")
                && !t.to_lowercase().contains("internal")
                && (t.contains(" at ") || t.contains("user.cl:"))
                && o.status.code() == Some(if mode == "begin" { 0 } else { 1 }),
            &o,
        );
    }
    evidence.finish();
}

// spec: spec/01-lexical.md §1.4.1; repl/spec/15-session-persistence.md §15.4; repl/spec/18-redefinition.md §18.1 — XN1, a source name cannot collide with the expression wrapper.
// defect: class=null-got-slot locus=src/process_form/form_dispatch.rs found=S130 owner=/dev
#[test]
fn s130_xn1_user_expr_survives_expression_turns_and_restart() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    for name in ["__expr", "expr2"] {
        let forms = format!("(defn {name} [x] (primitives/add-i64 x 1))\n(defn u [] ({name} 5))");
        let o = e::bare()
            .stdin(&format!("{forms}\n({name} 1)\n41\n(u)\n/quit\n"))
            .output();
        evidence.leg(
            &format!("XN1 {name} prompt"),
            o.status.success()
                && e::clean(&e::text(&o))
                && e::value(&o.stdout, 2)
                && e::value(&o.stdout, 41)
                && e::value(&o.stdout, 6),
            &o,
        );
        evidence.leg(
            &format!("XN1 {name} saved"),
            o.tmp_exists("user.cl") && o.read_tmp("user.cl").contains(&format!("(defn {name} ")),
            &o,
        );
        let o = e::restart(o, &format!("({name} 1)\n(u)"));
        evidence.leg(
            &format!("XN1 {name} restart"),
            o.status.success()
                && e::clean(&e::text(&o))
                && e::value(&o.stdout, 2)
                && e::value(&o.stdout, 6),
            &o,
        );
        for mode in ["run", "link"] {
            let cr = e::bare().user(&format!("{forms}\n(defn main [] (primitives/pure (if (primitives/eq-i64 ({name} 1) 2) (u) 99)))"));
            let o = if mode == "run" {
                cr.run("user.cl").output()
            } else {
                cr.link_then_run("user.cl").output()
            };
            evidence.leg(
                &format!("XN1 {name} {mode}"),
                o.status.code() == Some(6) && e::clean(&e::text(&o)),
                &o,
            );
        }
    }
    evidence.finish();
}

// spec: repl/spec/18-redefinition.md §18.1; repl/spec/15-session-persistence.md §15.2.1 — XN2, prefix-like source names receive ordinary redefinition checks.
// defect: class=silent-accept locus=src/redefine.rs found=S130 owner=/dev
#[test]
fn s130_xn2_macro_prefix_retype_is_atomic_and_same_type_follows() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    for name in ["__macro_f", "mf"] {
        for same in [false, true] {
            let o = e::reentry(
                &format!("(defn {name} [] 1) (defn u [] (primitives/add-i64 ({name}) 1))"),
                "(u)",
                &format!("(defn {name} [] {})", if same { "3" } else { "\"s\"" }),
                "(u)",
            );
            let t = e::turn(&o, 3);
            evidence.leg(
                &format!("XN2 {name} same={same} setup"),
                e::value(e::turn(&o, 1), 2),
                &o,
            );
            evidence.leg(
                &format!("XN2 {name} same={same} change"),
                if same {
                    e::clean(t) && !e::preserved(&o)
                } else {
                    t.contains("blocking dependents") && t.contains("user/u") && e::preserved(&o)
                },
                &o,
            );
            evidence.leg(
                &format!("XN2 {name} same={same} caller"),
                o.status.success() && e::value(e::turn(&o, 4), if same { 4 } else { 2 }),
                &o,
            );
            let o = e::restart(o, "(u)");
            evidence.leg(
                &format!("XN2 {name} same={same} restart"),
                o.status.success()
                    && e::clean(&e::text(&o))
                    && e::value(&o.stdout, if same { 4 } else { 2 }),
                &o,
            );
        }
    }
    let o = e::bare().stdin("(defmacro m [x] x)\n(defn __macro_m_clause_0 [] 9)\n(__macro_m_clause_0)\n(m 3)\n/quit\n").output();
    evidence.leg(
        "XN2 macro and ordinary clause-like name",
        o.status.success()
            && e::clean(&e::text(&o))
            && e::value(&o.stdout, 9)
            && e::value(&o.stdout, 3),
        &o,
    );
    evidence.finish();
}

// spec: spec/07-traits.md §7.1.5; repl/spec/15-session-persistence.md §15.2.1 — DT1 replaces DF9: implementation placement cannot determine a trait's result.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits found=S130 owner=/dev
#[test]
fn s130_dt1_undetermined_default_is_refused_before_publication() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    let support = "(deftrait (E [a]) (el [self] a))";
    let implementation = "(impl E primitives/Int (defn el [x] \"i\"))";
    for body in [
        "(el 3)",
        "(el self)",
        "(let [k (primitives/add-i64 self 1)] (el self))",
    ] {
        for placement in [
            "absent",
            "before",
            "cluster",
            "after",
            "module-before",
            "module-after",
        ] {
            let mut cr = e::bare();
            let external = placement.starts_with("module-");
            if external {
                cr = cr.file("world.cl", support).file(
                    "implementation.cl",
                    &format!("(import [world [*]])\n{implementation}"),
                );
            }
            let preamble = if external {
                "(import [world [*]])"
            } else {
                support
            };
            let imp = if external {
                "(import [implementation [*]])"
            } else {
                implementation
            };
            let prior = if matches!(placement, "before" | "module-before") {
                imp
            } else {
                ""
            };
            let later = if matches!(placement, "after" | "module-after") {
                imp
            } else {
                ""
            };
            let declaration = format!("(deftrait R (pr [self] {body}))");
            let entry = if placement == "cluster" {
                format!("(begin {implementation} {declaration})")
            } else {
                declaration.clone()
            };
            let o = cr.stdin(&format!("{preamble}\n{prior}\n{entry}\n{later}\n(pr true)\n(impl R primitives/Bool (defn pr [x] 1))\n919191\n/quit\n")).output();
            let diagnostic = e::turn(&o, 2);
            let body_start = entry.find(body).unwrap();
            let body_location = format!(" at {}..{}", body_start, body_start + body.len());
            let message = "trait `R`: nothing in the trait determines what its default `pr` returns: it is the result of `el`, which each implementation of `E` decides. Write the type before the body, as `(pr [self] :primitives/String …)`, or give the trait a parameter and write that";
            evidence.leg(
                &format!("DT1 {body} {placement} declaration message"),
                diagnostic.contains(message)
                    && diagnostic.contains(&body_location)
                    && !diagnostic.contains("internal"),
                &o,
            );
            evidence.leg(
                &format!("DT1 {body} {placement} no method or trait"),
                e::turn(&o, 4).contains("undefined variable: pr")
                    && e::turn(&o, 5).contains("unknown trait")
                    && e::value(e::turn(&o, 6), 919191)
                    && !o.read_tmp("user.cl").contains("(deftrait R")
                    && !o.read_tmp("user.cl").contains("(impl R"),
                &o,
            );
            let o = e::restart(o, "919191");
            evidence.leg(
                &format!("DT1 {body} {placement} restart"),
                o.status.success() && e::clean(&e::text(&o)) && e::value(&o.stdout, 919191),
                &o,
            );
            for mode in ["run", "link"] {
                let forms = format!(
                    "{preamble}\n{prior}\n{entry}\n{later}\n(defn main [] (primitives/pure 0))"
                );
                let file_body_start =
                    forms.find(&declaration).unwrap() + declaration.find(body).unwrap();
                let file_body_location =
                    format!(" at {}..{}", file_body_start, file_body_start + body.len());
                let cr = e::bare()
                    .file("world.cl", support)
                    .file(
                        "implementation.cl",
                        &format!("(import [world [*]])\n{implementation}"),
                    )
                    .user(&forms);
                let o = if mode == "run" {
                    cr.run("user.cl").output()
                } else {
                    cr.link("user.cl").output()
                };
                evidence.leg(
                    &format!("DT1 {body} {placement} {mode}"),
                    o.status.code() == Some(1)
                        && e::text(&o).contains(message)
                        && e::text(&o).contains("user.cl:")
                        && e::text(&o).contains(&file_body_location)
                        && !e::text(&o).contains("internal"),
                    &o,
                );
            }
        }
    }
    evidence.finish();
}

// spec: spec/07-traits.md §7.1.5 — DT1: concrete and trait-parameter annotations repair the default; implementations that inherit may report their own missing requirement first.
#[test]
fn s130_dt1_annotations_repair_and_failed_clusters_publish_nothing() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    for (name, forms, expr, answer) in [
        (
            "concrete",
            "(deftrait (E [a]) (el [self] a)) (impl E primitives/Int (defn el [x] \"abcd\")) (deftrait R (pr [self] :primitives/String (el 3))) (impl R primitives/Bool)",
            "(primitives/str-len (pr true))",
            4,
        ),
        (
            "parameter",
            "(deftrait (E [a]) (el [self] a)) (impl E primitives/Int (defn el [x] \"abcd\")) (deftrait (R [a]) (pr [self] :a (el self))) (impl R primitives/Int)",
            "(primitives/str-len (pr 3))",
            4,
        ),
        (
            "own-required",
            "(deftrait (R [a]) (el [self] a) (pr [self] (el self))) (impl R primitives/Int (defn el [x] 7))",
            "(pr 3)",
            7,
        ),
    ] {
        for mode in ["run", "link", "repl"] {
            let cr = e::bare();
            let o = match mode {
                "run" => cr
                    .user(&format!("{forms}\n(defn main [] (primitives/pure {expr}))"))
                    .run("user.cl")
                    .output(),
                "link" => cr
                    .user(&format!("{forms}\n(defn main [] (primitives/pure {expr}))"))
                    .link_then_run("user.cl")
                    .output(),
                _ => cr
                    .stdin(&format!("(begin {forms})\n{expr}\n/quit\n"))
                    .output(),
            };
            evidence.leg(
                &format!("DT1 repair {name} {mode}"),
                e::clean(&e::text(&o))
                    && if mode == "repl" {
                        o.status.success() && e::value(&o.stdout, answer)
                    } else {
                        o.status.code() == Some(answer)
                    },
                &o,
            );
        }
    }
    for tail in [
        "(impl R primitives/Bool)",
        "(pr true)",
        "(impl R primitives/Bool (defn pr [x] 7))",
    ] {
        let o=e::bare().stdin(&format!("(deftrait (E [a]) (el [self] a))\n(begin (deftrait R (pr [self] (el 3))) {tail})\n(pr true)\n(impl R primitives/Bool (defn pr [x] 7))\n919191\n/quit\n")).output();
        let t = e::turn(&o, 1);
        evidence.leg(
            &format!("DT1 failed cluster {tail}"),
            t.contains("Error:")
                && !t.to_lowercase().contains("internal")
                && e::turn(&o, 2).contains("undefined variable: pr")
                && e::turn(&o, 3).contains("unknown trait")
                && e::value(e::turn(&o, 4), 919191)
                && !o.read_tmp("user.cl").contains("(deftrait R"),
            &o,
        );
        if tail.contains("defn") {
            evidence.leg(
                "DT1 overriding cluster reports trait itself",
                t.contains("nothing in the trait determines what its default `pr` returns"),
                &o,
            );
        }
        let o = e::restart(o, "919191");
        evidence.leg(
            "DT1 failed cluster restart",
            e::clean(&e::text(&o)) && e::value(&o.stdout, 919191),
            &o,
        );
    }
    evidence.finish();
}

// spec: spec/07-traits.md §7.1.5 — DT1: every part of a default's result is determined, including fields, empty collections and recursive defaults.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits found=S130 owner=/dev
#[test]
fn s130_dt1_free_parts_and_unbroken_default_cycles_are_refused() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    for (name, support, body, sibling) in [
        ("empty-vector", "", "[]", ""),
        ("none", "(deftype (Opt a) None (Some [:a v]))", "None", ""),
        (
            "self-field",
            "(deftype (Box a) (Bx [:a v]))",
            "(match self [(Bx v) v])",
            "",
        ),
        (
            "overloads-agree",
            "(defn pj ([:primitives/Int x] 7) ([:primitives/Bool x] 8))",
            "(pj self)",
            "",
        ),
        (
            "overload-disagreement",
            "(defn pk ([:primitives/Int x] 7) ([:primitives/Bool x] \"b\"))",
            "(pk self)",
            "",
        ),
        ("self-cycle", "", "(pr self)", ""),
        (
            "sibling-cycle",
            "",
            "(other self)",
            "(other [self] (pr self))",
        ),
    ] {
        let declaration = format!("(deftrait R (pr [self] {body}) {sibling})");
        let o=e::bare().stdin(&format!("{support}\n{declaration}\n(pr true)\n(impl R primitives/Bool (defn pr [x] 7))\n919191\n/quit\n")).output();
        let diagnostic = e::turn(&o, 1);
        evidence.leg(
            &format!("DT1 {name} located refusal and repair"),
            diagnostic.contains("trait `R`")
                && diagnostic.contains("default `pr`")
                && if name.starts_with("overload") {
                    e::default_overload_refused(
                        &o,
                        "R",
                        "pr",
                        if name == "overloads-agree" {
                            "pj"
                        } else {
                            "pk"
                        },
                    ) && diagnostic.contains(&format!(
                        "at {}..{}:",
                        declaration.find(body).unwrap(),
                        declaration.find(body).unwrap() + body.len()
                    ))
                } else {
                    diagnostic.contains("nothing in the trait determines")
                        && diagnostic.contains("Write the type before the body")
                        && diagnostic.contains(":primitives/String")
                }
                && diagnostic.contains(" at ")
                && !diagnostic.contains("internal"),
            &o,
        );
        evidence.leg(
            &format!("DT1 {name} no published residue"),
            e::turn(&o, 2).contains("undefined variable: pr")
                && e::turn(&o, 3).contains("unknown trait")
                && e::value(e::turn(&o, 4), 919191)
                && (!o.tmp_exists("user.cl") || !o.read_tmp("user.cl").contains("(deftrait R")),
            &o,
        );
    }
    for (name, forms, expr) in [
        (
            "arity-selects-pa",
            "(defn pa ([x] 7) ([x y] 8)) (deftrait R (pr [self] (pa self))) (impl R primitives/Int)",
            "(pr 3)",
        ),
        (
            "known-argument-selects-pq",
            "(defn pq ([x :primitives/Int y] 7) ([x :primitives/Bool y] 8)) (deftrait R (pr [self] (pq self 3))) (impl R primitives/Int)",
            "(pr 3)",
        ),
        (
            "cycle-broken",
            "(deftrait R (pr [self] (other self)) (other [self] (if false 7 (pr self)))) (impl R primitives/Bool (defn pr [x] 7) (defn other [x] 7))",
            "(pr true)",
        ),
        (
            "annotated-empty",
            "(deftrait (R [a]) (pr [self] :(primitives/Vec a) []) (anchor [self :a y] primitives/Int)) (impl R primitives/Int (defn anchor [x :primitives/Int y] 1)) (defn result [] (primitives/add-i64 7 (primitives/vec-len (pr 3))))",
            "(result)",
        ),
    ] {
        let o = e::bare()
            .stdin(&format!("(begin {forms})\n{expr}\n/quit\n"))
            .output();
        evidence.leg(
            &format!("DT1 {name} determined control"),
            e::clean(&e::text(&o)) && e::value(&o.stdout, 7),
            &o,
        );
    }
    evidence.finish();
}

// spec: spec/07-traits.md §7.1.5; repl/spec/15-session-persistence.md §15.2.1 — TK1 and DF9's pk defaults now refuse the ambiguous call at declaration.
#[test]
fn s130_dt1_pk_replacement_and_open_default_refuse_ambiguous_call() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    for (case, trait_name, method, declaration) in [
        (
            "TK1 prior-type world",
            "Z",
            "zz",
            "(deftrait Z (zz [self] (pk self)))",
        ),
        (
            "DF9 open-default",
            "Y",
            "yy",
            "(deftrait Y (yy [self] (pk self)))",
        ),
    ] {
        let o = e::bare().stdin(&format!("(defn pk ([:primitives/Int x] 7) ([:primitives/Bool x] \"b\"))\n{declaration}\n({method} 3)\n919191\n/quit\n")).output();
        evidence.leg(
            case,
            e::default_overload_refused(&o, trait_name, method, "pk")
                && e::turn(&o, 1).contains(&format!(
                    "at {}..{}:",
                    declaration.find("(pk self)").unwrap(),
                    declaration.find("(pk self)").unwrap() + 9
                )),
            &o,
        );
        evidence.leg(
            &format!("{case} not published"),
            e::turn(&o, 2).contains(&format!("undefined variable: {method}"))
                && e::value(e::turn(&o, 3), 919191)
                && !o.read_tmp("user.cl").contains(declaration),
            &o,
        );
        let o = e::restart(o, &format!("({method} 3)\n919191"));
        evidence.leg(
            &format!("{case} restart"),
            e::text(&o).contains(&format!("undefined variable: {method}"))
                && e::value(&o.stdout, 919191),
            &o,
        );
    }
    evidence.finish();
}
// spec: spec/07-traits.md §7.1.5; repl/spec/18-redefinition.md §18.6; repl/spec/15-session-persistence.md §15.4 — TF1 cluster families participate in admission; accepted defaults materialize at re-impl or restart.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/traits/inheritance.rs found=S130 owner=/dev
#[test]
fn s130_tf1_reentry_with_a_family_of_its_own_cluster() {
    use helpers::e2e::Stage::*;
    use s130_evidence as e;
    let family = "(defn h ([x] 8) ([x y] 9))";
    let old = "(deftrait R (present [self] 7)) (impl R primitives/Int)";
    let trait_form = "(deftrait R (present [self] (h self self)))";
    let mut evidence = e::Evidence::default();
    // Check controls before the defect shapes, so a broken premise stops the cell.
    for (leg, setup, edit, answer, negative, control) in [
        ("d", format!("{old} {family}"), trait_form.to_string(), 9, false, true),
        ("e", old.to_string(), format!("(begin (defn h [x y] 9) {trait_form})"), 9, false, true),
        ("f", "(deftrait R (present [self] 7))".to_string(), format!("(begin {family} {trait_form})"), 9, false, true),
        ("g", "(defn marker [] 919191)".to_string(), format!("(begin {family} {trait_form} (impl R primitives/Int))"), 9, false, true),
        ("h", old.to_string(), format!("(begin (defn h ([x] 8) ([x y] \"bad\")) {trait_form})"), 7, true, true),
        ("i", old.to_string(), format!("(begin {family} (deftrait R (present [self] (h self self self))))"), 7, true, true),
        ("a", old.to_string(), format!("(begin {family} {trait_form})"), 9, false, false),
        ("b", old.to_string(), format!("(begin {trait_form} {family})"), 9, false, false),
        ("c", old.to_string(), format!("(begin {family} (deftrait R (present [self] (h self))))"), 8, false, false),
        ("j", format!("{old} {family}"), "(begin (defn h ([x] 8) ([x y] 9) ([x y z] 10)) (deftrait R (present [self] (h self self self))))".to_string(), 10, false, false),
    ] {
        let first_declaration = if leg == "i" {
            let o = e::bare().stdin(&format!("{edit}\n/quit\n")).output();
            Some(e::turn(&o, 0).split("no matching signature").nth(1).unwrap_or("").trim().to_string())
        } else { None };
        // Neither project has a re-impl before observation 2; only one gets it afterwards.
        for reimpl in [true, false] {
            let baseline = if leg == "f" || leg == "g" { "919191" } else { "(present 1)" };
            let live = if leg == "f" { "919191" } else { "(present 1)" };
            let tail = if reimpl { "(impl R primitives/Int)\n(present 1)\n" } else { "" };
            let cr = if leg == "d" { e::bare().user(old) } else { e::bare() };
            let setup = if leg == "d" { family } else { &setup };
            let o = cr.stdin(&format!(
                "(begin {setup})\n{baseline}\n/sh cp user.cl before.cl\n{edit}\n{live}\n{}\n/sh cp user.cl after.cl\n{tail}/quit\n",
                if negative { "h" } else { "919191" }
            )).output();
            let candidate = e::turn(&o, 3);
            let admitted = if negative {
                candidate.contains("Error:")
                    && !candidate.contains("undefined variable")
                    && if leg == "h" {
                        candidate.contains("present") && candidate.contains("primitives/Int") && candidate.contains("primitives/String")
                    } else {
                        let text = first_declaration.as_deref().unwrap();
                        !text.is_empty() && candidate.contains("no matching signature")
                            && candidate.split("no matching signature").nth(1).unwrap_or("").trim() == text
                    }
            } else { e::clean(candidate) };
            let saved = o.read_tmp("after.cl");
            let source_ok = if negative { o.read_tmp("before.cl") == saved } else {
                saved.contains(match leg {
                    "e" => "(defn h [x y] 9)",
                    "j" => "(defn h ([x] 8) ([x y] 9) ([x y z] 10))",
                    _ => family,
                }) && saved.contains(match leg { "c" => "(deftrait R (present [self] (h self)))", "j" => "(deftrait R (present [self] (h self self self)))", _ => trait_form })
                    && if leg == "f" { !saved.contains("(impl R") } else { true }
            };
            let checks = [
                ("setup", o.status.success() && e::clean(e::turn(&o, 0)) && e::value(e::turn(&o, 1), if leg == "f" || leg == "g" { 919191 } else { 7 })),
                ("admission", admitted),
                ("observation 1 live", e::clean(e::turn(&o, 4)) && e::value(e::turn(&o, 4), if leg == "f" { 919191 } else if leg == "g" { 9 } else { 7 })),
                ("observation 2 saved source", source_ok),
            ];
            for (clause, ok) in checks {
                evidence.leg(&format!("TF1 {leg} reimpl={reimpl} {clause}"), ok, &o);
                assert!(!control || ok, "TF1 control/negative {leg} stopped: {clause}\n{}", e::text(&o));
            }
            if negative {
                let ok = e::turn(&o, 5).contains("undefined variable: h");
                evidence.leg(&format!("TF1 {leg} negative name absent"), ok, &o);
                assert!(ok, "TF1 negative {leg} published h\n{}", e::text(&o));
            }
            if reimpl {
                let ok = e::clean(e::turn(&o, 7)) && e::clean(e::turn(&o, 8)) && e::value(e::turn(&o, 8), answer);
                evidence.leg(&format!("TF1 {leg} observation 3 re-impl"), ok, &o);
                assert!(!control || ok, "TF1 control/negative {leg} re-impl stopped\n{}", e::text(&o));
            } else {
                let o = e::restart(o, &format!("{}(present 1)", if leg == "f" { "(impl R primitives/Int)\n" } else { "" }));
                let ok = o.status.success() && e::clean(&e::text(&o)) && e::value(&o.stdout, answer);
                evidence.leg(&format!("TF1 {leg} observation 4 independent restart"), ok, &o);
                assert!(!control || ok, "TF1 control/negative {leg} restart stopped\n{}", e::text(&o));
            }
        }
    }
    let initial = "(deftrait R (present [self] 7))\n(impl R primitives/Int)\n";
    let replacement = format!("(begin {family} {trait_form} (impl R primitives/Int))\n");
    let o = e::bare()
        .file("m.cl", initial)
        .user("(import [m [present]])\n")
        .staged_output(&[
            Line("(present 1)"),
            Write("m.cl", replacement.as_bytes()),
            LineUntilOutput("/sh true", "[updated: m.cl]"),
            Line("(present 1)"),
        ]);
    eprintln!("TF1 k watched reload\n{}", e::text(&o));
    let after_reload = o.stdout.rsplit("[updated: m.cl]").next().unwrap();
    assert!(
        !e::value(after_reload, 7),
        "TF1 k STOP UNGRADED: watched reload keeps 7; return to QA\n{}",
        e::text(&o)
    );
    evidence.leg(
        "TF1 k initial 7 and watched reload 9",
        o.status.success()
            && e::clean(&e::text(&o))
            && e::value(&o.stdout, 7)
            && e::value(after_reload, 9),
        &o,
    );
    evidence.leg("TF1 k saved module", o.read_tmp("m.cl") == replacement, &o);
    // The reload's independent restart precedes any prompt re-impl.
    let o = e::restart(o, "(present 1)");
    evidence.leg(
        "TF1 k independent restart",
        o.status.success() && e::clean(&e::text(&o)) && e::value(&o.stdout, 9),
        &o,
    );
    let o = o
        .run_again()
        .stdin("/mod m\n(impl R primitives/Int)\n/mod\n(present 1)\n/quit\n")
        .output();
    evidence.leg(
        "TF1 k re-impl",
        o.status.success() && e::clean(&e::text(&o)) && e::value(&o.stdout, 9),
        &o,
    );
    let o = e::bare()
        .file("m.cl", &replacement)
        .user("(import [m [present]])\n")
        .stdin("(present 1)\n/quit\n")
        .output();
    evidence.leg(
        "TF1 k file read at first start",
        o.status.success() && e::clean(&e::text(&o)) && e::value(&o.stdout, 9),
        &o,
    );
    evidence.finish();
}

// spec: repl/spec/18-redefinition.md §18.6; spec/07-traits.md §7.1.5 — TF1 file replacements are checked as first declarations.
#[test]
fn s130_tf1_k2_file_with_separate_inheritor() {
    use helpers::e2e::Stage::*;
    use s130_evidence as e;
    let old = "(deftrait R (present [self] 7))\n";
    let entry = "(import [w [probe]])\n";
    let mut evidence = e::Evidence::default();
    for (name, result, call, use_add, error_file) in [
        ("positive", "9", "(h self self)", false, ""),
        ("k2-n1", "9", "(h self self self)", false, "t.cl"),
        ("k2-n2", "\"bad\"", "(h self self)", true, "w.cl"),
        ("string-twin", "\"bad\"", "(h self self)", false, ""),
    ] {
        let probe = if use_add {
            "(primitives/add-i64 (present 1) 1)"
        } else {
            "(present 1)"
        };
        let writer =
            format!("(import [t [R present]])\n(impl R primitives/Int)\n(defn probe [] {probe})\n");
        let replacement = format!(
            "(begin (defn h ([x] 8) ([x y] {result})) (deftrait R (present [self] {call})))\n"
        );
        let marker = if error_file.is_empty() {
            "[updated: t.cl]".to_string()
        } else {
            format!("[errors: {error_file}]")
        };
        let o = e::bare()
            .cli_flag("--no-cache")
            .file("t.cl", old)
            .file("w.cl", &writer)
            .user(entry)
            .staged_output(&[
                Line("(w/probe)"),
                Write("t.cl", replacement.as_bytes()),
                LineUntilOutput("/sh true", &marker),
                Line("(w/probe)"),
            ]);
        eprintln!("K2 {name} live\n{}", e::text(&o));
        let check = |o: &helpers::e2e::CrOutput| {
            let t = e::text(o);
            if error_file.is_empty() {
                e::clean(&t)
                    && if name == "positive" {
                        e::value(&o.stdout, 9)
                    } else {
                        o.stdout.contains(":primitives/String \"bad\"")
                    }
            } else {
                t.contains(&format!("[errors: {error_file}]"))
                    && if use_add {
                        t.contains("primitives/String") && t.contains("primitives/Int")
                    } else {
                        t.contains("no matching signature")
                    }
            }
        };
        evidence.leg(&format!("{name} reload"), check(&o), &o);
        evidence.leg(
            &format!("{name} files"),
            o.read_tmp("t.cl") == replacement
                && o.read_tmp("w.cl") == writer
                && o.read_tmp("user.cl") == entry,
            &o,
        );
        let o = e::restart(o, "(w/probe)");
        eprintln!("K2 {name} restart\n{}", e::text(&o));
        evidence.leg(&format!("{name} restart"), check(&o), &o);
    }
    evidence.finish();
}

// spec: repl/spec/18-redefinition.md §18.6; repl/spec/15-session-persistence.md §15.2.3 — RT2 guards inherited defaults after a cache restore.
#[test]
fn s130_rt2_restored_writer() {
    use s130_evidence as e;
    let trait_file = "(deftrait R (present [self] 7))\n";
    let entry = "(import [w [probe]])\n";
    let mut evidence = e::Evidence::default();
    // /mod rebuilds w before this trial. The cache hit below proves startup only.
    // The fallback is a diagnostic attempt, not credited restore-path evidence.
    for fallback in [false, true] {
        for (name, cache, override_body) in [
            ("cached", true, false),
            ("no-cache", false, false),
            ("override", true, true),
        ] {
            let writer = format!(
                "(import [t [R present]])\n(impl R primitives/Bool{})\n(defn probe [] (present true))\n",
                if override_body {
                    " (defn present [x] 7)"
                } else {
                    ""
                }
            );
            let warm = e::bare()
                .file("t.cl", trait_file)
                .file("w.cl", &writer)
                .file("main.cl", entry)
                .cli_flag("main.cl")
                .stdin("(probe)\n/quit\n")
                .output();
            evidence.leg(
                "RT2 warm",
                e::clean(&e::text(&warm)) && e::value(&warm.stdout, 7),
                &warm,
            );
            let cr = warm
                .run_again()
                .env("CRANELISP_MODULE_TRACE", "1")
                .env("CRANELISP_SCHEDULER_TRACE", "1");
            let cr = cr.cli_flag(if fallback { "t.cl" } else { "main.cl" });
            let cr = if cache { cr } else { cr.cli_flag("--no-cache") };
            let prefix = if fallback {
                "(import [w [probe]])\n(probe)"
            } else {
                "(probe)\n/mod t"
            };
            if fallback {
                let o = cr.stdin("(import [w [probe]])\n/quit\n").output();
                eprintln!("RT2 fallback {name} route attempt\n{}", e::text(&o));
                eprintln!(
                    "RT2 fallback route blocked before trial={}",
                    e::text(&o).contains("circular dependency")
                );
                continue;
            }
            let o = cr.stdin(&format!("{prefix}\n(deftrait R (present [self] (primitives/add-i64 self 1)))\n/mod main\n(probe)\n/quit\n")).output();
            eprintln!("RT2 fallback={fallback} {name}\n{}", e::text(&o));
            let edit = e::turn(&o, 2);
            evidence.leg(
                &format!("RT2 fallback={fallback} {name} edit"),
                if override_body {
                    e::clean(edit)
                } else {
                    edit.contains("inherit")
                        && edit.contains("primitives/Bool")
                        && edit.contains("module `w`")
                },
                &o,
            );
            evidence.leg(
                &format!("RT2 fallback={fallback} {name} next call"),
                e::value(e::turn(&o, 4), 7),
                &o,
            );
            evidence.leg(
                &format!("RT2 fallback={fallback} {name} files"),
                o.read_tmp("w.cl") == writer
                    && o.read_tmp("main.cl") == entry
                    && (override_body || o.read_tmp("t.cl") == trait_file),
                &o,
            );
            if cache {
                evidence.leg(
                    &format!("RT2 fallback={fallback} {name} w restored at startup/import"),
                    o.stderr.contains("cache hit (.meta valid) for w\n"),
                    &o,
                );
            }
            let o = o
                .run_again()
                .cli_flag("main.cl")
                .stdin("(w/probe)\n/quit\n")
                .output();
            eprintln!("RT2 fallback={fallback} {name} restart\n{}", e::text(&o));
            evidence.leg(
                &format!("RT2 fallback={fallback} {name} restart"),
                e::clean(&e::text(&o)) && e::value(&o.stdout, 7),
                &o,
            );
            let o = o
                .run_again()
                .cli_flag("main.cl")
                .cli_flag("--no-cache")
                .stdin("(w/probe)\n/quit\n")
                .output();
            evidence.leg(
                &format!("RT2 fallback={fallback} {name} uncached restart"),
                e::clean(&e::text(&o)) && e::value(&o.stdout, 7),
                &o,
            );
        }
    }
    evidence.finish();
}

// spec: repl/spec/18-redefinition.md §18.1; repl/spec/15-session-persistence.md §15.4 — DM1 eagerly rematerializes a changed generic body calling a family.
#[test]
fn s130_dm1_demanded_instance_whose_body_calls_a_family() {
    use s130_evidence as e;
    let family = "(defn pick ([x] x) ([x y] y))";
    let original = "(defn wrap [x] (pick x x))";
    let mut evidence = e::Evidence::default();
    for (name, pick, realise, edit, negative, answer) in [
        (
            "realised-family",
            family,
            true,
            "(defn wrap [x] (pick (pick x) 7))",
            false,
            7,
        ),
        (
            "plain-twin",
            "(defn pick [x y] y)",
            true,
            "(defn wrap [x] (pick (pick x x) 7))",
            false,
            7,
        ),
        (
            "unrealised-twin",
            family,
            false,
            "(defn wrap [x] (pick (pick x) 7))",
            false,
            7,
        ),
        (
            "confirmed-same-type",
            family,
            true,
            "(defn wrap [x] (pick (pick x) x))",
            false,
            1,
        ),
        (
            "missing-clause",
            family,
            true,
            "(defn wrap [x] (pick x x x))",
            true,
            1,
        ),
    ] {
        let o = e::bare()
            .stdin(&format!(
                "{pick}\n{original}\n{}\n/sh cp user.cl before.cl\n{edit}\n(wrap 1)\n/quit\n",
                if realise { "(wrap 1)" } else { "919191" }
            ))
            .output();
        eprintln!("DM1 {name} live\n{}", e::text(&o));
        let refused = e::turn(&o, 4).contains("Error:");
        if refused {
            evidence.leg(
                &format!("DM1 {name} refusal keeps body and file"),
                e::value(e::turn(&o, 5), 1) && e::preserved(&o),
                &o,
            );
        }
        evidence.leg(
            &format!("DM1 {name} admission"),
            if negative {
                refused
                    && e::turn(&o, 4).contains("no matching signature")
                    && e::turn(&o, 4).contains("pick")
                    && e::preserved(&o)
            } else {
                !refused && e::value(e::turn(&o, 5), answer) && o.read_tmp("user.cl").contains(edit)
            },
            &o,
        );
        let o = e::restart(o, "(wrap 1)");
        eprintln!("DM1 {name} restart\n{}", e::text(&o));
        evidence.leg(
            &format!("DM1 {name} restart"),
            e::clean(&e::text(&o)) && e::value(&o.stdout, answer),
            &o,
        );
    }
    let module = format!("(import [m [pick]])\n{original}\n");
    let edit = "(defn wrap [x] (pick (pick x) 7))";
    let o = e::bare()
        .file("m.cl", &format!("{family}\n"))
        .file("d.cl", &module)
        .user("(import [d [wrap]])\n")
        .stdin(&format!(
            "(wrap 1)\n/mod d\n/sh cp d.cl before.cl\n{edit}\n(wrap 1)\n/quit\n"
        ))
        .output();
    eprintln!("DM1 imported module live\n{}", e::text(&o));
    let refused = e::turn(&o, 3).contains("Error:");
    evidence.leg(
        "DM1 imported family edit and file",
        !refused && e::value(e::turn(&o, 4), 7) && o.read_tmp("d.cl").contains(edit),
        &o,
    );
    let o = e::restart(o, "(wrap 1)");
    eprintln!("DM1 imported restart\n{}", e::text(&o));
    evidence.leg(
        "DM1 imported family restart",
        e::clean(&e::text(&o)) && e::value(&o.stdout, 7),
        &o,
    );
    evidence.finish();
}

// spec: repl/spec/18-redefinition.md §18.1, §18.2, §18.3; repl/spec/15-session-persistence.md §15.4 — FD1 family signature changes must respect external callers.
#[test]
fn s130_fd1_family_type_change_keeps_blocking_dependent() {
    use s130_evidence as e;
    let family = "(defn pick ([x] x) ([x y] y))";
    let wrap = "(defn wrap [x] (pick x x))";
    let mut evidence = e::Evidence::default();
    for (name, original, dependent, edit, blocked) in [
        (
            "symptom",
            family,
            true,
            "(defn pick ([x] x) ([x y] \"s\"))",
            true,
        ),
        (
            "plain-control",
            "(defn pick [x y] y)",
            true,
            "(defn pick [x y] \"s\")",
            true,
        ),
        (
            "no-dependent",
            family,
            false,
            "(defn pick ([x] x) ([x y] \"s\"))",
            false,
        ),
        (
            "same-type",
            family,
            true,
            "(defn pick ([x] x) ([x y] (if true y y)))",
            false,
        ),
        (
            "add-clause",
            family,
            true,
            "(defn pick ([x] x) ([x y] y) ([x y z] z))",
            true,
        ),
        (
            "remove-called-clause",
            family,
            true,
            "(defn pick ([x] x))",
            true,
        ),
    ] {
        let o = e::bare().stdin(&format!("{original}\n{}\n{}\n/sh cp user.cl before.cl\n{edit}\n{}\n(pick 1 2)\n{}\n{}\n/quit\n", if dependent { wrap } else { "919191" }, if dependent { "(wrap 1)" } else { "(pick 1 2)" }, if dependent { "(wrap 1)" } else { "919191" }, if dependent { "(wrap true)" } else { "919191" }, if dependent { "(if (wrap true) 111 222)" } else { "919191" })).output();
        eprintln!(
            "FD1 {name} live\n{}\nFD1 {name} saved\n{}",
            e::text(&o),
            o.read_tmp("user.cl")
        );
        let edit_text = e::turn(&o, 4);
        let refused = edit_text.contains("Error:");
        evidence.leg(
            &format!("FD1 {name} admission"),
            if blocked {
                refused && e::preserved(&o) && {
                    let mut remainder = edit_text;
                    [
                        "user/pick",
                        "old language type:",
                        "proposed language type:",
                        "blocking dependents: user/wrap",
                        "retain the old type or introduce a new name",
                    ]
                    .iter()
                    .all(|part| {
                        if let Some((_, tail)) = remainder.split_once(part) {
                            remainder = tail;
                            true
                        } else {
                            false
                        }
                    })
                }
            } else {
                !refused && e::clean(edit_text) && o.read_tmp("user.cl").contains(edit)
            },
            &o,
        );
        if dependent {
            evidence.leg(
                &format!("FD1 {name} old realised call"),
                e::value(e::turn(&o, 5), 1),
                &o,
            );
            evidence.leg(
                &format!("FD1 {name} fresh Bool call"),
                e::turn(&o, 7).contains(":primitives/Bool true"),
                &o,
            );
            evidence.leg(
                &format!("FD1 {name} Bool if"),
                e::value(e::turn(&o, 8), 111),
                &o,
            );
        }
        let o = e::restart(
            o,
            if dependent {
                "wrap\n(wrap 1)\n(wrap true)\n(if (wrap true) 111 222)"
            } else {
                "(pick 1 2)"
            },
        );
        eprintln!("FD1 {name} restart\n{}", e::text(&o));
        if dependent {
            evidence.leg(
                &format!("FD1 {name} restart retains coherent old type"),
                e::clean(&e::text(&o))
                    && e::value(&o.stdout, 1)
                    && o.stdout.contains(":primitives/Bool true")
                    && e::value(&o.stdout, 111),
                &o,
            );
        } else {
            evidence.leg(
                "FD1 no-dependent restart",
                e::clean(&e::text(&o)) && o.stdout.contains(":primitives/String \"s\""),
                &o,
            );
        }
    }
    let concrete_family =
        "(defn pick ([:primitives/Int x] x) ([:primitives/Int x :primitives/Int y] y))";
    for (name, original, caller, realise, edit, answer) in [
        (
            "generic-family-concrete-caller",
            family,
            "(defn wrap [:primitives/Int x] (pick x x))",
            true,
            "(defn pick ([x] x) ([x y] \"s\"))",
            1,
        ),
        (
            "concrete-family-generic-caller",
            concrete_family,
            "(defn wrap [x] (pick 1 2))",
            true,
            "(defn pick ([:primitives/Int x] x) ([:primitives/Int x :primitives/Int y] \"s\"))",
            2,
        ),
        (
            "concrete-pair",
            concrete_family,
            "(defn wrap [:primitives/Int x] (pick x x))",
            true,
            "(defn pick ([:primitives/Int x] x) ([:primitives/Int x :primitives/Int y] \"s\"))",
            1,
        ),
        (
            "unrealised-type-change",
            family,
            wrap,
            false,
            "(defn pick ([x] x) ([x y] \"s\"))",
            1,
        ),
        (
            "unrealised-add-clause",
            family,
            wrap,
            false,
            "(defn pick ([x] x) ([x y] y) ([x y z] z))",
            1,
        ),
        (
            "unrealised-remove-clause",
            family,
            wrap,
            false,
            "(defn pick ([x] x))",
            1,
        ),
    ] {
        let o = e::bare()
            .stdin(&format!(
                "{original}\n{caller}\n{}\n/sh cp user.cl before.cl\n{edit}\n(wrap 1)\n/quit\n",
                if realise { "(wrap 1)" } else { "919191" }
            ))
            .output();
        eprintln!(
            "FD1 {name} live\n{}\nFD1 {name} saved\n{}",
            e::text(&o),
            o.read_tmp("user.cl")
        );
        evidence.leg(
            &format!("FD1 {name} setup"),
            (0..3).all(|i| e::clean(e::turn(&o, i))) && o.read_tmp("before.cl").contains(caller),
            &o,
        );
        let mut remainder = e::turn(&o, 4);
        let ordered = [
            "user/pick",
            "old language type:",
            "proposed language type:",
            "blocking dependents: user/wrap",
            "retain the old type or introduce a new name",
        ]
        .iter()
        .all(|part| {
            if let Some((_, tail)) = remainder.split_once(part) {
                remainder = tail;
                true
            } else {
                false
            }
        });
        evidence.leg(
            &format!("FD1 {name} admission and preserved file"),
            e::turn(&o, 4).contains("Error:") && ordered && e::preserved(&o),
            &o,
        );
        evidence.leg(
            &format!("FD1 {name} old call"),
            e::value(e::turn(&o, 5), answer),
            &o,
        );
        let o = e::restart(o, "(wrap 1)");
        eprintln!("FD1 {name} restart\n{}", e::text(&o));
        evidence.leg(
            &format!("FD1 {name} restart"),
            e::clean(&e::text(&o)) && e::value(&o.stdout, answer),
            &o,
        );
    }
    // Each route owns a fresh project; cached legs restore only their own binary's cache.
    let edit = "(defn pick ([x] x) ([x y] y) ([x y z] z))";
    for (name, imports, caller, realise, cached, blocked) in [
        (
            "contested",
            "(import [m [pick]])\n(import [n [pick]])",
            wrap,
            false,
            false,
            true,
        ),
        (
            "contested-after-call",
            "(import [m [pick]])\n(import [n [pick]])",
            wrap,
            true,
            false,
            true,
        ),
        (
            "uncontested-control",
            "(import [m [pick]])",
            wrap,
            false,
            false,
            true,
        ),
        (
            "plain-selected-negative",
            "(import [m [pick]])\n(import [n [pick]])",
            "(defn wrap [x] (pick x x x x))",
            true,
            false,
            false,
        ),
        (
            "renamed",
            "(import [m [(pick pk)]])",
            "(defn wrap [x] (pk x x))",
            false,
            false,
            true,
        ),
        (
            "unrenamed-control",
            "(import [m [pick]])",
            wrap,
            false,
            false,
            true,
        ),
        (
            "contested-cached",
            "(import [m [pick]])\n(import [n [pick]])",
            wrap,
            false,
            true,
            true,
        ),
        (
            "renamed-cached",
            "(import [m [(pick pk)]])",
            "(defn wrap [x] (pk x x))",
            false,
            true,
            true,
        ),
        ("glob", "(import [m [*]])", wrap, false, false, true),
        (
            "re-export",
            "(import [shell [pick]])",
            wrap,
            false,
            false,
            true,
        ),
    ] {
        let initial = format!("{family}\n");
        let setup = format!(
            "{imports}\n{caller}\n{}\n",
            if realise { "(wrap 3)" } else { "919191" }
        );
        let trial =
            format!("/mod m\n/sh cp m.cl before.cl\n{edit}\n(pick 1 2)\n(pick 1 2 3)\n/quit\n");
        let cr = e::bare()
            .file("m.cl", &initial)
            .file(
                "n.cl",
                if blocked {
                    "(defn pick [] true)\n"
                } else {
                    "(defn pick [a b c d] d)\n"
                },
            )
            .file("shell.cl", "(import [m [pick]])\n(export [m [pick]])\n");
        let (o, edit_turn) = if cached {
            let warm = cr.stdin(&format!("{setup}/quit\n")).output();
            eprintln!("FD1 {name} warm\n{}", e::text(&warm));
            evidence.leg(
                &format!("FD1 {name} setup"),
                warm.status.success()
                    && e::clean(&e::text(&warm))
                    && warm.read_tmp("user.cl").contains(caller)
                    && warm.tmp_exists(".cranelisp-cache/user.meta.json")
                    && warm.tmp_exists(".cranelisp-cache/m.meta.json"),
                &warm,
            );
            let o = warm
                .run_again()
                .env("CRANELISP_MODULE_TRACE", "1")
                .stdin(&trial)
                .output();
            evidence.leg(
                &format!("FD1 {name} restart reads own cache"),
                o.stderr.contains("cache hit (.meta valid) for m\n"),
                &o,
            );
            (o, 2)
        } else {
            let count = setup.lines().count();
            let o = cr.stdin(&format!("{setup}{trial}")).output();
            evidence.leg(
                &format!("FD1 {name} setup"),
                (0..count).all(|i| e::clean(e::turn(&o, i)))
                    && o.read_tmp("user.cl").contains(caller)
                    && (!realise || e::value(e::turn(&o, count - 1), 3)),
                &o,
            );
            (o, count + 2)
        };
        eprintln!(
            "FD1 {name} trial\n{}\nFD1 {name} saved m.cl\n{}",
            e::text(&o),
            o.read_tmp("m.cl")
        );
        let change = e::turn(&o, edit_turn);
        let mut remainder = change;
        let ordered = [
            "m/pick",
            "old language type:",
            "proposed language type:",
            "blocking dependents: user/wrap",
            "retain the old type or introduce a new name",
        ]
        .iter()
        .all(|part| {
            if let Some((_, tail)) = remainder.split_once(part) {
                remainder = tail;
                true
            } else {
                false
            }
        });
        evidence.leg(
            &format!("FD1 {name} admission and file"),
            o.status.success()
                && if blocked {
                    change.contains("Error:")
                        && ordered
                        && o.read_tmp("before.cl") == initial
                        && o.read_tmp("m.cl") == initial
                } else {
                    e::clean(change)
                        && o.read_tmp("before.cl") == initial
                        && o.read_tmp("m.cl").contains(edit)
                },
            &o,
        );
        evidence.leg(
            &format!("FD1 {name} live family"),
            e::value(e::turn(&o, edit_turn + 1), 2)
                && if blocked {
                    e::turn(&o, edit_turn + 2).contains("no matching signature")
                } else {
                    e::value(e::turn(&o, edit_turn + 2), 3)
                },
            &o,
        );
    }
    // Caller-side controls (§13.204): a family blocks and appears in /refs, like a plain caller.
    for (name, caller) in [
        (
            "family-caller-control",
            "(defn caller ([x] (helper x)) ([x y] y))",
        ),
        ("plain-caller-control", "(defn caller [x] (helper x))"),
    ] {
        let o = e::bare().stdin(&format!("(defn helper [x] x)\n{caller}\n/refs helper\n/sh cp user.cl before.cl\n(defn helper [x] \"s\")\n(caller 11)\n/quit\n")).output();
        eprintln!("FD1 {name}\n{}", e::text(&o));
        evidence.leg(
            &format!("FD1 {name} setup"),
            (0..2).all(|i| e::clean(e::turn(&o, i))),
            &o,
        );
        evidence.leg(
            &format!("FD1 {name} refs"),
            e::clean(e::turn(&o, 2)) && e::turn(&o, 2).contains("user/caller"),
            &o,
        );
        evidence.leg(
            &format!("FD1 {name} refused and retained"),
            o.status.success()
                && e::turn(&o, 4).contains("blocking dependents: user/caller")
                && e::preserved(&o)
                && e::value(e::turn(&o, 5), 11),
            &o,
        );
    }
    evidence.finish();
}

// spec: repl/spec/18-redefinition.md §18.1, §18.3; spec/05-definitions.md §5.13 — a cluster's plain callable replaces the prior family during checking.
#[test]
fn s130_family_to_plain_cluster_reads_its_own_definition() {
    use helpers::e2e::Stage::*;
    use s130_evidence as e;
    let family = "(defn pick ([x] x) ([x y] \"s\"))\n";
    let replacement =
        "(begin (defn pick [x y] 7) (defn wrap [x] (primitives/add-i64 (pick x x) 1)))";
    let mut evidence = e::Evidence::default();
    let o = e::bare()
        .stdin(&format!("{family}{replacement}\n(wrap 1)\n/quit\n"))
        .output();
    eprintln!("SEAM begin live\n{}", e::text(&o));
    evidence.leg(
        "seam begin accepts staged plain function",
        e::clean(&e::text(&o))
            && e::value(&o.stdout, 8)
            && o.read_tmp("user.cl").contains("(defn pick [x y] 7)"),
        &o,
    );
    let o = e::restart(o, "(wrap 1)");
    eprintln!("SEAM begin restart\n{}", e::text(&o));
    evidence.leg(
        "seam begin restart",
        e::clean(&e::text(&o)) && e::value(&o.stdout, 8),
        &o,
    );
    let o = e::bare()
        .cli_flag("--no-cache")
        .file("m.cl", family)
        .user("(import [m [pick]])\n")
        .staged_output(&[
            Line("(pick 1 2)"),
            Write("m.cl", replacement.as_bytes()),
            LineUntilOutput("/sh true", "[updated: m.cl]"),
            Line("(m/wrap 1)"),
        ]);
    eprintln!("SEAM module live\n{}", e::text(&o));
    evidence.leg(
        "seam module reload",
        e::clean(&e::text(&o)) && e::value(&o.stdout, 8),
        &o,
    );
    let o = e::restart(o, "(m/wrap 1)");
    eprintln!("SEAM module restart\n{}", e::text(&o));
    evidence.leg(
        "seam module restart",
        e::clean(&e::text(&o)) && e::value(&o.stdout, 8),
        &o,
    );
    for (name, initial, candidate, accepted, answer) in [
        (
            "cluster-String-used-as-Int",
            family,
            "(begin (defn pick [x y] \"s\") (defn wrap [x] (primitives/add-i64 (pick x x) 1)))",
            false,
            0,
        ),
        (
            "cluster-Int-used-as-String",
            family,
            "(begin (defn pick [x y] 7) (defn wrap [x] (primitives/str-len (pick x x))))",
            false,
            0,
        ),
        (
            "plain-to-family",
            "(defn pick [x y] 7)",
            "(begin (defn pick ([x] x) ([x y] \"s\")) (defn wrap [x] (primitives/str-len (pick x x))))",
            true,
            1,
        ),
    ] {
        let initial = initial.trim_end();
        let o = e::bare()
            .stdin(&format!(
                "{initial}\n/sh cp user.cl before.cl\n{candidate}\n(wrap 1)\n/quit\n"
            ))
            .output();
        eprintln!("FP1 {name} live\n{}", e::text(&o));
        evidence.leg(&format!("FP1 {name} setup"), e::clean(e::turn(&o, 0)), &o);
        evidence.leg(
            &format!("FP1 {name} admission"),
            if accepted {
                e::clean(e::turn(&o, 2))
                    && e::value(e::turn(&o, 3), answer)
                    && o.read_tmp("user.cl")
                        .contains("(defn pick ([x] x) ([x y] \"s\"))")
            } else {
                e::mismatch(e::turn(&o, 2))
                    && e::turn(&o, 2).contains("primitives/Int")
                    && e::turn(&o, 2).contains("primitives/String")
                    && e::preserved(&o)
                    && e::turn(&o, 3).contains("undefined variable: wrap")
            },
            &o,
        );
        let o = e::restart(o, "(wrap 1)");
        eprintln!("FP1 {name} restart\n{}", e::text(&o));
        evidence.leg(
            &format!("FP1 {name} restart"),
            if accepted {
                e::clean(&e::text(&o)) && e::value(&o.stdout, answer)
            } else {
                o.stdout.contains("undefined variable: wrap")
            },
            &o,
        );
    }
    evidence.finish();
}

// spec: repl/spec/18-redefinition.md §18.6 — a restored inheritor blocks an incompatible default without a rebuild.
#[test]
fn s130_wi1_exports_restores_inheritor_before_trait_edit() {
    use s130_evidence as e;
    let home = "(deftrait R (present [self] 7))\n";
    let writer =
        "(import [t [R present]])\n(impl R primitives/Bool)\n(defn probe [] (present true))\n";
    let mut evidence = e::Evidence::default();
    for variant in ["entry", "mod"] {
        let warm = e::bare()
            .file("t.cl", home)
            .file("w.cl", writer)
            .cli_flag("t.cl")
            .stdin("/exports w\n/quit\n")
            .output();
        evidence.leg(
            &format!("WI1 {variant} warm exports"),
            e::clean(&e::text(&warm)) && warm.stdout.contains("probe"),
            &warm,
        );
        let o = warm
            .run_again()
            .cli_flag(if variant == "entry" {
                "t.cl"
            } else {
                "user.cl"
            })
            .env("CRANELISP_MODULE_TRACE", "1")
            .env("CRANELISP_SCHEDULER_TRACE", "1")
            .stdin(&format!(
                "{}/exports w\n(deftrait R (present [self] (primitives/add-i64 self 1)))\n/quit\n",
                if variant == "mod" { "/mod t\n" } else { "" }
            ))
            .output();
        eprintln!(
            "WI1 {variant}\n{}\nWI1 saved t.cl\n{}",
            e::text(&o),
            o.read_tmp("t.cl")
        );
        evidence.leg(
            &format!("WI1 {variant} cache hit w"),
            o.stderr.contains("cache hit (.meta valid) for w\n"),
            &o,
        );
        // No compile in the whole trial is stronger than none before the edit.
        let compiled = o.stderr.lines().any(|line| {
            line.contains("module=w")
                && [
                    "RecompileModule",
                    "ClearModuleState",
                    "ReRegisterModule",
                    "ModuleStateTypechecking",
                ]
                .iter()
                .any(|event| line.contains(event))
        });
        evidence.leg(
            &format!("WI1 {variant} no w compile"),
            !compiled && o.stderr.contains("RegisterModuleCached\tmodule=w"),
            &o,
        );
        let edit = e::turn(&o, if variant == "entry" { 1 } else { 2 });
        evidence.leg(
            &format!("WI1 {variant} incompatible default refused"),
            edit.contains("Error:")
                && edit.contains("inherits `present`")
                && edit.contains("primitives/Bool")
                && edit.contains("module `w`")
                && o.read_tmp("t.cl") == home
                && o.read_tmp("w.cl") == writer,
            &o,
        );
    }
    evidence.finish();
}
