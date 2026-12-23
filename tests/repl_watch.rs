//! Sprint 64 Wave 6 batch 2 Part B carry-forward — File Watching cluster.
//!
//! Per the Wave 6 batch 2 audit, these 12 tests carry forward the
//! file-watching surface from `tests/sprint23.rs` (lines 540–1061). The
//! audit notes `repl/spec.md §14` has zero existing `[Tested]` annotations
//! across the carry-forward suite — these tests are the first §14 coverage.
//!
//! Spec anchors:
//!   - `repl/spec.md §14.1` — Watch Scope
//!   - `repl/spec.md §14.2` — Eager Recompilation (cascade, content hash)
//!   - `repl/spec.md §14.3` — Notification Format
//!   - `repl/spec.md §14.4` — Error Blocking (NO last-known-good; retry on fix)
//!   - `repl/spec.md §14.7` — Interaction with Object Cache
//!
//! Mode: subprocess REPL via the `Cranelisp` builder with piped stdin.
//! The harness writes `prelude.cl` + helper modules to the per-test
//! TempDir; the REPL is started in that cwd; tests use `/sh` shell
//! escapes to mutate watched files mid-session and `/sh sleep 0.5` to
//! give the FSEvents poller a window to fire.
//!
//! Note on #35 `watch_unchanged_modules_keep_cache`: per audit, that
//! test is the only Rust-API-only test in `sprint23.rs` (it imports
//! `cranelisp_backend::cache::*` directly). It is NOT carried forward
//! e2e here — `design/arch/fixmes/0144-harvest-tests-legacy-sprint23.md`
//! commits to `/int` (and downstream `/backend`) harvesting the
//! cache-manifest invariant test as a `#[cfg(test)]` unit test in
//! the owning crate. The 12 tests below are the e2e-shape watch
//! cluster only.

#[path = "helpers/e2e.rs"]
mod e2e;

use e2e::{CrOutput, Cranelisp};

/// Conventional prelude pulling primitives and defining the Num trait
/// for Int. Shared across watch tests that use operators (`+`).
const WATCH_PRELUDE_NUM: &str = "\
(export [primitives [*]])
(deftrait Num (+ [a b] self) (- [a b] self) (* [a b] self))
(impl Num Int (defn + [a b] (add-i64 a b)) (defn - [a b] (sub-i64 a b)) (defn * [a b] (mul-i64 a b)))
";

/// Minimal primitives-only prelude used by tests that only need bare
/// `add-i64` style calls (no operators or trait dispatch).
/// Re-EXPORT (not import) so the primitives flow through the implicit prelude
/// glob to the user site as bare names — spec §8.4 / §8.8 (FIXME 0263).
const WATCH_PRELUDE_PRIMS: &str = "(export [primitives [*]])\n";

// Every helper module a prelude here reaches opens with `(import [prelude []])`,
// in its initial file and in each `/sh echo` rewrite. Without the null import
// its implicit prelude import would close a cycle with the prelude (spec
// §8.8.1), and the session would fail at startup rather than exercise the edit.

/// The watched helper `mymod`, as the prelude first loads it.
const MYMOD: &str = "(import [prelude []])\n(defn val [] 42)";

/// Asserts that turn 1, the evaluation before the edit, gave `value`, so that
/// the session started cleanly and any `[errors:]` belongs to the edit.
fn assert_pre_edit_evaluation(out: &CrOutput, value: &str) {
    let first = out.stdout.split("user>").nth(1).unwrap_or("");
    assert!(
        first.contains(value),
        "precondition: the evaluation before the edit gives {value}: stdout={}\nstderr={}",
        out.stdout,
        out.stderr
    );
}

// =============================================================================
// 1. Watch Scope (§14.1)
// =============================================================================

// spec: repl/spec.md §14.1 — watch directories containing loaded files.
//   Editing a known module's `.cl` file should produce an `[updated:]`
//   or `[errors:]` notification. The watcher monitors the project
//   root because `prelude.cl` imports `mymod`, putting it in the
//   `file_to_module` map.
//
// (carry: legacy/sprint23.rs::watch_detects_source_change)
#[test]
fn watch_emits_notification_when_loaded_module_source_changes() {
    let prelude = format!("{WATCH_PRELUDE_PRIMS}(import [mymod [val]])\n");
    let stdin = "\
(add-i64 1 2)
/sh sleep 0.3
/sh echo '(import [prelude []]) (defn val [] 99)' > mymod.cl
/sh sleep 0.5
(add-i64 10 20)
/quit
";
    let out = Cranelisp::new()
        .repl()
        .file("prelude.cl", &prelude)
        .file("mymod.cl", MYMOD)
        .stdin(stdin)
        .output();
    assert_pre_edit_evaluation(&out, ":primitives/Int 3");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("[updated: mymod.cl]") || combined.contains("[errors: mymod.cl]"),
        "watcher should emit [updated: mymod.cl] or [errors: mymod.cl] notification: stdout={}\nstderr={}",
        out.stdout,
        out.stderr
    );
}

// =============================================================================
// 2. Change Detection (§14.2 — cascade, content hash)
// =============================================================================

// spec: repl/spec.md §14.2 — content-hash filter.
//   `touch` on a known module changes mtime but not content; the
//   content-hash gate must filter this out. NEGATIVE-shape: assert
//   that NO `[updated:` or `[errors:` notification appears.
//
// (carry: legacy/sprint23.rs::watch_ignores_metadata_only_changes)
#[test]
fn watch_does_not_notify_on_metadata_only_change() {
    let prelude = format!("{WATCH_PRELUDE_PRIMS}(import [mymod [val]])\n");
    let stdin = "\
(add-i64 1 2)
/sh sleep 0.3
/sh touch mymod.cl
/sh sleep 0.5
(add-i64 10 20)
/quit
";
    let out = Cranelisp::new()
        .repl()
        .file("prelude.cl", &prelude)
        .file("mymod.cl", MYMOD)
        .stdin(stdin)
        .output();
    assert_pre_edit_evaluation(&out, ":primitives/Int 3");
    assert!(
        !out.stdout.contains("[updated:") && !out.stdout.contains("[errors:"),
        "metadata-only change (touch, same content) should NOT trigger notification: stdout={}",
        out.stdout
    );
}

// spec: repl/spec.md §14.2 — cascade invalidation.
//   Module A imports module B. Editing B's source should produce
//   `[updated:]` notifications for BOTH B (direct change) and A
//   (cascade — A's compiled output depends on B's exports).
//
// (carry: legacy/sprint23.rs::watch_cascade_invalidation)
#[test]
fn watch_cascade_invalidates_dependent_module_on_dep_change() {
    let prelude = format!("{WATCH_PRELUDE_PRIMS}(import [mod_a [val-a]])\n");
    let stdin = "\
(add-i64 1 2)
/sh sleep 0.3
/sh echo '(import [prelude []]) (defn val-b [] 99)' > mod_b.cl
/sh sleep 0.5
(add-i64 10 20)
/quit
";
    let out = Cranelisp::new()
        .repl()
        .file("prelude.cl", &prelude)
        .file(
            "mod_a.cl",
            "(import [prelude []])\n(import [mod_b [val-b]])\n(defn val-a [] (val-b))",
        )
        .file("mod_b.cl", "(import [prelude []])\n(defn val-b [] 10)")
        .stdin(stdin)
        .output();
    assert_pre_edit_evaluation(&out, ":primitives/Int 3");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("[updated: mod_b.cl]") || combined.contains("[errors: mod_b.cl]"),
        "mod_b should get an update notification: stdout={}",
        out.stdout
    );
    assert!(
        combined.contains("[updated: mod_a.cl]") || combined.contains("[errors: mod_a.cl]"),
        "mod_a should get a cascade update notification: stdout={}",
        out.stdout
    );
}

// =============================================================================
// 3. Notification Format (§14.3)
// =============================================================================

// spec: repl/spec.md §14.3 — `[updated: <file>]` notification format.
//   Edit produces `[updated: mymod.cl]` (or `[errors:]` on failure).
//
// (carry: legacy/sprint23.rs::watch_notification_format)
#[test]
fn watch_notification_uses_bracketed_file_format() {
    let prelude = format!("{WATCH_PRELUDE_PRIMS}(import [mymod [val]])\n");
    let stdin = "\
(add-i64 1 2)
/sh sleep 0.3
/sh echo '(import [prelude []]) (defn val [] 99)' > mymod.cl
/sh sleep 0.5
(add-i64 10 20)
/quit
";
    let out = Cranelisp::new()
        .repl()
        .file("prelude.cl", &prelude)
        .file("mymod.cl", MYMOD)
        .stdin(stdin)
        .output();
    assert_pre_edit_evaluation(&out, ":primitives/Int 3");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("[updated: mymod.cl]") || combined.contains("[errors: mymod.cl]"),
        "notification should use [updated: <file>] or [errors: <file>] format: stdout={}",
        out.stdout
    );
}

// spec: repl/spec.md §14.3 — per-module notifications (no truncation).
//   Each module gets its own line. Edit two modules in one shell
//   command; at least one notification must appear.
//
// (carry: legacy/sprint23.rs::watch_notification_truncation)
#[test]
fn watch_emits_per_module_notifications_without_truncation() {
    let prelude =
        format!("{WATCH_PRELUDE_PRIMS}(import [mod_a [val-a]])\n(import [mod_b [val-b]])\n");
    let stdin = "\
(add-i64 1 2)
/sh sleep 0.5
/sh echo '(import [prelude []]) (defn val-a [] 10)' > mod_a.cl; echo '(import [prelude []]) (defn val-b [] 20)' > mod_b.cl
/sh sleep 1.0
(add-i64 10 20)
/quit
";
    let out = Cranelisp::new()
        .repl()
        .file("prelude.cl", &prelude)
        .file("mod_a.cl", "(import [prelude []])\n(defn val-a [] 1)")
        .file("mod_b.cl", "(import [prelude []])\n(defn val-b [] 2)")
        .stdin(stdin)
        .output();
    assert_pre_edit_evaluation(&out, ":primitives/Int 3");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("[updated:") || combined.contains("[errors:"),
        "should have at least one notification: stdout={}",
        out.stdout
    );
}

// spec: repl/spec.md §14.2 + §14.3 — a detected reload completes before the
// next evaluation, and its notification is deferred during input.
//   The notification line must NOT interleave with an expression
//   result line (e.g. `:Int 42`). REGRESSION-GUARD: the watcher
//   architecture only polls between prompts; this test guards that
//   property by line-by-line scanning for any line containing both
//   a result tag and a notification.
//
// (carry: legacy/sprint23.rs::watch_notification_deferred_during_input)
#[test]
fn watch_notification_appears_at_prompt_boundary_not_mid_result() {
    let prelude = "(export [mymod [val]])\n";
    let stdin = "\
(val)
/sh sleep 0.3
/sh echo '(import [prelude []]) (defn val [] 99)' > mymod.cl
/sh sleep 0.5
(val)
/quit
";
    let out = Cranelisp::new()
        .repl()
        .file("prelude.cl", prelude)
        .file("mymod.cl", MYMOD)
        .stdin(stdin)
        .output();
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "watch reload and following evaluation must complete successfully; {details}"
    );
    let initial = out
        .stdout
        .find(":primitives/Int 42")
        .unwrap_or_else(|| panic!("initial value must be observed before reload; {details}"));
    let notification = out
        .stdout
        .find("[updated: mymod.cl]")
        .unwrap_or_else(|| panic!("successful reload notification must appear; {details}"));
    let updated = out
        .stdout
        .find(":primitives/Int 99")
        .unwrap_or_else(|| panic!("the first evaluation after reload must observe 99; {details}"));
    assert!(
        initial < notification && notification < updated,
        "initial value, completed reload, and updated evaluation must appear in order; {details}"
    );
    for line in out.stdout.lines() {
        let has_result = line.contains(":Int ");
        let has_notification = line.contains("[updated:") || line.contains("[errors:");
        assert!(
            !(has_result && has_notification),
            "notification must not appear on the same line as a result: line={line:?}"
        );
    }
}

// Shared Q7 watcher setup. The two named callers force distinct Int and String
// realizations; the sentinel exposes any replay of an unrelated prompt
// expression.
fn generic_demand_reload_session(import_directly: bool) -> CrOutput {
    let prelude = if import_directly {
        WATCH_PRELUDE_PRIMS.to_string()
    } else {
        format!("{WATCH_PRELUDE_PRIMS}(export [generic_value [value-for]])\n")
    };
    let direct_import = if import_directly {
        "(import [generic_value [value-for]])\n"
    } else {
        ""
    };
    let stdin = format!(
        "{direct_import}\
(defn call-int [] (value-for 0))
(defn call-string [] (value-for \"text\"))
(call-int)
(call-string)
31337
/sh sleep 0.3
/sh echo '(import [prelude []]) (defn value-for [_] 42)' > generic_value.cl
/sh sleep 0.5
(call-int)
(call-string)
/quit
"
    );
    // The export route needs the null import; the direct-import control
    // carries it too, so the pair still differs only in the edge.
    Cranelisp::new()
        .repl()
        .file("prelude.cl", &prelude)
        .file(
            "generic_value.cl",
            "(import [prelude []])\n(defn value-for [_] 7)",
        )
        .stdin(&stdin)
        .output()
}

// spec: repl/spec.md §14.2 and design/int/session-transaction.md §7.3 — watcher reload
// recovers every prior concrete demand for a replaced generic dependency
// without replaying stale prompt expressions. The transitive prelude-export
// edge is the public subject; the direct-import sibling below is its control.
#[test]
fn watch_reload_recovers_two_generic_demands_without_replaying_stale_expression() {
    let out = generic_demand_reload_session(false);
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "generic dependency reload and both following calls must succeed; {details}"
    );
    assert_eq!(
        out.stdout.matches(":primitives/Int 31337").count(),
        1,
        "the unrelated prior prompt expression must not replay during reload; {details}"
    );
    let sentinel = out
        .stdout
        .find(":primitives/Int 31337")
        .expect("sentinel count established above");
    let notification = out
        .stdout
        .find("[updated: generic_value.cl]")
        .unwrap_or_else(|| panic!("successful dependency reload must be reported; {details}"));
    let (before_reload, after_reload) = out.stdout.split_at(notification);
    assert_eq!(
        before_reload.matches(":primitives/Int 7").count(),
        2,
        "both concrete callers must observe the initial generic body before reload; {details}"
    );
    assert_eq!(
        after_reload.matches(":primitives/Int 42").count(),
        2,
        "both recovered concrete callers must observe the replacement body after reload; {details}"
    );
    assert!(
        !after_reload.contains(":primitives/Int 7"),
        "no recovered caller may retain the prior generic body after reload; {details}"
    );
    let replacement = after_reload
        .find(":primitives/Int 42")
        .map(|offset| notification + offset)
        .expect("replacement result count established above");
    assert!(
        sentinel < notification && notification < replacement,
        "the stale expression, completed reload, and replacement calls must occur in order; {details}"
    );
}

// spec: repl/spec.md §14.2 and design/int/session-transaction.md §7.3 — direct-import
// control for the same two demands and stale-expression oracle. This keeps the
// reload subject identical while making the changed dependency an explicit
// edge of the user module rather than a transitive prelude export.
#[test]
fn watch_reload_direct_import_recovers_two_generic_demands_control() {
    let out = generic_demand_reload_session(true);
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "direct-import generic dependency reload and following calls must succeed; {details}"
    );
    assert_eq!(
        out.stdout.matches(":primitives/Int 31337").count(),
        1,
        "the unrelated prior prompt expression must not replay during direct reload; {details}"
    );
    let notification = out
        .stdout
        .find("[updated: generic_value.cl]")
        .unwrap_or_else(|| {
            panic!("successful direct dependency reload must be reported; {details}")
        });
    let (before_reload, after_reload) = out.stdout.split_at(notification);
    assert_eq!(
        before_reload.matches(":primitives/Int 7").count(),
        2,
        "both direct-import callers must observe the initial body before reload; {details}"
    );
    assert_eq!(
        after_reload.matches(":primitives/Int 42").count(),
        2,
        "both direct-import callers must observe the replacement after reload; {details}"
    );
    assert!(
        !after_reload.contains(":primitives/Int 7"),
        "no direct-import caller may retain the prior body after reload; {details}"
    );
    let sentinel = out
        .stdout
        .find(":primitives/Int 31337")
        .unwrap_or_else(|| panic!("sentinel must be present exactly once; {details}"));
    let replacement = after_reload
        .find(":primitives/Int 42")
        .map(|offset| notification + offset)
        .expect("replacement result count established above");
    assert!(
        sentinel < notification && notification < replacement,
        "sentinel, completed direct reload, and replacement calls must occur in order; {details}"
    );
}

// =============================================================================
// 4. Eager Recompilation (§14.2)
// =============================================================================

// spec: repl/spec.md §14.2 — eager recompilation on detected change.
//   After a content edit the REPL must emit `[updated: mymod.cl]`
//   (the success notification, distinct from `[errors:]`).
//
// (carry: legacy/sprint23.rs::watch_automatic_recompilation)
#[test]
fn watch_recompiles_changed_module_eagerly() {
    let prelude = format!("{WATCH_PRELUDE_PRIMS}(import [mymod [val]])\n");
    let stdin = "\
(add-i64 1 2)
/sh sleep 0.3
/sh echo '(import [prelude []]) (defn val [] 99)' > mymod.cl
/sh sleep 0.5
(add-i64 10 20)
/quit
";
    let out = Cranelisp::new()
        .repl()
        .file("prelude.cl", &prelude)
        .file("mymod.cl", MYMOD)
        .stdin(stdin)
        .output();
    assert_pre_edit_evaluation(&out, ":primitives/Int 3");
    assert!(
        out.stdout.contains("[updated: mymod.cl]"),
        "module should be eagerly recompiled with [updated: mymod.cl]: stdout={}",
        out.stdout
    );
}

// spec: repl/spec.md §14.2 — type incompatibility on reload.
//   Mutating the prelude to break a trait method body produces a
//   reload result notification (success or error). The pre-edit
//   evaluation `(+ 1 2)` must yield 3.
//
// (carry: legacy/sprint23.rs::watch_type_incompatibility_on_reload)
#[test]
fn watch_notifies_when_reload_introduces_type_incompatibility() {
    let stdin = "\
(+ 1 2)
/sh sleep 0.3
/sh echo '(export [primitives [*]]) (deftrait Num (+ [a b] self)) (impl Num Int (defn + [a b] \"not-an-int\"))' > prelude.cl
/sh sleep 0.5
(+ 10 20)
/quit
";
    let out = Cranelisp::new()
        .repl()
        .file("prelude.cl", WATCH_PRELUDE_NUM)
        .stdin(stdin)
        .output();
    assert!(
        out.stdout.contains("3"),
        "initial (+ 1 2) should return 3: stdout={}",
        out.stdout
    );
    assert!(
        out.stdout.contains("[updated: prelude.cl]") || out.stdout.contains("[errors: prelude.cl]"),
        "reload result should be notified: stdout={}",
        out.stdout
    );
}

// =============================================================================
// 5. Error Display + Blocking (§14.3, §14.4)
// =============================================================================

// spec: repl/spec.md §14.3 — `[errors: <file>]` format on parse failure.
//   Writing a syntax-error fragment to a watched module produces
//   the error-flavour notification.
//
// (carry: legacy/sprint23.rs::watch_error_display_format)
#[test]
fn watch_errors_notification_appears_on_broken_source() {
    let prelude = format!("{WATCH_PRELUDE_PRIMS}(import [mymod [val]])\n");
    let stdin = "\
(add-i64 1 2)
/sh sleep 0.3
/sh echo '(import [prelude []]) (defn val []' > mymod.cl
/sh sleep 0.5
(add-i64 10 20)
/quit
";
    let out = Cranelisp::new()
        .repl()
        .file("prelude.cl", &prelude)
        .file("mymod.cl", MYMOD)
        .stdin(stdin)
        .output();
    assert_pre_edit_evaluation(&out, ":primitives/Int 3");
    assert!(
        out.stdout.contains("[errors: mymod.cl]"),
        "reload failure should display [errors: mymod.cl]: stdout={}",
        out.stdout
    );
}

// spec: repl/spec.md §14.4 — errors block evaluation (NO last-known-good).
//   REGRESSION-GUARD: spec evolved away from a "last-known-good"
//   fallback. After a syntax error in a watched file, evaluation
//   must be blocked with a "Cannot evaluate" message; the test name
//   preserves the spec-pivot history.
//
// (carry: legacy/sprint23.rs::watch_error_recovery_last_known_good)
#[test]
fn watch_errors_block_evaluation_no_last_known_good() {
    let prelude = format!("{WATCH_PRELUDE_NUM}(import [mymod [val]])\n");
    let stdin = "\
(+ 1 2)
/sh sleep 0.3
/sh echo '(import [prelude []]) (defn val []' > mymod.cl
/sh sleep 0.5
(+ 10 20)
/quit
";
    let out = Cranelisp::new()
        .repl()
        .file("prelude.cl", &prelude)
        .file("mymod.cl", MYMOD)
        .stdin(stdin)
        .output();
    assert_pre_edit_evaluation(&out, ":primitives/Int 3");
    assert!(
        out.stdout.contains("[errors:"),
        "syntax error should trigger [errors:] notification: stdout={}",
        out.stdout
    );
    assert!(
        out.stdout.contains("Cannot evaluate"),
        "errors should block evaluation with 'Cannot evaluate' message: stdout={}",
        out.stdout
    );
}

// spec: repl/spec.md §14.4 — error resolved on next successful change.
//   REGRESSION-GUARD: break → fix loop. After a failed reload, fixing
//   the file should produce `[updated:]` and clear the error state.
//
// (carry: legacy/sprint23.rs::watch_retry_on_next_change)
#[test]
fn watch_clears_error_state_when_subsequent_edit_fixes_source() {
    let prelude = format!("{WATCH_PRELUDE_PRIMS}(import [mymod [val]])\n");
    let stdin = "\
(add-i64 1 2)
/sh sleep 0.3
/sh echo '(import [prelude []]) (defn val []' > mymod.cl
/sh sleep 0.5
(add-i64 10 20)
/sh sleep 0.1
/sh echo '(import [prelude []]) (defn val [] 99)' > mymod.cl
/sh sleep 0.5
(add-i64 10 20)
/quit
";
    let out = Cranelisp::new()
        .repl()
        .file("prelude.cl", &prelude)
        .file("mymod.cl", MYMOD)
        .stdin(stdin)
        .output();
    assert_pre_edit_evaluation(&out, ":primitives/Int 3");
    assert!(
        out.stdout.contains("[errors:"),
        "first change (broken) should trigger [errors:] notification: stdout={}",
        out.stdout
    );
    assert!(
        out.stdout.contains("[updated: mymod.cl]"),
        "second change (fix) should produce [updated: mymod.cl]: stdout={}",
        out.stdout
    );
}

// spec: repl/spec/14-file-watching.md §14.4 — a module that fails to recompile
// is reported as `[errors: <file>]`, evaluation is refused, and slash commands
// stay available. Here the edit makes a module the prelude imports fail
// typecheck. RED when authored (S122): most sessions hung at the reload, with
// no notification, every thread parked on a futex, and `/quit` never read.
// Imports through a REPL turn hung too, with or without a `deftype`. Controls
// that completed on every run: a parse error in the same shape
// (watch_errors_block_evaluation_no_last_known_good), an accepted reload, and
// a refused reload of the entry module. The importer's worker registered as a
// waiter on the already-failed dependency after its failure cascade had drained
// the waiters, so nothing woke it.
// defect: class=lost-wakeup locus=src/scheduler.rs::block_on_first_unready_closure_member found=S122 owner=/dev fixed=S122/63605970
#[test]
fn watch_type_error_reload_of_imported_module_blocks_without_hanging() {
    let stdin = "\
(mymod/val)
/sh sleep 0.3
/sh echo '(import [prelude []]) (defn val [] (val 1))' > mymod.cl
/sh sleep 0.5
5
/quit
";
    // The hang did not occur in every session, so all five must complete.
    for session in 1..=5 {
        let out = Cranelisp::new()
            .repl()
            .file("prelude.cl", "(import [mymod [val]])\n")
            .file("mymod.cl", MYMOD)
            .stdin(stdin)
            .timeout(std::time::Duration::from_secs(10))
            .try_output()
            .unwrap_or_else(|e| {
                panic!("session {session}: the REPL MUST report the failed reload and read `/quit`; {e}")
            });
        assert_pre_edit_evaluation(&out, ":primitives/Int 42");
        assert!(
            out.stdout.contains("[errors: mymod.cl]") && out.stdout.contains("Cannot evaluate"),
            "session {session}: the type error MUST be reported and block evaluation; stdout:\n{}",
            out.stdout
        );
    }
}

// =============================================================================
// 6. Cache Interaction (§14.7)
// =============================================================================

// spec: repl/spec.md §14.7 — cache invalidation on file change.
//   After an in-session edit + reload, `.cranelisp-cache/` must
//   exist (the recompilation step writes the cache).
//
// (carry: legacy/sprint23.rs::watch_invalidates_cache_on_change)
#[test]
fn watch_change_triggers_cache_directory_creation() {
    let prelude = format!("{WATCH_PRELUDE_PRIMS}(import [mymod [val]])\n");
    let stdin = "\
(add-i64 1 2)
/sh sleep 0.3
/sh echo '(import [prelude []]) (defn val [] 99)' > mymod.cl
/sh sleep 0.5
(add-i64 10 20)
/quit
";
    let out = Cranelisp::new()
        .repl()
        .file("prelude.cl", &prelude)
        .file("mymod.cl", MYMOD)
        .stdin(stdin)
        .output();
    assert_pre_edit_evaluation(&out, ":primitives/Int 3");
    assert!(
        out.stdout.contains("[updated: mymod.cl]") || out.stdout.contains("[errors: mymod.cl]"),
        "change should be detected and recompiled: stdout={}",
        out.stdout
    );
    assert!(
        out.tmp_exists(".cranelisp-cache"),
        "cache directory should exist after REPL session with module compilation; tmpdir={}",
        out.tmpdir.display()
    );
}

// NOTE on #35 `watch_unchanged_modules_keep_cache`:
//
// This Rust-API-only test (uses `cranelisp_backend::cache::*` directly)
// is intentionally NOT carried forward as e2e. Per audit recommendation
// (§A "Tests flagged for /sprint judgment") and the harvest commitment
// in `design/arch/fixmes/0144-harvest-tests-legacy-sprint23.md`, the
// cache-manifest invariant ("module B with unchanged source still hits
// cache after module A changes") is harvested into a `#[cfg(test)]`
// unit test inside `crates/cranelisp-backend/src/cache.rs` by the
// owning skill (/backend, via /int's harvest pass). The legacy file
// `tests/legacy/sprint23.rs::watch_unchanged_modules_keep_cache`
// preserves the existing test body verbatim until that harvest lands.

fn s124_sh_reload(target: Option<&str>) {
    let cr = Cranelisp::new()
        .file("real/math.cl", "(defn sq [x] (primitives/mul-i64 x x))")
        .user("(import [math [sq]]) (defn f [] (sq 3))");
    let root = cr.tmpdir_path();
    std::fs::hard_link(root.join("real/math.cl"), root.join("math.cl")).unwrap();
    let command = target.map_or_else(
        || "/sh true".to_owned(),
        |path| format!("/sh echo '(defn sq [x] (primitives/mul-i64 x 2))' > {path}"),
    );
    let out = cr
        .stdin(&format!("(f)\n{command}\n(f)\n"))
        .output()
        .assert_ok();
    let turns: Vec<_> = out.stdout.split("user> ").collect();
    assert!(turns[1].contains(":primitives/Int 9"), "{}", out.stdout);
    if target.is_some() {
        assert!(
            turns[2].contains("[updated: math.cl]") && turns[2].contains("[updated: user.cl]"),
            "save must be reported before its next prompt: {}",
            out.stdout
        );
        assert!(turns[3].contains(":primitives/Int 6"), "{}", out.stdout);
    } else {
        assert!(!out.stdout.contains("[updated:"), "{}", out.stdout);
        assert!(turns[3].contains(":primitives/Int 9"), "{}", out.stdout);
    }
}

// spec: repl/spec/14-file-watching.md §14.2 — T-1061, notification withheld
// defect: class=notification-only-detection locus=src/watch.rs::poll_changes found=S124 owner=/dev fixed=S124/b3e3887e
#[test]
fn s124_1061_save_without_notification() {
    s124_sh_reload(Some("real/math.cl"));
}

// spec: repl/spec/14-file-watching.md §14.2 — T-1061, watched-path late-notice subject
// defect: class=notification-only-detection locus=src/watch.rs::poll_changes found=S124 owner=/dev fixed=S124/b3e3887e
#[test]
fn s124_1061_watched_save_subject() {
    s124_sh_reload(Some("math.cl"));
}

// spec: repl/spec/14-file-watching.md §14.2 — T-1061, unchanged-file control
#[test]
fn s124_1061_no_save_control() {
    s124_sh_reload(None);
}

const XM2_INT: &str = "(defn h [] 1)\n(defn g [x] (primitives/add-i64 (h) 5))\n";
const XM2_STRING: &str =
    "(defn h [] \"four\")\n(defn g [x] (primitives/add-i64 (primitives/str-len (h)) 5))\n";

fn xm2_bare() -> Cranelisp {
    Cranelisp::new()
        .with_prelude(e2e::PreludeVariant::None)
        .timeout(std::time::Duration::from_secs(20))
}

fn xm2_no_file(root: &std::path::Path) -> Result<(), String> {
    if root.join("user.cl").exists() {
        Err("XM2 fixture requires user.cl to be absent".into())
    } else {
        Ok(())
    }
}

fn xm2_clean(text: &str) -> bool {
    let lower = text.to_lowercase();
    ![
        "error",
        "panicked",
        "cannot evaluate",
        "unknown command",
        "unrecognized command",
    ]
    .iter()
    .any(|word| lower.contains(word))
}

fn xm2_value(text: &str, value: i64) -> bool {
    regex::Regex::new(&format!(r"(?m)(?:^|> ):primitives/Int {value}\r?$"))
        .unwrap()
        .is_match(text)
}

fn xm2_after_update(o: &CrOutput) -> &str {
    assert!(
        !o.stdout.to_lowercase().contains("unknown command"),
        "{}",
        o.stdout
    );
    assert!(
        !o.stderr.to_lowercase().contains("unknown command"),
        "{}",
        o.stderr
    );
    o.stdout
        .split_once("[updated: m.cl]")
        .unwrap_or_else(|| panic!("XM2 never reached reload: {}{}", o.stdout, o.stderr))
        .1
}

fn xm2_generic(reverse: bool, second_type: bool, saved: bool, body_only: bool) {
    use e2e::Stage::*;
    let (old, new, before, after) = if body_only {
        (
            XM2_INT,
            "(defn h [] 2)\n(defn g [x] (primitives/add-i64 (h) 5))\n",
            6,
            7,
        )
    } else if reverse {
        (XM2_STRING, XM2_INT, 9, 6)
    } else {
        (XM2_INT, XM2_STRING, 6, 9)
    };
    let mut cr = xm2_bare().file("m.cl", old);
    if saved {
        cr = cr.user("(import [m []])\n");
    }
    let mut stages = vec![Line("/mod m"), Line("/mod user"), Line("(m/g 4)")];
    if second_type {
        stages.push(Line("(m/g \"s\")"));
    }
    if !saved {
        stages.push(Observe(xm2_no_file));
    }
    stages.extend([
        Write("m.cl", new.as_bytes()),
        LineUntilOutput("/sh true", "[updated: m.cl]"),
        Line("(m/g 4)"),
    ]);
    if second_type {
        stages.push(Line("(m/g \"s\")"));
    }
    let o = cr.staged_output(&stages);
    let _ = xm2_after_update(&o);
    let (setup, tail) = o
        .stdout
        .split_once("[updated: m.cl]")
        .expect("reload notification");
    assert!(
        xm2_clean(setup)
            && xm2_value(setup, before)
            && (!second_type || setup.matches(&format!(":primitives/Int {before}")).count() == 2),
        "XM2 setup: {}{}",
        o.stdout,
        o.stderr
    );
    assert!(
        o.status.success()
            && xm2_clean(tail)
            && xm2_value(tail, after)
            && (!second_type || tail.matches(&format!(":primitives/Int {after}")).count() == 2),
        "XM2 expected {after}, without abort: status={}\n{}{}",
        o.status,
        o.stdout,
        o.stderr
    );
    assert!(
        !tail.contains(&format!(":primitives/Int {before}\n")),
        "stale answer: {tail}"
    );
    if !saved {
        assert!(
            !o.tmp_exists("user.cl") && !tail.contains("[updated: user.cl]"),
            "{}",
            o.stdout
        );
    } else {
        assert!(tail.contains("[updated: user.cl]"), "{}", o.stdout);
    }
    let next = o
        .run_again()
        .stdin("/mod m\n/mod user\n(m/g 4)\n/quit\n")
        .output();
    assert!(
        next.status.success() && xm2_clean(&next.stdout) && xm2_value(&next.stdout, after),
        "XM2 fresh-session control: {}{}",
        next.stdout,
        next.stderr
    );
}

// spec: repl/spec/14-file-watching.md §14.2 — XM2: a holder without a file follows an Int-to-String save.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_xm2_absent_prompt_int_to_string() {
    xm2_generic(false, false, false, false);
}

// spec: repl/spec/14-file-watching.md §14.2 — XM2: the reverse change must answer 6 without aborting.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_xm2_absent_prompt_string_to_int() {
    xm2_generic(true, false, false, false);
}

// spec: repl/spec/14-file-watching.md §14.2 — XM2: two prior concrete demands are rebuilt.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
fn s130_xm2_absent_prompt_second_type() {
    xm2_generic(false, true, false, false);
}

// spec: repl/spec/14-file-watching.md §14.2 — XM2 body-only control, with no holder file.
#[test]
fn s130_xm2_body_only_control() {
    xm2_generic(false, false, false, true);
}

// spec: repl/spec/14-file-watching.md §14.2 — XM2 saved-holder control.
#[test]
fn s130_xm2_saved_holder_control() {
    xm2_generic(false, false, true, false);
}

#[cfg(unix)]
fn xm2_read_only(root: &std::path::Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(root, std::fs::Permissions::from_mode(0o500))
        .map_err(|e| e.to_string())
}

#[cfg(unix)]
fn xm2_writable(root: &std::path::Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(root, std::fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())
}

fn xm2_inline_file(root: &std::path::Path) -> Result<(), String> {
    let text = std::fs::read_to_string(root.join("user.cl")).map_err(|e| e.to_string())?;
    if text.contains("(mod ii)") && text.contains("(defn k []") {
        Ok(())
    } else {
        Err(format!(
            "inline module and k must have been saved: {text:?}"
        ))
    }
}

#[cfg(unix)]
fn xm2_definition_holder(inline: bool, saved: bool, failed_save: bool) {
    use e2e::Stage::*;
    let file_backed = saved || inline;
    let mut cr = xm2_bare().file("m.cl", "(defn h [] 1)\n");
    if saved {
        cr = cr.user("(import [m []])\n");
    }
    let mut stages = vec![Line("/mod m"), Line("/mod user")];
    if inline {
        stages.push(Line("(mod ii (defn q [] 9))"));
    }
    if failed_save {
        stages.push(Observe(xm2_read_only));
    }
    stages.push(Line("(defn k [] (primitives/add-i64 (m/h) 1))"));
    if failed_save {
        stages.push(Observe(xm2_writable));
    }
    stages.push(Line("(k)"));
    if !file_backed {
        stages.push(Observe(xm2_no_file));
    } else if inline {
        stages.push(Observe(xm2_inline_file));
    }
    stages.extend([
        Write("m.cl", b"(defn h [] \"four\")\n"),
        LineUntilOutput("/sh true", "[updated: m.cl]"),
        Line("(k)"),
    ]);
    let o = cr.staged_output(&stages);
    let tail = xm2_after_update(&o);
    let setup = o.stdout.split_once("[updated: m.cl]").unwrap().0;
    assert!(
        xm2_value(setup, 2),
        "XM2 own-definition setup never reached k: {}{}",
        o.stdout,
        o.stderr
    );
    if failed_save {
        assert!(
            o.stdout.to_lowercase().contains("failed to save")
                && o.stdout.to_lowercase().contains("permission denied"),
            "save did not fail: {}{}",
            o.stdout,
            o.stderr
        );
    } else {
        assert!(xm2_clean(setup), "XM2 setup: {}{}", o.stdout, o.stderr);
    }
    if saved && failed_save {
        assert!(
            o.status.success() && !tail.contains(":primitives/Int "),
            "XM2 safety control: no address or abort: status={}\n{}{}",
            o.status,
            o.stdout,
            o.stderr
        );
        return;
    }
    // No successful Int result is permitted here: k's old body cannot accept the new String.
    assert!(
        o.status.success()
            && tail.contains("Cannot evaluate")
            && !tail.contains(":primitives/Int "),
        "XM2 must lock without address or abort: status={}\n{}{}",
        o.status,
        o.stdout,
        o.stderr
    );
    if inline {
        assert!(
            tail.contains("user.cl — does not compile; fix it and save a version that compiles")
                && !tail.contains("not saved to a file"),
            "ordinary file lock: {tail}"
        );
    }
    if !file_backed {
        assert!(
            !tail.contains("[updated: user.cl]") && !tail.contains("user.cl —"),
            "{tail}"
        );
        assert!(
            tail.contains("not saved to a file")
                && tail.contains("m.cl")
                && tail.contains("restart"),
            "lock must name an available recovery: {tail}"
        );
    }
}

#[cfg(unix)]
struct Xm2Permissions(std::path::PathBuf, std::fs::Permissions);
#[cfg(unix)]
impl Xm2Permissions {
    fn remember(path: std::path::PathBuf) -> Self {
        let permissions = std::fs::metadata(&path).unwrap().permissions();
        Self(path, permissions)
    }
}
#[cfg(unix)]
impl Drop for Xm2Permissions {
    fn drop(&mut self) {
        if self.0.exists() {
            let _ = std::fs::set_permissions(&self.0, self.1.clone());
        }
    }
}

// spec: repl/spec/14-file-watching.md §14.2, §14.5 — XM2: an unsaved definition must be rebuilt or block evaluation.
// spec: repl/spec/15-session-persistence.md §15.1 — after write permission returns, an expression saves k and a restart has it.
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[test]
#[cfg(unix)]
fn s130_xm2_definition_failed_save_no_file() {
    use e2e::Stage::*;
    let cr = xm2_bare().file("m.cl", "(defn h [] 1)\n");
    let _permissions = Xm2Permissions::remember(cr.tmpdir_path());
    let mut o = cr.staged_output(&[
        Line("/mod m"),
        Line("/mod user"),
        Observe(xm2_read_only),
        Line("(defn k [] (primitives/add-i64 (m/h) 1))"),
        Observe(xm2_no_file),
        Observe(xm2_writable),
        Line("(k)"),
    ]);
    let text = format!("{}{}", o.stdout, o.stderr);
    assert!(
        text.contains("failed to save")
            && text.contains("Permission denied")
            && xm2_value(&o.stdout, 2),
        "{text}"
    );
    assert!(
        o.read_tmp("user.cl")
            .contains("(defn k [] (primitives/add-i64 (m/h) 1))")
    );
    for no_cache in [false, true] {
        let mut cr = o.run_again();
        if no_cache {
            cr = cr.cli_flag("--no-cache");
        }
        o = cr.stdin("(k)\n/quit\n").output();
        assert!(
            o.status.success() && xm2_value(&o.stdout, 2),
            "XM2 restart no_cache={no_cache}: {}{}",
            o.stdout,
            o.stderr
        );
    }
    let o = o.run_again().staged_output(&[
        Write("m.cl", b"(defn h [] \"four\")\n"),
        LineUntilOutput("/sh true", "[updated: m.cl]"),
        Line("(k)"),
    ]);
    let tail = xm2_after_update(&o);
    assert!(
        o.status.success()
            && tail.contains("Cannot evaluate")
            && tail.contains("user.cl — does not compile")
            && !tail.contains(":primitives/Int ")
            && !tail.contains("not saved to a file"),
        "{tail}"
    );
}

// spec: repl/spec/15-session-persistence.md §15.1; repl/spec/14-file-watching.md §14.5 — an inline mod saves the holder; an incompatible edit gives the ordinary file lock.
#[test]
#[cfg(unix)]
fn s130_xm2_definition_after_inline_mod() {
    xm2_definition_holder(true, false, false);
}

// spec: repl/spec/14-file-watching.md §14.2, §14.5 — XM2 safety control: a holder with a file and a later failed save cannot emit an address or abort.
#[test]
#[cfg(unix)]
fn s130_xm2_failed_save_with_file_safety_control() {
    xm2_definition_holder(false, true, true);
}

// spec: repl/spec/14-file-watching.md §14.2, §14.5 — XM2: the saved incompatible k locks the session.
#[test]
#[cfg(unix)]
fn s130_xm2_saved_definition_control() {
    xm2_definition_holder(false, true, false);
}

// spec: repl/spec/03-slash-commands.md — prompt cells must reject unknown commands.
#[test]
fn s130_prompt_unknown_command_control() {
    assert!(!xm2_clean(
        "error: unknown command 'reload'. Type /help for available commands."
    ));
    assert!(!xm2_clean("unknown command 'reload'"));
    assert!(xm2_clean(":primitives/Int 9"));
}

// spec: repl/spec/14-file-watching.md §14.2 — XM2: a previously unused concrete type uses the saved body.
#[test]
fn s130_xm2_unused_type_control() {
    use e2e::Stage::*;
    let o = xm2_bare().file("m.cl", XM2_INT).staged_output(&[
        Line("/mod m"),
        Line("/mod user"),
        Line("(m/g 4)"),
        Observe(xm2_no_file),
        Write("m.cl", XM2_STRING.as_bytes()),
        LineUntilOutput("/sh true", "[updated: m.cl]"),
        Line("(m/g \"s\")"),
    ]);
    let tail = xm2_after_update(&o);
    assert!(
        xm2_value(o.stdout.split_once("[updated: m.cl]").unwrap().0, 6),
        "{}",
        o.stdout
    );
    assert!(
        o.status.success() && xm2_clean(tail) && xm2_value(tail, 9),
        "{}{}",
        o.stdout,
        o.stderr
    );
}

// spec: repl/spec/14-file-watching.md §14.6 — XM2: restart establishes the new source in both directions.
#[test]
fn s130_xm2_fresh_session_control() {
    use e2e::Stage::*;
    for (old, new, before, after) in [(XM2_INT, XM2_STRING, 6, 9), (XM2_STRING, XM2_INT, 9, 6)] {
        let o = xm2_bare().file("m.cl", old).staged_output(&[
            Line("/mod m"),
            Line("/mod user"),
            Line("(m/g 4)"),
            Observe(xm2_no_file),
            Write("m.cl", new.as_bytes()),
            LineUntilOutput("/sh true", "[updated: m.cl]"),
        ]);
        assert!(
            o.status.success() && xm2_value(&o.stdout, before),
            "{}{}",
            o.stdout,
            o.stderr
        );
        let _ = xm2_after_update(&o);
        let next = o
            .run_again()
            .stdin("/mod m\n/mod user\n(m/g 4)\n/quit\n")
            .output();
        assert!(
            next.status.success() && xm2_clean(&next.stdout) && xm2_value(&next.stdout, after),
            "{}{}",
            next.stdout,
            next.stderr
        );
    }
}

#[cfg(unix)]
fn xm2_added_definition_legs(inline: bool, recover: bool) {
    use e2e::Stage::*;
    let mut stages = vec![Line("/mod m"), Line("/mod user")];
    if inline {
        stages.push(Line("(mod ii (defn q [] 9))"));
    } else {
        stages.push(Observe(xm2_read_only));
    }
    stages.push(Line("(defn k [] (primitives/add-i64 (m/h) 1))"));
    if !inline {
        stages.push(Observe(xm2_writable));
    }
    stages.push(Line("(k)"));
    let new = if recover {
        b"(defn h [] \"four\")\n".as_slice()
    } else {
        b"(defn h [] 2)\n".as_slice()
    };
    stages.extend([
        Write("m.cl", new),
        LineUntilOutput("/sh true", "[updated: m.cl]"),
        Line("(k)"),
    ]);
    if recover {
        stages.extend([
            Write("m.cl", b"(defn h [] 1)\n"),
            LineUntilOutput("/sh true", "[updated: m.cl]"),
            Line("(k)"),
        ]);
    }
    let o = xm2_bare()
        .file("m.cl", "(defn h [] 1)\n")
        .staged_output(&stages);
    let before = o
        .stdout
        .split_once("[updated: m.cl]")
        .expect("reload reached")
        .0;
    assert!(xm2_value(before, 2), "setup: {}{}", o.stdout, o.stderr);
    if !inline {
        assert!(o.stdout.contains("failed to save"), "{}", o.stdout);
    }
    let tail = xm2_after_update(&o);
    if recover {
        assert!(tail.contains("Cannot evaluate"), "never locked: {tail}");
        let last = o.stdout.rsplit_once("[updated: m.cl]").unwrap().1;
        assert!(
            o.status.success() && xm2_value(last, 2) && !last.contains("Cannot evaluate"),
            "recovery: {}{}",
            o.stdout,
            o.stderr
        );
    } else {
        assert!(
            o.status.success() && xm2_value(tail, 3) && xm2_clean(tail),
            "compatible reload: {}{}",
            o.stdout,
            o.stderr
        );
    }
}

// spec: repl/spec/14-file-watching.md §14.2 — XM2: compatible edit keeps an unsaved k.
#[test]
#[cfg(unix)]
fn s130_xm2_compatible_edit_keeps_failed_save_definition() {
    xm2_added_definition_legs(false, false);
}

// spec: repl/spec/14-file-watching.md §14.2 — XM2: compatible edit after inline mod.
#[test]
#[cfg(unix)]
fn s130_xm2_compatible_edit_keeps_inline_definition() {
    xm2_added_definition_legs(true, false);
}

// spec: repl/spec/14-file-watching.md §14.5 — XM2: saved-back dependency unlocks k.
#[test]
#[cfg(unix)]
fn s130_xm2_lock_recovers_failed_save_definition() {
    xm2_added_definition_legs(false, true);
}

// spec: repl/spec/14-file-watching.md §14.5 — XM2: saved-back dependency unlocks inline holder.
#[test]
#[cfg(unix)]
fn s130_xm2_lock_recovers_inline_definition() {
    xm2_added_definition_legs(true, true);
}

fn s130_expression_cycle(saved: bool, closes_cycle: bool) {
    use e2e::Stage::*;
    let mut cr = xm2_bare()
        .file("x.cl", "(import [y [yy]])\n(defn g [a] (yy))\n")
        .file("y.cl", "(defn yy [] 2)\n");
    if saved {
        cr = cr.user("(import [x [g]])\n");
    }
    let replacement = if closes_cycle {
        "(import [x [g]])\n(defn yy [] 2)\n"
    } else {
        "(defn yy [] 3)\n"
    };
    let mut stages = vec![Line("(x/g 4)")];
    if !saved {
        stages.push(Observe(xm2_no_file));
    }
    stages.extend([
        Write("y.cl", replacement.as_bytes()),
        Line("/sh true"),
        Line("777"),
    ]);
    let o = cr.staged_output(&stages);
    let (setup, tail) = o
        .stdout
        .split_once(":primitives/Int 2")
        .expect("the expression must answer before the save");
    assert!(
        xm2_clean(setup) && o.status.success(),
        "{}{}",
        o.stdout,
        o.stderr
    );
    let text = format!("{tail}{}", o.stderr);
    if closes_cycle {
        assert_eq!(
            text.matches("circular dependency").count(),
            1,
            "the save must report the cycle once, before any further use of x: {text}"
        );
        assert!(
            text.contains("Cannot evaluate") && !xm2_value(tail, 777),
            "the cycle must lock the session: {text}"
        );
    } else {
        assert!(
            xm2_clean(&text) && xm2_value(tail, 777),
            "an acyclic save must leave evaluation open: {text}"
        );
    }
    if !saved {
        assert!(
            !o.tmp_exists("user.cl"),
            "expressions must not create user.cl"
        );
    }
}

// spec: repl/spec/14-file-watching.md §14.5 — a save closing a cycle reports it even when the entry holds only expressions.
// defect: class=error-swallow locus=src/session_v4/lifecycle.rs::reenter_cycle found=S130 owner=/dev
#[test]
fn s130_cycle_save_expression_only_entry_reports_and_locks() {
    s130_expression_cycle(false, true);
}

// spec: repl/spec/14-file-watching.md §14.5 — a named import of the cycle reports and locks, independently of which file is named.
#[test]
fn s130_cycle_save_file_backed_entry_control() {
    s130_expression_cycle(true, true);
}

// spec: repl/spec/14-file-watching.md §14.2, §14.5 — a save that closes no cycle leaves the expression-only entry usable.
#[test]
fn s130_cycle_save_acyclic_editor_control() {
    s130_expression_cycle(false, false);
}

#[path = "helpers/s130_cycles.rs"]
mod s130_cycles;

#[cfg(unix)]
fn s130_file_wins(redefined: bool) {
    use e2e::Stage::*;
    let initial = if redefined {
        "(import [m [h]])\n(defn k [] 1)\n"
    } else {
        "(import [m [h]])\n"
    };
    let o = xm2_bare()
        .file("m.cl", "(defn h [] 1)\n")
        .user(initial)
        .staged_output(&[
            Observe(xm2_read_only),
            Line("(defn k [] 7)"),
            Line("(k)"),
            Write("m.cl", b"(defn h [] 2)\n"),
            LineUntilOutput("/sh true", "[updated: m.cl]"),
            Line("(k)"),
            Observe(xm2_writable),
        ]);
    let t = format!("{}{}", o.stdout, o.stderr);
    eprintln!("RL{} file authority: {t}", if redefined { 2 } else { 1 });
    assert!(
        t.contains("failed to save") && t.contains("Permission denied") && xm2_value(&o.stdout, 7),
        "setup: {t}"
    );
    let tail = xm2_after_update(&o);
    assert!(
        o.status.success()
            && !tail.contains("Cannot evaluate")
            && if redefined {
                xm2_value(tail, 1)
            } else {
                tail.contains("undefined variable: k") && !tail.contains(":primitives/Int ")
            },
        "file authority: {t}"
    );
}
// spec: repl/spec/14-file-watching.md §14.2 — RL1 file reload loses an unsaved new definition.
#[cfg(unix)]
#[test]
fn s130_rl1_file_authority_control() {
    s130_file_wins(false);
}
// spec: repl/spec/14-file-watching.md §14.2 — RL2 file reload restores a saved definition over an unsaved change.
#[cfg(unix)]
#[test]
fn s130_rl2_file_authority_control() {
    s130_file_wins(true);
}

#[cfg(unix)]
fn s130_wf1(form: &str, unsaved: &str, pronoun: &str) {
    use e2e::Stage::*;
    let original = "(defn old [] 1)\n";
    let out = xm2_bare()
        .user(original)
        .file("m.cl", "(defn h [] 2)\n")
        .file("n.cl", "(defn q [] 3)\n")
        .staged_output(&[
            Observe(xm2_read_only),
            Line(form),
            Observe(s130_wf1_backing_unchanged),
            Observe(xm2_writable),
            Line(if form.contains("defn k") {
                "(k)"
            } else {
                "(h)"
            }),
            Line("777"),
        ]);
    let t = format!("{}{}", out.stdout, out.stderr);
    assert!(
        t.contains("failed to save")
            && t.contains("Permission denied")
            && xm2_value(
                &out.stdout,
                if form.contains("defn k") && !form.contains("(h)") {
                    7
                } else {
                    2
                }
            ),
        "WF1 fixture: {t}"
    );
    assert!(
        out.read_tmp("user.cl").contains("(defn old [] 1)"),
        "WF1 retry retains earlier source"
    );
    let error = format!(
        "Error: failed to save {}/user.cl: Permission denied (os error 13); {unsaved}; until saved, a reload from an existing backing file or a restart loses {pronoun}.",
        out.tmpdir.display()
    );
    eprintln!("WF1 {unsaved}: {t}");
    let turn = e2e::repl_output_lines(&out.stdout).join("\n");
    assert!(
        out.stdout.contains(&error)
            && !out.stderr.contains("failed to save")
            && turn.contains("777"),
        "WF1: expected {error:?}\n{t}"
    );
    let saved = out.read_tmp("user.cl");
    let forms: &[&str] = match form {
        "(begin (defn k [] 7) (defn j [] 8))" => &["(defn k [] 7)", "(defn j [] 8)"],
        "(import [m [h]]) (import [n [q]])" => &["(import [m [h]])", "(import [n [q]])"],
        "(import [m [h]]) (defn k [] (h))" => &["(import [m [h]])", "(defn k [] (h))"],
        _ => &[form],
    };
    let old_position = saved.find("(defn old [] 1)").unwrap();
    for typed in forms {
        assert_eq!(
            saved.matches(typed).count(),
            1,
            "WF1 each typed form once: {saved:?}"
        );
        let position = saved.find(typed).unwrap();
        assert!(
            if typed.starts_with("(import") {
                position < old_position
            } else {
                position > old_position
            },
            "WF1 section 22 placement: {saved:?}"
        );
    }
    let prefix = out.stdout.split_once(&error).unwrap().0;
    let ordinary = prefix
        .rsplit_once("user>")
        .map(|(_, t)| t.trim())
        .unwrap_or("");
    if form.contains("defn") {
        assert!(
            !ordinary.is_empty(),
            "definition output precedes the error: {t}"
        );
    } else {
        assert!(
            ordinary.is_empty(),
            "imports have no ordinary feedback: {t}"
        );
    }
}
// spec: repl/spec/15-session-persistence.md §15.1 — WF1 one definition's failed save.
#[cfg(unix)]
#[test]
fn s130_wf1_definition() {
    s130_wf1("(defn k [] 7)", "the definition is not saved", "it");
}
// spec: repl/spec/15-session-persistence.md §15.1 — WF1 several definitions' failed save.
#[cfg(unix)]
#[test]
fn s130_wf1_definitions() {
    s130_wf1(
        "(begin (defn k [] 7) (defn j [] 8))",
        "the definitions are not saved",
        "them",
    );
}
// spec: repl/spec/15-session-persistence.md §15.1 — WF1 one declaration's failed save.
#[cfg(unix)]
#[test]
fn s130_wf1_declaration() {
    s130_wf1("(import [m [h]])", "the declaration is not saved", "it");
}
// spec: repl/spec/15-session-persistence.md §15.1 — WF1 several declarations' failed save.
#[cfg(unix)]
#[test]
fn s130_wf1_declarations() {
    s130_wf1(
        "(import [m [h]]) (import [n [q]])",
        "the declarations are not saved",
        "them",
    );
}
// spec: repl/spec/15-session-persistence.md §15.1 — WF1 definitions and declarations' failed save.
#[cfg(unix)]
#[test]
fn s130_wf1_both() {
    s130_wf1(
        "(import [m [h]]) (defn k [] (h))",
        "the definitions and declarations are not saved",
        "them",
    );
}
// spec: repl/spec/15-session-persistence.md §15.1 — WF1 a successful save emits no failure.
#[test]
fn s130_wf1_good_save_control() {
    let o = xm2_bare().stdin("(defn k [] 7)\n(k)\n/quit\n").output();
    assert!(
        xm2_clean(&o.stdout)
            && xm2_value(&o.stdout, 7)
            && !format!("{}{}", o.stdout, o.stderr).contains("failed to save")
            && o.read_tmp("user.cl").contains("(defn k [] 7)")
    );
}

// spec: repl/spec/15-session-persistence.md §15.1, §15.4 — WF1 another module's failed save names that module and preserves its file.
#[cfg(unix)]
#[test]
fn s130_wf1_other_module() {
    use e2e::Stage::*;
    let original = "(defn old [] 1)\n";
    let o = xm2_bare().file("m.cl", original).staged_output(&[
        Line("/mod m"),
        Observe(xm2_read_only),
        Line("(defn k [] 7)"),
        Observe(xm2_writable),
        Line("(k)"),
    ]);
    let t = format!("{}{}", o.stdout, o.stderr);
    assert!(
        t.contains("Permission denied") && xm2_value(&o.stdout, 7),
        "WF1 fixture: {t}"
    );
    assert!(
        o.read_tmp("m.cl").contains("(defn k [] 7)"),
        "WF1 retry saves the accepted definition"
    );
    let expected = format!(
        "Error: failed to save {}/m.cl: Permission denied (os error 13); the definition is not saved; until saved, a reload from an existing backing file or a restart loses it.",
        o.tmpdir.display()
    );
    assert!(
        o.stdout.contains(&expected)
            && !o.stderr.contains("failed to save")
            && o.read_tmp("m.cl").contains("(defn k [] 7)"),
        "WF1 other module: {t}"
    );
}

#[cfg(unix)]
fn s130_wf1_backing_unchanged(root: &std::path::Path) -> Result<(), String> {
    let s = std::fs::read_to_string(root.join("user.cl")).map_err(|e| e.to_string())?;
    if s == "(defn old [] 1)\n" {
        Ok(())
    } else {
        Err(format!("WF1 failure changed backing bytes: {s}"))
    }
}

// spec: repl/spec/15-session-persistence.md §15.1 — WF2: every failed retry reports the whole debt; an expression saves it when permissions recover.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[cfg(unix)]
#[test]
fn s130_wf2_retries_each_turn_and_saves_every_pending_definition() {
    use e2e::Stage::*;
    let o = xm2_bare()
        .user(";; retained comment\n(defn old [] 1)\n")
        .staged_output(&[
            Observe(xm2_read_only),
            Line("(defn k [] 7)"),
            Line("(defn j [] 8)"),
            Line("1"),
            Observe(xm2_writable),
            Line("2"),
            Line("(primitives/add-i64 (k) (j))"),
        ]);
    let t = format!("{}{}", o.stdout, o.stderr);
    let errors: Vec<_> = o
        .stdout
        .lines()
        .filter(|l| l.starts_with("Error: failed to save "))
        .collect();
    assert_eq!(errors.len(), 3, "WF2 one error per failed turn: {t}");
    for (i, unsaved) in [
        "the definition is not saved",
        "the definitions are not saved",
        "the definitions are not saved",
    ]
    .iter()
    .enumerate()
    {
        let pronoun = if i == 0 { "it" } else { "them" };
        assert_eq!(
            errors[i],
            format!(
                "Error: failed to save {}/user.cl: Permission denied (os error 13); {unsaved}; until saved, a reload from an existing backing file or a restart loses {pronoun}.",
                o.tmpdir.display()
            ),
            "WF2 whole error: {t}"
        );
    }
    let saved = o.read_tmp("user.cl");
    assert!(
        saved.contains(";; retained comment")
            && saved.contains("(defn old [] 1)")
            && saved.contains("(defn k [] 7)")
            && saved.contains("(defn j [] 8)")
            && xm2_value(&o.stdout, 15)
            && !o.stderr.contains("failed to save"),
        "WF2 complete retry: {t}\n{saved}"
    );
    let o = o
        .run_again()
        .stdin("(primitives/add-i64 (k) (j))\n/quit\n")
        .output();
    assert!(
        o.status.success()
            && xm2_value(&o.stdout, 15)
            && !format!("{}{}", o.stdout, o.stderr).contains("Error:")
    );
}

// spec: repl/spec/14-file-watching.md §14.9; repl/spec/15-session-persistence.md §15.1 — RL5: an expression restores missing or unreadable files byte for byte, without a new definition.
#[cfg(unix)]
#[test]
fn s130_rl5_live_missing_or_unopenable_file_replaced_after_expression() {
    use e2e::Stage::*;
    fn unreadable(root: &std::path::Path) -> Result<(), String> {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(root.join("user.cl"), std::fs::Permissions::from_mode(0))
            .map_err(|e| e.to_string())
    }
    fn restored(root: &std::path::Path) -> Result<(), String> {
        let text = std::fs::read_to_string(root.join("user.cl"))
            .map_err(|e| format!("RL5 next expression did not replace the file: {e}"))?;
        if text == ";; retained bytes\n(defn k [] 7)\n" {
            Ok(())
        } else {
            Err(format!("RL5 whole text lost: {text}"))
        }
    }
    for cannot_open in [false, true] {
        let mut stages = vec![Line("(k)")];
        if cannot_open {
            stages.push(Observe(unreadable));
        } else {
            stages.push(Remove("user.cl"));
        }
        stages.extend([Line("1"), Observe(restored), Line("(k)")]);
        let o = xm2_bare()
            .user(";; retained bytes\n(defn k [] 7)\n")
            .staged_output(&stages);
        let t = format!("{}{}", o.stdout, o.stderr);
        assert!(
            o.status.success()
                && xm2_value(&o.stdout, 1)
                && xm2_value(&o.stdout, 7)
                && !t.contains("Cannot evaluate")
                && !t.contains("Error:"),
            "RL5 cannot_open={cannot_open}: {t}"
        );
    }
}

// spec: repl/spec/15-session-persistence.md §15.1; repl/spec/14-file-watching.md §14.5 — WF2: a refused locked turn still retries the pending write, before the dependent is rebuilt.
// defect: class=module-state locus=src/session_v4/lifecycle.rs found=S130 owner=/dev
#[cfg(unix)]
#[test]
fn s130_wf2_locked_turn_retries_pending_write() {
    use e2e::Stage::*;
    let o = xm2_bare()
        .file("m.cl", "(defn h [] 1)\n")
        .user("(import [m [h]])\n(defn old [] (h))\n")
        .staged_output(&[
            Observe(xm2_read_only),
            Line("(defn k [] 7)"),
            Write("m.cl", b"(defn h [] (missing))\n"),
            LineUntilOutput("/sh true", "[errors: m.cl]"),
            Line("818181"),
            Observe(xm2_writable),
            Line("919191"),
            Write("m.cl", b"(defn h [] 1)\n"),
            LineUntilOutput("/sh true", "[updated: m.cl]"),
            Line("(k)"),
        ]);
    let t = format!("{}{}", o.stdout, o.stderr);
    assert!(
        t.contains("Cannot evaluate")
            && !xm2_value(&o.stdout, 818181)
            && !xm2_value(&o.stdout, 919191),
        "WF2 fixture must reach refused locked turns: {t}"
    );
    let turns: Vec<_> = ::regex::Regex::new(r"\d+\+\d+ms; \S+> ")
        .unwrap()
        .split(&o.stdout)
        .map(str::to_string)
        .collect();
    let locked = turns
        .iter()
        .find(|s| s.contains("Cannot evaluate"))
        .expect("locked expression");
    assert!(
        locked.contains("Error: failed to save")
            && locked.contains(
                "until saved, a reload from an existing backing file or a restart loses it."
            ),
        "WF2 refused turn still reports its failed retry: {t}"
    );
    assert!(
        o.read_tmp("user.cl").contains("(defn k [] 7)") && xm2_value(&o.stdout, 7),
        "WF2 retry saves the pending definition before dependent reload: {t}"
    );
}
