// spec_08_modules.rs — Module system (Sprint 64 Wave 5 Batch 3).
//
// Covers `spec/08-modules.md`. Carries forward language-behaviour assertions
// from legacy integration-tier `tests/modules.rs`, `tests/ring1.rs`,
// `tests/ring2.rs`, `tests/sprint59_neg.rs`, and `tests/e2e.rs`.
// Module tests use on-disk fixtures via the `Cranelisp::file()` builder
// and `--run` mode (mode-specific exception per
// the [current mode-canonicalisation guidance](plan/PLAN.md#mode-canonicalisation--repl-is-the-canonical-surface-for-language-conformance) — module discovery is
// most cleanly tested through the batch-driver's project-root resolution).
//
// What this file covers:
//   - Module declaration (§8.2)
//   - Imports — specific names, glob (§8.3)
//   - Qualified names (§8.5)
//   - Name resolution (§8.6)
//   - Visibility — defn-, deftype- (§8.7)
//   - Prelude (§8.8)
//   - Synthetic modules — primitives (§8.9)
//   - Module compilation order (§8.10)

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{Cranelisp, PreludeVariant, run_through_all_modes};
use std::time::Duration;

// =============================================================================
// §8.3 Import — specific names + cross-module call
// =============================================================================

// spec: spec/08-modules.md §8.3 — import a specific name from a sibling module
#[test]
fn import_specific_name_compiles_and_runs() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(import [util [helper]])\n(defn main [] (primitives/pure (helper)))",
        )
        .file("util.cl", "(defn helper [] 42)")
        .run("main.cl")
        .output()
        .assert_exit(42);
}

// =============================================================================
// §8.3 Import — glob
// =============================================================================

// spec: spec/08-modules.md §8.3 — `[*]` glob import
#[test]
fn import_glob_brings_in_all_exports() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(import [util [*]])\n(defn main [] (primitives/pure (helper)))",
        )
        .file("util.cl", "(defn helper [] 17)")
        .run("main.cl")
        .output()
        .assert_exit(17);
}

// =============================================================================
// §8.5 Qualified Names
// =============================================================================

// spec: spec/08-modules.md §8.5 — call via fully-qualified `module/name`
#[test]
fn qualified_name_resolution() {
    // Qualified access does not require a names list: importing the module
    // (here triggered transitively by referencing `util/helper`) makes the
    // qualified name resolvable. We use a glob import to bring helper into
    // scope plus reference via qualified name to assert resolution works.
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(import [util [helper]])\n(defn main [] (primitives/pure (util/helper)))",
        )
        .file("util.cl", "(defn helper [] 99)")
        .run("main.cl")
        .output()
        .assert_exit(99);
}

// =============================================================================
// §8.7 Visibility — defn- private
// =============================================================================

// spec: spec/08-modules.md §8.7 — defn- private MUST NOT be importable
#[test]
fn private_defn_not_importable_neg() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(import [util [secret]])\n(defn main [] (secret))",
        )
        .file("util.cl", "(defn- secret [] 0)")
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "importing a defn- private name MUST be rejected (spec §8.7)"
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("secret")
            || combined.contains("private")
            || combined.contains("not found")
            || combined.contains("not exported"),
        "error should diagnose missing/private 'secret'; got: {combined}"
    );
}

// =============================================================================
// §8.7 Visibility — deftype- private
// =============================================================================

// spec: spec/08-modules.md §8.7 — deftype- private MUST NOT be importable
#[test]
fn private_deftype_not_importable_neg() {
    let out = Cranelisp::new()
        .file("main.cl", "(import [util [Hidden]])\n(defn main [] 0)")
        .file("util.cl", "(deftype- Hidden [:Int x])")
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "importing a deftype- private type MUST be rejected (spec §8.7)"
    );
}

// =============================================================================
// §8.6 Name Resolution — local shadows imported
// =============================================================================

// spec: spec/08-modules.md §8.6 — local binding shadows module-scope name
#[test]
fn local_let_shadows_imported_name() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(import [util [helper]])\n(defn main [] (primitives/pure (let [helper 7] helper)))",
        )
        .file("util.cl", "(defn helper [] 100)")
        .run("main.cl")
        .output()
        .assert_exit(7);
}

// =============================================================================
// §8.9 Synthetic primitives module — always available
// =============================================================================

// spec: spec/08-modules.md §8.9 — primitives synthetic module is available
#[test]
fn synthetic_primitives_module_available() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [*]])\n(defn main [] (primitives/pure (add-i64 1 2)))",
        )
        .run("main.cl")
        .output()
        .assert_exit(3);
}

// =============================================================================
// §8.3.1 — import of a non-existent name MUST error
// =============================================================================

// spec: spec/08-modules.md §8.3 — non-existent imported name fails compilation
#[test]
fn import_of_non_existent_name_errors_neg() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(import [util [does-not-exist]])\n(defn main [] (does-not-exist))",
        )
        .file("util.cl", "(defn exists [] 42)")
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "importing a non-existent name MUST be a compile-time error (spec §8.3)"
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("does-not-exist")
            || combined.contains("not found")
            || combined.contains("unknown"),
        "error should name the missing import; got: {combined}"
    );
}

// =============================================================================
// §8.10 Module Compilation Order — cycle detection
// =============================================================================

// spec: spec/08-modules.md §8.10 — circular module imports MUST be rejected
#[test]
fn module_cycle_detection_neg() {
    // Spec §8.10.2: "Circular dependencies MUST be detected and reported as
    // a compile-time error." The implementation rejects cycles via cascading
    // dependency-failure diagnostics. The diagnostic text does not currently
    // say "cycle" (FIXME(/int) potentially — UX gap, not a spec violation),
    // so the test asserts only that the program is rejected.
    let out = Cranelisp::new()
        .file("main.cl", "(import [a [f]])\n(defn main [] (f))")
        .file("a.cl", "(import [b [g]])\n(defn f [] (g))")
        .file("b.cl", "(import [a [f]])\n(defn g [] (f))")
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "import cycles MUST be rejected at compile time (spec §8.10.2); \
         stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.10 — circular module imports MUST be rejected
//
// OQ-2 (Sprint 78): the tightest 2-node mutual import (m ↔ n) under the
// in-call-stack dep-drive. The existing `module_cycle_detection_neg` above
// covers a 3-node chain; this covers the 2-node mutual case that
// `design/int/int.md §6.2` reasons about directly — "W blocks
// M on N; a worker blocks N on M; the second block_for_typecheck detects the
// M→N→M cycle". It additionally asserts the LIVENESS property OQ-2 names:
// rejection fires BEFORE any wait (the cycle path runs detect_cycle_locked
// before adding the waiter), so the subprocess TERMINATES promptly rather than
// deadlocking. The `.timeout(...)` bound makes a deadlock regression surface as
// a Timeout panic, not an infinitely-hanging test.
#[test]
fn mutual_import_cycle_rejected_before_wait_neg() {
    // Tightest 2-node mutual cycle: m imports n, n imports m. `main` is the
    // entry that pulls in m.
    let out = Cranelisp::new()
        .file("main.cl", "(import [m [f]])\n(defn main [] (f))")
        .file("m.cl", "(import [n [g]])\n(defn f [] (g))")
        .file("n.cl", "(import [m [f]])\n(defn g [] (f))")
        .run("main.cl")
        .timeout(Duration::from_secs(10))
        .output();
    // (1) Rejection: the program does NOT succeed. (The diagnostic text need
    //     not say "cycle" — matching `module_cycle_detection_neg`'s note that
    //     the wording is a UX gap, not a spec violation.)
    // (2) Liveness: reaching this assertion at all proves the subprocess
    //     terminated within the 10s bound — `.output()` would have panicked
    //     with CrError::Timeout on a deadlock regression. This is the OQ-2
    //     "fires before any wait" evidence: rejection is prompt, not after a
    //     block-and-deadlock.
    assert!(
        !out.status.success(),
        "2-node mutual import cycle (m ↔ n) MUST be rejected before any wait \
         (spec §8.10; design/int/int.md §6.2); \
         stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
}

// =============================================================================
// §8.3.7 — super at top-level MUST error (REPL surface)
// =============================================================================

// spec: spec/08-modules.md §8.3 — `super` at the top-level rejected
#[test]
fn super_import_at_top_level_neg() {
    // The REPL is inherently in the top-level user module; `super` there
    // has no parent to resolve to, MUST be rejected.
    let out = Cranelisp::new()
        .repl()
        .stdin("(import [super [*]])\n")
        .output();
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("super")
            || combined.to_lowercase().contains("top-level")
            || combined.contains("parent")
            || combined.contains("error")
            || combined.contains("Error"),
        "REPL super-import should produce a diagnostic (spec §8.3); got: {combined}"
    );
}

// =============================================================================
// §8.3.9 — import placement and ordering (Wave 5.5 GAP-COVER)
//
// These two tests carry forward sprint59_neg.rs assertions that were missed
// by the Wave 5 dedupe.
// =============================================================================

// spec: spec/08-modules.md §8.3 — (import …) placed inside a let body MUST be
// rejected: imports are top-level forms, extracted before macro expansion.
// (carry: legacy/sprint59_neg.rs::import_inside_let_rejected_neg)
#[test]
fn import_inside_let_rejected_neg() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(defn main []\n  (let [x 1]\n    (import [util [helper]])\n    (helper)))",
        )
        .file("util.cl", "(defn helper [] 42)")
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "(import …) inside a let body MUST be rejected — spec §8.3 requires \
         imports as top-level forms; stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.3.9 — multiple `import` forms accumulate; effects
// MUST be visible to all definitions regardless of source position.
// Per §8.3.9: "An implementation MUST process `import` before compiling
// definitions in the same module, so that imported names are available
// during type checking and code generation."
// (carry: legacy/sprint59_neg.rs::import_below_use_still_available_before_definitions)
//
// FIXME(/int): the integration-tier helper `batch_run_file` accepts this
// program; the binary `--run` path rejects it with "entry module has no
// `main` function". Spec parity gap between integration helper and binary
// surface; defect is in `/int` orchestration. Failing-not-ignored per
// `memory/feedback_failing_not_ignored.md`. Ledger entry added under
// Wave 5.5.
#[test]
fn import_below_use_still_available_before_definitions() {
    // The defn references `helper` BEFORE the import line — but per §8.3.9
    // imports are extracted en bloc before compilation, so `main` MUST see
    // `helper` at typecheck time.
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(defn main [] (primitives/pure (helper)))\n(import [util [helper]])",
        )
        .file("util.cl", "(defn helper [] 42)")
        .run("main.cl")
        .output()
        .assert_exit(42);
}

// =============================================================================
// §8.2.2 Inline Submodule Declaration — extraction + parent rewrite
//
// FIXME 0217 (S81 bite-1) implemented spec §8.2.2 step 2: after the inline body
// is written to the backing file (step 1), the PARENT source file is rewritten
// in place, replacing `(mod name form…)` with bare `(mod name)`. The in-crate
// unit tests pin the pure splice (`splice_inline_mod_to_bare`) with a HAND-BUILT
// span; these e2e tests were authored as the owed end-to-end regression guard
// (FIXME 0330) and instead SURFACED a defect.
//
// Fixed defect (FIXME 0336, /dev int): under `--run`, `rewrite_parent_inline_mod`
// was invoked TWICE for the same `(mod child …)` form — the S78 cluster
// retry-from-top re-ran Pass-0 against the original `sexps` (span 29..59) AFTER
// the first pass had already shrunk the on-disk parent to 77 bytes. The second
// call sliced the STALE span over the rewritten file, producing a corrupt parent
// (`(mod child)e (child/helper)))`). The exact-match idempotence guard in
// `splice_inline_mod_to_bare` missed because the stale-span slice was not exactly
// `(mod child)`. The first run still exited correctly (in-memory state was fine),
// but the durable backing-file damage broke every subsequent run. The reader
// span (29..59) and the pure splice were correct; the bug was the
// double-invocation with a stale span on cluster retry, in `src/process_form.rs`.
//
// These tests went RED under 0336 and pass since its fix; they pin the
// spec-correct behaviour.
// =============================================================================

// spec: spec/08-modules.md §8.2.2 — first compilation of an inline `(mod child
// form…)` MUST (1) create the backing file `{stem}/child.cl` containing the
// inline body, and (2) rewrite the parent file so the inline form becomes a
// bare `(mod child)` reference WITH SURROUNDING FORMS PRESERVED. After
// extraction the submodule is indistinguishable from one created manually.
#[test]
fn inline_mod_extracts_backing_file_and_rewrites_parent() {
    let cr = Cranelisp::new()
        .file(
            "app.cl",
            "(import [primitives [pure]])\n\
             (mod child (defn helper [] 7))\n\
             (defn main [] (primitives/pure (app.child/helper)))",
        )
        .run("app.cl");
    let out = cr.output().assert_exit(7);

    // Step 1: the backing file was created with the inline body.
    assert!(
        out.tmp_exists("app/child.cl"),
        "backing file app/child.cl MUST be created from the inline body"
    );
    let child = out.read_tmp("app/child.cl");
    assert!(
        child.contains("(defn helper [] 7)"),
        "backing file MUST contain the inline body, got:\n{child}"
    );

    // Step 2: the parent file was rewritten — the inline form is now a bare
    // `(mod child)` reference, the inline body is gone, and the surrounding
    // forms (import, main) are preserved INTACT. The last assertion failed under
    // FIXME 0336 (the `main` form was truncated by the stale-span re-rewrite).
    let parent = out.read_tmp("app.cl");
    assert!(
        parent.contains("(mod child)"),
        "parent MUST be rewritten to a bare `(mod child)` reference, got:\n{parent}"
    );
    assert!(
        !parent.contains("(mod child (defn helper [] 7))"),
        "the inline body MUST NOT remain in the parent after extraction, got:\n{parent}"
    );
    assert!(
        parent.contains("(import [primitives [pure]])")
            && parent.contains("(defn main [] (primitives/pure (app.child/helper)))"),
        "surrounding forms MUST be preserved intact (FIXME 0336 corrupts `main`), got:\n{parent}"
    );
}

// spec: spec/08-modules.md §8.2.2 — the inline form is a "one-time creation
// syntax": after extraction, subsequent compilations use the extracted file.
// Re-running the project MUST be idempotent — the parent already holds the bare
// `(mod child)` reference and the program output is unchanged.
#[test]
fn inline_mod_extraction_is_idempotent_on_rerun() {
    let cr = Cranelisp::new()
        .file(
            "app.cl",
            "(import [primitives [pure]])\n\
             (mod child (defn helper [] 7))\n\
             (defn main [] (primitives/pure (app.child/helper)))",
        )
        .run("app.cl");
    let first = cr.output().assert_exit(7);
    let child_after_first = first.read_tmp("app/child.cl");

    // Second run in the same project tree: the rewritten parent + extracted
    // backing file MUST re-run cleanly to the same result. This failed under
    // 0336 because the first run corrupted `app.cl`.
    let second = first.run_again().run("app.cl").output().assert_exit(7);
    assert_eq!(
        child_after_first,
        second.read_tmp("app/child.cl"),
        "the extracted backing file MUST be unchanged on re-run"
    );
}

// =============================================================================
// §8.2.2 — inline `(mod test …)` extraction writes the backing file
// LIB-DIR-RELATIVE (`{parent_dir}/…`), never CWD-relative (FIXME 0423 — /int)
// =============================================================================
//
// Fixed defect (FIXME 0423, /int): when a module that lives in a CRANELISP_LIB
// directory declared an INLINE `(mod test …)` body, and the program was run
// from a working directory that was NOT the lib-dir, the extractor wrote the
// extracted backing file CWD-relative (`<cwd>/<module>/test.cl`) instead of
// next to its parent in the lib-dir (`<lib-dir>/<module>/test.cl`). This was
// the root cause of the stray `./collections/`, `./num/`, … trees that
// appeared at the repo root when the stdlib self-test runner was invoked from
// the repo root in S87 (then band-aided by a `.gitignore` guard). The parent
// rewrite (to bare `(mod test)`) correctly targeted the lib-dir copy; only the
// backing-file write mis-resolved against the process CWD.
//
// REPRO (this test): `mod.cl` with an inline `(mod test …)` lives in the
// lib-dir (`lib/` under the per-test tmpdir, on CRANELISP_LIB); the `--run`
// driver (`driver.cl`) sits at the tmpdir ROOT, which is the process CWD.
// CWD (tmpdir root) ≠ lib-dir (tmpdir/lib). After the run, the extracted
// backing file MUST appear under the lib-dir (`lib/mod/test.cl`) and MUST NOT
// appear CWD-relative (`mod/test.cl` at the tmpdir root).
//
// It went RED under 0423 and passes since its fix; it pins the spec-correct
// lib-dir-relative behaviour.

// spec: spec/08-modules.md §8.2.2 — extraction step 1 writes the backing file
// at `{parent_dir}/{stem}/{name}.cl`; `{parent_dir}` is the parent module's OWN
// directory (the lib-dir for a lib-dir module), NEVER the process working
// directory. The stray CWD-relative write was FIXME 0423.
#[test]
fn inline_mod_test_extraction_writes_lib_dir_relative_not_cwd() {
    // `accum.cl` lives in the lib-dir (`lib/`, on CRANELISP_LIB). It declares
    // an inline `(mod test …)` body — the extractor must write the backing
    // file next to `accum.cl` (under `lib/`), not under the process CWD.
    let out = Cranelisp::new()
        .file(
            "lib/accum.cl",
            "(import [prelude []])\n\
             (import [primitives [add-i64]])\n\
             (defn double [x] (add-i64 x x))\n\
             (mod test \
               (import [primitives [add-i64]]) \
               (defn check [x] (add-i64 x 1)))",
        )
        // The `--run` driver sits at the tmpdir ROOT (= the process CWD), which
        // is DISTINCT from the lib-dir. It imports `accum` to force its load +
        // the inline-`(mod test)` extraction.
        .file(
            "driver.cl",
            "(import [accum [double]])\n\
             (import [primitives [pure]])\n\
             (defn main [] (primitives/pure (double 21)))",
        )
        .lib_dir("lib")
        .run("driver.cl")
        .output()
        .assert_exit(42);

    // CORRECT (§8.2.5): the backing file is written next to its parent in the
    // lib-dir. Fails today under 0423 (the write is CWD-relative, so the
    // lib-dir copy is never created).
    assert!(
        out.tmp_exists("lib/accum/test.cl"),
        "the extracted `(mod test)` backing file MUST be written LIB-DIR-relative \
         at lib/accum/test.cl; under FIXME 0423 it is written CWD-relative instead"
    );

    // NEGATIVE (the 0423 symptom): no stray backing file appears CWD-relative
    // (at the tmpdir root, outside the lib-dir). This is the assertion that is
    // RED today — the stray `accum/test.cl` is written next to the driver.
    assert!(
        !out.tmp_exists("accum/test.cl"),
        "NO stray backing file may appear OUTSIDE the lib-dir (CWD-relative \
         accum/test.cl) — this is the FIXME-0423 stray-write defect"
    );
}

// spec: spec/08-modules.md §8.2.2 — extraction step 1 formats the inline body as
// source text. FIXME 0423 secondary symptom: the regen pretty-printer must emit
// `:Type` (NO space after the colon), not `: Type`. Per
// `memory/annotation-reader-macro-binds-following-form`, `:Type` is a
// reader-macro-like annotation that binds the immediately-following form with no
// intervening space. The extracted backing file MUST preserve that spacing.
//
// RED-first: the regen path inserts a space (`: Type`) today (the latent
// formatting divergence noted in FIXME 0423). The lib-dir-relative write fix and
// the spacing fix land together in /int's regen pass (Wave 6 / S88-landed source).
#[test]
fn regen_annotation_spacing_no_space_after_colon() {
    let out = Cranelisp::new()
        .file(
            "lib/annot.cl",
            "(import [primitives [add-i64]])\n\
             (defn double [x] (add-i64 x x))\n\
             (mod test \
               (import [primitives [add-i64]]) \
               (defn check [:primitives/Int x] (add-i64 x 1)))",
        )
        .file(
            "driver.cl",
            "(import [annot [double]])\n\
             (import [primitives [pure]])\n\
             (defn main [] (primitives/pure (double 21)))",
        )
        .lib_dir("lib")
        .run("driver.cl")
        .output()
        .assert_exit(42);

    // The extracted backing file must exist lib-dir-relative (the 0423 primary
    // fix); read it and assert the annotation spacing is `:Type`, not `: Type`.
    if out.tmp_exists("lib/annot/test.cl") {
        let body = out.read_tmp("lib/annot/test.cl");
        assert!(
            body.contains(":primitives/Int") && !body.contains(": primitives/Int"),
            "regen MUST emit `:Type` (no space), not `: Type` — the reader-macro \
             binds the following form with no intervening space (FIXME 0423 \
             secondary); extracted body:\n{body}"
        );
    } else {
        // The lib-dir-relative backing file is not written yet (the 0423 primary
        // defect); the spacing cannot be checked until that lands. Fail loudly so
        // this is a visible RED guard, not a vacuous pass.
        panic!(
            "the extracted `(mod test)` backing file MUST be written lib-dir-relative \
             at lib/annot/test.cl before the regen annotation-spacing can be \
             verified (FIXME 0423 primary + secondary land together)"
        );
    }
}

// =============================================================================
// §8.10.3 Whole-Module Compilation — explicit (mod ...) declaration
//
// Wave 5.6 carry-forwards from legacy/modules.rs. All 13 use the
// tempdir-fixture + --run pattern (mode-specific exception per
// the [current mode-canonicalisation guidance](plan/PLAN.md#mode-canonicalisation--repl-is-the-canonical-surface-for-language-conformance) — module discovery is most cleanly
// tested through the batch-driver's project-root resolution).
// =============================================================================

// spec: spec/08-modules.md §8.10.3 — explicit `(mod util)` parent declaration
// before sibling import. The child file lives at `main/util.cl` because the
// parent declares (mod util), making the child a proper submodule of `main`.
// (carry: legacy/modules.rs::import_dependency_compiles_correctly)
#[test]
fn import_dependency_compiles_correctly() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(mod util)\n(import [main.util [helper]])\n(defn main [] (primitives/pure (helper)))",
        )
        .file("main/util.cl", "(defn helper [] 99)")
        .run("main.cl")
        .output()
        .assert_exit(99);
}

// =============================================================================
// §8.11.2 Module Resolution Search Order — project root precedence
// =============================================================================

// spec: spec/08-modules.md §8.11.2 — project root MUST shadow stdlib for
// modules with the same name. REGRESSION-GUARD: Slice 1 boundary; the
// stdlib copy returns a different value, so a value mismatch would
// indicate stdlib precedence (a regression).
// (carry: legacy/modules.rs::project_root_shadows_stdlib)
#[test]
fn project_root_shadows_stdlib() {
    let cr = Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(mod helper)\n(defn main [] (primitives/pure (main.helper/val)))",
        )
        .file("main/helper.cl", "(defn val [] 100)")
        // Stdlib copy with a DIFFERENT value — if the resolver picked
        // stdlib over project root, the exit would be 200.
        .file("stdlib/main/helper.cl", "(defn val [] 200)")
        .lib_dir("stdlib")
        .run("main.cl");
    cr.output().assert_exit(100);
}

// spec: spec/08-modules.md §8.2.5 — a declared child must exist beside its declaring file.
// (carry: legacy/modules.rs::stdlib_module_compiles_and_runs)
#[test]
fn stdlib_module_compiles_and_runs() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(mod helper)\n(defn main [] (primitives/pure 55))",
        )
        // Note: NO `main/helper.cl` at project root — only in stdlib.
        .file("stdlib/main/helper.cl", "(defn compute [] 55)")
        .lib_dir("stdlib")
        .run("main.cl")
        .output()
        .assert_exit(1)
        .assert_stderr_contains("main.cl:2:1:")
        .assert_stderr_contains("main/helper.cl");
}

// spec: spec/08-modules.md §8.11.2 — a root module absent from the project resolves from a library.
#[test]
fn imported_root_module_present_only_in_library_compiles_and_runs() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [helper [compute]])\n(defn main [] (primitives/pure (compute)))",
        )
        .file("stdlib/helper.cl", "(defn compute [] 55)")
        .lib_dir("stdlib")
        .run("main.cl")
        .output()
        .assert_exit(55);
}

// =============================================================================
// §8.4 Export — re-export shell module patterns
// =============================================================================

// spec: spec/08-modules.md §8.4 — a shell module that imports + re-exports
// (the prelude-like pattern) compiles. Here `main.shell` defines a function
// directly; main imports from the shell.
// (carry: legacy/modules.rs::prelude_like_reexport_compiles)
#[test]
fn prelude_like_reexport_compiles() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(mod shell)\n(import [main.shell [get-val]])\n(defn main [] (primitives/pure (get-val)))",
        )
        .file("main/shell.cl", "(defn get-val [] 88)")
        .run("main.cl")
        .output()
        .assert_exit(88);
}

// =============================================================================
// §8.3 Import — multi-segment module path
// =============================================================================

// spec: spec/08-modules.md §8.3 — a 3-segment module path
// (`main.shell.inner`) MUST resolve. The intermediate module has its
// own `(mod inner)` declaration before importing from the leaf.
// (carry: legacy/modules.rs::multi_dot_module_path_in_import)
#[test]
fn multi_dot_module_path_in_import() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(mod shell)\n(import [main.shell [relay]])\n(defn main [] (primitives/pure (relay)))",
        )
        .file(
            "main/shell.cl",
            "(mod inner)\n(import [main.shell.inner [get-val]])\n(defn relay [] (get-val))",
        )
        .file("main/shell/inner.cl", "(defn get-val [] 88)")
        .run("main.cl")
        .output()
        .assert_exit(88);
}

// =============================================================================
// §8.5.1 Module-Qualified Names — three-level dependency chain
// =============================================================================

// spec: spec/08-modules.md §8.5.1 — A → B → C dependency chain via
// qualified ref into a leaf module. Mid declares `(mod leaf)` and refers
// to `main.mid.leaf/value` directly without an explicit import.
// (carry: legacy/modules.rs::nested_dependency_chain_compiles)
#[test]
fn nested_dependency_chain_compiles() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(mod mid)\n(import [main.mid [relay]])\n(defn main [] (primitives/pure (relay)))",
        )
        .file(
            "main/mid.cl",
            "(mod leaf)\n(defn relay [] (main.mid.leaf/value))",
        )
        .file("main/mid/leaf.cl", "(defn value [] 7)")
        .run("main.cl")
        .output()
        .assert_exit(7);
}

// =============================================================================
// §8.5.4 Auto-Loading — qualified ref into nonexistent module
// =============================================================================

// spec: spec/08-modules.md §8.5.4 — qualified reference to a non-existent
// module MUST be a compile-time error. The auto-loader cannot find a file
// for `nonexistent`.
// (carry: legacy/modules.rs::qualified_ref_to_missing_module_errors)
#[test]
fn qualified_ref_to_missing_module_errors_neg() {
    let out = Cranelisp::new()
        .file("main.cl", "(defn main [] (nonexistent/foo))")
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "qualified ref to non-existent module MUST be rejected (spec §8.5.4); \
         stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
}

/// `--run main.cl` over a project holding `main.cl` and `b.cl`.
fn run_main_with_b(main: &str, b: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .file("main.cl", main)
        .file("b.cl", b)
        .run("main.cl")
        .output()
}

// spec: spec/08-modules.md §8.5.4 edge 1 — a fully-qualified type name in an
// annotation loads its module
// defect: class=wrong-reject locus=cranelisp-typecheck::fq-type-reference-resolution found=S122 owner=/dev fixed=S122/56e4d2e1
// One-module form of tests/cache.rs::fq_type_only_reference_loads_its_module_on_a_fresh_compile.
// The control differs only in a named import that loads `b` first, so `b/T`
// resolves once `b` is loaded. Before the S122 correction the subject failed with the type error
// "module `b` referenced by `b/T` is not loaded", not the loader's
// module-not-found error: nothing turned the unloaded type home into a load.
#[test]
fn fq_type_annotation_alone_loads_its_module() {
    let b = "(import [primitives [Int]])\n(deftype T [:Int n])\n(defn mk [] (T 7))\n";
    let annotated = "(defn h [:b/T t] :Int 7)\n(defn main [] (primitives/pure 7))\n";
    let control = run_main_with_b(
        &format!("(import [primitives [pure Int]])\n(import [b [mk]])\n{annotated}"),
        b,
    );
    assert_eq!(
        control.status.code(),
        Some(7),
        "control: with `b` loaded, `:b/T` must resolve:\n{}",
        control.stderr
    );
    let subject = run_main_with_b(&format!("(import [primitives [pure Int]])\n{annotated}"), b);
    assert_eq!(
        subject.status.code(),
        Some(7),
        "`:b/T` alone must load `b`:\n{}",
        subject.stderr
    );
}

// spec: spec/08-modules.md §8.5.4 edge 1 (type) and edge 2 — a qualified type
// spelled through an alias-only import (§8.3.6) loads the alias target
// defect: class=wrong-reject locus=cranelisp-typecheck::fq-type-reference-resolution found=S122 owner=/dev fixed=S122/56e4d2e1
// The control's named import loads `b`, so `:bb/T` resolves through the alias.
// In the subject only the annotation can load `b`; a gap that names the spelled
// `bb` instead of `b` fails as an unknown module `bb`.
#[test]
fn fq_type_annotation_through_alias_only_import_loads_its_target() {
    let b = "(import [primitives [Int]])\n(deftype T [:Int n])\n(defn mk [] (T 7))\n";
    let rest = "(defn h [:bb/T t] :Int 7)\n(defn main [] (primitives/pure 7))\n";
    let prefix = "(import [primitives [pure Int]])\n";
    let control = run_main_with_b(&format!("{prefix}(import [(b bb) [mk]])\n{rest}"), b);
    assert_eq!(
        control.status.code(),
        Some(7),
        "control: with `b` loaded, `:bb/T` must resolve through the alias:\n{}",
        control.stderr
    );
    let subject = run_main_with_b(&format!("{prefix}(import [(b bb) []])\n{rest}"), b);
    assert_eq!(
        subject.status.code(),
        Some(7),
        "`:bb/T` alone must load the alias target `b`:\n{}",
        subject.stderr
    );
}

// spec: spec/08-modules.md §8.5.4 edge 3 — a qualified type naming a module with
// no backing file is a compile-time error at the reference site
// The control replaces only the annotation, so the rejection is the annotation's.
// A synthetic span renders `at 0..0`; `output` panics if the compile never ends.
#[test]
fn fq_type_annotation_to_missing_module_errors_at_reference_site_neg() {
    let program = |param: &str| {
        Cranelisp::new()
            .file(
                "main.cl",
                &format!(
                    "(import [primitives [pure Int]])\n(defn h [{param} t] :Int 7)\n(defn main [] (primitives/pure 7))\n"
                ),
            )
            .run("main.cl")
            .output()
    };
    program(":Int").assert_exit(7);
    let out = program(":zz/T");
    assert!(
        !out.status.success() && out.stderr.contains("zz"),
        "`:zz/T` with no `zz.cl` must be rejected naming `zz`: exit={:?}\n{}",
        out.status.code(),
        out.stderr
    );
    assert!(
        !out.stderr.contains("at 0..0"),
        "the rejection must be located at the reference, not `at 0..0`:\n{}",
        out.stderr
    );
}

/// Asserts once every leg has run, reporting each leg's verdict and output, so
/// an early failure cannot hide a later leg's outcome.
fn assert_all_legs(legs: &[(&str, bool, &helpers::e2e::CrOutput)]) {
    let report: Vec<String> = legs
        .iter()
        .map(|(name, ok, out)| {
            format!(
                "[{}] {name}: exit={:?}\n{}",
                if *ok { "ok" } else { "FAIL" },
                out.status.code(),
                out.stderr.trim_end()
            )
        })
        .collect();
    assert!(legs.iter().all(|(_, ok, _)| *ok), "{}", report.join("\n"));
}

const TRAIT_TR: &str = "(deftrait Tr (tr [x] self))\n";

/// `--run main.cl`, with `b.cl` beside it when given.
fn run_main_with_optional_b(main: &str, b: Option<&str>) -> helpers::e2e::CrOutput {
    let project = Cranelisp::new().file("main.cl", main);
    match b {
        Some(b) => project.file("b.cl", b),
        None => project,
    }
    .run("main.cl")
    .output()
}

// spec: spec/08-modules.md §8.5.4 edges 1 and 3; §3.9.3 — a qualified value
// annotation resolves in the named module: a missing module is rejected at the
// reference, and a trait in an unloaded module is accepted
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/infer.rs::infer_annotate found=S122 owner=/dev fixed=S122/56e4d2e1
// Subject B guards the repair's shape: rejecting every unloaded qualifier, or
// forcing the type reading, fails it. FT-4 fences the parameter route.
#[test]
fn fq_value_annotation_neg_missing_module_rejected_unloaded_trait_accepted() {
    let program = |annotation: &str, b: Option<&str>| {
        run_main_with_optional_b(
            &format!(
                "(import [primitives [pure Int]])\n(defn h [t] {annotation} t)\n(defn main [] (primitives/pure 7))\n"
            ),
            b,
        )
    };
    let control = program(":Int", None);
    let missing = program(":zz/T", None);
    let unloaded_trait = program(":b/Tr", Some(TRAIT_TR));
    assert_all_legs(&[
        (
            "control `:Int` exits 7",
            control.status.code() == Some(7),
            &control,
        ),
        (
            "subject A `:zz/T`, no `zz.cl`: rejected naming `zz`",
            !missing.status.success() && missing.stderr.contains("zz"),
            &missing,
        ),
        (
            "subject A: located, not `at 0..0`",
            !missing.stderr.contains("at 0..0"),
            &missing,
        ),
        (
            "subject B `:b/Tr`, `b` not imported: exits 7",
            unloaded_trait.status.code() == Some(7),
            &unloaded_trait,
        ),
    ]);
}

// spec: spec/08-modules.md §8.6.1; §3.9.3 — a parameter annotation's qualified
// trait resolves in the named module, not by its bare name
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/program/register.rs::register_defn_signature found=S122 owner=/dev fixed=S122/56e4d2e1
// Each subject differs from its control in one thing: subject 1 adds a local
// `Tr`, subject 2 omits the named import of `b`.
#[test]
fn fq_param_trait_annotation_resolves_in_named_module_neg_not_captured_by_bare_trait() {
    let program = |main_body: &str, b: Option<&str>| {
        run_main_with_optional_b(
            &format!(
                "(import [primitives [pure]])\n{main_body}(defn main [] (primitives/pure 7))\n"
            ),
            b,
        )
    };
    let missing = "(defn h [:zz/Tr x] 7)\n";
    let control_1 = program(missing, None);
    let subject_1 = program(&format!("{TRAIT_TR}{missing}"), None);
    let qualified = "(defn h [:b/Tr x] 7)\n";
    let control_2 = program(&format!("(import [b [Tr]])\n{qualified}"), Some(TRAIT_TR));
    let subject_2 = program(qualified, Some(TRAIT_TR));
    let rejected_naming_zz =
        |out: &helpers::e2e::CrOutput| !out.status.success() && out.stderr.contains("zz");
    assert_all_legs(&[
        (
            "control 1 `:zz/Tr`, no local `Tr`: rejected naming `zz`",
            rejected_naming_zz(&control_1),
            &control_1,
        ),
        (
            "subject 1 `:zz/Tr` beside a local `Tr`: rejected naming `zz`",
            rejected_naming_zz(&subject_1),
            &subject_1,
        ),
        (
            "control 2 `:b/Tr` with `(import [b [Tr]])`: exits 7",
            control_2.status.code() == Some(7),
            &control_2,
        ),
        (
            "subject 2 `:b/Tr`, `b` not imported: exits 7",
            subject_2.status.code() == Some(7),
            &subject_2,
        ),
    ]);
}

// Qualified names in a stacked trait bound and in a constructor pattern.
// Each subject differs from its control only in the claimed cause: the
// bound's stack length, the pattern's qualifier spelling, the constructor's
// position (pattern versus value), or the parameter's annotation.

/// `--run main.cl` over `files`.
fn run_project(files: &[(&str, &str)]) -> helpers::e2e::CrOutput {
    files
        .iter()
        .fold(Cranelisp::new(), |c, (path, src)| c.file(path, src))
        .run("main.cl")
        .output()
}

// C-PRIVATE-SUBTREE (S126 evidence delta §35, condition 49).
fn s126_private_subtree_project(parent: &str, child: &str, main: &str) -> Cranelisp {
    Cranelisp::new()
        .file("p.cl", parent)
        .file("p/c.cl", child)
        .file("main.cl", main)
}

fn s126_private_subtree_check(project: impl Fn() -> Cranelisp, rejection: Option<(&str, &str)>) {
    if let Err(report) = s126_private_subtree_result(project, rejection) {
        panic!("{report}");
    }
}

fn s126_private_subtree_result(
    project: impl Fn() -> Cranelisp,
    rejection: Option<(&str, &str)>,
) -> Result<(), String> {
    let mut verdicts = Vec::new();
    for mode in ["run", "link", "repl"] {
        let out = match mode {
            "run" => project().cli_flag("--no-cache").run("main.cl").output(),
            "link" => project().link_then_run("main.cl").output(),
            _ => project().cli_flag("main.cl").stdin("(main)\n").output(),
        };
        let diag = format!("{}{}", out.stdout, out.stderr);
        let ok = match rejection {
            Some((name, needle)) => {
                diag.contains(name)
                    && diag.contains(needle)
                    && if mode == "repl" {
                        matches!(out.status.code(), Some(0 | 1))
                            && !out.stdout.contains(":primitives/Int 42")
                    } else {
                        out.status.code() == Some(1)
                    }
            }
            None if mode == "repl" => {
                out.status.success()
                    && out.stdout.contains(":primitives/Int 42")
                    && !diag.contains("[errors:")
            }
            None => out.status.code() == Some(42),
        };
        verdicts.push((mode, ok, out));
    }
    let report = verdicts
        .iter()
        .map(|(mode, ok, out)| {
            format!(
                "[{}] {mode}: exit={:?}, expected={}\nstdout:\n{}\nstderr:\n{}",
                if *ok { "ok" } else { "FAIL" },
                out.status.code(),
                rejection
                    .map(|(name, needle)| format!("refusal naming {name}: {needle}"))
                    .unwrap_or_else(|| "value 42".to_string()),
                out.stdout,
                out.stderr,
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    if verdicts.iter().all(|(_, ok, _)| *ok) {
        Ok(())
    } else {
        Err(report)
    }
}

// spec: spec/08-modules.md §8.7.3 — C-PRIVATE-SUBTREE D1: qualified private constructor in a child
// defect: class=wrong-reject locus=crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates found=S126 owner=/arch
#[test]
fn s126_private_subtree_qualified_constructor() {
    s126_private_subtree_check(
        || {
            s126_private_subtree_project(
                "(import [primitives [Int]]) (deftype- Box (Bx [:Int v])) (mod c)",
                "(defn run [] (match (p/Bx 42) [_ 42]))",
                "(defn main [] (primitives/pure (p.c/run)))",
            )
        },
        None,
    );
}

// spec: spec/08-modules.md §8.7.3 — C-PRIVATE-SUBTREE D1 discriminating controls
#[test]
fn s126_private_subtree_constructor_controls() {
    for (parent, child) in [
        (
            "(import [primitives [Int]]) (deftype Box (Bx [:Int v])) (mod c)",
            "(defn run [] (match (p/Bx 42) [_ 42]))",
        ),
        ("(defn- hid [] 42) (mod c)", "(defn run [] (p/hid))"),
        (
            "(import [primitives [Int]]) (deftype- Box (Bx [:Int v])) (defn mk [] (Bx 42)) (mod c)",
            "(defn value [:p/Box b] (match b [_ 42])) (defn run [] (value (p/mk)))",
        ),
        (
            "(import [primitives [Int]]) (deftype- Box (Bx [:Int v])) (mod c)",
            "(import [p [Bx]]) (defn run [] (match (Bx 42) [(Bx v) v]))",
        ),
        (
            "(import [primitives [Int]]) (deftype- Box (Bx [:Int v])) (defn mk [] (p/Bx 42)) (mod c)",
            "(defn run [] (match (p/mk) [_ 42]))",
        ),
    ] {
        s126_private_subtree_check(
            || {
                s126_private_subtree_project(
                    parent,
                    child,
                    "(defn main [] (primitives/pure (p.c/run)))",
                )
            },
            None,
        );
    }
}

// spec: spec/08-modules.md §8.7.3 — C-PRIVATE-SUBTREE: a child may export an ancestor's private name
#[test]
fn s127_private_subtree_export_importable() {
    s126_private_subtree_check(
        || {
            s126_private_subtree_project(
                "(defn- hid [] 42) (mod c)",
                "(export [p [hid]])",
                "(import [p.c [hid]]) (defn main [] (primitives/pure (hid)))",
            )
        },
        None,
    );
}

// spec: spec/08-modules.md §8.7.3 — C-PRIVATE-SUBTREE D2 discriminating controls
#[test]
fn s126_private_subtree_export_controls() {
    for (parent, child, main, rejection) in [
        (
            "(defn hid [] 42) (mod c)",
            "(export [p [hid]])",
            "(import [p.c [hid]]) (defn main [] (primitives/pure (hid)))",
            None,
        ),
        (
            "(defn- hid [] 42) (mod c)",
            "(export [p [*]])",
            "(import [p.c [hid]]) (defn main [] (primitives/pure (hid)))",
            Some(("hid", "'hid' not found in module 'p.c'")),
        ),
        (
            "(mod c) (export [p.c [hid]])",
            "(defn- hid [] 42)",
            "(import [p [hid]]) (defn main [] (primitives/pure (hid)))",
            Some(("hid", "'hid' is not public in 'p.c'")),
        ),
    ] {
        s126_private_subtree_check(
            || s126_private_subtree_project(parent, child, main),
            rejection,
        );
    }
}

// spec: spec/08-modules.md §8.7.3 — C-PRIVATE-SUBTREE: an exported private name is reachable qualified
// defect: class=wrong-reject locus=crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates found=S127 owner=/arch
#[test]
fn s127_private_subtree_export_qualified() {
    s126_private_subtree_check(
        || {
            s126_private_subtree_project(
                "(defn- hid [] 42) (mod c)",
                "(export [p [hid]])",
                "(defn main [] (primitives/pure (p.c/hid)))",
            )
        },
        None,
    );
}

// spec: spec/08-modules.md §8.7.3 — C-PRIVATE-SUBTREE: public twin of the qualified export
#[test]
fn s127_private_subtree_export_qualified_public_control() {
    s126_private_subtree_check(
        || {
            s126_private_subtree_project(
                "(defn hid [] 42) (mod c)",
                "(export [p [hid]])",
                "(defn main [] (primitives/pure (p.c/hid)))",
            )
        },
        None,
    );
}

// spec: spec/08-modules.md §8.7.3 — C-PRIVATE-SUBTREE: a private trait's short method name in a child
// defect: class=wrong-reject locus=crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates found=S127 owner=/arch
#[test]
fn s127_private_subtree_qualified_trait_method() {
    s126_private_subtree_check(
        || {
            s126_private_subtree_project(
                "(import [primitives [Int]]) (deftrait- Tr (tm [self] Int)) (impl Tr Int (defn tm [x] 42)) (mod c)",
                "(defn run [] (p/tm 1))",
                "(defn main [] (primitives/pure (p.c/run)))",
            )
        },
        None,
    );
}

// spec: spec/08-modules.md §8.7.3 — C-PRIVATE-SUBTREE: stored method key and public trait controls
#[test]
fn s127_private_subtree_qualified_trait_method_controls() {
    for (visibility, method) in [("deftrait-", "p/Tr.tm"), ("deftrait", "p/tm")] {
        s126_private_subtree_check(
            || {
                s126_private_subtree_project(
                    &format!(
                        "(import [primitives [Int]]) ({visibility} Tr (tm [self] Int)) (impl Tr Int (defn tm [x] 42)) (mod c)"
                    ),
                    &format!("(defn run [] ({method} 1))"),
                    "(defn main [] (primitives/pure (p.c/run)))",
                )
            },
            None,
        );
    }
}

// spec: spec/08-modules.md §8.2.3; §8.7.3 — C-PRIVATE-SUBTREE: an alias-only import cannot bypass mod-
// defect: class=silent-accept locus=src/process_form/dependency.rs::check_private_submodule_import found=S127 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn s127_private_submodule_alias_access_not_allowed_neg() {
    s126_private_subtree_check(
        || {
            s126_private_subtree_project(
                "(mod- internal) (defn anchor [] 0)",
                "",
                "(import [p [anchor]]) (import [(p.internal pi) []]) (defn main [] (primitives/pure (pi/leaf)))",
            )
            .file("p/internal.cl", "(defn leaf [] 42)")
        },
        Some(("internal", "private")),
    );
}

// spec: spec/08-modules.md §8.2.3; §8.7.3 — C-PRIVATE-SUBTREE: public alias and private named-import controls
#[test]
fn s127_private_submodule_alias_access_controls() {
    for (declaration, names, rejection) in [
        ("mod", "", None),
        ("mod-", "leaf", Some(("internal", "8.2.3"))),
    ] {
        s126_private_subtree_check(
            || {
                s126_private_subtree_project(
                    &format!("({declaration} internal) (defn anchor [] 0)"),
                    "",
                    &format!("(import [p [anchor]]) (import [(p.internal pi) [{names}]]) (defn main [] (primitives/pure (pi/leaf)))"),
                )
                .file("p/internal.cl", "(defn leaf [] 42)")
            },
            rejection,
        );
    }
}

// spec: spec/08-modules.md §8.5.2; §8.5.3 — C-DOTTED-REEXPORT: constructor values and patterns through the exporter
// defect: class=wrong-reject locus=crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates found=S126 owner=/arch
#[test]
fn s127_dotted_reexport_constructor_value_and_pattern() {
    // The home-constructed leg reaches the pattern even while the value fails.
    let results: Vec<_> = ["x/T.MkT", "p/T.MkT"]
        .into_iter()
        .map(|constructor| {
            s126_private_subtree_result(
                || {
                    s126_private_subtree_project(
                        "(import [primitives [Int]]) (deftype T (MkT [:Int v]))",
                        "",
                        &format!("(defn main [] (primitives/pure (match ({constructor} 4) [(x/T.MkT v) (primitives/add-i64 v 38)])))"),
                    )
                    .file("x.cl", "(export [p [T]])")
                },
                None,
            )
        })
        .collect();
    assert!(
        results.iter().all(Result::is_ok),
        "{}",
        results
            .into_iter()
            .filter_map(Result::err)
            .collect::<Vec<_>>()
            .join("\n"),
    );
}

// spec: spec/08-modules.md §8.5.2; §8.5.3 — C-DOTTED-REEXPORT: constructor's home qualifier and imported parent controls
#[test]
fn s127_dotted_reexport_constructor_controls() {
    for (import, qualifier) in [("", "p/T.MkT"), ("(import [x [T]])", "T.MkT")] {
        s126_private_subtree_check(
            || {
                s126_private_subtree_project(
                    "(import [primitives [Int]]) (deftype T (MkT [:Int v]))",
                    "",
                    &format!("{import} (defn main [] (primitives/pure (match ({qualifier} 4) [({qualifier} v) (primitives/add-i64 v 38)])))"),
                )
                .file("x.cl", "(export [p [T]])")
            },
            None,
        );
    }
}

// spec: spec/08-modules.md §8.5.2; §8.5.3 — C-DOTTED-REEXPORT: trait method through the exporter
// defect: class=wrong-reject locus=crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates found=S126 owner=/arch
#[test]
fn s127_dotted_reexport_trait_method() {
    s126_private_subtree_check(
        || {
            s126_private_subtree_project(
                "(import [primitives [Int]]) (deftrait Tr (tm [self] Int)) (impl Tr Int (defn tm [x] 42))",
                "",
                "(defn main [] (primitives/pure (x/Tr.tm 1)))",
            )
            .file("x.cl", "(export [p [Tr]])")
        },
        None,
    );
}

// spec: spec/08-modules.md §8.5.2; §8.5.3 — C-DOTTED-REEXPORT: trait method's home qualifier control
#[test]
fn s127_dotted_reexport_trait_method_control() {
    s126_private_subtree_check(
        || {
            s126_private_subtree_project(
                "(import [primitives [Int]]) (deftrait Tr (tm [self] Int)) (impl Tr Int (defn tm [x] 42))",
                "",
                "(defn main [] (primitives/pure (p/Tr.tm 1)))",
            )
            .file("x.cl", "(export [p [Tr]])")
        },
        None,
    );
}

// spec: spec/08-modules.md §8.5.2; §8.5.3 — C-DOTTED-REEXPORT: own-module qualification inside the exporter
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/checker.rs::normalize_self_qualified found=S127 owner=/dev
#[test]
fn s127_dotted_reexport_inside_qualified_constructor() {
    s126_private_subtree_check(
        || {
            s126_private_subtree_project(
                "(import [primitives [Int]]) (deftype T (MkT [:Int v]))",
                "",
                "(defn main [] (primitives/pure (x/run)))",
            )
            .file("x.cl", "(export [p [T]]) (defn run [] (match (x/T.MkT 4) [(T.MkT v) (primitives/add-i64 v 38)]))")
        },
        None,
    );
}

// spec: spec/08-modules.md §8.5.2; §8.5.3 — C-DOTTED-REEXPORT: bare dotted constructor inside the exporter
#[test]
fn s127_dotted_reexport_inside_bare_constructor_control() {
    s126_private_subtree_check(
        || {
            s126_private_subtree_project(
                "(import [primitives [Int]]) (deftype T (MkT [:Int v]))",
                "",
                "(defn main [] (primitives/pure (x/run)))",
            )
            .file("x.cl", "(export [p [T]]) (defn run [] (match (T.MkT 4) [(T.MkT v) (primitives/add-i64 v 38)]))")
        },
        None,
    );
}

// spec: spec/08-modules.md §8.2.3; §8.7.3 — C-PRIVATE-SUBTREE D3: outside qualified access through mod-
// defect: class=silent-accept locus=src/process_form/dependency.rs::check_private_submodule_import found=S126 owner=/dev fixed=S127
// The fix deleted the historical locus.
#[test]
fn s126_private_submodule_qualified_access_not_allowed_neg() {
    s126_private_subtree_check(
        || {
            s126_private_subtree_project(
                "(mod- internal) (defn anchor [] 0)",
                "",
                "(import [p [anchor]]) (defn main [] (primitives/pure (p.internal/leaf)))",
            )
            .file("p/internal.cl", "(defn leaf [] 42)")
        },
        Some(("internal", "private")),
    );
}

// spec: spec/08-modules.md §8.2.3; §8.7.3 — C-PRIVATE-SUBTREE D3 discriminating controls
#[test]
fn s126_private_submodule_access_controls() {
    for (parent, child, main, rejection) in [
        (
            "(mod internal) (defn anchor [] 0)",
            "",
            "(import [p [anchor]]) (defn main [] (primitives/pure (p.internal/leaf)))",
            None,
        ),
        (
            "(mod- internal) (defn anchor [] 0)",
            "",
            "(import [p [anchor]]) (import [p.internal [leaf]]) (defn main [] (primitives/pure (leaf)))",
            Some(("internal", "8.2.3")),
        ),
        (
            "(mod- internal) (defn run [] (p.internal/leaf))",
            "",
            "(defn main [] (primitives/pure (p/run)))",
            None,
        ),
        (
            "(mod- internal) (mod c)",
            "(defn run [] (p.internal/leaf))",
            "(defn main [] (primitives/pure (p.c/run)))",
            None,
        ),
    ] {
        s126_private_subtree_check(
            || {
                s126_private_subtree_project(parent, child, main)
                    .file("p/internal.cl", "(defn leaf [] 42)")
            },
            rejection,
        );
    }
}

// spec: spec/08-modules.md §8.6.6 step 1; spec/03-types.md §3.9.2 — an
// alias-qualified trait in a stacked bound resolves in the aliased module
// defect: class=resolver-mirror locus=crates/cranelisp-typecheck/src/program/register.rs::resolve_bound_param found=S122 owner=/dev fixed=S122/56e4d2e1
// The REPL displays the published scheme, whose constraint must name `zz/Tr`;
// the spec fixes no constraint order, so either order is accepted. The scheme
// was observed because, when this cell was written, `--run` could not see an
// unused bound: DB-1 (tests/plan/s122-evidence-delta.md, "Declared bound not
// checked at the call site") left a declared bound unchecked at the call site.
#[test]
fn fq_stacked_bound_trait_through_alias_resolves_in_aliased_module() {
    let scheme = |bound: &str| {
        Cranelisp::new()
            .repl()
            .with_prelude(PreludeVariant::PrimitivesOnly)
            .file(
                "zz.cl",
                "(import [primitives [Int]])\n(deftrait Tr (tr [self] Int))\n",
            )
            .stdin(&format!(
                "(import [(zz z) []])\n\
                 (deftrait Ts (ts [self] Int))\n\
                 (defn f [{bound} x] 7)\n/quit\n"
            ))
            .output()
    };
    let control = scheme(":z/Tr");
    let subject = scheme(":Ts :z/Tr");
    let control_ok = control
        .stdout
        .contains(":(Fn [:zz/Tr a] primitives/Int) user/f");
    let subject_ok = subject
        .stdout
        .lines()
        .find(|line| line.contains(") user/f"))
        .is_some_and(|line| {
            [
                ":(Fn [:user/Ts :zz/Tr a] primitives/Int) user/f",
                ":(Fn [:zz/Tr :user/Ts a] primitives/Int) user/f",
            ]
            .iter()
            .any(|scheme| line.contains(scheme))
                && !line.contains(":z/Tr")
        });
    assert!(
        control_ok && subject_ok,
        "control `[:z/Tr x]` must display `[:zz/Tr a]` (ok={control_ok}):\n{}\n\
         subject `[:Ts :z/Tr x]` must display `user/Ts` and `zz/Tr`, in either order, \
         and not `z/Tr` (ok={subject_ok}):\n{}",
        control.stdout.trim_end(),
        subject.stdout.trim_end()
    );
}

// spec: spec/08-modules.md §8.5.4 edge 3; §8.6.6 step 5 — a stacked bound
// naming a module with no backing file is a compile-time error
// defect: class=resolver-mirror locus=crates/cranelisp-typecheck/src/program/register.rs::resolve_bound_param found=S122 owner=/dev fixed=S122/56e4d2e1
#[test]
fn fq_stacked_bound_trait_to_missing_module_rejected_neg() {
    let program = |bound: &str| {
        run_project(&[(
            "main.cl",
            &format!(
                "(import [primitives [pure Int]])\n\
                 (deftrait Ts (ts [self] Int))\n\
                 (defn f [{bound} x] 7)\n\
                 (defn main [] (primitives/pure 7))\n"
            ),
        )])
    };
    // An accepted program exits 7.
    let rejected_naming_nosuch = |out: &helpers::e2e::CrOutput| {
        out.status.code() != Some(7) && out.stderr.contains("nosuch")
    };
    let control = program(":nosuch/Tr");
    let subject = program(":Ts :nosuch/Tr");
    assert_all_legs(&[
        (
            "control `[:nosuch/Tr x]`, no `nosuch.cl`: rejected naming `nosuch`",
            rejected_naming_nosuch(&control),
            &control,
        ),
        (
            "subject `[:Ts :nosuch/Tr x]`, no `nosuch.cl`: rejected naming `nosuch`",
            rejected_naming_nosuch(&subject),
            &subject,
        ),
    ]);
}

const PATTERN_SHAPES: &str = "(import [primitives [Int]])\n(deftype Circle [:Int r])\n";

// spec: spec/08-modules.md §8.6.6 step 1; §8.6.5 — an alias-qualified
// constructor pattern resolves in the aliased module, as its value twin does
// defect: class=resolver-mirror locus=crates/cranelisp-typecheck/src/checker.rs::resolve_constructor_entry found=S122 owner=/dev fixed=S122/56e4d2e1
#[test]
fn fq_ctor_pattern_through_alias_resolves_in_aliased_module() {
    let program = |pattern: &str| {
        run_project(&[
            (
                "main.cl",
                &format!(
                    "(import [primitives [pure]])\n\
                     (import [(shapes s) []])\n\
                     (defn radius [c] (match c [({pattern} r) r]))\n\
                     (defn main [] (primitives/pure (radius (s/Circle 8))))\n"
                ),
            ),
            ("shapes.cl", PATTERN_SHAPES),
        ])
    };
    let control = program("shapes/Circle");
    let subject = program("s/Circle");
    assert_all_legs(&[
        (
            "control: value `(s/Circle 8)`, pattern `(shapes/Circle r)`: exits 8",
            control.status.code() == Some(8),
            &control,
        ),
        (
            "subject: value `(s/Circle 8)`, pattern `(s/Circle r)`: exits 8",
            subject.status.code() == Some(8),
            &subject,
        ),
    ]);
}

// spec: spec/08-modules.md §8.7.3; §8.6.6 — a private constructor is
// inaccessible through a qualified pattern, as through a qualified value
// defect: class=resolver-mirror locus=crates/cranelisp-typecheck/src/checker.rs::resolve_constructor_entry found=S122 owner=/dev fixed=S122/56e4d2e1
#[test]
fn fq_ctor_pattern_private_constructor_rejected_neg() {
    let program = |body: &str| {
        run_project(&[
            (
                "main.cl",
                &format!("(import [primitives [pure]])\n(defn main [] (primitives/pure {body}))\n"),
            ),
            (
                "shapes.cl",
                "(import [primitives [Int]])\n\
                 (deftype- Secret (Hid [:Int v]))\n\
                 (defn mk [] (Hid 8))\n",
            ),
        ])
    };
    // An accepted control exits 7 and an accepted subject 8.
    let rejected_naming_hid = |out: &helpers::e2e::CrOutput| {
        !matches!(out.status.code(), Some(7 | 8)) && out.stderr.contains("Hid")
    };
    let control = program("(match (shapes/Hid 8) [_ 7])");
    let subject = program("(match (shapes/mk) [(shapes/Hid v) v])");
    assert_all_legs(&[
        (
            "control: value `(shapes/Hid 8)` from `main`: rejected naming `Hid`",
            rejected_naming_hid(&control),
            &control,
        ),
        (
            "subject: pattern `(shapes/Hid v)` from `main`: rejected naming `Hid`",
            rejected_naming_hid(&subject),
            &subject,
        ),
    ]);
}

// spec: spec/08-modules.md §8.5.4 edge 1 (pattern position) — a qualified
// constructor pattern that is the only reference to its module loads it
// defect: class=resolver-mirror locus=crates/cranelisp-typecheck/src/checker.rs::resolve_constructor_entry found=S122 owner=/dev fixed=S122/56e4d2e1
// `radius` is never called: a later value reference such as
// `(radius (shapes/Circle 8))` loads `shapes` before the pattern is checked.
#[test]
fn fq_ctor_pattern_as_only_reference_loads_its_module() {
    let program = |param: &str| {
        run_project(&[
            (
                "main.cl",
                &format!(
                    "(import [primitives [pure]])\n\
                     (defn radius [{param}] (match c [(shapes/Circle r) r]))\n\
                     (defn main [] (primitives/pure 8))\n"
                ),
            ),
            ("shapes.cl", PATTERN_SHAPES),
        ])
    };
    let control = program(":shapes/Circle c");
    let subject = program("c");
    assert_all_legs(&[
        (
            "control: `radius`'s parameter annotated `:shapes/Circle`: exits 8",
            control.status.code() == Some(8),
            &control,
        ),
        (
            "subject: the pattern is the only reference to `shapes`: exits 8",
            subject.status.code() == Some(8),
            &subject,
        ),
    ]);
}

/// Module `q`, or the file-backed `a.q`, whose `g` returns `n`.
fn q_returning(n: i32) -> String {
    format!(
        "(import [primitives [Int]])\n\
         (deftype T (C [:Int v]))\n\
         (defn g [] {n})\n\
         (defn anchor-{n} [] 0)\n"
    )
}

// spec: spec/08-modules.md §8.11.2 item 1; §8.11.2.1; §8.6.5 — `q/…` reaches the
// current module's submodule only when that module declares `(mod q)`; an
// undeclared `a/q.cl` on disk is not a submodule of `a`, so
// `q/…` in `a` names the root `q` in value and pattern position alike
// defect: class=resolver-mirror locus=crates/cranelisp-typecheck/src/checker.rs::qualified_candidate_modules found=S122 owner=/dev fixed=S122/236aa44d
// The locus was deleted by the fix (design/typecheck/typecheck.md §3.6).
#[test]
fn qualified_name_to_undeclared_registered_child_resolves_to_root_module() {
    // Only the declared-child controls may load `a.q` (§8.1.1).
    let q = q_returning;
    let program = |a_decl: &str, subject: &str| {
        run_project(&[
            (
                "main.cl",
                "(import [primitives [pure]])\n\
                 (import [a [h]])\n\
                 (defn main [] (primitives/pure (h)))\n",
            ),
            (
                "a.cl",
                &format!("{a_decl}(import [b [anchor]])\n(defn h [] {subject})\n"),
            ),
            (
                "b.cl",
                &format!(
                    "{}(import [q [anchor-99]])\n(defn anchor [] 0)\n",
                    if a_decl.is_empty() {
                        ""
                    } else {
                        "(import [a.q [anchor-11]])\n"
                    }
                ),
            ),
            ("a/q.cl", &q(11)),
            ("q.cl", &q(99)),
        ])
    };
    let pattern = "(match (q/C 9) [(q/C v) v])";
    let value = "(q/g)";
    let pattern_subject = program("", pattern);
    let value_subject = program("", value);
    let pattern_control = program("(mod q)\n", &pattern.replace("q/", "a.q/"));
    let value_control = program("(mod q)\n", &value.replace("q/", "a.q/"));
    assert_all_legs(&[
        (
            "pattern subject, `a` declares no `(mod q)`: exits 9",
            pattern_subject.status.code() == Some(9),
            &pattern_subject,
        ),
        (
            "value subject `(q/g)`, `a` declares no `(mod q)`: exits 99 (the root `q`)",
            value_subject.status.code() == Some(99),
            &value_subject,
        ),
        (
            "pattern control `(a.q/C)`,  `a` declares `(mod q)`: exits 9",
            pattern_control.status.code() == Some(9),
            &pattern_control,
        ),
        (
            "value control `(a.q/g)`, `a` declares `(mod q)`: exits 11 (the child `a.q`)",
            value_control.status.code() == Some(11),
            &value_control,
        ),
    ]);
}

// spec: spec/08-modules.md §8.11.2 item 1; §8.11.2.1 — a bare module name in
// `import` or `export` reaches the current module's submodule only when that
// module declares `(mod q)`; a file-backed `a/q.cl` that nothing declares is
// not a submodule of `a`, so the name resolves to the root `q`; a declared
// child is reached whatever else is loaded, and through an import alias
// defect: class=resolver-mirror locus=src/process_form/dependency.rs::resolve_current_module_relative found=S122 owner=/dev fixed=S122/0272a5d9
// The locus was deleted by the fix; the single resolver is now
// `src/imports.rs::DeclaredChildren` (design/int/int.md §6.9).
#[test]
fn import_and_export_of_undeclared_file_backed_child_resolve_to_root_module() {
    // `a/q.cl` returns 11 and the root `q.cl` 99; nothing imports `a.q`.
    // `main` runs `main_imports`, then calls `a`'s `entry`.
    let program = |main_imports: &str, a_src: &str, entry: &str| {
        run_project(&[
            (
                "main.cl",
                &format!(
                    "(import [primitives [pure]])\n\
                     {main_imports}\
                     (import [a [{entry}]])\n\
                     (defn main [] (primitives/pure ({entry})))\n"
                ),
            ),
            ("a.cl", a_src),
            ("a/q.cl", &q_returning(11)),
            ("q.cl", &q_returning(99)),
        ])
    };
    let import = |decl: &str| {
        program(
            "",
            &format!(
                "{decl}(import [{} [g]])\n(defn h [] (g))\n",
                if decl.is_empty() { "q" } else { "a.q" }
            ),
            "h",
        )
    };
    let export = |decl: &str| {
        program(
            "",
            &format!(
                "{decl}(export [{} [g]])\n",
                if decl.is_empty() { "q" } else { "a.q" }
            ),
            "g",
        )
    };
    let import_subject = import("");
    let export_subject = export("");
    let import_control = import("(mod q)\n");
    let export_control = export("(mod q)\n");
    // The root `q` is loaded before `a` declares and imports its child.
    let root_first = program(
        "(import [q [anchor-99]])\n",
        "(mod q)\n(import [a.q [g]])\n(defn h [] (g))\n",
        "h",
    );
    let alias = program(
        "",
        "(mod q)\n(import [(a.q qq) [g]])\n(defn h [] (qq/g))\n",
        "h",
    );
    assert_all_legs(&[
        (
            "root first: `main` loads the root `q`, then `a` declares `(mod q)` and imports `[a.q [g]]`: exits 11 (the child `a.q`)",
            root_first.status.code() == Some(11),
            &root_first,
        ),
        (
            "alias: `a` declares `(mod q)` and calls `(qq/g)` through `(import [(a.q qq) [g]])`: exits 11 (the child `a.q`)",
            alias.status.code() == Some(11),
            &alias,
        ),
        (
            "import subject `(import [q [g]])`, `a` declares no `(mod q)`: exits 99 (the root `q`)",
            import_subject.status.code() == Some(99),
            &import_subject,
        ),
        (
            "export subject `(export [q [g]])`, `a` declares no `(mod q)`: exits 99 (the root `q`)",
            export_subject.status.code() == Some(99),
            &export_subject,
        ),
        (
            "import control, `a` declares `(mod q)`: exits 11 (the child `a.q`)",
            import_control.status.code() == Some(11),
            &import_control,
        ),
        (
            "export control, `a` declares `(mod q)`: exits 11 (the child `a.q`)",
            export_control.status.code() == Some(11),
            &export_control,
        ),
    ]);
}

// =============================================================================
// §8.3.6 Alias-Only Import / §8.3.7 Null Import
// =============================================================================

const ALIAS_TARGET_B: &str = "(defn f [] 11)\n";

// spec: spec/08-modules.md §8.3.6 — Alias-Only Import (the alias serves
// qualified access, §8.6.6 step 1, whether or not its target is already loaded)
// defect: class=wrong-reject locus=src/process_form/dependency.rs::handle_import found=S115 owner=/dev fixed=S122/bc675d86
// FIXME 0798. A fresh compile registered no alias for the empty-name form, so
// `bb/f` failed as an undeclared qualifier ("module 'bb' referenced by
// 'bb/...' not found"), even when an earlier named import had loaded `b`.
// The explicit-name alias control resolves `bb/f`; the already-loaded subject
// guards against a repair that registers the alias only when it loads.
#[test]
fn alias_only_import_alias_resolves_qualified_call() {
    let prefix = "(import [primitives [pure]])\n";
    let call = "(defn main [] (primitives/pure (bb/f)))\n";
    let control = run_main_with_b(
        &format!("{prefix}(import [(b bb) [f]])\n{call}"),
        ALIAS_TARGET_B,
    );
    assert_eq!(
        control.status.code(),
        Some(11),
        "control: an explicit-name alias must resolve `bb/f`:\n{}",
        control.stderr
    );
    let mut rejected = Vec::new();
    for (shape, imports) in [
        ("alias-only", "(import [(b bb) []])\n"),
        (
            "alias-only, target already loaded",
            "(import [b [f]])\n(import [(b bb) []])\n",
        ),
    ] {
        let out = run_main_with_b(&format!("{prefix}{imports}{call}"), ALIAS_TARGET_B);
        if out.status.code() != Some(11) {
            rejected.push(format!(
                "{shape}: exit={:?}\n{}",
                out.status.code(),
                out.stderr
            ));
        }
    }
    assert!(
        rejected.is_empty(),
        "`(import [(b bb) []])` must register `bb` for `bb/f`:\n{}",
        rejected.join("\n")
    );
}

// spec: spec/08-modules.md §8.6.6 — Qualified Name Resolution Order (step 5: a
// qualifier that names no alias and no module is an unknown module)
#[test]
fn undeclared_alias_qualifier_is_not_resolved_neg() {
    let out = run_main_with_b(
        "(import [primitives [pure]])\n(import [(b bb) []])\n(defn main [] (primitives/pure (vv/f)))\n",
        ALIAS_TARGET_B,
    );
    assert!(
        !out.status.success() && out.stderr.contains("'vv'"),
        "`vv/f` must be rejected naming `vv` when only `bb` is declared: exit={:?}\n{}",
        out.status.code(),
        out.stderr
    );
}

// spec: spec/08-modules.md §8.3.7 — Null Import (imports nothing and does not
// load the module)
#[test]
fn null_import_does_not_load_its_module() {
    let broken = "(defn f [] (no-such-name))\n";
    let named = run_main_with_b(
        "(import [primitives [pure]])\n(import [b [f]])\n(defn main [] (primitives/pure 5))\n",
        broken,
    );
    assert!(
        !named.status.success() && named.stderr.contains("no-such-name"),
        "control: loading `b` must report its compile error: exit={:?}\n{}",
        named.status.code(),
        named.stderr
    );
    run_main_with_b(
        "(import [primitives [pure]])\n(import [b []])\n(defn main [] (primitives/pure 5))\n",
        broken,
    )
    .assert_exit(5);
}

// =============================================================================
// §8.7.3 Private Name Semantics — glob excludes private
// =============================================================================

// spec: spec/08-modules.md §8.7.3 — `[*]` glob import MUST NOT bring in
// names defined with `(defn-)`. REGRESSION-GUARD: a regression in glob
// import that pulled in private names would break the visibility boundary.
// (carry: legacy/modules.rs::glob_import_excludes_private)
#[test]
fn glob_import_excludes_private_neg() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(mod util)\n(import [main.util [*]])\n(defn main [] (secret))",
        )
        .file(
            "main/util.cl",
            "(defn- secret [] 42)\n(defn public-fn [] 1)",
        )
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "glob import MUST NOT include private (defn-) names — calling 'secret' \
         from main MUST fail (spec §8.7.3); stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
}

// =============================================================================
// §8.4 Export — re-export chains
// =============================================================================

// spec: spec/08-modules.md §8.4.1 — a named re-export makes the source
// module's binding visible to the importer through the shell module.
// (carry: legacy/modules.rs::export_specific_reexport)
#[test]
fn export_specific_reexport() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(mod shell)\n(import [main.shell [val]])\n(defn main [] (primitives/pure (val)))",
        )
        .file(
            "main/shell.cl",
            "(mod inner)\n(import [main.shell.inner [val]])\n(export [main.shell.inner [val]])",
        )
        .file("main/shell/inner.cl", "(defn val [] 42)")
        .run("main.cl")
        .output()
        .assert_exit(42);
}

// spec: spec/08-modules.md §8.4.2 — a glob re-export `[*]` re-exports all
// public names from the source module through the shell.
// (carry: legacy/modules.rs::export_glob_reexport)
#[test]
fn export_glob_reexport() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [add-i64 pure]])\n\
             (mod shell)\n\
             (import [main.shell [a b]])\n\
             (defn main [] (primitives/pure (add-i64 (a) (b))))",
        )
        .file(
            "main/shell.cl",
            "(mod inner)\n\
             (import [main.shell.inner [*]])\n\
             (export [main.shell.inner [*]])",
        )
        .file("main/shell/inner.cl", "(defn a [] 10)\n(defn b [] 20)")
        .run("main.cl")
        .output()
        .assert_exit(30);
}

// spec: spec/08-modules.md §8.4.4 — re-export semantics MUST compose
// across a 3-level chain: leaf → mid → shell → main.
// (carry: legacy/modules.rs::export_transitive_reexport_chain)
#[test]
fn export_transitive_reexport_chain() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (mod shell)\n\
             (import [main.shell [deep-val]])\n\
             (defn main [] (primitives/pure (deep-val)))",
        )
        .file(
            "main/shell.cl",
            "(mod mid)\n\
             (import [main.shell.mid [deep-val]])\n\
             (export [main.shell.mid [deep-val]])",
        )
        .file(
            "main/shell/mid.cl",
            "(mod leaf)\n\
             (import [main.shell.mid.leaf [deep-val]])\n\
             (export [main.shell.mid.leaf [deep-val]])",
        )
        .file("main/shell/mid/leaf.cl", "(defn deep-val [] 77)")
        .run("main.cl")
        .output()
        .assert_exit(77);
}

// spec: spec/08-modules.md §8.4.3 — a single shell module MAY re-export
// names from multiple distinct source modules.
// (carry: legacy/modules.rs::export_multiple_modules)
#[test]
fn export_multiple_modules() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [add-i64 pure]])\n\
             (mod shell)\n\
             (import [main.shell [alpha beta]])\n\
             (defn main [] (primitives/pure (add-i64 (alpha) (beta))))",
        )
        .file(
            "main/shell.cl",
            "(mod a)\n\
             (mod b)\n\
             (import [main.shell.a [alpha]])\n\
             (import [main.shell.b [beta]])\n\
             (export [main.shell.a [alpha]\n         main.shell.b [beta]])",
        )
        .file("main/shell/a.cl", "(defn alpha [] 3)")
        .file("main/shell/b.cl", "(defn beta [] 7)")
        .run("main.cl")
        .output()
        .assert_exit(10);
}

// spec: spec/08-modules.md §8.4.4 — a re-export of a private name MUST
// fail. Re-export semantics cannot bypass the visibility boundary set by
// `(defn-)`.
// (carry: legacy/modules.rs::export_private_name_not_reexported)
#[test]
fn export_private_name_not_reexported_neg() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(mod shell)\n\
             (import [main.shell [secret]])\n\
             (defn main [] (secret))",
        )
        .file(
            "main/shell.cl",
            "(mod inner)\n\
             (import [main.shell.inner [*]])\n\
             (export [main.shell.inner [secret]])",
        )
        .file(
            "main/shell/inner.cl",
            "(defn- secret [] 42)\n(defn public-fn [] 1)",
        )
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "re-exporting a (defn-) private name MUST be rejected (spec §8.4.4); \
         stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
}

// =============================================================================
// Wave 5.6 file 6 e2e.rs chunk-3 GAP-COVER carry-forward (REGRESSION-GUARD).
// =============================================================================

// spec: spec/08-modules.md §8.3 — an imported (or REPL-defined) function
// MUST be usable as a higher-order argument. Source comment from legacy
// e2e: "Bug: REPL codegen fails with 'undefined variable' when an
// imported function is passed as an argument to a higher-order function."
// REGRESSION-GUARD: the legacy test defines `even?` inline (avoiding
// module discovery in isolated e2e dirs); the imported-fn-as-value angle
// in REPL mode is what's load-bearing.
// (carry: legacy/e2e.rs::e2e_imported_fn_as_higher_order_arg_repl)
#[test]
fn imported_fn_as_higher_order_arg_in_repl_mode() {
    let out = Cranelisp::new()
        .repl()
        .stdin(
            // spec/03-types.md §3.1: bare type refs (`:Int`, `:Bool`) MUST be
            // imported or fully-qualified — so the type names are imported
            // alongside the functions (RT1 fixture fix, S77 W-Fix).
            r##"(import [primitives [Int Bool eq-i64 sub-i64 mul-i64 div-i64]])
(defn rem [:Int a :Int b] :Int (sub-i64 a (match (div-i64 a b) [primitives/None -91 (primitives/Some observed) (mul-i64 observed b)])))
(defn even? [:Int x] :Bool (eq-i64 (rem x 2) 0))
(defn apply-fn [f x] (f x))
(apply-fn even? 4)
"##,
        )
        .output();
    assert!(
        !out.stdout.contains("Error:") && !out.stdout.contains("error:"),
        "fn passed as higher-order arg MUST NOT error in REPL per spec/08 §8.3; got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains("true"),
        "(apply-fn even? 4) MUST evaluate to true; got:\n{}",
        out.stdout
    );
}

// =============================================================================
// Wave 5.6 file 8 ring2.rs chunk 4 GAP-COVER carry-forwards (REGRESSION-GUARDs).
// =============================================================================

// spec: spec/08-modules.md §8.7.3 — after `[*]` glob import, a private name
// MUST NOT be reachable via the qualified ref `<module>/<name>` either. The
// existing canonical (`glob_import_excludes_private_neg`) only exercises the
// bare-name path; this asserts the qualified-ref-after-glob angle, which is
// the regression-prone composition (a fix that loosens visibility could
// pass the bare-name test while letting the qualified-ref escape).
// REGRESSION-GUARD: post-Sprint-16 D5 P1-HIGH negative-coverage shape.
// (carry: legacy/ring2.rs::neg_glob_import_private_not_via_qualified)
#[test]
fn glob_import_private_not_accessible_via_qualified_ref_neg() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(mod util)\n\
             (import [main.util [*]])\n\
             (defn main [] (main.util/secret))",
        )
        .file("main/util.cl", "(defn helper [] 42)\n(defn- secret [] 99)")
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "private name MUST NOT be accessible via qualified ref after glob \
         import (spec §8.7.3); stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.2.3 — a `(mod- internal)` private submodule
// MUST NOT be importable from a peer module under the same parent. Distinct
// from `(defn-)` private-name tests: this exercises private-submodule
// declaration via `mod-`, which has zero existing carry-forward coverage.
// REGRESSION-GUARD: spec/08 §8.2.3 promises private-submodule isolation;
// silently loosening it would compromise module encapsulation.
// (carry: legacy/ring2.rs::neg_private_submodule_not_importable_from_peer)
#[test]
fn mod_dash_private_submodule_not_importable_from_peer_neg() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(mod host)\n\
             (mod consumer)\n\
             (import [main.consumer [run]])\n\
             (defn main [] (run))",
        )
        .file("main/host.cl", "(mod- internal)\n(defn public-fn [] 1)")
        .file("main/host/internal.cl", "(defn private-leaf [] 42)")
        .file(
            "main/consumer.cl",
            "(import [main.host.internal [private-leaf]])\n\
             (defn run [] (private-leaf))",
        )
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "peer module MUST NOT import from a `(mod- internal)` private \
         submodule (spec §8.2.3); stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.7.3 — a `(defmacro- secret-mac ...)` private
// macro MUST NOT be importable from a peer module. Macro-visibility is
// covered indirectly by spec/08 §8.7.3 ("private name semantics") and
// spec/09 §9.2 (which lists `defmacro-` syntax); macro-visibility has
// zero pre-existing carry-forward, making this the only regression-guard
// for that boundary.
// REGRESSION-GUARD: post-Sprint-16 D5 P1-HIGH negative-coverage shape.
// Cross-ref: spec/09-macros.md §9.2.
// (carry: legacy/ring2.rs::neg_private_macro_not_importable)
#[test]
fn defmacro_dash_private_not_importable_neg() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(mod util)\n\
             (import [main.util [secret-mac]])\n\
             (defn main [] (secret-mac 1))",
        )
        .file(
            "main/util.cl",
            "(defmacro- secret-mac [x] x)\n(defn helper [] 42)",
        )
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "private (defmacro-) macro MUST NOT be importable (spec §8.7.3 + \
         spec/09 §9.2); stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
}

// =============================================================================
// Null-import resolution (§8.3.7) — free-standing
// =============================================================================
//
// Spec subject: §8.3.7 Null Import — a module that suppresses the implicit
// prelude glob via `(import [prelude []])` MUST resolve EVERY referenced name
// through explicit imports; any name it leaves unimported is `undefined
// variable`, not silently picked up from the prelude.
//
// Decoupled from real stdlib (was: imported `seq.lazy` via
// `use_workspace_stdlib_for_stdlib_conformance_only`). The original test only
// exercised whether `stdlib/seq/lazy.cl` happened to import its names — a
// /stdlib conformance concern, not a language-rule concern, and it broke when
// the real stdlib momentarily stopped compiling (FIXME 0312/0314 — the
// two-`Option` collision, since CLOSED in S78 Wave 6 via the
// `fn.option`/`fn.result`/`collections.pair` re-export of the canonical
// `primitives` ADTs).
// This free-standing version pins the LANGUAGE RULE directly with a tiny
// test-owned module graph: a null-importing leaf that DOES explicitly import
// the names it uses resolves cleanly; the negative companion below pins that a
// null-importing leaf that OMITS an import fails with `undefined variable`.
//
// The fixture is spec-clean (no `primitives` glob + separate Option footgun):
// it defines its own ADT in one module and explicitly imports the constructor
// into the null-importing leaf.

// spec: spec/08-modules.md §8.3.7 — Null Import: a module that suppresses
//       the prelude glob via `(import [prelude []])` resolves every referenced
//       name through explicit imports (positive path).
#[test]
fn null_import_module_resolves_all_names_via_explicit_imports() {
    // `lib/data.cl` defines a Box ADT. `lib/leaf.cl` null-imports the prelude
    // and EXPLICITLY imports `Box`/`unbox` plus the bare primitives it uses —
    // so every referenced name resolves. `main.cl` drives the leaf.
    let out = Cranelisp::new().file("lib.cl", "(mod data)\n(mod leaf)\n")
        .file(
            "lib/data.cl",
            "(deftype (Box a) (Boxed [:a v]))\n\
             (defn unbox [b] (match b [(Boxed v) v]))",
        )
        .file(
            "lib/leaf.cl",
            "(import [prelude []])\n\
             (import [primitives [add-i64]])\n\
             (import [lib.data [Box Boxed unbox]])\n\
             (defn wrapped [] (Boxed (add-i64 40 2)))\n\
             (defn value [] (unbox (wrapped)))",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(import [lib.leaf [value]])\n(defn main [] (primitives/pure (value)))",
        )
        .run("main.cl")
        .output();

    let combined = format!("{}\n{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("undefined variable"),
        "a null-importing module (`(import [prelude []])`) that EXPLICITLY \
         imports every name it references MUST resolve cleanly (spec §8.3.7); \
         got:\n{combined}"
    );
    out.assert_exit(42);
}

// spec: spec/08-modules.md §8.3.7 — Null Import (negative): a name a
//       null-importing module references but does NOT explicitly import is
//       `undefined variable` — the prelude glob is suppressed, so there is no
//       implicit fallback that would silently resolve it.
#[test]
fn null_import_module_neg_unimported_name_is_undefined() {
    // Same shape, but `lib/leaf.cl` references `Boxed`/`unbox` WITHOUT importing
    // `lib.data`. Under null-import there is no prelude fallback, so the
    // constructor reference MUST fail to resolve.
    let out = Cranelisp::new()
        .file("lib.cl", "(mod data)\n(mod leaf)\n")
        .file(
            "lib/data.cl",
            "(deftype (Box a) (Boxed [:a v]))\n\
             (defn unbox [b] (match b [(Boxed v) v]))",
        )
        .file(
            "lib/leaf.cl",
            "(import [prelude []])\n\
             (import [primitives [add-i64]])\n\
             (defn value [] (unbox (Boxed (add-i64 40 2))))",
        )
        .file(
            "main.cl",
            "(import [lib.leaf [value]])\n(defn main [] (value))",
        )
        .run("main.cl")
        .output();

    assert!(
        !out.status.success(),
        "a null-importing module that references a name it did NOT explicitly \
         import MUST fail (no prelude fallback, spec §8.3.7); exit={:?}\n{}\n{}",
        out.status.code(),
        out.stdout,
        out.stderr
    );
    let combined = format!("{}\n{}", out.stdout, out.stderr);
    assert!(
        combined.contains("undefined") || combined.contains("Boxed") || combined.contains("unbox"),
        "the diagnostic MUST name the unresolved symbol; got:\n{combined}"
    );
}

// =============================================================================
// §8.3 + §8.10.1 — Multi-import discipline + scheduler resumption
// (carry-forward: legacy/v4_pipeline.rs §E — Wave 6 batch 6)
// =============================================================================

// spec: spec/08-modules.md §8.3 — multiple separate import forms in one
// module, each importing from a different sibling module.
// (carry: legacy/v4_pipeline.rs::v4_multiple_imports)
#[test]
fn multiple_import_forms_in_one_module() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (import [alpha [get-alpha]])\n\
             (import [beta [get-beta]])\n\
             (defn main [] (primitives/pure (primitives/add-i64 (get-alpha) (get-beta))))",
        )
        .file("alpha.cl", "(defn get-alpha [] 50)")
        .file("beta.cl", "(defn get-beta [] 60)")
        .run("main.cl")
        .output()
        .assert_exit(110);
}

// spec: spec/08-modules.md §8.10.1 — a defn defined BEFORE an import
// must survive the suspension caused by the import blocking. The
// scheduler must save/restore the accumulator so that local defns
// declared above the import remain available after the dep loads.
// (carry: legacy/v4_pipeline.rs::v4_resumption_correctness)
// REGRESSION-GUARD: Step 5 lazy-discovery resumption invariant
// (design/int/int.md §6.2).
//
// Clean stderr shows the resumption compiled; exit 42 (10 + 32) shows the
// defn declared before the import is the one called after the dep loads.
#[test]
fn defn_before_import_resumes_correctly_after_dep_load() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (defn local-fn [] 10)\n\
             (import [util [remote-fn]])\n\
             (defn main [] (primitives/pure (primitives/add-i64 (local-fn) (remote-fn))))",
        )
        .file("util.cl", "(defn remote-fn [] 32)")
        .run("main.cl")
        .output();
    // Filter benign nice-worker warnings from stderr.
    let err: String = out
        .stderr
        .lines()
        .filter(|line| !line.starts_with("nice-worker:"))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        err.is_empty(),
        "compilation should succeed cleanly; stderr: {}",
        err
    );
    out.assert_exit(42);
}

// =============================================================================
// S78 §1 — Entry module is ordinary; `"user"` is only the default CLI name.
// design/int/int.md §6.5 (entry-module concept, name-agnostic).
//
// The entry module is the `main`-bearing module the session is asked to
// compile + run. Under `--run <file>` it is named after the file (`main.rs`
// `resolve_target_from` → file stem), NOT a literal `"user"`. Most programs
// have NO `user` module at all. These are GREEN behaviour-preservation guards
// that the §1 de-special-casing must keep passing (the `--run` entry
// registration is already name-agnostic — `main.rs:172`).
// =============================================================================

// spec: design/int/int.md §6.5 — a `--run` program whose entry
//   file is named non-`user` compiles and runs. The entry module is `sudoku`
//   (the file stem), an ordinary module; there is no `user` module anywhere.
#[test]
fn entry_module_named_non_user_runs() {
    Cranelisp::new()
        .file(
            "sudoku.cl",
            "(import [primitives [pure]])\n(defn main [] (primitives/pure 7))",
        )
        .run("sudoku.cl")
        .output()
        .assert_exit(7);
}

// spec: design/int/int.md §6.5 — a program with NO `user` module
//   anywhere works end-to-end: the entry (named `myapp`) imports a sibling
//   (`board`), and neither file is `user.cl`. Exercises cross-module call +
//   import-gap drive against a non-`user` entry.
#[test]
fn program_with_no_user_module_runs_end_to_end() {
    Cranelisp::new()
        .file(
            "myapp.cl",
            "(import [primitives [pure]])\n(import [board [cell]])\n(defn main [] (primitives/pure (cell)))",
        )
        .file("board.cl", "(defn cell [] 42)")
        .run("myapp.cl")
        .output()
        .assert_exit(42);
}

// spec: design/int/int.md §6.5 — regression: the CLI default
//   entry name (`user`, when no target is given) still works. `--run user.cl`
//   names the entry `user` and runs it.
#[test]
fn entry_module_default_user_name_still_runs() {
    Cranelisp::new()
        .user("(import [primitives [pure]])\n(defn main [] (primitives/pure 5))")
        .run("user.cl")
        .output()
        .assert_exit(5);
}

// =============================================================================
// §8.6.4 / §8.6.5 — module candidates: terminal-source dedup
//                   vs distinct-terminal use-site ambiguity
// =============================================================================
//
// These two tests pin the §8.6.4 terminal-source comparison ruling
// (/arch, 2026-06-13). §8.6.4 says same-source duplicates "the same name
// arriving through two re-export paths from the same original definition"
// are NOT ambiguous — the comparison is by TERMINAL source, not immediate
// source. §8.6.5 keeps globs as PEERS of specific imports: candidates have no
// precedence tier. `glob_and_reexport_of_same_terminal_dedup` rejects duplicate
// exposure of one terminal; `distinct_terminal_overlap_collides` proves that
// genuinely distinct terminals both survive until the typed use site.

// spec: spec/08-modules.md §8.6.4 — terminal-source dedup. A glob import of
// `prim` (immediate source `prim`) co-exists with a specific import of `Foo`
// from `reexp` (immediate source `reexp`) when `reexp` RE-EXPORTS `prim/Foo`:
// both bare `Foo` entries chain-follow to the SAME terminal `(prim, Foo)`, so
// they dedup silently rather than duplicating the candidate. MUST compile clean — no
// `Ambiguous`. (Comparing only the immediate sources `prim` vs `reexp` would
// wrongly read two sources and report a false collision.)
#[test]
fn glob_and_reexport_of_same_terminal_dedup() {
    // `prim` is the terminal home of `Foo`. `reexp` imports + re-exports it.
    // `main` brings `Foo` BOTH ways (glob of `prim` + specific from `reexp`),
    // then constructs and destructures it — exercising the deduped binding.
    let out = Cranelisp::new()
        .file(
            "prim.cl",
            "(import [primitives [Int]])\n\
             (deftype Foo [:Int n])",
        )
        .file(
            "reexp.cl",
            "(import [prim [Foo]])\n\
             (export [prim [Foo]])",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (import [prim [*]])\n\
             (import [reexp [Foo]])\n\
             (defn main [] (primitives/pure (match (Foo 42) [(Foo n) n])))",
        )
        .run("main.cl")
        .output();

    let combined = format!("{}\n{}", out.stdout, out.stderr);
    assert!(
        !combined.to_lowercase().contains("ambiguous")
            && !combined.to_lowercase().contains("no matching")
            && !combined.contains("undefined variable"),
        "a glob import + a re-export of one of its names share the SAME \
         terminal source `(prim, Foo)` and MUST dedup silently — NOT collide \
         as `Ambiguous`, disappear, or become a zero-survivor use (spec §8.6.4 \
         terminal-source comparison); got:\n{combined}"
    );
    out.assert_exit(42);
}

// spec: spec/08-modules.md §8.6.5 — distinct-terminal collision. Two modules
// `a` and `b` each define their OWN, DIFFERENT `Bar`. Importing both bare and
// passing the unconstrained first-class constructor spelling MUST produce a
// use-site ambiguity naming both qualified alternatives. This is the footgun
// protection §8.6.5 preserves — globs are PEERS of specific imports, so
// distinct terminals remain peers regardless of import shape; terminal-source
// dedup (§8.6.4) MUST NOT silently merge or pick one winner.
#[test]
fn distinct_terminal_overlap_collides() {
    // `a/Bar` and `b/Bar` are genuinely-different definitions (distinct
    // terminals). `discard` gives the one bare constructor use no selecting
    // type information, keeping this a single-site diagnostic discriminator.
    let out = Cranelisp::new()
        .file(
            "a.cl",
            "(import [primitives [Int]])\n\
             (deftype Bar [:Int x])",
        )
        .file(
            "b.cl",
            "(import [primitives [Int]])\n\
             (deftype Bar [:Int y])",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (import [a [Bar]])\n\
             (import [b [Bar]])\n\
             (defn discard [f] 0)\n\
             (defn main [] (primitives/pure (discard Bar)))",
        )
        .run("main.cl")
        .output();

    assert!(
        !out.status.success(),
        "two DISTINCT terminal `Bar` definitions imported under the same bare \
         name MUST remain peers and make an unconstrained use ambiguous (spec \
         §8.6.5; no silent winner); compilation MUST fail. stdout:\n{}\nstderr:\n{}",
        out.stdout,
        out.stderr
    );
    let combined = format!("{}\n{}", out.stdout, out.stderr);
    assert!(
        combined.to_lowercase().contains("ambiguous"),
        "the ambiguity diagnostic MUST identify the conflict as ambiguous; \
         got:\n{combined}"
    );
    // Negative-coverage: the diagnostic MUST name BOTH qualified alternatives
    // so the user can disambiguate (`a/Bar` and `b/Bar`).
    assert!(
        combined.contains("a/Bar") && combined.contains("b/Bar"),
        "the ambiguity diagnostic MUST name BOTH qualified alternatives \
         (`a/Bar` and `b/Bar`) so the user can disambiguate (spec §8.6.5); \
         got:\n{combined}"
    );
    assert!(
        !combined.contains("undefined variable")
            && !combined.to_lowercase().contains("no matching"),
        "two compatible terminal candidates are an ambiguity, not unknown-name \
         or zero-survivor failure; got:\n{combined}"
    );
    assert_eq!(
        combined.matches("a/Bar").count(),
        1,
        "the ambiguity diagnostic MUST deduplicate canonical alternative `a/Bar`; \
         got:\n{combined}"
    );
    assert_eq!(
        combined.matches("b/Bar").count(),
        1,
        "the ambiguity diagnostic MUST deduplicate canonical alternative `b/Bar`; \
         got:\n{combined}"
    );

    // Qualification is the positive twin: both terminal identities remain
    // directly usable even while their shared bare spelling is contested.
    Cranelisp::new()
        .file(
            "a.cl",
            "(import [primitives [Int]])\n\
             (deftype Bar [:Int x])",
        )
        .file(
            "b.cl",
            "(import [primitives [Int]])\n\
             (deftype Bar [:Int y])",
        )
        .file(
            "qualified.cl",
            "(import [primitives [pure add-i64]])\n\
             (import [a [Bar]])\n\
             (import [b [Bar]])\n\
             (defn main []\n\
               (primitives/pure (add-i64\n\
                 (match (a/Bar 3) [(a/Bar x) x])\n\
                 (match (b/Bar 4) [(b/Bar y) y]))))",
        )
        .run("qualified.cl")
        .output()
        .assert_exit(7);
}

// =============================================================================
// §8.9.1 / §3.1 — primitive bare-name import battery (FIXME 0216)
// =============================================================================
//
// §8.9.1 + §3.1: primitive names (types `Int`/`Bool`/`Float`/`String` AND
// functions `add-i64` etc.) live in `primitives` in QUALIFIED form only. Bare
// references require prelude re-export or an explicit import; FQ references
// (`primitives/Int`, `primitives/add-i64`) always work regardless of imports.
//
// Expected GREEN (the S78 architectural cascade landed — `Type::from_name`
// bridge removed, primitives registered uniformly). This is new coverage
// guarding the rule, not failing-first. `PreludeVariant::None` = NO prelude,
// NO implicit primitives import.

// Pipe `lines` to a bare REPL (no prelude, no primitives import) and capture.
fn repl_no_prelude(lines: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::None)
        .stdin(lines)
        .output()
}

// spec: spec/08-modules.md §8.9.1 — bare `:Int` with no primitives import and
// no prelude MUST be a compile-time "unknown type" error: the primitive type
// `Int` lives in `primitives` in QUALIFIED form only, so the bare name is
// unreachable without a re-export or explicit import. This guards the §8.9.1
// REACHABILITY rule (the type IS real but out of scope) — distinct from
// `annotation_unknown_type_is_error`, which guards a name that is no type at
// all. Asserts the SPEC-CORRECT `unknown type` signal (FIXME 0329: the prior
// `|| contains("error")` fallback matched a swallowed parse error before the
// annotation-pairing fix landed; now the `Expr::Annotate` node exists at top
// level and typecheck's reachability check fires the precise diagnostic).
#[test]
fn bare_primitive_type_int_neg_unknown_type_without_import() {
    let out = repl_no_prelude(":Int 42\n");
    let s = out.stdout.to_lowercase();
    assert!(
        s.contains("unknown type `int`"),
        "bare `:Int` with no primitives import / no prelude MUST be an \
         `unknown type` compile-time error naming `Int` (spec §8.9.1 \
         reachability); got:\n{}",
        out.stdout
    );
    // Negative: the bare-name path MUST NOT resolve `Int` and display a value.
    assert!(
        !out.stdout.contains(":primitives/Int 42"),
        "bare `:Int` (no import) MUST NOT resolve the primitive type and \
         display `:primitives/Int 42` — that would violate §8.9.1 \
         reachability; got:\n{}",
        out.stdout
    );
}

// spec: spec/08-modules.md §8.9.1 — same reachability rule for `:Bool`,
// `:Float`, `:String`: each bare primitive type name with no import is an
// unknown-type error naming that type.
#[test]
fn bare_primitive_types_bool_float_string_neg_unknown_without_import() {
    for (annot, lit, tyname) in [
        (":Bool", "true", "bool"),
        (":Float", "1.0", "float"),
        (":String", "\"hi\"", "string"),
    ] {
        let line = format!("{annot} {lit}\n");
        let out = repl_no_prelude(&line);
        let s = out.stdout.to_lowercase();
        let needle = format!("unknown type `{tyname}`");
        assert!(
            s.contains(&needle),
            "bare `{annot}` with no primitives import / no prelude MUST be an \
             `unknown type` compile-time error naming `{tyname}` (spec §8.9.1 \
             reachability); got:\n{}",
            out.stdout
        );
    }
}

// spec: spec/08-modules.md §8.9.1 — the fully-qualified `:primitives/Int`
// annotation MUST work with NO import / no prelude. FQ reachability is the
// §8.11.4 "primitives remain available" guarantee.
#[test]
fn fq_primitive_type_int_works_without_import() {
    repl_no_prelude(":primitives/Int 42\n").assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/08-modules.md §8.9.1 — negative-coverage on the FQ path: it MUST
// NOT trip the unknown-type error that the BARE form does. FQ is the
// always-available escape hatch.
#[test]
fn fq_primitive_type_int_neg_no_unknown_type_error() {
    let out = repl_no_prelude(":primitives/Int 42\n");
    assert!(
        !out.stdout.to_lowercase().contains("unknown type"),
        "`:primitives/Int` (FQ) MUST NOT produce an `unknown type` error — \
         FQ references are always available regardless of imports \
         (spec §8.9.1 / §8.11.4); got:\n{}",
        out.stdout
    );
}

// spec: spec/08-modules.md §8.9.1 — primitive FUNCTION side: bare `add-i64`
// with no import / no prelude MUST be an "unknown name" compile-time error
// (the bare-name rule applies to functions as well as types).
#[test]
fn bare_primitive_fn_add_i64_neg_unknown_name_without_import() {
    let out = repl_no_prelude("(add-i64 1 2)\n");
    let s = out.stdout.to_lowercase();
    assert!(
        s.contains("unknown")
            || s.contains("undefined")
            || s.contains("not in scope")
            || s.contains("error"),
        "bare `add-i64` with no primitives import / no prelude MUST be an \
         `unknown name` compile-time error (spec §8.9.1); got:\n{}",
        out.stdout
    );
}

// spec: spec/08-modules.md §8.9.1 — primitive FUNCTION FQ path:
// `primitives/add-i64` MUST work with no import / no prelude.
#[test]
fn fq_primitive_fn_add_i64_works_without_import() {
    repl_no_prelude("(primitives/add-i64 1 2)\n").assert_stdout_contains(":primitives/Int 3");
}

// =============================================================================
// §2.3.8 / §1.4.5 — `:Type` annotation binds the following form in EVERY
// position (FIXME 0329 — the annotation-pairing fix)
// =============================================================================
//
// spec: spec/02-grammar.md §2.3.8 — `annotate_expr = annotation expr`. The
// `:Type` token is a reader-level prefix binding the immediately-following
// form into one `Expr::Annotate`, in every expression position (top-level,
// parenthesized, argument, …). It is never a standalone atom. spec/01-lexical.md
// §1.4.5 carries the lexical-level statement (colon-prefix is an annotation
// introducer, not a `var_ref`). Before the S81 frontend `build_forms` +
// int cluster-grouping fix, the top-level / list-head positions never built
// the `Expr::Annotate` node (a leading `:Type` parsed as a bare `Var`); these
// tests lock the ratified semantics.
//
// `Int` / `Float` are reachable via an explicit `(import [primitives […]])`
// (the bare names are QUALIFIED-only per §8.9.1); `Foo` is left unreachable.

// Pipe `lines` to a bare REPL after importing the primitive types so `Int` /
// `Float` resolve as bare names. `Foo` is NOT imported (stays unknown).
fn repl_with_prim_types(lines: &str) -> helpers::e2e::CrOutput {
    let stdin = format!("(import [primitives [Int Float Bool String]])\n{lines}");
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::None)
        .stdin(&stdin)
        .output()
}

// spec: spec/02-grammar.md §2.3.8 — a top-level `:Int 42` is an `annotate_expr`
// binding the following form (`42`); its inferred type unifies with `Int` and
// the REPL displays the annotated value `:primitives/Int 42`. (Also §1.4.5 —
// the leading `:Int` is the annotation introducer, not a `var_ref`.)
#[test]
fn annotation_binds_top_level_following_form() {
    repl_with_prim_types(":Int 42\n").assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/02-grammar.md §2.3.8 — the inner form's inferred type MUST unify
// with the annotation. `:Float 42` annotates the Int literal `42` with `Float`,
// so the expected Float conflicts with the inferred Int.
// spec: repl/spec/05-error-presentation.md §5.3 — expected annotation, actual inferred type.
#[test]
fn annotation_type_mismatch_is_unify_error() {
    let out = repl_with_prim_types(":Float 42\n");
    out.assert_stdout_contains("type mismatch: expected primitives/Float, got primitives/Int");
}

// spec: spec/02-grammar.md §2.3.8 — the annotation type MUST resolve. `:Foo 42`
// names no type `Foo` (left unimported / undefined), so it is an unknown-type
// error — NOT a silently-ignored leading symbol (the pre-fix behaviour).
#[test]
fn annotation_unknown_type_is_error() {
    // `Foo` is deliberately unreachable: no import, no prelude.
    let out = repl_no_prelude(":Foo 42\n");
    out.assert_stdout_contains("unknown type `Foo`");
}

// spec: spec/02-grammar.md §2.3.8 — `(:Int 42)` is NOT a special form: the
// reader binds `:Int` to the single following element `42`, yielding a
// one-element list whose sole element is `(annotate Int 42)`; the list is then
// the ordinary application of that one (Int-typed) element. Applying an Int as
// a function fails — the callee is expected to be a function but is `Int`,
// reported as `expected Int, got (Fn …)`. (Also §1.4.5 — a leading `:Type`
// inside parens annotates only the next element, it is not the application
// callee.)
#[test]
fn annotation_in_paren_is_application_of_annotated_element() {
    let out = repl_with_prim_types("(:Int 42)\n");
    // The annotated element has type Int but is applied as a function.
    out.assert_stdout_contains_all(&["type mismatch", "expected primitives/Int, got (Fn"]);
}

// spec: spec/02-grammar.md §2.3.8 — the annotation's unification check is
// performed during typechecking, BEFORE any application semantics of the
// enclosing form. For `(:Float 42)` the inner `:Float 42` annotation fails to
// unify (expected Float, inferred Int) and that error is reported FIRST — the not-a-function
// error of `annotation_in_paren_is_application_of_annotated_element` is NOT
// reached.
// spec: repl/spec/05-error-presentation.md §5.3 — expected annotation, actual inferred type.
#[test]
fn annotation_in_paren_unify_precedes_not_a_function() {
    let out = repl_with_prim_types("(:Float 42)\n");
    // The unify mismatch (Int vs Float) is reported …
    let out =
        out.assert_stdout_contains("type mismatch: expected primitives/Float, got primitives/Int");
    // … and the not-a-function `(Fn …)` mismatch is NOT the reported error.
    out.assert_stdout_does_not_contain("got (Fn");
}

// =============================================================================
// §8.2.5 Module Declaration — bare `(mod name)` NESTED-only resolution
//
// Regression guard for FIXME 0337 (S81 surfaced; S82 ruled nested-only via
// FIXME 0345). A bare `(mod child)` (no inline body) in an entry file MUST
// resolve the NESTED child path `{stem}/{name}.cl` — for `main.cl` declaring
// `(mod child)` that is `main/child.cl` (loaded module `main.child`). It MUST
// NOT fall back to a SIBLING `child.cl` in the same directory (that file, if
// present, is the independent peer module `child`, reachable only via
// `import`). The implementation already follows §8.2.5; these guards pin it.
//
// Earlier shape (S81): these guards encoded the OLD *sibling* expectation,
// which the §8.2.5 nested-only ruling (FIXME 0345) made wrong. Rewritten S82
// to the nested expectation — they PASS against the (correct) implementation.
//
// Owning skill: /int (module resolution); the behaviour is normative per
// §8.2.5 and these guards lock it against regression.
// =============================================================================

// spec: spec/08-modules.md §8.2.5 — bare `(mod child)` resolves the NESTED
//   child file `{stem}/{name}.cl` (here `main/child.cl`, module `main.child`).
#[test]
fn bare_mod_decl_resolves_nested_child_for_entry_main() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(mod child)\n(defn main [] (primitives/pure (main.child/answer)))",
        )
        .file("main/child.cl", "(defn answer [] 42)")
        .run("main.cl")
        .output()
        // CORRECT (§8.2.5): the nested child fn resolves and main exits 42.
        .assert_exit(42);
}

// spec: spec/08-modules.md §8.2.5 — negative companion: a bare `(mod child)`
//   MUST NOT auto-resolve a SIBLING `child.cl`. Only the nested
//   `{stem}/child.cl` is sought; a sibling peer is reachable only via
//   `import`, never `mod`. With no nested `main/child.cl` present, the build
//   MUST fail (the resolver does not silently fall back to the sibling).
#[test]
fn bare_mod_decl_neg_does_not_resolve_sibling_file() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(mod child)\n(defn main [] (primitives/pure (main.child/answer)))",
        )
        // A SIBLING child.cl exists, but no NESTED main/child.cl. Per §8.2.5
        // the bare `(mod child)` seeks ONLY main/child.cl and must NOT fall
        // back to this sibling.
        .file("child.cl", "(defn answer [] 42)")
        .run("main.cl")
        .output();
    // CORRECT (§8.2.5): the sibling is NOT considered, so resolution of the
    // nested `main.child` fails — main must NOT exit 42 (which would mean the
    // sibling was wrongly resolved). Assert the failure surfaces the
    // nested-module lookup, not a successful sibling fallback.
    assert_ne!(
        out.status.code(),
        Some(42),
        "bare `(mod child)` MUST NOT fall back to a SIBLING `child.cl` \
         (§8.2.5 nested-only); exit 42 would mean the sibling was wrongly \
         resolved.\nstdout={}\nstderr={}",
        out.stdout,
        out.stderr
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("main.child"),
        "the failure MUST name the NESTED module `main.child` (the only path \
         §8.2.5 seeks), confirming no sibling fallback was attempted.\n\
         stdout={}\nstderr={}",
        out.stdout,
        out.stderr
    );
}

// =============================================================================
// §8.3.8 Super Import — child submodule resolves parent symbols
//
// Repro for FIXME 0342 (S81 close), passing since its fix. A plain (non-cyclic)
// `(import [super [name]])` from a `(mod test ...)` submodule MUST resolve the
// parent module's symbols (both fns and type constructors). It errored
// `'name' not found in module '<parent>'` — the submodule typechecked before
// the parent's definitions were visible to it (an ordering issue).
//
// This is DISTINCT from the §8.3.8 mutual-import deadlock limitation — there
// is no cycle here (parent does not import from the child).
//
// The visible error was a typecheck "not found"; the root cause was suspected
// in int's load ordering.
// =============================================================================

// spec: spec/08-modules.md §8.3.8 — non-cyclic child→parent `super` import of
//   a parent fn MUST resolve (FIXME 0342).
#[test]
fn super_import_resolves_parent_fn() {
    Cranelisp::new()
        .file(
            "superp.cl",
            "(defn helper [x] x)\n\
             (mod test\n  \
               (import [super [helper]])\n  \
               (import [primitives [eq-i64]])\n  \
               (defn test-h [] (eq-i64 (helper 5) 5)))",
        )
        .file(
            "entry.cl",
            "(import [primitives [pure]])\n\
             (import [superp [helper]])\n\
             (defn main [] (primitives/pure (helper 7)))",
        )
        .run("entry.cl")
        .output()
        // CORRECT: the submodule sees the parent's `helper`, the project
        // compiles, and main exits 7. Before the fix this failed with
        // `'helper' not found in module 'superp'`.
        .assert_exit(7);
}

// spec: spec/08-modules.md §8.3.8 — non-cyclic child→parent `super` import of
//   a parent TYPE constructor MUST resolve (FIXME 0342).
//
// Fixture corrected (S82): the original repro used a postfix annotation
// `[b :superp/Box]` which is INVALID — `:Type` is a reader-macro-like
// annotation that binds the IMMEDIATELY-FOLLOWING form (the prefix form
// `[:superp/Box b]`), never the preceding binder (per
// `memory/annotation-reader-macro-binds-following-form.md`). It also used a
// `box-v` accessor; the spec (§5 — auto-generated accessor = the FIELD name)
// has no `box-v`, and at S82 the field-name accessor (`v`) did not resolve as
// a free callable (a separate typecheck issue).
//
// This guard's SUBJECT is the `super` import of a parent type constructor, NOT
// accessor/annotation mechanics. It therefore extracts the field via `match`
// destructuring (the spec-blessed pattern, see examples/10-adts.cl) and drops
// the (broken) self-qualified annotation. With the fixture corrected the
// behaviour-under-test resolves and main exits 9.
#[test]
fn super_import_resolves_parent_type_constructor() {
    Cranelisp::new()
        .file(
            "superp.cl",
            "(deftype Box [:primitives/Int v])\n\
             (defn unbox [b] (match b [(Box x) x]))\n\
             (mod test\n  \
               (import [super [Box]])\n  \
               (defn make [] (Box 3)))",
        )
        .file(
            "entry.cl",
            "(import [primitives [pure]])\n\
             (import [superp [Box unbox]])\n\
             (defn main [] (primitives/pure (unbox (Box 9))))",
        )
        .run("entry.cl")
        .output()
        // CORRECT: the submodule sees the parent's `Box` constructor (via the
        // `super` import) and the project compiles; main exits 9.
        .assert_exit(9);
}

// =============================================================================
// §8.5 Qualified Names — self-qualified type reference (FIXME 0351)
// =============================================================================

// spec: spec/08-modules.md §8.5 — a module MUST be able to reference its own
// types by their fully-qualified (module-qualified) name.
// Defect repro (FIXME 0351, /typecheck, S83), passing since its fix.
// Inside `t.cl` (compiled as module `t`), the type `Box` is defined locally;
// annotating a parameter with the self-qualified name `:t/Box` MUST resolve
// to that local type. Before the fix it errored:
//   `unknown type `t/Box` (from module ``)`.
// Single-file, no super-import — this is the (a) repro of 0351, isolating the
// self-qualified resolution defect from the 0342 super-import guard.
//
// The behaviour-under-test is the self-qualified `:t/Box` annotation on `unbox`
// (module `t` referencing its OWN type by qualified name). Post-S80 `main` MUST
// return `IO _`, so the body is wrapped in `pure` (importing `[primitives [pure]]`),
// mirroring the corrected sibling `super_import_resolves_parent_type_constructor`.
// The wrap is the `main` envelope only; the self-qualified resolution is unchanged.
#[test]
fn self_qualified_type_reference_resolves_to_local_type() {
    Cranelisp::new()
        .file(
            "t.cl",
            "(import [primitives [pure]])\n\
             (deftype Box [:primitives/Int v])\n\
             (defn unbox [:t/Box b] (match b [(Box x) x]))\n\
             (defn main [] (primitives/pure (unbox (Box 9))))",
        )
        .run("t.cl")
        .output()
        // CORRECT: `:t/Box` resolves to the locally-defined `Box`; main exits 9.
        .assert_exit(9);
}

// =============================================================================
// §8.2 Submodules — `(mod test)` inside a TRAIT-DEFINING module
//
// Regression guards for S86 D3 and D4, the self-test-rollout blockers: isolated,
// stdlib-free, single-tree repros of the `(mod test …)`-inside-a-trait-module
// path that `/stdlib` could not roll out. Both pass. Same family as the 0342
// super-import guards above and the impl-body-scope D1.
// =============================================================================

// spec: spec/08-modules.md §8.2 — a `(mod name)` child submodule MUST load
//   WITHOUT re-processing (re-defining) the parent module's top-level forms.
//
// D3 (S86): a trait-defining module that declared a `(mod test)` child errored
// "trait <T> already defined": adding any child submodule, even a trivial one
// that imports nothing from the parent, processed the parent's `(deftrait …)`
// twice. The `(mod test)` child was the entire trigger. It blocked rolling
// self-tests into the trait-defining foundation modules (compare.eq, num.num).
//
// Minimal, stdlib-free: `eqmod.cl` defines a one-method trait + one impl and
// declares `(mod test)`; `eqmod/test.cl` is a trivial test fn that touches
// NOTHING in the parent. `entry.cl` imports the trait so the project compiles.
#[test]
fn mod_test_child_in_trait_module_does_not_redefine_parent_trait() {
    Cranelisp::new()
        .file(
            "eqmod.cl",
            "(import [primitives [eq-i64 Bool Int]])\n\
             (deftrait Eq (= [a b] Bool))\n\
             (impl Eq Int (defn = [a b] (eq-i64 a b)))\n\
             (mod test)",
        )
        .file(
            "eqmod/test.cl",
            "(defn test-trivial [] :primitives/Bool true)",
        )
        .file(
            "entry.cl",
            "(import [primitives [pure]])\n\
             (import [eqmod [Eq =]])\n\
             (defn main [] (primitives/pure 0))",
        )
        .run("entry.cl")
        .output()
        // CORRECT: the child submodule loads without re-processing the parent's
        // `(deftrait Eq …)`; the project compiles and main exits 0. D3 failed
        // with `type error … trait Eq already defined` (the parent's deftrait
        // span), exit 1.
        .assert_exit(0);
}

// spec: spec/08-modules.md §8.3.8 — a `(mod test)` child submodule that imports
//   the parent's TRAIT via `super` MUST resolve that trait as a usable
//   constraint inside the child's scope.
//
// D4 (S86) failed to resolve the super-imported trait as a parameter bound.
// The child must use the parent's Eq, whose Int impl satisfies its call.
#[test]
fn mod_test_child_super_imported_parent_trait_resolves_as_constraint() {
    Cranelisp::new()
        // `Int` implements `Eq` because `(use-it 1)` binds `use-it`'s declared
        // bound at `Int` (spec/03-types.md §3.9.2).
        .file(
            "eqmod.cl",
            "(import [primitives [Bool Int]])\n\
             (deftrait Eq (= [a b] Bool))\n\
             (impl Eq Int (defn = [a b] true))\n\
             (mod test)",
        )
        .file(
            "eqmod/test.cl",
            "(import [super [Eq]])\n\
             (import [primitives [Bool]])\n\
             (defn use-it [:Eq a] :Bool true)\n\
             (defn test-x [] :Bool (use-it 1))",
        )
        .file(
            "entry.cl",
            "(import [primitives [pure]])\n\
             (import [eqmod [Eq]])\n\
             (defn main [] (primitives/pure 0))",
        )
        .run("entry.cl")
        .output()
        // CORRECT: the super-imported `Eq` resolves as a constraint inside the
        // child; the project compiles and main exits 0. D4 failed with
        // `type error … unknown type `Eq` (from module ``)` at the child's
        // `use-it` defn, exit 1.
        .assert_exit(0);
}

// =============================================================================
// §8.8.1 Implicit prelude — re-export-only / prelude-provided `defn` body
//        dropped from the consuming program's codegen batch — DEFECT DEF-1 (S86)
// =============================================================================
//
// DEF-1 (fixed) — a plain `defn` that the consuming program reached ONLY through
// the implicit-prelude glob (a bare call, no explicit import) typechecked but
// its BODY never entered the user program's codegen batch. The call resolved at
// typecheck (the prelude-resolution fallback per §8.8.1 surfaced the name into
// bare scope), then codegen failed `undefined function: <name>`.
//
// ISOLATION (this session, /qa S86 step 1.5a):
//   - The bare prelude-provided call FAILED; an EXPLICIT `(import [prelude [name]])`
//     of the SAME name WORKED (the control test below, exit 3). So the trigger
//     was the implicit-glob / re-export path, NOT the function itself.
//   - The body had to wrap a GOT-dispatched primitive (`vec-len`, `vec-push`,
//     `pure`) to surface the drop. A wrapper of an INLINE-emitted primitive
//     (`add-i64`) appeared to work because the inline materialised at the call
//     site — masking the same batch-derivation gap. `count` (wraps `vec-len`)
//     is the representative shape.
//   - The long-re-exported bare `pure` (io.monad) was an earlier instance.
//
// Owner at the time: /int. `derive_codegen_batch` emitted only
// `ModuleEntry::Def` entries; a name surfaced via the implicit-prelude fallback
// installed as `ModuleEntry::Import`/`Reexport`, which was codegen-skipped, and
// the prelude's provision did not cascade the body into the consuming module's
// batch. Localized at the batch-derivation seam.
//
// The cell asserts the CORRECT behaviour (a prelude-provided function is
// callable bare; the program runs to exit 3). It was RED
// (`codegen error … undefined function: count`, exit 1) until the body entered
// the batch, and passes since.

const PRELUDE_WITH_COUNT: &str = "\
(export [primitives [*]])
(defn count [v] (vec-len v))
";

// spec: spec/08-modules.md §8.8.1 — a function provided ONLY through the implicit
// prelude (bare call, no explicit import) MUST be callable; its body MUST enter
// the consuming program's codegen batch. DEF-1: today codegen-fails
// `undefined function: count` (exit 1) — the bare-call/re-export path drops the body.
#[test]
fn def1_prelude_provided_defn_called_bare_enters_codegen_batch() {
    // `count` wraps the GOT-dispatched primitive `vec-len`; main calls `count`
    // BARE (relies on the implicit-prelude fallback, no explicit import).
    // Vec of 3 ⇒ exit 3 when GREEN.
    Cranelisp::new()
        .prelude(PRELUDE_WITH_COUNT)
        .user("(defn main [] (primitives/pure (count [10 20 30])))")
        .run("user.cl")
        .output()
        .assert_exit(3);
}

// spec: spec/08-modules.md §8.8.1 — CONTROL: the SAME prelude-provided function
// reached via an EXPLICIT `(import [prelude [count]])` already works (exit 3).
// This pins that the implicit-glob/re-export path — not the function — is the
// DEF-1 trigger. GREEN today; a behaviour-preservation guard.
#[test]
fn def1_prelude_provided_defn_explicit_import_works_control() {
    Cranelisp::new()
        .prelude(PRELUDE_WITH_COUNT)
        // Explicit import of `count`; `pure` comes via the implicit prelude glob.
        .user(
            "(import [prelude [count]])\n\
             (import [primitives [pure]])\n\
             (defn main [] (primitives/pure (count [10 20 30])))",
        )
        .run("user.cl")
        .output()
        .assert_exit(3);
}

// =============================================================================
// §1D — D0030 mutual-import: cycle-error, NOT a hang (S93 race gate)
//
// Design of record: design/int/signature-body-prepass.md §4 — the ratified
// user ruling (S93 Phase-3, coarse reading / FIXME 0448 closed) is that MUTUAL
// IMPORTS ARE A COMPILE-TIME CYCLE-ERROR — they are NOT compiled. The module-
// atomic signature/body pre-pass barrier converts the D0030 deadlock (a HANG)
// into a deterministic cycle-detected error at the import site (a strict
// improvement: a hang is the worst failure mode).
//
// Posture: RED-first on HEAD via a BOUNDED TIMEOUT. HEAD deadlocks (FIXME 0426),
// so `try_output()` returns `CrError::Timeout` — the test fails its assertion
// but is bounded (it does NOT wedge `cargo nextest`; the harness kills the child
// at the bound). Post-fix (the barrier): a clean cycle diagnostic → GREEN.
// =============================================================================

// spec: design/int/signature-body-prepass.md §4 — two modules that each
// `(import …)` the other MUST terminate with a cycle-detected diagnostic at the
// import site within a bounded time, NOT hang and NOT panic.
#[test]
fn mutual_import_pair_diagnoses_cycle_not_hang() {
    // a.cl imports b; b.cl imports a — a 2-cycle in the static import closure.
    let result = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file(
            "a.cl",
            "(import [b [bb]])\n\
             (defn aa [] 1)\n\
             (defn main [] (add-i64 (aa) (bb)))\n",
        )
        .file("b.cl", "(import [a [aa]])\n(defn bb [] 2)\n")
        // Bounded so a HEAD deadlock surfaces as a Timeout error rather than
        // wedging the suite. Post-fix the cycle diagnostic is near-instant.
        .timeout(Duration::from_secs(8))
        .run("a.cl")
        .try_output();

    let out = match result {
        Ok(o) => o,
        Err(e) => panic!(
            "mutual import MUST terminate with a cycle diagnostic, not hang — \
             the process did not exit within the bound ({e}). This is the HEAD \
             D0030 deadlock (FIXME 0426); the signature/body pre-pass barrier \
             (signature-body-prepass.md §4) flips this GREEN."
        ),
    };
    let combined = format!("{}{}", out.stdout, out.stderr).to_lowercase();
    // POST-FIX target (signature-body-prepass.md §4): the module-atomic barrier's
    // `dependency_closure` finds a 2-cycle with no topological order and emits a
    // clean CYCLE-detected diagnostic at the import site. RED-first on HEAD: the
    // form-by-form resolver instead surfaces a confusing dependency error
    // (`'aa' not found in module 'a'`) — neither a clean cycle diagnostic nor (for
    // this specific-import shape) a deadlock. The bounded timeout above still
    // guards the deadlock shape from wedging the suite.
    assert!(
        combined.contains("cycle") || combined.contains("circular"),
        "mutual import MUST surface a CYCLE diagnostic (signature-body-prepass.md \
         §4). HEAD emits a confusing non-cycle error instead — RED-first, GREEN \
         when the pre-pass barrier lands. got: {combined}"
    );
    assert!(
        !combined.contains("panic"),
        "mutual import MUST be a clean cycle diagnostic, not a panic, got: {combined}"
    );
}

// =============================================================================
// FIXME 0434 sweep (this sprint) — import / `(mod)` target, qualified vs bare.
// verify-on-HEAD: a passing row is a standing [Tested+Neg] regression guard on
// the qualified module-target path; a failing row is a surfaced sibling defect
// handed to /frontend with this minimal repro.
// =============================================================================

// =============================================================================
// §8.11.2 — bare (current-module-relative) submodule re-export resolution
// (S96 Phase 6 user-proxy validation; PRE-EXISTING, unrelated to S96).
// =============================================================================
//
// Defect repro, passing since its fix. §8.11.2 step 1 mandates that when resolving
// a module name inside a module, the FIRST search step is "Submodule of current
// module -- already registered via (mod name) in the current module" (no file
// search required). A shell module that declares `(mod child)` and then
// re-exports a name from it by the BARE relative name —
//
//   (mod child)
//   (export [child [foo]])
//
// — therefore MUST resolve `child` to the current module's submodule. It
// failed:
//   module 'child' not found (re-exported by 'shell')
// because the export-resolution path (src/process_form/dependency.rs
// `handle_export` → `pipeline::resolve_module_file`) skipped §8.11.2 step 1 and
// resolved `child` only as a project-root / lib-dir ROOT module — which did not
// exist (the file is `shell/child.cl`, i.e. module `shell.child`).
//
// Isolation at the time (`tests/AGENTS.md §"Isolating Cross-Crate Failures"`):
//   - The SELF-CONTAINED fixture reproduced it (this test — no stdlib
//     dependency). The defect was NOT stdlib-specific; the `stdlib/core.cl`
//     `(export [syntax …])` / `(export [io …])` bare re-exports were merely the
//     surfacing instance.
//   - The FULLY-QUALIFIED form `(export [shell.child [foo]])` WORKED (exit 42) —
//     see `export_specific_reexport` above — pinning the axis to bare-relative
//     name resolution, NOT re-export semantics in general.
//   - The same skip affected bare-relative IMPORT
//     (`(import [child …])` ⇒ "module 'child' not found (imported by 'shell')").
//   - The bug reproduced in-project AND via a lib path.
//
// The error originated in `src/process_form/dependency.rs` (/int), which did
// not honour §8.11.2 step 1 (submodule-of-current-module) before falling
// through to project-root / lib-dir file resolution.
//
// spec: spec/08-modules.md §8.11.2 — Module Resolution Search Order (step 1,
//   submodule of current module).
#[test]
fn bare_relative_submodule_reexport_resolves() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (import [shell [foo]])\n\
             (defn main [] (primitives/pure (foo 41)))",
        )
        .file(
            "shell.cl",
            "(mod child)\n\
             (export [shell.child [foo]])",
        )
        .file(
            "shell/child.cl",
            "(import [primitives [add-i64]])\n\
             (defn foo [x] (add-i64 x 1))",
        )
        .run("main.cl")
        .output()
        // The full path re-exports the declared child through shell (§8.4).
        .assert_exit(42);
}

// =============================================================================
// Candidate-registration and use-site selection (§8.6.4–§8.6.5). A local
// definition and an imported declaration with distinct canonical identities
// both register. Textual order and prior use do not affect that candidate set;
// an equally compatible bare call is ambiguous and names both alternatives.
// Reduced stdlib-free: local module `util`, fn `measure`.
// =============================================================================

// spec: spec/08-modules.md §8.6.4 — condition 51; local definition refused before a use.
#[test]
fn import_used_then_shadowed_by_defn_is_rejected_error() {
    let out = Cranelisp::new().with_prelude(PreludeVariant::PrimitivesOnly)
        .file("util.cl", "(defn measure [v] (primitives/vec-len v))\n")
        .stdin("(import [util [measure]])\n(measure [1 2 3])\n818181\n(defn measure [v] :Int 99)\n919191\n(measure [1 2 3])\n").output();
    assert!(
        helpers::e2e::marked_repl_turn(&out)
            .to_lowercase()
            .contains("error"),
        "{}",
        combined(&out)
    );
    assert_eq!(
        out.stdout.matches(":primitives/Int 3").count(),
        2,
        "earlier import remains callable: {}",
        combined(&out)
    );
    assert!(!out.stdout.contains(":primitives/Int 99"));
}

// spec: spec/08-modules.md §8.6.4 — condition 51; local definition refused before a use.
#[test]
fn import_shadowed_by_defn_before_first_call_is_rejected_error() {
    let out = Cranelisp::new().with_prelude(PreludeVariant::PrimitivesOnly)
        .file("util.cl", "(defn measure [v] (primitives/vec-len v))\n")
        .stdin("(import [util [measure]])\n818181\n(defn measure [v] :Int 99)\n919191\n(measure [1 2 3])\n").output();
    assert!(
        helpers::e2e::marked_repl_turn(&out)
            .to_lowercase()
            .contains("error"),
        "{}",
        combined(&out)
    );
    assert_eq!(
        out.stdout.matches(":primitives/Int 3").count(),
        1,
        "earlier import remains callable: {}",
        combined(&out)
    );
    assert!(!out.stdout.contains(":primitives/Int 99"));
}

// =============================================================================
// §8.5.2 Dotted Names — constructor in value position
// =============================================================================

// spec: spec/08-modules.md §8.5.2 — dotted constructor access `Type.Ctor` is a
// first-class value reference: "Like dotted constructor/method access, the
// canonical accessor is a derived consequence of `Type` being in bare scope
// ... first-class — `Box.v` MAY be passed as an argument or bound to a
// variable." Whenever the parent type is in bare scope (here: same-module
// `deftype`), `Type.Ctor` MUST resolve — as a value, not only in call/pattern
// position. The bare constructor `Red` resolves in value position AND the
// language even DISPLAYS the value using the canonical dotted form
// (`:user/Color Color.Red`), yet writing that same `Color.Red` as input in
// value position failed `undefined variable`. By contrast the dotted FIELD
// accessor `Box.v` resolved as a value — so the dotted-member resolver
// enumerated field accessors but omitted constructors. Mode-independent
// (`--run` and REPL both failed); nullary and applied (`Opt.Some`) ctors alike.
//
// This test asserts the spec-correct behaviour (exit 7 via a bare-pattern
// match on a value bound through the dotted constructor ref). It was RED until
// the dotted value-position constructor path was fixed, and passes since.
// defect: class=enumeration-miss locus=crates/cranelisp-typecheck/src/checker.rs::resolve_dotted_field_accessor found=S108 owner=/dev
#[test]
fn dotted_constructor_in_value_position_resolves() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (deftype Color Red Green)\n\
             (defn main [] (primitives/pure (match (let [c Color.Red] c) [Red 7 Green 0])))",
        )
        .run("main.cl")
        .output()
        .assert_exit(7);
}

// =============================================================================
// Sprint 109 — §8.5.4 Auto-loading (AL rows) + 0571 FQ defect class (FQ rows) +
// dotted-`Type.Ctor` capability (DC rows) + 0570 `mod-` search twin (MV rows).
// [Historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md), Sprint 109.
// Fixtures are stdlib-free: own modules composed into the tmpdir via `.file()`,
// PreludeVariant::None (default) unless a row needs primitives named in-file.
// =============================================================================

/// Combined stdout+stderr of a capture — module/compile errors under `--run`
/// may land on either stream; error tests match the union (substring standard).
fn combined(out: &helpers::e2e::CrOutput) -> String {
    format!("{}\n{}", out.stdout, out.stderr)
}

/// The 0571 D1 signature (FQ-D3): a source-level fault that typecheck must
/// decide leaking to the backend surfaces as the doubly-wrapped
/// `codegen error … codegen failed for / … codegen error` shape. A conforming
/// resolution-layer diagnostic NEVER produces this. Shared across AL/FQ rows.
fn assert_no_doubly_wrapped_codegen_leak(text: &str) {
    let leak =
        text.contains("codegen failed for /") || (text.matches("codegen error").count() >= 2);
    assert!(
        !leak,
        "output leaks a doubly-wrapped codegen-layer error (FQ-D3 §8.5.4 edge 3 \
         — a resolution-layer fault MUST NOT surface as a codegen leak):\n{text}"
    );
}

// --- AL-1 / A1 — call position auto-loads, all modes (§8.5.4 edge 1) ---------

// spec: spec/08-modules.md §8.5.4 — a FQ call-position reference to an
// unimported, file-backed module auto-loads and resolves it, uniformly across
// REPL, `--run`, and `--link` (edge 1: all modes). Mode divergence is a defect.
#[test]
fn fq_call_position_autoloads_all_modes() {
    let aux = "(import [primitives [Int mul-i64]])\n\
               (defn square [:Int x] :Int (mul-i64 x x))\n";
    let entry = "(import [primitives [pure]])\n\
                 (defn main [] (primitives/pure (mathx/square 5)))\n";
    // --run
    Cranelisp::new()
        .file("mathx.cl", aux)
        .file("main.cl", entry)
        .run("main.cl")
        .output()
        .assert_exit(25);
    // --link then run
    Cranelisp::new()
        .file("mathx.cl", aux)
        .file("main.cl", entry)
        .link_then_run("main.cl")
        .output()
        .assert_exit(25);
    // REPL — the aux module in cwd auto-loads on the qualified reference.
    Cranelisp::new()
        .repl()
        .file("mathx.cl", aux)
        .stdin("(mathx/square 5)\n")
        .output()
        .assert_stdout_contains(":primitives/Int 25");
}

// spec: spec/08-modules.md §8.5.4 edge 1 (value position, A2) — a FQ reference
// bound in a `let` and applied auto-loads and resolves (concrete fn).
#[test]
fn fq_value_position_ref_call_through_let() {
    let aux = "(import [primitives [Int add-i64]])\n\
               (defn inc1 [:Int x] :Int (add-i64 x 1))\n";
    let entry = "(import [primitives [pure]])\n\
                 (defn main [] (primitives/pure (let [f mathx/inc1] (f 41))))\n";
    Cranelisp::new()
        .file("mathx.cl", aux)
        .file("main.cl", entry)
        .run("main.cl")
        .output()
        .assert_exit(42);
    Cranelisp::new()
        .file("mathx.cl", aux)
        .file("main.cl", entry)
        .link_then_run("main.cl")
        .output()
        .assert_exit(42);
}

// spec: spec/08-modules.md §8.5.4 edge 1 (macro, A3) + §9.3.6 — a FQ reference
// to a macro auto-loads its defining module and expands at the qualified call
// site. Verify-first: A3 is expected GREEN today per arch verification.
#[test]
fn fq_macro_ref_expands_at_qualified_site() {
    let aux = "(import [primitives [Int add-i64]])\n\
               (defmacro dbl [x] `(add-i64 ~x ~x))\n";
    let entry = "(import [primitives [pure]])\n\
                 (defn main [] (primitives/pure (macx/dbl 21)))\n";
    let out = Cranelisp::new()
        .file("macx.cl", aux)
        .file("main.cl", entry)
        .run("main.cl")
        .output();
    assert_no_doubly_wrapped_codegen_leak(&combined(&out));
    out.assert_exit(42);
}

// spec: spec/08-modules.md §8.5.4 edge 1 (type, A4) — a fully-qualified type
// annotation composed with value references to the same unloaded module
// (`shapes/Circle.r`, `(shapes/Circle 9)`). The value references load `shapes`
// on their own, so this cell does not isolate the type trigger;
// `fq_type_annotation_alone_loads_its_module` does.
#[test]
fn fq_type_annotation_triggers_autoload() {
    let aux = "(import [primitives [Int]])\n\
               (deftype Circle [:Int r])\n";
    let entry = "(import [primitives [pure Int]])\n\
                 (defn area [:shapes/Circle c] :Int (shapes/Circle.r c))\n\
                 (defn main [] (primitives/pure (area (shapes/Circle 9))))\n";
    let out = Cranelisp::new()
        .file("shapes.cl", aux)
        .file("main.cl", entry)
        .run("main.cl")
        .output();
    assert_no_doubly_wrapped_codegen_leak(&combined(&out));
    out.assert_exit(9);
}

// --- AL-2 — absolute path resolution + phantom-child negative ----------------

// spec: spec/08-modules.md §8.1.1, §8.5.4 — condition 52, undeclared absolute child is refused.
#[test]
fn fq_ref_autoloads_absolute_module_path() {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("util/helper.cl", "(defn val [] 13)\n")
        .file(
            "main.cl",
            "(defn main [] (primitives/pure (util.helper/val)))\n",
        )
        .run("main.cl")
        .output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "ancestor source is required: {}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.5.4 edge 2 (NEG) — auto-load MUST NOT invent a
// phantom child module from a bare qualifier: `util/helper` names an ABSOLUTE
// module `util`; when no `util.cl` (nor `util/`) backs it, the reference is a
// compile-time error at the reference site, not a silently-invented child.
#[test]
fn autoload_neg_no_phantom_child_from_bare_qualifier() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (defn main [] (primitives/pure (util.helper/val)))\n",
        )
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "an unresolvable absolute FQ path MUST error, not invent a phantom child; {}",
        combined(&out)
    );
    assert_no_doubly_wrapped_codegen_leak(&combined(&out));
}

// --- AL-3 — file-not-found error at the REFERENCE SITE (span-pinned RED) -----

// spec: spec/08-modules.md §8.5.4 edge 3 — auto-load that cannot locate a
// backing file is a compile-time error AT THE REFERENCE SITE, produced at the
// resolution layer, naming both the referenced and referencing modules. It MUST
// NOT surface with the bogus `0..0` span, as `undefined variable`, or through a
// codegen-layer frame.
// defect: class=check-gate-leak locus=crates/cranelisp-typecheck (missing-module FQ ref reported at module head 0..0, not the reference span) found=S108 owner=/dev
#[test]
fn fq_ref_missing_module_errors_at_reference_site() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (defn main [] (primitives/pure (nonesuch/square 5)))\n",
        )
        .run("main.cl")
        .output();
    let text = combined(&out);
    assert!(!out.status.success(), "missing module MUST error; {text}");
    // Names both modules (referenced + referencing).
    assert!(
        text.contains("nonesuch"),
        "error MUST name the referenced module 'nonesuch'; {text}"
    );
    // Span-pinned (structural): the reference-site span, NOT the bogus `0..0`
    // module-head span. RED today (the wrap reports at module head).
    assert!(
        !text.contains("at 0..0"),
        "error MUST be span-pinned at the reference site, not the bogus `0..0` \
         module-head span (AL-3, structural span standard); {text}"
    );
    // Neg facet: resolution-layer, not a codegen/undefined-variable leak.
    assert!(
        !text.contains("undefined variable"),
        "a missing-module FQ ref is a resolution-layer error, NOT `undefined \
         variable`; {text}"
    );
    assert_no_doubly_wrapped_codegen_leak(&text);
}

// --- AL-4 — member absent names module+member, order-independent -------------

// spec: spec/08-modules.md §8.5.4 edge 4 — an auto-loaded module that lacks the
// named member yields "module X has no member Y", naming both.
#[test]
fn fq_ref_member_absent_names_module_and_member() {
    let out = Cranelisp::new()
        .file(
            "mathx.cl",
            "(import [primitives [Int]])\n(defn present [] :Int 1)\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (defn main [] (primitives/pure (mathx/absent)))\n",
        )
        .run("main.cl")
        .output();
    let text = combined(&out);
    assert!(!out.status.success(), "member-absent MUST error; {text}");
    assert!(
        text.contains("mathx") && text.contains("absent"),
        "error MUST name both the module and the absent member; {text}"
    );
    assert_no_doubly_wrapped_codegen_leak(&text);
}

// spec: spec/08-modules.md §8.5.4 edge 4 (NEG twin) — the member-absent error is
// order-independent: identical class whether the module was auto-loaded by this
// reference or explicitly imported first. The preloaded leg must produce the
// same member-absent error (not a different diagnostic).
#[test]
fn fq_ref_member_absent_error_identical_when_preloaded_neg() {
    let out = Cranelisp::new()
        .file(
            "mathx.cl",
            "(import [primitives [Int]])\n(defn present [] :Int 1)\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (import [mathx [present]])\n\
             (defn main [] (primitives/pure (mathx/absent)))\n",
        )
        .run("main.cl")
        .output();
    let text = combined(&out);
    assert!(
        !out.status.success(),
        "member-absent MUST error even when preloaded; {text}"
    );
    assert!(
        text.contains("mathx") && text.contains("absent"),
        "preloaded leg MUST give the SAME member-absent error naming both \
         (order-independence, §8.6.4 terminal-source); {text}"
    );
}

// --- AL-5 — dependency compile failure ⇒ chained diagnostic; REPL survives ---

// spec: spec/08-modules.md §8.5.4 edge 5 — a located-but-failing dependency
// fails the referencing form with a chained diagnostic naming the failed
// module, at the reference site (not a session-killer).
#[test]
fn fq_ref_dep_compile_error_chained_diagnostic() {
    let out = Cranelisp::new()
        .file(
            "broken.cl",
            "(import [primitives [Int]])\n(defn f [] :Int (not-a-thing 1))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(defn main [] (primitives/pure (broken/f)))\n",
        )
        .run("main.cl")
        .output();
    let text = combined(&out);
    assert!(
        !out.status.success(),
        "a failing dep MUST fail the reference; {text}"
    );
    assert!(
        text.contains("broken"),
        "the chained diagnostic MUST name the failed module 'broken'; {text}"
    );
}

// spec: spec/08-modules.md §8.5.4 edge 5 (NEG) — a REPL session survives an
// auto-load dependency compile error: the failing reference reports and the
// session continues to the next prompt (a follow-on form still evaluates).
#[test]
fn fq_ref_dep_compile_error_repl_survives_to_next_prompt_neg() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file(
            "broken.cl",
            "(import [primitives [Int]])\n(defn f [] :Int (not-a-thing 1))\n",
        )
        .stdin("(broken/f)\n(add-i64 1 2)\n")
        .output();
    // The follow-on form MUST still evaluate — the session survived.
    out.assert_stdout_contains(":primitives/Int 3");
}

// --- AL-6 — cycles ⇒ circular-dependency error naming the path (B4 RED) ------

// spec: spec/08-modules.md §8.5.4 edge 6 — a FQ reference that closes a module
// dependency cycle MUST be reported as a circular-dependency error naming the
// cycle path, at parity with import-induced cycles. It MUST NOT deadlock and
// MUST NOT surface as "undefined variable".
// defect: class=routing-misclassify locus=src/worker.rs (FQ-induced cycle reported as `undefined variable`, not circular-dependency) found=S108 owner=/dev
#[test]
fn fq_ref_cycle_reports_circular_dependency_path() {
    let out = Cranelisp::new()
        .file(
            "a.cl",
            "(import [primitives [Int]])\n(defn x [] :Int (b/y))\n",
        )
        .file(
            "b.cl",
            "(import [primitives [Int]])\n(defn y [] :Int (a/x))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(defn main [] (primitives/pure (a/x)))\n",
        )
        .timeout(Duration::from_secs(15))
        .run("main.cl")
        .output();
    let text = combined(&out);
    assert!(!out.status.success(), "a FQ cycle MUST error; {text}");
    assert!(
        text.to_lowercase().contains("circular") || text.to_lowercase().contains("cycle"),
        "a FQ-induced cycle MUST be a circular-dependency error naming the path; {text}"
    );
    assert!(
        !text.contains("undefined variable"),
        "a FQ cycle MUST NOT surface as `undefined variable` (§8.5.4 edge 6); {text}"
    );
}

// spec: spec/08-modules.md §8.5.4 edge 6 (mixed cycle, B5/C2) — a cycle mixing
// an `import` edge and an FQ-ref edge (A imports B, B FQ-refs A) is deterministic
// (the import edge forces the order) and MUST report as a cycle, never
// `undefined variable`.
#[test]
fn fq_ref_mixed_cycle_import_plus_fq_reports_cycle() {
    let out = Cranelisp::new()
        .file(
            "a.cl",
            "(import [primitives [Int]])\n(import [b [y]])\n(defn x [] :Int (y))\n",
        )
        .file(
            "b.cl",
            "(import [primitives [Int]])\n(defn y [] :Int (a/x))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(import [a [x]])\n(defn main [] (primitives/pure (x)))\n",
        )
        .timeout(Duration::from_secs(15))
        .run("main.cl")
        .output();
    let text = combined(&out);
    assert!(!out.status.success(), "a mixed cycle MUST error; {text}");
    assert!(
        text.to_lowercase().contains("circular") || text.to_lowercase().contains("cycle"),
        "a mixed import+FQ cycle MUST report as a cycle; {text}"
    );
    assert!(
        !text.contains("undefined variable"),
        "a mixed cycle MUST NOT surface as `undefined variable`; {text}"
    );
}

// spec: spec/08-modules.md §8.5.4 — edge 6 at mode parity: `a/f` calls `b/g`,
// which calls `a/f`, and `user.cl` is the entry for both `--run user.cl` and
// the REPL. `--run` reports the circular dependency (the control, asserted
// first); the REPL loading the same `user.cl` at startup MUST report the same
// circular-dependency error. An `import` cycle is reported so in both modes.
// ACT-1013, REPL fresh-load face.
// Before the S122 fix the REPL reported `in-memory codegen incomplete for 'a'`
// instead.
// defect: class=mode-divergence locus=src/scheduler.rs::SchedulerError::InmemIncomplete found=S122 owner=/dev — unattributed; the face's emission site, not a placed mechanism
#[test]
fn fq_ref_cycle_repl_startup_reports_circular_dependency_like_run() {
    const USER: &str = "(import [primitives [pure]])\n(defn main [] (primitives/pure (a/f)))\n";
    let cyclic = || {
        Cranelisp::new()
            .file("a.cl", "(defn f [] (b/g))\n")
            .file("b.cl", "(defn g [] (a/f))\n")
            .user(USER)
            .timeout(Duration::from_secs(15))
    };
    let names_cycle = |text: &str| {
        let text = text.to_lowercase();
        text.contains("circular") || text.contains("cycle")
    };

    let run = cyclic().run("user.cl").output();
    let run_text = combined(&run);
    assert!(
        !run.status.success() && names_cycle(&run_text),
        "control: `--run user.cl` MUST report the circular dependency; {run_text}"
    );

    let repl = cyclic().repl().stdin("(main)\n/quit\n").output();
    let repl_text = combined(&repl);
    assert!(
        repl_text.contains("[errors:") && names_cycle(&repl_text),
        "the REPL startup load MUST report the same circular dependency as `--run`; {repl_text}"
    );
}

// spec: spec/08-modules.md §8.10.2 — an `import` cycle is a circular-dependency
// error in the REPL too: `a` imports `f`'s callee `g` from `b`, which imports
// `f` from `a`, and the REPL loading `user.cl`, which imports `a`, reports the
// cycle at startup and refuses `(main)`. The `import`-edge twin of
// `fq_ref_cycle_repl_startup_reports_circular_dependency_like_run`, kept as a
// separate cell so it stays observable while that one fails.
#[test]
fn import_cycle_repl_startup_reports_circular_dependency() {
    let out = Cranelisp::new()
        .file("a.cl", "(import [b [g]])\n(defn f [] (g))\n")
        .file("b.cl", "(import [a [f]])\n(defn g [] (f))\n")
        .user("(import [primitives [pure]])\n(import [a [f]])\n(defn main [] (primitives/pure (f)))\n")
        .timeout(Duration::from_secs(15))
        .repl()
        .stdin("(main)\n/quit\n")
        .output();
    let text = combined(&out);
    let startup = out.stdout.split("user>").next().unwrap_or("");
    let main_turn = out.stdout.split("user>").nth(1).unwrap_or("");
    assert!(
        startup.contains("[errors:") && startup.to_lowercase().contains("circular"),
        "the REPL startup MUST report the circular dependency; {text}"
    );
    assert!(
        main_turn.to_lowercase().contains("error") && !main_turn.contains(":primitives/"),
        "`(main)` MUST be refused while the cycle stands; {text}"
    );
}

// --- AL-8 — idempotence: a second reference does not reload ------------------

// spec: spec/08-modules.md §8.5.4 edge 8 — a second FQ reference to an
// already-loaded module resolves against the loaded instance (at most once per
// context). Observed behaviorally here: two references in one program both
// resolve to the correct combined value.
// NOTE (enumerated /dev-unit deferral): the "exactly one load event"
// structural assertion via CRANELISP_MODULE_TRACE is not reliably expressible
// e2e (the trace emits only sparse cache-hit lines). /dev pins the at-most-once
// load in the worker (`drive_module_dep`) with a load-counter unit test.
#[test]
fn fq_ref_second_reference_no_reload() {
    Cranelisp::new()
        .file(
            "mathx.cl",
            "(import [primitives [Int mul-i64]])\n(defn square [:Int x] :Int (mul-i64 x x))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure add-i64]])\n\
             (defn main [] (primitives/pure (add-i64 (mathx/square 5) (mathx/square 6))))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(61);
}

// --- AL-9 — visibility unchanged; private member via FQ is an error ----------

// spec: spec/08-modules.md §8.5.4 edge 9 + §8.6.6 — a private member reached via
// FQ auto-load reference is a compile-time error (auto-load does not widen
// visibility).
#[test]
fn fq_ref_private_member_rejected_neg() {
    let out = Cranelisp::new()
        .file(
            "mathx.cl",
            "(import [primitives [Int]])\n(defn- secret [] :Int 99)\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(defn main [] (primitives/pure (mathx/secret)))\n",
        )
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "a private member MUST NOT be reachable via FQ auto-load (§8.5.4 edge 9); {}",
        combined(&out)
    );
}

// spec: spec/08-modules.md §8.5.4 edge 9 (pos twin) — a public member via the
// same FQ auto-load path resolves.
#[test]
fn fq_ref_public_member_resolves() {
    Cranelisp::new()
        .file(
            "mathx.cl",
            "(import [primitives [Int]])\n(defn public-val [] :Int 7)\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(defn main [] (primitives/pure (mathx/public-val)))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(7);
}

// --- AL-10 — no scope pollution ---------------------------------------------

// spec: spec/08-modules.md §8.5.4 edge 10 (NEG) — auto-load installs NO bare
// bindings: after a FQ reference `(mathx/square 3)` resolves, the bare name
// `square` is still unresolved in the referencing module.
#[test]
fn autoload_neg_installs_no_bare_bindings() {
    let out = Cranelisp::new()
        .file(
            "mathx.cl",
            "(import [primitives [Int mul-i64]])\n(defn square [:Int x] :Int (mul-i64 x x))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure add-i64]])\n\
             (defn main [] (primitives/pure (add-i64 (mathx/square 3) (square 4))))\n",
        )
        .run("main.cl")
        .output();
    assert!(
        !out.status.success(),
        "auto-load MUST NOT install a bare `square` binding (§8.5.4 edge 10); {}",
        combined(&out)
    );
    assert!(
        combined(&out).contains("square"),
        "the error should be the unresolved bare `square`; {}",
        combined(&out)
    );
}

// spec: spec/08-modules.md §8.5.4 edge 10 (NEG) — auto-load introduces no §8.6.5
// ambiguity: a local `(defn square …)` after a FQ ref to `mathx/square` is NOT a
// conflict (the FQ ref installed no bare `square`), so the program compiles.
#[test]
fn autoload_neg_no_ambiguity_with_local_def() {
    Cranelisp::new()
        .file(
            "mathx.cl",
            "(import [primitives [Int mul-i64]])\n(defn square [:Int x] :Int (mul-i64 x x))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure Int add-i64]])\n\
             (defn use-fq [] :Int (mathx/square 3))\n\
             (defn square [:Int x] :Int (add-i64 x 1))\n\
             (defn main [] (primitives/pure (add-i64 (use-fq) (square 4))))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(14);
}

// --- AL-11 — chain depth ≥3 parks/resumes -----------------------------------

// spec: spec/08-modules.md §8.5.4 edges 1+8 composed — a FQ chain A→B→C of depth
// three parks and resumes, producing the correct value.
#[test]
fn fq_ref_chain_depth_three_resumes() {
    Cranelisp::new()
        .file("cc.cl", "(import [primitives [Int]])\n(defn v [] :Int 4)\n")
        .file(
            "bb.cl",
            "(import [primitives [Int add-i64]])\n(defn v [] :Int (add-i64 (cc/v) 10))\n",
        )
        .file(
            "aa.cl",
            "(import [primitives [Int add-i64]])\n(defn v [] :Int (add-i64 (bb/v) 100))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(defn main [] (primitives/pure (aa/v)))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(114);
}

// --- AL-12 — diamond loads C once, both legs resume -------------------------

// spec: spec/08-modules.md §8.5.4 edges 7+8 composed — a diamond (root refs A
// and B, both FQ-ref C) loads C once and both legs resume with correct values.
// (Load-count via trace is a /dev-unit pin per AL-8; here we assert behaviorally
// that both legs resolve against the one loaded C.)
#[test]
fn fq_ref_diamond_loads_once_both_resume() {
    Cranelisp::new()
        .file(
            "cc.cl",
            "(import [primitives [Int]])\n(defn base [] :Int 5)\n",
        )
        .file(
            "aa.cl",
            "(import [primitives [Int add-i64]])\n(defn va [] :Int (add-i64 (cc/base) 1))\n",
        )
        .file(
            "bb.cl",
            "(import [primitives [Int add-i64]])\n(defn vb [] :Int (add-i64 (cc/base) 2))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure add-i64]])\n\
             (defn main [] (primitives/pure (add-i64 (aa/va) (bb/vb))))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(13);
}

// --- C1-e2e — the in-flight race confidence sweep (edge 7) -------------------

// spec: spec/08-modules.md §8.5.4 edge 7 — in-flight atomicity. Deterministic
// e2e forcing of the interleaving is unattainable (no scheduler-pause hook), so
// this is the probabilistic confidence sweep: repeat the diamond-under-load
// spawn many times; EVERY iteration MUST exit 0 with the correct value and
// NEVER report `has no member` (the racy misclassification). A single failing
// iteration is a real bug — the forbidden dispositions (flaky/timing-sensitive)
// apply in full. The deterministic guard is the /dev int gap-arm unit pins
// (C1-unit: absent⇒park; non-terminal⇒PARK-not-err; terminal+present⇒resolve;
// terminal+absent⇒member-absent) enumerated in PLAN §C.
#[test]
fn autoload_diamond_race_under_load_repeated() {
    let cc = "(import [primitives [Int]])\n(defn base [] :Int 5)\n";
    let aa = "(import [primitives [Int add-i64]])\n(defn va [] :Int (add-i64 (cc/base) 1))\n";
    let bb = "(import [primitives [Int add-i64]])\n(defn vb [] :Int (add-i64 (cc/base) 2))\n";
    // root imports A and B (import wave puts both in-flight); A also FQ-refs B.
    let main = "(import [primitives [pure add-i64]])\n\
                (import [aa [va]])\n(import [bb [vb]])\n\
                (defn main [] (primitives/pure (add-i64 (va) (vb))))\n";
    for i in 0..25 {
        let out = Cranelisp::new()
            .file("cc.cl", cc)
            .file("aa.cl", aa)
            .file("bb.cl", bb)
            .file("main.cl", main)
            .cli_flag("--priority-workers")
            .cli_flag("4")
            .run("main.cl")
            .output();
        let text = combined(&out);
        assert!(
            !text.contains("has no member"),
            "iteration {i}: the in-flight member-probe race misclassified as \
             `has no member` (§8.5.4 edge 7 — a real bug, never flaky); {text}"
        );
        out.assert_exit(13);
    }
}

// =============================================================================
// FQ defect-class rows (0571) — FQ-D1 (check-gate-leak), FQ-D3 (no-leak sweep),
// FQ-D4 (import invariance twin).
// =============================================================================

// spec: spec/08-modules.md §8.5.4 edge 1 + spec/03-types.md §3.11 — a
// value-position FQ reference to a GENERIC fn concretely used MUST either
// resolve check-side (a mono minted at the inferred concrete type) or die
// check-side with an actionable annotation-required error — NEVER a codegen-
// layer error. Before the fix it leaked the doubly-wrapped codegen error.
// defect: class=check-gate-leak locus=crates/cranelisp-typecheck (value-position ref to slot-less Polymorphic template never mints a mono; leaks to backend/literals.rs) found=S108 owner=/dev
#[test]
fn fq_value_ref_generic_fn_concrete_use_never_reaches_codegen() {
    let out = Cranelisp::new()
        .file(
            "mathx.cl",
            "(import [primitives [Int Vec vec-len]])\n(defn gcount [v] :Int (vec-len v))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (defn main [] (primitives/pure (let [f mathx/gcount] (f [1 2 3]))))\n",
        )
        .run("main.cl")
        .output();
    let text = combined(&out);
    // The load-bearing assertion: it MUST NOT reach the backend as a codegen
    // leak. Either it resolves (exit 3) or it is a check-side annotation error.
    assert_no_doubly_wrapped_codegen_leak(&text);
    if out.status.success() {
        assert_eq!(out.status.code(), Some(3), "if it resolves, the value is 3");
    } else {
        assert!(
            !text.contains("codegen"),
            "a slot-less generic value-position FQ ref MUST be decided check-side, \
             not leaked to codegen (0571 D1 check-gate-leak); {text}"
        );
    }
}

// spec: spec/08-modules.md §8.5.4 edge 3 (NEG sweep) — no AL/FQ fixture output
// ever matches the doubly-wrapped codegen-error shape. Dedicated guard using
// the shared helper over the FQ-D1 fixture.
#[test]
fn fq_ref_neg_no_doubly_wrapped_codegen_error() {
    let out = Cranelisp::new()
        .file(
            "mathx.cl",
            "(import [primitives [Int Vec vec-len]])\n(defn gcount [v] :Int (vec-len v))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (defn main [] (primitives/pure (mathx/gcount [1 2 3])))\n",
        )
        .run("main.cl")
        .output();
    assert_no_doubly_wrapped_codegen_leak(&combined(&out));
}

// spec: spec/08-modules.md §8.5.4 edge 10 + §8.6.4 — import invariance: the same
// program with and without a prior `(import [mathx [square]])` behaves
// identically (value AND diagnostic legs). Here the value leg: both produce 25.
#[test]
fn fq_ref_import_invariance_twin() {
    let aux = "(import [primitives [Int mul-i64]])\n(defn square [:Int x] :Int (mul-i64 x x))\n";
    // Leg A — no prior import.
    let a = Cranelisp::new()
        .file("mathx.cl", aux)
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(defn main [] (primitives/pure (mathx/square 5)))\n",
        )
        .run("main.cl")
        .output();
    // Leg B — with a prior import of the same member.
    let b = Cranelisp::new()
        .file("mathx.cl", aux)
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(import [mathx [square]])\n\
             (defn main [] (primitives/pure (mathx/square 5)))\n",
        )
        .run("main.cl")
        .output();
    a.assert_exit(25);
    b.assert_exit(25);
}

// =============================================================================
// Dotted-`Type.Ctor` capability (DC rows) — value-position twins + product +
// import-shape provenance. Pattern-position twins live in
// tests/spec_06_pattern_matching.rs (DC-4/DC-5); cache row in tests/cache.rs.
// =============================================================================

// spec: spec/08-modules.md §8.5.2/§8.6.5 — two in-scope types sharing BOTH
// constructor names (`Some` data + `None` nullary): the canonical dotted forms
// `Maybe.Some`/`Option.Some` (applied) and `Maybe.None`/`Option.None` (nullary)
// each resolve directly and unconditionally in value position. Both types share
// both names so the fixture exercises the same-named DATA and same-named NULLARY
// cases — not only the `Some` data ctor. Concrete construction only — no
// free-type-var param annotation (W1 fixture constraint). Mode-relevant DC twin:
// run through REPL/--run/--link. GREEN after the W1 registration change.
#[test]
fn same_named_ctors_dotted_value_position_both_resolve() {
    run_through_all_modes(
        "(import [primitives [pure add-i64]])\n\
         (deftype (Maybe a) None (Some [:a v]))\n\
         (deftype (Option a) None (Some [:a v]))\n\
         (defn main [] (primitives/pure\n\
           (add-i64 (match (Maybe.Some 7) [(Maybe.Some x) x Maybe.None 0])\n\
                    (match Option.None [(Option.Some x) x Option.None 3]))))\n",
        PreludeVariant::None,
    )
    .assert_all_equal(10);
}

// spec: spec/08-modules.md §8.6.5 + §6.2.1 unifying rule — in VALUE position
// there is no type context, so a contested bare constructor ALWAYS poisons: bare
// `Some` in value position is a compile-time error LISTING the canonical
// alternatives `Maybe.Some`/`Option.Some`. This is the "no context" arm of the
// DC-3/DC-11 unifying-rule pair (value always poisons; pattern resolves when the
// scrutinee is determined). 0568 facet: the diagnostic MUST NOT contain the
// internal `__expr` binder. RED today — bare `Some` silently resolves.
// defect: class=silent-accept locus=crates/cranelisp-typecheck (contested bare ctor `Some` silently resolves instead of poisoning) found=S108 owner=/dev
#[test]
fn same_named_ctors_bare_value_poisoned_lists_alternatives_neg() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure Int]])\n\
             (deftype (Maybe a) MNone (Some [:a v]))\n\
             (deftype (Option a) ONone (Some [:a v]))\n\
             (defn main [] (primitives/pure (match (Some 7) [(Some x) x _ 0])))\n",
        )
        .run("main.cl")
        .output();
    let text = combined(&out);
    assert!(
        !out.status.success(),
        "a contested bare ctor `Some` MUST be poisoned (§8.6.5), not silently \
         resolve; {text}"
    );
    assert!(
        text.contains("Maybe.Some") && text.contains("Option.Some"),
        "the poison error MUST list the canonical alternatives; {text}"
    );
    assert!(
        !text.contains("__expr") && !text.contains("(expression)"),
        "the diagnostic MUST NOT leak the internal `__expr` binder (0568); {text}"
    );
}

// spec: spec/08-modules.md §8.5.2/§8.6.5 (DC-6 twin A — define+import) — same
// assertions as the define+define twin, with one type local and one imported.
// A provenance that grew its own codepath diverges the twins.
#[test]
fn same_named_ctors_define_plus_import_twin() {
    let out = Cranelisp::new()
        .file(
            "optmod.cl",
            "(import [primitives [Int]])\n(deftype (Option a) ONone (Some [:a v]))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure Int]])\n\
             (import [optmod [Option]])\n\
             (deftype (Maybe a) MNone (Some [:a v]))\n\
             (defn main [] (primitives/pure (match (Maybe.Some 7) [(Some x) x MNone 0])))\n",
        )
        .run("main.cl")
        .output();
    assert_no_doubly_wrapped_codegen_leak(&combined(&out));
    out.assert_exit(7);
}

// spec: spec/08-modules.md §8.5.2/§8.6.5 (DC-6 twin B — import+import) — both
// types imported; dotted forms resolve, bare contest poisons.
#[test]
fn same_named_ctors_import_plus_import_twin() {
    let maybe = "(import [primitives [Int]])\n(deftype (Maybe a) MNone (Some [:a v]))\n";
    let option = "(import [primitives [Int]])\n(deftype (Option a) ONone (Some [:a v]))\n";
    // pos: dotted resolves.
    Cranelisp::new()
        .file("maybemod.cl", maybe)
        .file("optmod.cl", option)
        .file(
            "main.cl",
            "(import [primitives [pure Int]])\n\
             (import [maybemod [Maybe]])\n(import [optmod [Option]])\n\
             (defn main [] (primitives/pure (match (Maybe.Some 7) [(Some x) x MNone 0])))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(7);
    // neg: bare contest poisons.
    let neg = Cranelisp::new()
        .file("maybemod.cl", maybe)
        .file("optmod.cl", option)
        .file(
            "main.cl",
            "(import [primitives [pure Int]])\n\
             (import [maybemod [Maybe]])\n(import [optmod [Option]])\n\
             (defn main [] (primitives/pure (match (Some 7) [(Some x) x _ 0])))\n",
        )
        .run("main.cl")
        .output();
    assert!(
        !neg.status.success(),
        "a contested bare ctor across two imported types MUST poison; {}",
        combined(&neg)
    );
}

// spec: spec/08-modules.md §8.5.2 — a trait method is a member of its trait, so
// `T.m` resolves wherever `T` is in bare scope: through a direct import and
// through a prelude re-export, as `tm/T.m` does at the trait's home.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/checker.rs::dotted_member_identity found=S122 owner=/dev fixed=S122/63605970
#[test]
fn imported_trait_dotted_method_resolves_via_import_and_prelude_reexport() {
    let tm = "(import [prelude []])\n(import [primitives [*]])\n\
              (deftrait T (m [x] self))\n\
              (impl T Int (defn m [x] (add-i64 x 1)))\n";
    let control = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file("tm.cl", tm)
        .file(
            "main.cl",
            "(import [tm [T]])\n(defn main [] (primitives/pure (tm/T.m 4)))\n",
        )
        .run("main.cl")
        .output();
    assert_eq!(
        control.status.code(),
        Some(5),
        "control: the qualified member `tm/T.m` MUST dispatch at its home; {}",
        combined(&control)
    );
    // Both subjects are captured before either is asserted, so a failure
    // reports each route's outcome.
    let direct_import = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file("tm.cl", tm)
        .file(
            "main.cl",
            "(import [tm [T]])\n(defn main [] (primitives/pure (T.m 4)))\n",
        )
        .run("main.cl")
        .output();
    let prelude_reexport = Cranelisp::new()
        .prelude("(export [primitives [*]])\n(export [tm [T m]])\n")
        .file("tm.cl", tm)
        .file("main.cl", "(defn main [] (primitives/pure (T.m 4)))\n")
        .run("main.cl")
        .output();
    let failures: Vec<String> = [
        ("direct import `(import [tm [T]])`", &direct_import),
        ("prelude re-export `(export [tm [T m]])`", &prelude_reexport),
    ]
    .into_iter()
    .filter(|(_, out)| out.status.code() != Some(5))
    .map(|(route, out)| {
        format!(
            "`(T.m 4)` through {route} MUST exit 5, got {:?}; {}",
            out.status.code(),
            combined(out)
        )
    })
    .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n---\n"));
}

// spec: spec/08-modules.md §8.5.2 — an ambiguous parent spelling needs its module qualification before a dotted member resolves; §8.6.4 prelude and import candidates merge; §8.6.5 ambiguity diagnostics list the surviving canonical alternatives
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/checker.rs::dotted_member_identity found=S122 owner=/dev fixed=S122/63605970
// The prelude and `tm` each define a trait `T`; importing `tm`'s makes bare
// `T` ambiguous, so `T.m` must be rejected, listing both parents (ACT-1001
// P-1; before the fix the prelude impl ran, exiting 104).
#[test]
fn dotted_member_under_ambiguous_trait_parent_is_rejected_neg() {
    let prelude = "(export [primitives [*]])\n(deftrait T (m [x] primitives/Bool))\n\
                   (impl T Int (defn m [x] (primitives/eq-i64 x 4)))\n";
    let tm = "(import [prelude []])\n(import [primitives [*]])\n\
              (deftrait T (m [x] primitives/Int))\n\
              (impl T Int (defn m [x] (add-i64 x 1)))\n";
    let run = |main: &str| {
        Cranelisp::new()
            .prelude(prelude)
            .file("tm.cl", tm)
            .file("main.cl", main)
            .run("main.cl")
            .output()
    };
    let prelude_only = run("(defn main [] (primitives/pure (if (T.m 4) 104 0)))\n");
    assert_eq!(
        prelude_only.status.code(),
        Some(104),
        "control: with no import, `T.m` MUST dispatch to the prelude impl; {}",
        combined(&prelude_only)
    );
    let qualified = run("(import [tm [T]])\n(defn main [] (primitives/pure (tm/T.m 4)))\n");
    assert_eq!(
        qualified.status.code(),
        Some(5),
        "control: the qualified member `tm/T.m` MUST dispatch to `tm`'s impl; {}",
        combined(&qualified)
    );
    let subject = run("(import [tm [T]])\n(defn main [] (primitives/pure (if (T.m 4) 104 0)))\n");
    let text = combined(&subject);
    let code = subject.status.code();
    assert!(
        code != Some(104)
            && code != Some(5)
            && !subject.status.success()
            && text.contains("prelude/T")
            && text.contains("tm/T"),
        "`T.m` under an ambiguous parent `T` (prelude and `(import [tm [T]])`) \
         MUST be rejected with alternatives prelude/T and tm/T, got exit {:?} \
         (104 = the prelude impl ran, 5 = the import took silent precedence); {}",
        code,
        text
    );
}

// spec: spec/08-modules.md §8.5.2 product corner (DC-7) — for a product type
// whose ctor name equals the type name, the dotted form `Point.Point` is
// degenerate and does NOT resolve; bare `Point` does, with no spurious poison.
#[test]
fn product_ctor_dotted_form_does_not_resolve_neg() {
    // pos: bare Point works.
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure Int add-i64]])\n\
             (deftype Point [:Int x :Int y])\n\
             (defn main [] (primitives/pure (add-i64 (Point.x (Point 3 4)) (Point.y (Point 3 4)))))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(7);
    // neg: Point.Point does not resolve.
    let neg = Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure Int]])\n\
             (deftype Point [:Int x :Int y])\n\
             (defn main [] (primitives/pure (Point.x (Point.Point 3 4))))\n",
        )
        .run("main.cl")
        .output();
    assert!(
        !neg.status.success(),
        "the degenerate dotted form `Point.Point` MUST NOT resolve (§8.5.2); {}",
        combined(&neg)
    );
}

// spec: spec/08-modules.md §8.5.2 first-class MAY (DC-8) — a dotted ctor is
// first-class: bound in a `let` and applied. It was RED until the dotted
// value-position constructor path landed.
#[test]
fn dotted_ctor_passed_as_argument_and_let_bound() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure Int]])\n\
             (deftype (Maybe a) MNone (Some [:a v]))\n\
             (deftype (Option a) ONone (Some [:a v]))\n\
             (defn main [] (primitives/pure (match (let [f Maybe.Some] (f 3)) [(Some x) x MNone 0])))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(3);
}

// =============================================================================
// MV-4 — `mod-` child-file pattern loads (the /stdlib precondition). Gate row:
// verified PASS empirically before authoring the 0570/MV group.
// =============================================================================

// spec: spec/08-modules.md §8.2.5 — a `(mod- test)` private submodule declared
// via the child-file pattern (`<module>/test.cl`) loads and is usable from the
// parent subtree (here: a qualified reference `main.test/answer`).
#[test]
fn mod_dash_child_file_pattern_loads() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (mod- test)\n\
             (defn main [] (primitives/pure (main.test/answer)))\n",
        )
        .file(
            "main/test.cl",
            "(import [primitives [Int]])\n(defn answer [] :Int 42)\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(42);
}

// =============================================================================
// Sprint 109 W1-prep — §D.1 acceptance negatives (the 73-regression classes as
// permanent guards). The [historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md)
// records S109 D.1. AN-1/AN-4 are
// behaviour-invariance pins (GREEN today, must stay green through commit-1/2);
// AN-2/AN-5 are pre-existing-defect repros owed ahead of the wave.
// =============================================================================

// spec: spec/08-modules.md §8.6.2 (chain-follow to terminal) — AN-1(a) prelude-
// cascade ROOT-CAUSE twin. A prelude-shaped module with a `(mod test)` submodule
// whose test file `match`es an imported bare nullary ctor MUST NOT cause the
// parent's LATER export lines to fail to install (the `collections.list.test`
// one-hop miss cascade that took down `do`/`pure`/`cond`/…). Guard: a name
// defined AFTER the `(mod test)` is still importable. GREEN today; invariance pin.
#[test]
fn prelude_module_with_ctor_matching_submodule_still_exports_all() {
    Cranelisp::new()
        .file(
            "colors.cl",
            "(import [primitives [Int]])\n(deftype Color Red Green Blue)\n",
        )
        .file(
            "pre.cl",
            "(import [primitives [Int]])\n\
             (import [colors [Red Green Blue]])\n\
             (mod test)\n\
             (defn later-fn [] :Int 99)\n\
             (export [colors [Color Red Green Blue]])\n",
        )
        .file(
            "pre/test.cl",
            "(import [primitives [Int]])\n\
             (import [colors [Red Green Blue]])\n\
             (defn t [] :Int (match Red [Red 1 Green 2 Blue 3]))\n",
        )
        .file(
            "main.cl",
            "(import [primitives [pure]])\n\
             (import [pre [later-fn]])\n\
             (defn main [] (primitives/pure (later-fn)))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(99);
}

// spec: spec/06-pattern-matching.md §6.3 + spec/08-modules.md §8.6.2 — AN-2
// cross-module nullary-ctor SOUNDNESS: an imported bare nullary ctor (`Red`),
// reached through a ≥2-hop re-export chain, `match`ed on, MUST produce the CORRECT
// arm value (the wrong-value / "match failed" shape is the silent-soundness neg
// facet arch found in `lookup_constructor`'s one-hop miss). Mode-relevant.
// NOTE (/testing, S109 W1-prep): the defect does NOT reproduce as RED on the
// current binary in the shapes probed (bare/qualified/renamed import, 2- and
// 3-hop re-export, glob/specific, --run/REPL, contested/uncontested) — the
// `lookup_constructor` global-fallback rescues them. Authored as the soundness
// guard asserting the CORRECT value; it is currently GREEN. Arch's exact RED
// repro is owed (reported to /qa). Kept as the permanent soundness guard the
// class targets.
// defect: class=resolver-mirror locus=cranelisp-backend/src/compiler/context.rs::lookup_constructor (one-hop copy vs resolve_driven multi-hop — two resolvers, one name) found=S109 owner=/dev
#[test]
fn imported_bare_nullary_ctor_match_compiles_to_tag_not_closure() {
    let defmod = "(import [primitives [Int]])\n(deftype Color Red Green Blue)\n";
    let midmod = "(export [defmod [Color Red Green Blue]])\n"; // re-export hop (≥2 hops)
    let entry = "(import [primitives [pure Int]])\n\
                 (import [midmod [Red Green Blue]])\n\
                 (defn main [] (primitives/pure (match Red [Red 1 Green 2 Blue 3])))\n";
    // --run
    let run = Cranelisp::new()
        .file("defmod.cl", defmod)
        .file("midmod.cl", midmod)
        .file("main.cl", entry)
        .run("main.cl")
        .output();
    run.assert_exit(1);
    // --link
    Cranelisp::new()
        .file("defmod.cl", defmod)
        .file("midmod.cl", midmod)
        .file("main.cl", entry)
        .link_then_run("main.cl")
        .output()
        .assert_exit(1);
}

// spec: spec/08-modules.md §8.4 import shapes + §8.6.2 — AN-4 member-glob import
// keeps bare ctor refs: after a glob `(import [m [*]])` a bare imported ctor
// constructs and pattern-matches; the member-glob twin `(import [m [Lst.*]])`
// does the same. GREEN today; invariance pin (guards alias-edge installation).
#[test]
fn glob_import_bare_ctor_still_resolves() {
    let m = "(import [primitives [Int]])\n(deftype Lst (Cons [:Int h :Lst t]) Nil)\n";
    // glob import
    Cranelisp::new()
        .file("m.cl", m)
        .file(
            "main.cl",
            "(import [primitives [pure Int]])\n\
             (import [m [*]])\n\
             (defn main [] (primitives/pure (match (Cons 5 Nil) [(Cons h t) h Nil 0])))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(5);
    // member-glob twin
    Cranelisp::new()
        .file("m.cl", m)
        .file(
            "main.cl",
            "(import [primitives [pure Int]])\n\
             (import [m [Lst.*]])\n\
             (defn main [] (primitives/pure (match (Cons 9 Nil) [(Cons h t) h Nil 0])))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(9);
}

// spec: spec/08-modules.md §8.5.2 field-accessor alias + §8.6.2 — AN-5 latent
// same-cluster `--run` defect: a bare field accessor `v` MUST resolve in the SAME
// cluster under `--run`. RED today: bare `v` is never resolved same-cluster
// (the live-only chain-follow misses the same-module staged alias) → `undefined
// variable: v`. Flips GREEN at commit-1 (the §3.5 primitive amendment).
// defect: class=wrong-scope-lookup locus=cranelisp-types/src/resolve.rs::chain_follow_committed (same-module Import hop reads LIVE table, misses the caller's staging view) found=S109 owner=/dev
#[test]
fn bare_field_accessor_same_cluster_run_mode() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [primitives [pure Int]])\n\
             (deftype Box [:Int v])\n\
             (defn main [] (primitives/pure (v (Box 7))))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(7);
}

// =============================================================================
// Sprint 109 — 0571.2 negatives (I1 + I2). `/review` proved these in the landed
// 0571 change-set (35153cf8). See the [historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md),
// S109 0571.2 negatives.
// =============================================================================

// spec: spec/08-modules.md §8.5.4 edge 4/5 — a retry after a FAILED auto-load
// MUST NOT falsely claim "module X has no member Y" (the member exists; the
// module never loaded). The real dependency compile error MUST surface (or the
// reference resolve once fixed), never a spurious no-member claim. RED today: the
// REPL caches the failed load as "loaded but empty", so the second `(broken/f)`
// says `module 'broken' has no member 'f'` — clobbering the real error.
// defect: class=error-swallow locus=src/session_v4 (a failed auto-load is cached as loaded-but-empty; the retry surfaces a false no-member claim instead of the real dep error) found=S109 owner=/dev
#[test]
fn failed_autoload_retry_does_not_claim_no_member_neg() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file(
            "broken.cl",
            "(import [primitives [Int]])\n(defn f [:Int x] :Int (nonexistent-thing x))\n",
        )
        .stdin("(broken/f 1)\n(broken/f 2)\n")
        .output();
    // The FIRST reference reports the real dependency compile error.
    assert!(
        out.stdout.contains("nonexistent-thing"),
        "the first reference MUST surface the real dep compile error; got:\n{}",
        out.stdout
    );
    // The retry MUST NOT falsely claim the module has no member `f`.
    assert!(
        !out.stdout.contains("has no member 'f'"),
        "a retry after a FAILED auto-load MUST NOT falsely claim `module 'broken' \
         has no member 'f'` — `f` exists; the module failed to load (§8.5.4 edge \
         4/5); got:\n{}",
        out.stdout
    );
}

// --- I2 — concrete generic fn-value ref in non-Apply/non-Let positions -------
// FIXME 0585 (/qa owns the full value-position matrix); these are the three
// leaking cells (if / match / vector) authored as the REDs. `deftype`-free.

/// The generic-fn module: `gcount`/`gother` stay polymorphic (param inferred as
/// `(Vec _)`), so a value-position reference must be monomorphised check-side.
const I2_MATHX: &str = "(import [primitives [Int Vec vec-len]])\n\
     (defn gcount [xs] :Int (vec-len xs))\n\
     (defn gother [xs] :Int 0)\n";

// spec: spec/08-modules.md §8.5.4 edge 1 + spec/03-types.md §3.11.1 — a concrete
// generic fn-value reference in an `if` value position MUST resolve check-side (a
// mono minted at the inferred concrete type) or die check-side with the §3.11.1
// annotation-required error — NEVER reach codegen as `undefined variable`. RED
// today: it leaks the doubly-wrapped codegen error.
// defect: class=check-gate-leak locus=crates/cranelisp-typecheck (value-position generic ref in a non-Apply/non-Let position never mints a mono; leaks to backend) found=S109 owner=/dev
#[test]
fn fq_generic_value_ref_in_if_position_never_reaches_codegen() {
    let out = Cranelisp::new()
        .file("mathx.cl", I2_MATHX)
        .file(
            "main.cl",
            "(import [primitives [pure Bool]])\n\
             (defn main [] (primitives/pure ((if true mathx/gcount mathx/gother) [1 2 3])))\n",
        )
        .run("main.cl")
        .output();
    let text = combined(&out);
    assert_no_doubly_wrapped_codegen_leak(&text);
    if !out.status.success() {
        assert!(
            !text.contains("codegen"),
            "a concrete generic fn-value ref in `if` position MUST be decided \
             check-side (resolve or §3.11.1 annotation error), never leak to \
             codegen (I2, 0585); {text}"
        );
    }
}

// spec: spec/08-modules.md §8.5.4 edge 1 + spec/03-types.md §3.11.1 — same, in a
// `match`-arm value position (deftype-free: seeded `Option` scrutinee). RED today.
// defect: class=check-gate-leak locus=crates/cranelisp-typecheck (value-position generic ref in a match-arm position never mints a mono; leaks to backend) found=S109 owner=/dev
#[test]
fn fq_generic_value_ref_in_match_position_never_reaches_codegen() {
    let out = Cranelisp::new()
        .file("mathx.cl", I2_MATHX)
        .file(
            "main.cl",
            "(import [primitives [pure Option Some None]])\n\
             (defn main [] (primitives/pure\n\
               ((match (Some 0) [(Some _) mathx/gcount None mathx/gother]) [1 2 3])))\n",
        )
        .run("main.cl")
        .output();
    let text = combined(&out);
    assert_no_doubly_wrapped_codegen_leak(&text);
    if !out.status.success() {
        assert!(
            !text.contains("codegen"),
            "a concrete generic fn-value ref in a `match`-arm value position MUST \
             be decided check-side, never leak to codegen (I2, 0585); {text}"
        );
    }
}

// spec: spec/08-modules.md §8.5.4 edge 1 + spec/03-types.md §3.11.1 — same, as a
// VECTOR element used concretely (`(vec-get [gcount] 0)` applied). RED today.
// defect: class=check-gate-leak locus=crates/cranelisp-typecheck (value-position generic ref as a vector element never mints a mono; leaks to backend) found=S109 owner=/dev
#[test]
fn fq_generic_value_ref_in_vector_position_never_reaches_codegen() {
    let out = Cranelisp::new()
        .file("mathx.cl", I2_MATHX)
        .file(
            "main.cl",
            "(import [primitives [pure Vec vec-get]])\n\
             (defn main [] (primitives/pure (match (vec-get [mathx/gcount] 0) [primitives/None -91 (primitives/Some f) (f [1 2 3])])))\n",
        )
        .run("main.cl")
        .output();
    let text = combined(&out);
    assert_no_doubly_wrapped_codegen_leak(&text);
    if !out.status.success() {
        assert!(
            !text.contains("codegen"),
            "a concrete generic fn-value ref as a vector element MUST be decided \
             check-side, never leak to codegen (I2, 0585); {text}"
        );
    }
}

// =============================================================================
// §8.8.1 / §8.10.2 — the implicit prelude import is a dependency (PD-1)
// =============================================================================

/// `prelude.cl` imports `x`, whose `one` gives 3. `x.cl` references `prelude`
/// only when `opt_out` adds the null import. `main.cl` returns `(x/one)`.
fn prelude_importing_x(opt_out: bool) -> Cranelisp {
    let x = if opt_out {
        "(import [prelude []])\n(defn one [] 3)\n"
    } else {
        "(defn one [] 3)\n"
    };
    Cranelisp::new()
        .prelude("(export [primitives [*]])\n(import [x [one]])\n")
        .file("x.cl", x)
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(defn main [] (primitives/pure (x/one)))\n",
        )
        .user("")
        .timeout(Duration::from_secs(15))
}

/// Whether some line of `text` reports a circular dependency naming both
/// `prelude` and `x` as whole words.
fn names_prelude_x_cycle(text: &str) -> bool {
    text.lines().any(|line| {
        line.trim_end()
            .ends_with("circular dependency detected: x -> prelude -> x")
    }) && (text.contains("[errors: x.cl]") || text.contains("module 'x' failed:"))
}

/// Each fresh-load mode's output for the project, with whether `(x/one)` was
/// evaluated to 3: the exit code under `--run` and `--link`, turn 1 in the REPL.
fn prelude_importing_x_in_every_mode(opt_out: bool) -> Vec<(&'static str, bool, String)> {
    let exits_3 = |out: &helpers::e2e::CrOutput| out.status.code() == Some(3);
    let run = prelude_importing_x(opt_out).run("main.cl").output();
    let link = prelude_importing_x(opt_out)
        .link_then_run("main.cl")
        .output();
    let repl = prelude_importing_x(opt_out)
        .repl()
        .stdin("(x/one)\n/quit\n")
        .output();
    let repl_gives_3 = repl
        .stdout
        .split("user>")
        .nth(1)
        .is_some_and(|turn| turn.contains(":primitives/Int 3"));
    let described =
        |out: &helpers::e2e::CrOutput| format!("status {:?}\n{}", out.status.code(), combined(out));
    vec![
        ("--run", exits_3(&run), described(&run)),
        ("--link", exits_3(&link), described(&link)),
        ("REPL startup", repl_gives_3, described(&repl)),
    ]
}

// spec: spec/08-modules.md §8.8.1 and §8.10.2 — the implicit prelude import is a
// dependency on `prelude`, so `x`, which the prelude imports and whose source
// does not reference `prelude`, closes `prelude -> x -> prelude`. The cycle MUST
// be reported naming both modules, and `(x/one)` is not evaluated, in `--run`,
// `--link` and REPL startup alike. `x` uses no prelude name, so the rejection
// cannot rest on use.
#[test]
fn prelude_dependency_without_opt_out_neg_rejected_as_cycle_in_every_mode() {
    let mut violated = Vec::new();
    for (mode, evaluated, output) in prelude_importing_x_in_every_mode(false) {
        let mut legs = Vec::new();
        if !names_prelude_x_cycle(&output) {
            legs.push("the cycle naming `prelude` and `x` is reported");
        }
        if evaluated {
            legs.push("`(x/one)` is not evaluated");
        }
        if !legs.is_empty() {
            violated.push(format!("{mode}: {}\n{output}", legs.join("; ")));
        }
    }
    assert!(
        violated.is_empty(),
        "violated:\n- {}",
        violated.join("\n- ")
    );
}

// spec: spec/08-modules.md §8.8.1 and §8.3.7 — control: the same project with
// `(import [prelude []])` in `x.cl`. The null import suppresses the implicit
// import and loads nothing, so there is no cycle, and `(x/one)` gives 3 in
// `--run`, `--link` and REPL startup alike.
#[test]
fn prelude_dependency_with_null_import_runs_in_every_mode_control() {
    let violated: Vec<String> = prelude_importing_x_in_every_mode(true)
        .into_iter()
        .filter(|(_, gives_3, _)| !gives_3)
        .map(|(mode, _, output)| format!("{mode}: `(x/one)` gives 3\n{output}"))
        .collect();
    assert!(
        violated.is_empty(),
        "violated:\n- {}",
        violated.join("\n- ")
    );
}

// =============================================================================
// PF-1 — a dependency that does not parse is located in its own file (batch)
// =============================================================================

/// The file named by a diagnostic's leading `<file>:<line>:<col>: ` location,
/// or `None` for a line without one.
fn diagnostic_file(line: &str) -> Option<&str> {
    let (location, _) = line.split_once(": ")?;
    let mut parts = location.rsplitn(3, ':');
    let numeric = |p: Option<&str>| p.is_some_and(|s| s.parse::<u32>().is_ok());
    if numeric(parts.next()) && numeric(parts.next()) {
        parts.next()
    } else {
        None
    }
}

/// `--run main.cl` exits 1, and its located diagnostics name `dependency`'s
/// file and never the entry `main.cl`.
fn assert_run_locates_failure_in(out: &helpers::e2e::CrOutput, dependency: &str) {
    let files: Vec<&str> = out.stderr.lines().filter_map(diagnostic_file).collect();
    assert!(
        out.status.code() == Some(1) && files.contains(&dependency) && !files.contains(&"main.cl"),
        "`--run main.cl` must exit 1 with the parse failure located in \
         `{dependency}`, not in the entry `main.cl`; located files: {files:?}\n\
         --- exit {:?}\n--- stderr:\n{}",
        out.status.code(),
        out.stderr
    );
}

// spec: repl/spec/05-error-presentation.md §5.1 Error Format — item 2, the
// source location: under `--run`, an imported `lib.cl` that does not parse is
// reported at a location in `lib.cl`, not in the entry `main.cl`, and the run
// exits 1. Design: repl-lifecycle §1.3.1, a dependency that fails before it
// registers (PF-1), Batch.
// Pre-fix (binary `5dddfaf4…`, this cell run by `test` on 2026-10-02; QA's
// REPL faces in `.local/qa-s122-6b-lock2/observed-parse-faces.txt`):
// `main.cl:1:1: error: module error at 0..40: module 'main' failed: parse error
// at 0..40: unclosed '('`.
#[test]
fn run_unparseable_imported_module_is_located_in_its_file() {
    let out = Cranelisp::new()
        .file("lib.cl", "(defn inc1 [x] (primitives/add-i64 x 1)\n")
        .file(
            "main.cl",
            "(import [primitives [pure]])\n(import [lib [inc1]])\n(defn main [] (primitives/pure (inc1 1)))\n",
        )
        .run("main.cl")
        .output();
    assert_run_locates_failure_in(&out, "lib.cl");
}

// spec: repl/spec/05-error-presentation.md §5.1 Error Format — item 2: the
// prelude twin of the import cell. Under `--run`, a project `prelude.cl` that
// does not parse, reached through the implicit prelude import
// (spec/08-modules.md §8.8.1), is reported at a location in `prelude.cl`, not
// in the entry `main.cl`, and the run exits 1. PF-1, Batch.
// Pre-fix (binary `5dddfaf4…`, this cell run by `test` on 2026-10-02):
// `main.cl:1:30: error: module error at 29..69: module 'main' failed: parse
// error at 29..69: unclosed '('`, the prelude's span read against the entry.
#[test]
fn run_unparseable_project_prelude_is_located_in_its_file() {
    let out = Cranelisp::new()
        .prelude("(export [primitives [pure]])\n(defn inc1 [x] (primitives/add-i64 x 1)\n")
        .file("main.cl", "(defn main [] (primitives/pure (inc1 1)))\n")
        .run("main.cl")
        .output();
    assert_run_locates_failure_in(&out, "prelude.cl");
}

// =============================================================================
// R2 — a dependency's load failure is located at its line in its own file
// (batch)
// =============================================================================
//
// The pre-fix outputs quoted below are the review's probes
// (`.local/review-s122-lock/probe2.py`) on a binary built 2026-10-01 22:50
// that is not retained; they survive only as quoted in
// `.local/s122-6a/review5-result.md`. These cells were written after the
// correction, so none of them was observed RED.

/// An entry `user.cl` whose `inc1` import from `lib` starts on line 3, so a
/// span taken from the entry cannot be mistaken for one in `lib.cl`.
const RS_USER: &str = ";; pad\n;; pad\n(import [lib [inc1]])\n(defn main [] (inc1 1))\n";

/// `--run user.cl` over `RS_USER` and `lib.cl` holding `lib`.
fn run_with_failing_lib(lib: &[u8]) -> helpers::e2e::CrOutput {
    let b = Cranelisp::new().user(RS_USER);
    let path = b.tmpdir_path().join("lib.cl");
    std::fs::write(&path, lib).unwrap_or_else(|e| panic!("write {}: {e}", path.display()));
    b.run("user.cl").output()
}

/// Whether the run exited 1 with a diagnostic whose location starts `prefix`.
fn exits_1_located_at(out: &helpers::e2e::CrOutput, prefix: &str) -> bool {
    out.status.code() == Some(1) && out.stderr.lines().any(|l| l.starts_with(prefix))
}

// spec: repl/spec/05-error-presentation.md §5.1 Error Format — item 2, the
// source location: under `--run`, an imported `lib.cl` that fails to parse on
// line 3 is reported at `lib.cl:3:`, and the run exits 1. RS-1.
// Pre-fix (review probe `run-lib-parse-line3`): `lib.cl:1:1 … parse error at
// 0..0`, the parse span zeroed.
#[test]
fn run_unparseable_imported_module_is_located_at_its_line() {
    let out = run_with_failing_lib(b"(defn a [] 1)\n\n(defn inc1 [x] (primitives/add-i64 x 1)\n");
    assert!(
        exits_1_located_at(&out, "lib.cl:3:"),
        "exit 1 with the parse failure located at `lib.cl:3:`\n--- exit {:?}\n--- stderr:\n{}",
        out.status.code(),
        out.stderr
    );
}

// spec: repl/spec/05-error-presentation.md §5.1 Error Format — item 2: under
// `--run`, an imported `lib.cl` that is not valid UTF-8 is reported at
// `lib.cl:1:1:`, an empty span at the file's start, and not at the import's
// span in `user.cl` (`23..33`); the run exits 1. RS-2.
// Pre-fix (review probe `run-lib-utf8`): the loader's import span was carried
// into `lib.cl`, "at 23..33".
#[test]
fn run_unreadable_imported_module_is_located_at_its_start() {
    let out = run_with_failing_lib(b"(defn inc1 [x] 1)\n\xff\n");
    assert!(
        exits_1_located_at(&out, "lib.cl:1:1:") && !out.stderr.contains("23..33"),
        "exit 1 with the read failure located at `lib.cl:1:1:` and without the \
         import's span `23..33`\n--- exit {:?}\n--- stderr:\n{}",
        out.status.code(),
        out.stderr
    );
}

// spec: repl/spec/05-error-presentation.md §5.1 Error Format — item 2: under
// `--run`, an imported `lib.cl` whose line 2 fails to typecheck is reported at
// `lib.cl:2:`, not in the entry with `lib.cl`'s offsets; the run exits 1.
// RS-3.
// Pre-fix (review probe `run-lib-type`, on an unpadded fixture): `user.cl:1:16`,
// the type error carrying no file.
#[test]
fn run_ill_typed_imported_module_is_located_at_its_line() {
    let out = run_with_failing_lib(b";; c\n(defn inc1 [x] (primitives/add-i64 x \"a\"))\n");
    assert!(
        exits_1_located_at(&out, "lib.cl:2:"),
        "exit 1 with the type failure located at `lib.cl:2:`\n--- exit {:?}\n--- stderr:\n{}",
        out.status.code(),
        out.stderr
    );
}

fn box_import_fixture(entry: &str) -> Cranelisp {
    Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .file(
            "lib.cl",
            "(deftype Box [:Int value])\n(defn mk [] (Box 7))\n(defn unbox [b] (Box.value b))\n",
        )
        .file("main.cl", entry)
        .cli_flag("--no-cache")
}

// spec: spec/08-modules.md §8.3.5 — unrenamed control for ACT-0997.
#[test]
fn box_import_unrenamed_control() {
    box_import_fixture(
        "(import [lib [Box]])\n(defn main [] (primitives/pure (lib/unbox (Box (Box.value (lib/mk))))))",
    )
    .run("main.cl")
    .output()
    .assert_exit(7);
}

// spec: spec/08-modules.md §8.3.5 — a renamed type keeps its canonical identity.
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs found=S122 owner=/dev fixed=S124/42e6d929
// ACT-0997; control: box_import_unrenamed_control.
#[test]
fn box_import_renamed_binds_canonical_type() {
    box_import_fixture(
        "(import [lib [(Box B)]])\n(defn main [] (primitives/pure (lib/unbox (B (B.value (lib/mk))))))",
    )
    .run("main.cl")
    .output()
    .assert_exit(7);
}

// spec: spec/08-modules.md §8.3.5 — a self-rename is valid.
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs found=S122 owner=/dev fixed=S124/42e6d929
// ACT-0997; control: box_import_unrenamed_control.
#[test]
fn box_import_self_rename_is_accepted() {
    box_import_fixture(
        "(import [lib [(Box Box)]])\n(defn main [] (primitives/pure (Box.value (Box 7))))",
    )
    .run("main.cl")
    .output()
    .assert_exit(7);
}

fn export_cycle_fixture() -> Cranelisp {
    Cranelisp::new()
        .file("c.cl", "(defn k [] 7)")
        .file("a.cl", "(export [c [k]]) (export [b [g]]) (defn f [] 1)")
        .file("b.cl", "(defn g [] (a/k))")
        .user("(defn run [] (b/g))")
        .file(
            "main.cl",
            "(import [primitives [pure]]) (defn main [] (primitives/pure (b/g)))",
        )
        .cli_flag("--no-cache")
}

// spec: spec/08-modules.md §8.10.1–§8.10.3 — export edges close cycles too.
// defect: class=error-swallow locus=src/process_form/dependency.rs::handle_export found=S122 owner=/dev fixed=S124/870aacd8
// ACT-1016 face 2 formerly swallowed an export-closed cycle; control: export_dependency_without_cycle_control.
#[test]
fn export_closed_cycle_run_reports_cycle_neg() {
    let out = export_cycle_fixture().run("main.cl").output();
    let text = combined(&out);
    assert!(
        out.status.code() == Some(1)
            && text.contains("circular")
            && (text.contains("a -> b -> a") || text.contains("b -> a -> b"))
            && !text.contains("not found in module"),
        "export-closed a/b cycle must report circular dependency, not unresolved name; {text}"
    );
}

// spec: spec/08-modules.md §8.10.1–§8.10.3 — startup observes export cycles.
// defect: class=error-swallow locus=src/process_form/dependency.rs::handle_export found=S122 owner=/dev fixed=S124/870aacd8
// ACT-1016 face 2 formerly swallowed an export-closed cycle; control: export_dependency_without_cycle_control.
#[test]
fn export_closed_cycle_startup_reports_cycle_neg() {
    let out = export_cycle_fixture().repl().stdin("/quit\n").output();
    let text = combined(&out);
    assert!(
        text.contains("circular")
            && (text.contains("a -> b -> a") || text.contains("b -> a -> b"))
            && !text.contains("not found in module"),
        "startup must report the export-closed a/b cycle, not unresolved name; {text}"
    );
}

// spec: spec/08-modules.md §8.10.1 — acyclic re-export control for ACT-1016.
#[test]
fn export_dependency_without_cycle_control() {
    export_cycle_fixture()
        .file("a.cl", "(export [c [k]]) (defn f [] 1)")
        .run("main.cl")
        .output()
        .assert_exit(7);
}

fn impl_head_diagnostic(head: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .prelude("(export [primitives [*]]) (deftrait T (m [x] Bool))")
        .file(
            "tm.cl",
            "(import [prelude []]) (import [primitives [*]]) (deftrait T (m [x] primitives/Int))",
        )
        .file(
            "main.cl",
            &format!("(import [tm [T]]) (impl {head} Int (defn m [x] x)) (defn main [] (primitives/pure 0))"),
        )
        .run("main.cl")
        .cli_flag("--no-cache")
        .output()
}

// spec: spec/07-traits.md §7.4; spec/08-modules.md §8.6.5 — unknown-head control.
#[test]
fn impl_unknown_trait_diagnostic_control() {
    let out = impl_head_diagnostic("MissingTrait");
    assert_eq!(out.status.code(), Some(1), "{}", combined(&out));
    assert!(
        out.stderr.contains("unknown trait: MissingTrait"),
        "{}",
        combined(&out)
    );
}

// spec: spec/08-modules.md §8.6.5 — ambiguity names all surviving canonicals.
// defect: class=error-swallow locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::resolve_impl_trait_ref found=S122 owner=/dev
// ACT-1001 P-3; control: impl_unknown_trait_diagnostic_control.
#[test]
fn impl_ambiguous_trait_names_both_candidates_neg() {
    let out = impl_head_diagnostic("T");
    let text = combined(&out);
    assert!(
        out.status.code() == Some(1)
            && text.contains("ambiguous")
            && text.contains("prelude/T")
            && text.contains("tm/T")
            && !text.contains("unknown trait"),
        "ambiguous impl head must name prelude/T and tm/T, not unknown trait; {text}"
    );
}

fn failed_import_diagnostic(fail: bool) -> Cranelisp {
    let helper = if fail {
        "(defn f [] (primitives/add-i64 true 1))"
    } else {
        "(defn f [] 2)"
    };
    Cranelisp::new()
        .file("helper.cl", helper)
        .file("main.cl", "; distinct reference location\n\n(import [helper [f]])\n(defn main [] (primitives/pure (f)))\n")
}

// spec: spec/08-modules.md §8.10.3 — ACT-1017 control imports a non-failed module.
#[test]
fn non_failed_import_diagnostic_control() {
    failed_import_diagnostic(false)
        .link_then_run("main.cl")
        .output()
        .assert_exit(2);
    failed_import_diagnostic(false)
        .run("main.cl")
        .output()
        .assert_exit(2)
        .assert_stderr_empty();
}

// spec: repl/spec/05-error-presentation.md §5.5 — at most one located category prefix per diagnostic.
// defect: class=error-swallow locus=src/scheduler.rs::refuse_failed_dependency_locked found=S122 owner=/dev fixed=S123/f5822487
// Before W1, the failed-import diagnostic repeated its located category prefix.
// ACT-1017 prefix; control: non_failed_import_diagnostic_control.
#[test]
fn failed_import_has_one_located_prefix_neg() {
    let out = failed_import_diagnostic(true).link("main.cl").output();
    assert_eq!(out.status.code(), Some(1), "{}", combined(&out));
    assert!(
        out.stderr.contains("type mismatch"),
        "must reach dependency refusal; {}",
        combined(&out)
    );
    let prefix =
        regex::Regex::new(r"(?:module|type) error (?:in [^\n]+?: )?at \d+\.\.\d+:").unwrap();
    for line in out
        .stderr
        .lines()
        .filter(|line| line.contains("type mismatch"))
    {
        assert!(
            prefix.find_iter(line).count() <= 1,
            "failed-import diagnostic must have at most one located prefix; {line}"
        );
    }
}

// spec: repl/spec/05-error-presentation.md §5.1 — source location belongs to the named file.
// defect: class=error-swallow locus=src/scheduler.rs::refuse_failed_dependency_locked found=S122 owner=/dev fixed=S122/aed0fcb1
// ACT-1017 location regression guard; control: non_failed_import_diagnostic_control. The helper
// fails on line 1; main's import is line 3. Either may locate the refusal with
// its own file, but the helper's offset must not be rendered inside main.cl.
#[test]
fn failed_import_location_belongs_to_named_file_neg() {
    let out = failed_import_diagnostic(true).link("main.cl").output();
    assert_eq!(out.status.code(), Some(1), "{}", combined(&out));
    assert!(
        out.stderr.contains("type mismatch"),
        "must reach dependency refusal; {}",
        combined(&out)
    );
    assert!(
        out.stderr
            .lines()
            .any(|line| line.starts_with("main.cl:3:1:") || line.starts_with("helper.cl:1:")),
        "failed-import location must name helper.cl:1 or main.cl:3:1; {}",
        combined(&out)
    );
    assert!(
        out.stderr
            .lines()
            .filter(|line| line.starts_with("main.cl:"))
            .all(|line| line.starts_with("main.cl:3:")),
        "failed helper's offset must not be rendered inside main.cl; {}",
        combined(&out)
    );
}

// K-7 / ACT-1055 and K-8 / ACT-1056; allocation: plan/s123-evidence-delta.md §8.10.
fn member_import_fixture() -> Cranelisp {
    Cranelisp::new().file(
        "mathx.cl",
        "(deftype Shade Red Blue)\n\
         (deftrait Seven (seven [x] primitives/Int))\n\
         (impl Seven primitives/Int (defn seven [x] 7))\n\
         (defn square [x] (primitives/mul-i64 x x))\n\
         (defn cube [x] (primitives/mul-i64 x (primitives/mul-i64 x x)))",
    )
}

fn assert_member_import_result(import: &str, body: &str, expected: i32) {
    let out = member_import_fixture()
        .file(
            "app.cl",
            &format!("{import}\n(defn main [] (primitives/pure {body}))"),
        )
        .run("app.cl")
        .output();
    if out.status.code() != Some(expected) {
        let diagnostic = format!("{}{}", out.stdout, out.stderr);
        assert!(
            diagnostic.contains("undefined variable")
                || diagnostic.contains("unknown constructor in pattern"),
            "member-import RED must be armed at name resolution: {diagnostic}"
        );
    }
    out.assert_exit(expected);
}

// spec: spec/08-modules.md §8.3.11 — selective members enter bare scope
// defect: class=wrong-reject locus=src/imports.rs::collect_specific found=S123 owner=/dev fixed=S124/42e6d929
#[test]
fn selective_member_ctor_binds_bare_value_and_pattern() {
    assert_member_import_result(
        "(import [mathx [Shade.Blue]])",
        "(match Blue [Blue 7 _ 0])",
        7,
    );
}

// spec: spec/08-modules.md §8.3.11 — selective members enter bare scope
// defect: class=wrong-reject locus=src/imports.rs::collect_specific found=S123 owner=/dev fixed=S124/42e6d929
#[test]
fn selective_member_trait_method_binds_bare_name() {
    assert_member_import_result("(import [mathx [Seven.seven]])", "(seven 1)", 7);
}

// spec: spec/08-modules.md §8.3.11 — a selective member does not bind its parent or siblings
#[test]
fn selective_member_does_not_bind_sibling_neg() {
    let out = member_import_fixture()
        .file(
            "app.cl",
            "(import [mathx [Shade.Blue]])\n(defn main [] (primitives/pure (match Red [_ 0])))",
        )
        .run("app.cl")
        .output();
    assert!(
        !out.status.success(),
        "unexpected acceptance: {}{}",
        out.stdout,
        out.stderr
    );
    let diagnostic = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diagnostic.contains("undefined variable: Red"),
        "wrong refusal: {diagnostic}"
    );
}

// spec: spec/08-modules.md §8.3.11 — a selective member does not bind its parent or siblings
#[test]
fn selective_member_does_not_bind_parent_dotted_member_neg() {
    let out = member_import_fixture()
        .file("app.cl", "(import [mathx [Shade.Blue]])\n(defn main [] (primitives/pure (match Shade.Blue [_ 0])))")
        .run("app.cl").output();
    assert!(
        !out.status.success(),
        "unexpected acceptance: {}{}",
        out.stdout,
        out.stderr
    );
    let diagnostic = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diagnostic.contains("undefined variable: Shade.Blue"),
        "wrong refusal: {diagnostic}"
    );
}

// spec: spec/08-modules.md §8.3.11 — a selective member does not bind its parent or siblings
#[test]
fn selective_member_does_not_bind_parent_type_neg() {
    let out = member_import_fixture()
        .file("app.cl", "(import [mathx [Shade.Blue]])\n(defn main [] (primitives/pure (let [x :Shade mathx/Shade.Blue] 0)))")
        .run("app.cl").output();
    assert!(
        !out.status.success(),
        "unexpected acceptance: {}{}",
        out.stdout,
        out.stderr
    );
    let diagnostic = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diagnostic.contains("unknown type `Shade`"),
        "wrong refusal: {diagnostic}"
    );
}

// spec: spec/08-modules.md §8.3.11 — member glob control for selective imports
#[test]
fn selective_member_glob_control() {
    assert_member_import_result("(import [mathx [Shade.*]])", "(match Blue [Blue 7 _ 0])", 7);
}

// spec: spec/08-modules.md §8.3.11 — each names-list entry contributes its bindings
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_names_list found=S123 owner=/dev fixed=S124/42e6d929
#[test]
fn mixed_parent_and_member_glob_keeps_both() {
    assert_member_import_result(
        "(import [mathx [Shade Shade.*]])",
        "(match Shade.Blue [Blue 7 _ 0])",
        7,
    );
}

// spec: spec/08-modules.md §8.3.11 — each names-list entry contributes its bindings
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_names_list found=S123 owner=/dev fixed=S124/42e6d929
#[test]
fn mixed_member_glob_and_function_keeps_both() {
    assert_member_import_result(
        "(import [mathx [Shade.* square]])",
        "(match Blue [Blue (square 7) _ 0])",
        49,
    );
}

// spec: spec/08-modules.md §8.3.11 — each names-list entry contributes its bindings
#[test]
fn mixed_member_glob_two_specs_control() {
    assert_member_import_result(
        "(import [mathx [Shade] mathx [Shade.*]])",
        "(match Shade.Blue [Blue 7 _ 0])",
        7,
    );
}

fn export_fixture(export: &str, body: &str) -> helpers::e2e::CrOutput {
    member_import_fixture()
        .file("api.cl", &format!("{export}\n(defn marker [] 1)"))
        .file(
            "app.cl",
            &format!("(import [api [*]])\n(defn main [] (primitives/pure {body}))"),
        )
        .run("app.cl")
        .output()
}

fn assert_export_result(export: &str, body: &str, expected: i32) {
    let out = export_fixture(export, body);
    if out.status.code() != Some(expected) {
        let diagnostic = format!("{}{}", out.stdout, out.stderr);
        assert!(
            diagnostic.contains("expected symbol for export module path")
                || diagnostic.contains("undefined variable"),
            "export RED must be armed at mount parsing or name resolution: {diagnostic}"
        );
    }
    out.assert_exit(expected);
}

// spec: spec/08-modules.md §8.4, §8.4.4, §8.3.11 — export bindings and public mounts
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_export_entries found=S123 owner=/dev fixed=S124/42e6d929
#[test]
fn export_mount_reexports_and_exposes_unlisted_member() {
    assert_export_result(
        "(export [(mathx math) [square]])",
        "(primitives/add-i64 (square 3) (api.math/cube 2))",
        17,
    );
}

// spec: spec/08-modules.md §8.4, §8.4.4, §8.3.11 — export bindings and public mounts
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_export_entries found=S123 owner=/dev fixed=S124/42e6d929
#[test]
fn export_mount_only_exposes_qualified_member() {
    assert_export_result("(export [(mathx math) []])", "(api.math/square 7)", 49);
}

// spec: spec/08-modules.md §8.4, §8.4.4, §8.3.11 — export bindings and public mounts
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_names_list found=S123 owner=/dev fixed=S124/42e6d929
#[test]
fn export_mixed_member_glob_keeps_function() {
    assert_export_result(
        "(export [mathx [Shade.* square]])",
        "(match Blue [Blue (square 7) _ 0])",
        49,
    );
}

// spec: spec/08-modules.md §8.4, §8.4.4, §8.3.11 — export bindings and public mounts
#[test]
fn export_unmounted_control() {
    assert_export_result("(export [mathx [square]])", "(square 7)", 49);
}

// spec: spec/08-modules.md §8.4.4 — mount-only export adds no bare names
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_export_entries found=S123 owner=/dev fixed=S124/42e6d929
#[test]
fn export_mount_only_does_not_reexport_bare_names_neg() {
    let out = export_fixture("(export [(mathx math) []])", "(square 7)");
    assert!(
        !out.status.success(),
        "unexpected bare re-export: {}{}",
        out.stdout,
        out.stderr
    );
    let diagnostic = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diagnostic.contains("undefined variable: square"),
        "must load the mount and reject only the bare name: {diagnostic}"
    );
}

fn s124_projection_modules() -> Cranelisp {
    Cranelisp::new().file("mathx.cl", r#"(import [primitives [*]]) (deftype Shade Blue Dark) (deftype Hue Red Green) (defn square [n] (mul-i64 n n)) (defn y [] 7) (defn x [] 3)"#).file("api.cl", "(export [mathx [(square sq)]])").file("api0.cl", "(export [mathx [square]])").file("broken.cl", "(defn malformed [")
}

fn s124_module_value(cr: Cranelisp, src: &str, expected: i32, mode: &str) {
    let out = match mode {
        "run" => cr.file("p.cl", src).run("p.cl").output(),
        "link" => cr.file("p.cl", src).link_then_run("p.cl").output(),
        _ => cr
            .file("p.cl", src)
            .cli_flag("p.cl")
            .stdin("(main)\n")
            .output(),
    };
    let diag = format!("{}{}", out.stdout, out.stderr);
    if mode == "repl" {
        assert!(
            out.status.success() && out.stdout.contains(&format!(":primitives/Int {expected}")),
            "{diag}"
        );
    } else {
        assert_eq!(out.status.code(), Some(expected), "{diag}");
    }
    assert!(
        !diag.contains("[errors:") && !diag.contains("undefined function"),
        "{diag}"
    );
}

// spec: spec/08-modules.md §8.4 — S124 r2_a
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_names_list found=S124 owner=/dev fixed=S124/42e6d929
#[test]
fn s124_modules_r2_a_run() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [Shade.* Hue.*]]) (defn main [] (primitives/pure (match Dark [Dark (match Red [Red 49 _ 99]) _ 98])))"#,
        49,
        "run",
    );
}

// spec: spec/08-modules.md §8.4 — S124 r2_a
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_names_list found=S124 owner=/dev fixed=S124/42e6d929
#[test]
fn s124_modules_r2_a_link() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [Shade.* Hue.*]]) (defn main [] (primitives/pure (match Dark [Dark (match Red [Red 49 _ 99]) _ 98])))"#,
        49,
        "link",
    );
}

// spec: spec/08-modules.md §8.4 — S124 r2_a
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_names_list found=S124 owner=/dev fixed=S124/42e6d929
#[test]
fn s124_modules_r2_a_repl() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [Shade.* Hue.*]]) (defn main [] (primitives/pure (match Dark [Dark (match Red [Red 49 _ 99]) _ 98])))"#,
        49,
        "repl",
    );
}

// spec: spec/08-modules.md §8.4 — S124 r2_b
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_names_list found=S124 owner=/dev fixed=S124/42e6d929
#[test]
fn s124_modules_r2_b_run() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [(square sq)]]) (defn main [] (primitives/pure (sq 7)))"#,
        49,
        "run",
    );
}

// spec: spec/08-modules.md §8.4 — S124 r2_b
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_names_list found=S124 owner=/dev fixed=S124/42e6d929
#[test]
fn s124_modules_r2_b_link() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [(square sq)]]) (defn main [] (primitives/pure (sq 7)))"#,
        49,
        "link",
    );
}

// spec: spec/08-modules.md §8.4 — S124 r2_b
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_names_list found=S124 owner=/dev fixed=S124/42e6d929
#[test]
fn s124_modules_r2_b_repl() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [(square sq)]]) (defn main [] (primitives/pure (sq 7)))"#,
        49,
        "repl",
    );
}

// spec: spec/08-modules.md §8.4 — S124 r2_c
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_export_entries found=S124 owner=/dev fixed=S124/42e6d929
#[test]
fn s124_modules_r2_c_run() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [api [sq]]) (defn main [] (primitives/pure (sq 7)))"#,
        49,
        "run",
    );
}

// spec: spec/08-modules.md §8.4 — S124 r2_c
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_export_entries found=S124 owner=/dev fixed=S124/42e6d929
#[test]
fn s124_modules_r2_c_link() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [api [sq]]) (defn main [] (primitives/pure (sq 7)))"#,
        49,
        "link",
    );
}

// spec: spec/08-modules.md §8.4 — S124 r2_c
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/module_extract.rs::parse_export_entries found=S124 owner=/dev fixed=S124/42e6d929
#[test]
fn s124_modules_r2_c_repl() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [api [sq]]) (defn main [] (primitives/pure (sq 7)))"#,
        49,
        "repl",
    );
}

// spec: spec/08-modules.md §8.4 — S124 r2_control
#[test]
fn s124_modules_r2_control_run() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [api0 [square]]) (defn main [] (primitives/pure (square 7)))"#,
        49,
        "run",
    );
}

// spec: spec/08-modules.md §8.4 — S124 r2_control
#[test]
fn s124_modules_r2_control_link() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [api0 [square]]) (defn main [] (primitives/pure (square 7)))"#,
        49,
        "link",
    );
}

// spec: spec/08-modules.md §8.4 — S124 r2_control
#[test]
fn s124_modules_r2_control_repl() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [api0 [square]]) (defn main [] (primitives/pure (square 7)))"#,
        49,
        "repl",
    );
}

// spec: spec/08-modules.md §8.4 — S124 dup
#[test]
fn s124_modules_dup_run() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [Shade.Blue Shade.*]]) (defn main [] (primitives/pure (match Blue [Blue 49 _ 99])))"#,
        49,
        "run",
    );
}

// spec: spec/08-modules.md §8.4 — S124 dup
#[test]
fn s124_modules_dup_link() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [Shade.Blue Shade.*]]) (defn main [] (primitives/pure (match Blue [Blue 49 _ 99])))"#,
        49,
        "link",
    );
}

// spec: spec/08-modules.md §8.4 — S124 dup
#[test]
fn s124_modules_dup_repl() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [Shade.Blue Shade.*]]) (defn main [] (primitives/pure (match Blue [Blue 49 _ 99])))"#,
        49,
        "repl",
    );
}

// spec: spec/08-modules.md §8.4 — S124 dup_glob_control
#[test]
fn s124_modules_dup_glob_control_run() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [Shade.*]]) (defn main [] (primitives/pure (match Blue [Blue 49 _ 99])))"#,
        49,
        "run",
    );
}

// spec: spec/08-modules.md §8.4 — S124 dup_glob_control
#[test]
fn s124_modules_dup_glob_control_link() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [Shade.*]]) (defn main [] (primitives/pure (match Blue [Blue 49 _ 99])))"#,
        49,
        "link",
    );
}

// spec: spec/08-modules.md §8.4 — S124 dup_glob_control
#[test]
fn s124_modules_dup_glob_control_repl() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [Shade.*]]) (defn main [] (primitives/pure (match Blue [Blue 49 _ 99])))"#,
        49,
        "repl",
    );
}

// spec: spec/08-modules.md §8.4 — S124 dup_dotted
#[test]
fn s124_modules_dup_dotted_run() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [Shade.Blue]]) (defn main [] (primitives/pure (match Blue [Blue 49 _ 99])))"#,
        49,
        "run",
    );
}

// spec: spec/08-modules.md §8.4 — S124 dup_dotted
#[test]
fn s124_modules_dup_dotted_link() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [Shade.Blue]]) (defn main [] (primitives/pure (match Blue [Blue 49 _ 99])))"#,
        49,
        "link",
    );
}

// spec: spec/08-modules.md §8.4 — S124 dup_dotted
#[test]
fn s124_modules_dup_dotted_repl() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(import [mathx [Shade.Blue]]) (defn main [] (primitives/pure (match Blue [Blue 49 _ 99])))"#,
        49,
        "repl",
    );
}

// spec: spec/08-modules.md §8.4 — S124 exp0
#[test]
fn s124_modules_exp0_run() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(export [broken []]) (defn main [] (primitives/pure 49))"#,
        49,
        "run",
    );
}

// spec: spec/08-modules.md §8.4 — S124 exp0
#[test]
fn s124_modules_exp0_link() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(export [broken []]) (defn main [] (primitives/pure 49))"#,
        49,
        "link",
    );
}

// spec: spec/08-modules.md §8.4 — S124 exp0
#[test]
fn s124_modules_exp0_repl() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(export [broken []]) (defn main [] (primitives/pure 49))"#,
        49,
        "repl",
    );
}

// spec: spec/08-modules.md §8.4 — S124 exp0_control
#[test]
fn s124_modules_exp0_control_run() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(export [mathx []]) (defn main [] (primitives/pure 49))"#,
        49,
        "run",
    );
}

// spec: spec/08-modules.md §8.4 — S124 exp0_control
#[test]
fn s124_modules_exp0_control_link() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(export [mathx []]) (defn main [] (primitives/pure 49))"#,
        49,
        "link",
    );
}

// spec: spec/08-modules.md §8.4 — S124 exp0_control
#[test]
fn s124_modules_exp0_control_repl() {
    let cr = s124_projection_modules();
    s124_module_value(
        cr,
        r#"(export [mathx []]) (defn main [] (primitives/pure 49))"#,
        49,
        "repl",
    );
}

fn s124_super_reexport(mode: &str, cycle: bool) {
    let cr = Cranelisp::new();
    let cr = if cycle {
        cr.file("p.cl", "(mod child (export [super [x]])) (defn x [] 49) (defn main [] (primitives/pure (p.child/x)))")
    } else {
        cr.file("p.cl", "(mod child) (defn x [] 49)")
            .file("p/child.cl", "(export [super [x]])")
            .file("app.cl", "(import [p.child [x]]) (defn main [] (primitives/pure (if (primitives/eq-i64 (x) 49) (p.child/x) 99)))")
    };
    let entry = if cycle { "p.cl" } else { "app.cl" };
    let out = match mode {
        "run" => cr.run(entry).output(),
        "link" => cr.link_then_run(entry).output(),
        _ => cr.cli_flag(entry).stdin("(main)\n/quit\n").output(),
    };
    let text = combined(&out);
    if cycle {
        assert!(
            text.contains("circular")
                && (text.contains("p -> p.child -> p") || text.contains("p.child -> p -> p.child"))
                && !text.contains("not found in module"),
            "ACT-1016: the parent/child cycle must be named as a circular dependency; {text}"
        );
        if mode != "repl" {
            out.assert_exit(1);
        }
    } else if mode == "repl" {
        out.assert_ok()
            .assert_stdout_contains(":primitives/Int 49")
            .assert_stdout_does_not_contain("[errors:");
    } else {
        out.assert_exit(49);
    }
}

// spec: spec/08-modules.md §8.4 — T-SUP: imported and qualified super re-export
#[test]
fn s124_modules_super_run() {
    s124_super_reexport("run", false);
}

// spec: spec/08-modules.md §8.4 — T-SUP: imported and qualified super re-export
#[test]
fn s124_modules_super_link() {
    s124_super_reexport("link", false);
}

// spec: spec/08-modules.md §8.4 — T-SUP: imported and qualified super re-export
#[test]
fn s124_modules_super_repl() {
    s124_super_reexport("repl", false);
}

// spec: spec/08-modules.md §8.5.4 item 6 — ACT-1016 super-export cycle; acyclic control: s124_modules_super_run
// defect: class=error-swallow locus=src/process_form/dependency.rs::handle_export found=S124 owner=/dev fixed=S124/870aacd8
#[test]
fn s124_modules_super_cycle_neg_run() {
    s124_super_reexport("run", true);
}

// spec: spec/08-modules.md §8.5.4 item 6 — ACT-1016 super-export cycle; acyclic control: s124_modules_super_link
// defect: class=error-swallow locus=src/process_form/dependency.rs::handle_export found=S124 owner=/dev fixed=S124/870aacd8
#[test]
fn s124_modules_super_cycle_neg_link() {
    s124_super_reexport("link", true);
}

// spec: spec/08-modules.md §8.5.4 item 6 — ACT-1016 super-export cycle; acyclic control: s124_modules_super_repl
// defect: class=error-swallow locus=src/process_form/dependency.rs::handle_export found=S124 owner=/dev fixed=S124/870aacd8
#[test]
fn s124_modules_super_cycle_neg_repl() {
    s124_super_reexport("repl", true);
}

// spec: spec/08-modules.md §8.6.4 — T-ALIAS
// defect: class=silent-accept locus=src/imports.rs::import_alias_writer found=S122 owner=/dev fixed=S124/42e6d929
#[test]
fn s124_modules_alias_conflict_file() {
    let out = Cranelisp::new()
        .file("a.cl", "(defn v [] 1)")
        .file("b.cl", "(defn v [] 2)")
        .file(
            "p.cl",
            "(import [(a z) []])\n(import [(b z) []])\n(defn main [] (primitives/pure (z/v)))",
        )
        .run("p.cl")
        .output();
    assert!(
        !out.status.success(),
        "conflicting aliases accepted: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(out.stderr.contains("p.cl:2:"), "{}", out.stderr);
}

// spec: spec/08-modules.md §8.6.4 — T-ALIAS, later turn
// defect: class=silent-accept locus=src/imports.rs::import_alias_writer found=S122 owner=/dev fixed=S124/42e6d929
#[test]
fn s124_modules_alias_conflict_turn() {
    let out = Cranelisp::new()
        .file("a.cl", "(defn v [] 1)")
        .file("b.cl", "(defn v [] 2)")
        .stdin("(import [(a z) []])\n(import [(b z) []])\n(z/v)\n")
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains("error"),
        "conflicting aliases accepted: {}",
        out.stdout
    );
    out.assert_stdout_contains(":primitives/Int 1")
        .assert_stdout_does_not_contain(":primitives/Int 2");
}

// spec: spec/08-modules.md §8.6.4 — T-ALIAS distinct-name control
#[test]
fn s124_modules_alias_distinct_control() {
    s124_module_value(
        Cranelisp::new()
            .file("a.cl", "(defn v [] 1)")
            .file("b.cl", "(defn v [] 2)"),
        "(import [(a za) []]) (import [(b zb) []]) (defn main [] (primitives/pure (primitives/add-i64 (za/v) (zb/v))))",
        3,
        "run",
    );
}

fn s124_alias_fixture() -> Cranelisp {
    Cranelisp::new()
        .file("app/s.cl", "(defn q [] 0)")
        .file("lib.cl", "(defn x [] 3) (defn y [] 7)")
        .file("lib1.cl", "(defn x [] 3) (defn y [] 1)")
        .file("lib2.cl", "(defn x [] 3) (defn y [] 2)")
}

fn s124_alias_refusal(forms: &str, line: usize, repl: bool) {
    let out = if repl {
        s124_alias_fixture()
            .stdin(&format!("{forms}\n5\n"))
            .output()
    } else {
        s124_alias_fixture()
            .file(
                "app.cl",
                &format!("{forms}\n(defn main [] (primitives/pure 0))"),
            )
            .run("app.cl")
            .output()
    };
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("alias") || diag.contains("mount"),
        "alias diagnostic required: {diag}"
    );
    assert!(
        !diag.contains("expected symbol") && !diag.contains("invalid export"),
        "semantic collision, not parser refusal: {diag}"
    );
    if repl {
        assert!(out.status.success() && diag.contains("error"), "{diag}");
        assert!(out.stdout.contains(":primitives/Int 5"), "{diag}");
    } else {
        assert!(
            !out.status.success() && diag.contains(&format!("app.cl:{line}:")),
            "{diag}"
        );
    }
}

// spec: spec/08-modules.md §8.4.4 — T-mnt_child_before
#[test]
fn s124_modules_mnt_child_before() {
    s124_alias_refusal(
        r#"(mod s)
(export [(lib s) [x]])"#,
        2,
        false,
    );
}

// spec: spec/08-modules.md §8.4.4 — T-mnt_child_after
#[test]
fn s124_modules_mnt_child_after() {
    s124_alias_refusal(
        r#"(export [(lib s) [x]])
(mod s)"#,
        1,
        false,
    );
}

// spec: spec/08-modules.md §8.4.4 — T-mnt_different_same_form
#[test]
fn s124_modules_mnt_different_same_form() {
    s124_alias_refusal(r#"(export [(lib1 s) [x] (lib2 s) [x]])"#, 1, false);
}

// spec: spec/08-modules.md §8.4.4 — T-mnt_different_later_form
#[test]
fn s124_modules_mnt_different_later_form() {
    s124_alias_refusal(
        r#"(export [(lib1 s) [x]])
(export [(lib2 s) [x]])"#,
        2,
        false,
    );
}

// spec: spec/08-modules.md §8.4.4 — T-mnt_different_later_turn
#[test]
fn s124_modules_mnt_different_later_turn() {
    s124_alias_refusal(
        r#"(export [(lib1 s) [x]])
(export [(lib2 s) [x]])"#,
        2,
        true,
    );
}

// spec: spec/08-modules.md §8.4.4 — T-q4_conflict_import_first
#[test]
fn s124_modules_q4_conflict_import_first() {
    s124_alias_refusal(
        r#"(import [(lib1 s) []])
(export [(lib2 s) [x]])"#,
        2,
        false,
    );
}

// spec: spec/08-modules.md §8.4.4 — T-q4_conflict_export_first
#[test]
fn s124_modules_q4_conflict_export_first() {
    s124_alias_refusal(
        r#"(export [(lib2 s) [x]])
(import [(lib1 s) []])"#,
        2,
        false,
    );
}

// spec: spec/08-modules.md §8.4.4 — T-q4_conflict_turns
#[test]
fn s124_modules_q4_conflict_turns() {
    s124_alias_refusal(
        r#"(import [(lib1 s) []])
(export [(lib2 s) [x]])"#,
        2,
        true,
    );
}

// spec: spec/08-modules.md §8.4.4 — T-mnt_same_target, public route and cache restart
#[test]
fn s124_modules_mnt_same_target() {
    let src = r#"(export [(lib s) [x]])
(export [(lib s) [x]])
(export [(lib s) [x]])
(defn inside [] (s/y))
"#;
    let out=s124_alias_fixture().file("p.cl",src).file("app.cl","(import [p [inside]]) (defn main [] (primitives/pure (primitives/add-i64 (inside) (p.s/y))))").run("app.cl").output().assert_exit(14);
    out.run_again()
        .env("CRANELISP_MODULE_TRACE", "1")
        .run("app.cl")
        .output()
        .assert_stderr_contains("cache hit (.meta valid) for p")
        .assert_exit(14);
}

// spec: spec/08-modules.md §8.4.4 — T-q4_equal_import_first, public route and cache restart
#[test]
fn s124_modules_q4_equal_import_first() {
    let src = r#"(import [(lib s) []])
(export [(lib s) [x]])
(defn inside [] (s/y))
"#;
    let out=s124_alias_fixture().file("p.cl",src).file("app.cl","(import [p [inside]]) (defn main [] (primitives/pure (primitives/add-i64 (inside) (p.s/y))))").run("app.cl").output().assert_exit(14);
    out.run_again()
        .env("CRANELISP_MODULE_TRACE", "1")
        .run("app.cl")
        .output()
        .assert_stderr_contains("cache hit (.meta valid) for p")
        .assert_exit(14);
}

// spec: spec/08-modules.md §8.4.4 — T-q4_equal_export_first, public route and cache restart
#[test]
fn s124_modules_q4_equal_export_first() {
    let src = r#"(export [(lib s) [x]])
(import [(lib s) []])
(defn inside [] (s/y))
"#;
    let out=s124_alias_fixture().file("p.cl",src).file("app.cl","(import [p [inside]]) (defn main [] (primitives/pure (primitives/add-i64 (inside) (p.s/y))))").run("app.cl").output().assert_exit(14);
    out.run_again()
        .env("CRANELISP_MODULE_TRACE", "1")
        .run("app.cl")
        .output()
        .assert_stderr_contains("cache hit (.meta valid) for p")
        .assert_exit(14);
}

// spec: spec/08-modules.md §8.4; repl/spec/15-session-persistence.md §15.4 — T-reg_rename
#[test]
fn s124_modules_reg_rename() {
    let out = s124_alias_fixture()
        .file("colors.cl", "(deftype Shade Blue Dark)")
        .file("boxes.cl", "(deftype Box [:primitives/Int n])")
        .file("traits.cl", "(deftrait Show (show [self] primitives/Int))")
        .stdin(
            r#"(import [lib [(x ex)]])
(defn extra [] 5)
(ex)
"#,
        )
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "{}{}",
        out.stdout,
        out.stderr
    );
    let saved = out.read_tmp("user.cl");
    assert!(!saved.is_empty());
    out.run_again()
        .cli_flag("--no-cache")
        .stdin(
            r#"(ex)
"#,
        )
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 3")
        .assert_stdout_does_not_contain("[errors:");
}

// spec: spec/08-modules.md §8.4; repl/spec/15-session-persistence.md §15.4 — T-reg_dotted
#[test]
fn s124_modules_reg_dotted() {
    let out = s124_alias_fixture()
        .file("colors.cl", "(deftype Shade Blue Dark)")
        .file("boxes.cl", "(deftype Box [:primitives/Int n])")
        .file("traits.cl", "(deftrait Show (show [self] primitives/Int))")
        .stdin(
            r#"(import [colors [Shade.Blue]])
(defn extra [] 5)
(match Blue [Blue 3 _ 99])
"#,
        )
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "{}{}",
        out.stdout,
        out.stderr
    );
    let saved = out.read_tmp("user.cl");
    assert!(!saved.is_empty());
    out.run_again()
        .cli_flag("--no-cache")
        .stdin(
            r#"(match Blue [Blue 3 _ 99])
"#,
        )
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 3")
        .assert_stdout_does_not_contain("[errors:");
}

// spec: spec/08-modules.md §8.4; repl/spec/15-session-persistence.md §15.4 — T-reg_glob
#[test]
fn s124_modules_reg_glob() {
    let out = s124_alias_fixture()
        .file("colors.cl", "(deftype Shade Blue Dark)")
        .file("boxes.cl", "(deftype Box [:primitives/Int n])")
        .file("traits.cl", "(deftrait Show (show [self] primitives/Int))")
        .stdin(
            r#"(import [colors [Shade.*]])
(defn extra [] 5)
(match Blue [Blue 3 _ 99])
"#,
        )
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "{}{}",
        out.stdout,
        out.stderr
    );
    let saved = out.read_tmp("user.cl");
    assert!(!saved.is_empty());
    out.run_again()
        .cli_flag("--no-cache")
        .stdin(
            r#"(match Blue [Blue 3 _ 99])
"#,
        )
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 3")
        .assert_stdout_does_not_contain("[errors:");
}

// spec: spec/08-modules.md §8.4; repl/spec/15-session-persistence.md §15.4 — T-reg_mount
#[test]
fn s124_modules_reg_mount() {
    let out = s124_alias_fixture()
        .file("colors.cl", "(deftype Shade Blue Dark)")
        .file("boxes.cl", "(deftype Box [:primitives/Int n])")
        .file("traits.cl", "(deftrait Show (show [self] primitives/Int))")
        .stdin(
            r#"(export [(lib s) [x]])
(defn extra [] 5)
(s/y)
"#,
        )
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains(":primitives/Int 7"),
        "{}{}",
        out.stdout,
        out.stderr
    );
    let saved = out.read_tmp("user.cl");
    assert!(!saved.is_empty());
    out.run_again()
        .cli_flag("--no-cache")
        .stdin(
            r#"(s/y)
"#,
        )
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 7")
        .assert_stdout_does_not_contain("[errors:");
}

// spec: spec/08-modules.md §8.4; repl/spec/15-session-persistence.md §15.4 — T-d10_type_rename
#[test]
fn s124_modules_d10_type_rename() {
    let out = s124_alias_fixture()
        .file("colors.cl", "(deftype Shade Blue Dark)")
        .file("boxes.cl", "(deftype Box [:primitives/Int n])")
        .file("traits.cl", "(deftrait Show (show [self] primitives/Int))")
        .stdin(
            r#"(import [boxes [(Box B)]])
(deftrait Show (show [self] primitives/Int))
(impl Show B (defn show [_] 3))
(defn extra [] 5)
(show (B 1))
"#,
        )
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "{}{}",
        out.stdout,
        out.stderr
    );
    let saved = out.read_tmp("user.cl");
    assert!(
        saved.contains("(impl Show B"),
        "impl head as written: {saved}"
    );
    out.run_again()
        .cli_flag("--no-cache")
        .stdin(
            r#"(show (B 1))
"#,
        )
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 3")
        .assert_stdout_does_not_contain("[errors:");
}

// spec: spec/08-modules.md §8.4; repl/spec/15-session-persistence.md §15.4 — T-d10_trait_rename
#[test]
fn s124_modules_d10_trait_rename() {
    let out = s124_alias_fixture()
        .file("colors.cl", "(deftype Shade Blue Dark)")
        .file("boxes.cl", "(deftype Box [:primitives/Int n])")
        .file("traits.cl", "(deftrait Show (show [self] primitives/Int))")
        .stdin(
            r#"(import [traits [(Show S) Show.*]])
(impl S primitives/Int (defn show [n] (primitives/add-i64 n 2)))
(defn extra [] 5)
(show 1)
"#,
        )
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "{}{}",
        out.stdout,
        out.stderr
    );
    let saved = out.read_tmp("user.cl");
    assert!(
        saved.contains("(impl S primitives/Int"),
        "impl head as written: {saved}"
    );
    out.run_again()
        .cli_flag("--no-cache")
        .stdin(
            r#"(show 1)
"#,
        )
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 3")
        .assert_stdout_does_not_contain("[errors:");
}

// spec: spec/08-modules.md §8.4 — T-SUP root-module refusal controls
#[test]
fn s124_modules_root_super_refusal_controls() {
    for form in ["(import [super [x]])", "(export [super [x]])"] {
        let out = Cranelisp::new()
            .file(
                "app.cl",
                &format!("{form}\n(defn main [] (primitives/pure 0))"),
            )
            .run("app.cl")
            .output();
        assert!(
            !out.status.success()
                && out.stderr.contains("super")
                && out.stderr.contains("app.cl:1:"),
            "{}{}",
            out.stdout,
            out.stderr
        );
    }
}

// spec: spec/08-modules.md §8.3.11 — T-DUP, dotted source projects only the member
#[test]
fn s124_modules_dotted_source_not_local_name() {
    let out=Cranelisp::new().file("colors.cl","(deftype Shade Blue Dark)").file("p.cl","(import [colors [Shade.Blue]]) (defn main [] (primitives/pure (match Shade.Blue [Blue 5 _ 99])))").run("p.cl").output();
    assert!(
        !out.status.success() && out.stderr.contains("Shade.Blue"),
        "{}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.4.4 — T-MNT-b, idempotent mount across turns
#[test]
fn s124_modules_same_mount_later_turn() {
    let out = s124_alias_fixture()
        .stdin("(export [(lib s) [x]])\n(export [(lib s) [x]])\n(s/y)\n")
        .output()
        .assert_ok();
    out.assert_stdout_contains(":primitives/Int 7")
        .assert_stdout_does_not_contain("Error:");
}

// spec: spec/08-modules.md §8.4.4 — T-MNT-b, idempotent mount in one form
#[test]
fn s124_modules_same_mount_same_form() {
    let out = s124_alias_fixture()
        .stdin("(export [(lib s) [x] (lib s) [x]])\n(s/y)\n")
        .output()
        .assert_ok();
    out.assert_stdout_contains(":primitives/Int 7")
        .assert_stdout_does_not_contain("Error:");
}

#[derive(Clone, Copy)]
enum CandidateSelectionLeg {
    PolymorphicCall,
    PolymorphicValue,
    OneCandidate,
    MonomorphicCall,
}

fn s124_selected_candidate_value(mode: &str, leg: CandidateSelectionLeg) {
    let monomorphic = matches!(leg, CandidateSelectionLeg::MonomorphicCall);
    let mut fixture = Cranelisp::new()
        .file(
            "m.cl",
            if monomorphic {
                "(defn conv [a] (primitives/add-i64 a 100))"
            } else {
                "(defn conv [a f] (f (primitives/add-i64 a 100)))"
            },
        )
        .file("n.cl", "(defn conv [s] (primitives/str-len s))");
    if mode != "link" {
        fixture = fixture.cli_flag("--no-cache");
    }
    let second_import = if matches!(leg, CandidateSelectionLeg::OneCandidate) {
        ""
    } else {
        "(import [n [conv]])\n"
    };
    let definitions = format!(
        "(import [primitives [pure add-i64]])\n(import [m [conv]])\n{second_import}{}",
        if matches!(leg, CandidateSelectionLeg::PolymorphicValue) {
            "(defn app [g] (g 5 (fn [x] (add-i64 x 1))))\n"
        } else {
            ""
        },
    );
    let expression = match leg {
        CandidateSelectionLeg::PolymorphicValue => "(app conv)",
        CandidateSelectionLeg::MonomorphicCall => "(conv 5)",
        _ => "(conv 5 (fn [x] (add-i64 x 1)))",
    };
    fixture = match mode {
        "repl" => fixture
            .repl()
            .stdin(&format!("{definitions}{expression}\n")),
        "run" | "link" => {
            let fixture = fixture.file(
                "p.cl",
                &format!("{definitions}(defn main [] (primitives/pure {expression}))\n"),
            );
            if mode == "run" {
                fixture.run("p.cl")
            } else {
                fixture.link_then_run("p.cl")
            }
        }
        _ => unreachable!(),
    };
    let out = fixture.output();
    let diagnostics = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !diagnostics.to_lowercase().contains("error")
            && !diagnostics.to_lowercase().contains("warning"),
        "no diagnostic: {diagnostics}"
    );
    assert!(
        !diagnostics.contains("undefined function")
            && !diagnostics.contains("reached codegen without a mono"),
        "selected candidate must have a concrete callable instance: {diagnostics}"
    );
    let expected = if monomorphic { 105 } else { 106 };
    if mode == "repl" {
        out.assert_ok()
            .assert_stdout_contains(&format!(":primitives/Int {expected}"))
            .assert_stdout_does_not_contain("[errors:")
            .assert_stdout_does_not_contain("error:");
    } else {
        out.assert_exit(expected);
    }
}

// spec: spec/08-modules.md §8.6.5 — ACT-1075 — select an imported polymorphic callable from two candidates
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/program/support.rs found=S124 fixed=S127 owner=/dev
#[test]
fn s124_1075_polymorphic_call_run() {
    s124_selected_candidate_value("run", CandidateSelectionLeg::PolymorphicCall);
}

// spec: spec/08-modules.md §8.6.5 — ACT-1075 — select an imported polymorphic callable from two candidates
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/program/support.rs found=S124 fixed=S127 owner=/dev
#[test]
fn s124_1075_polymorphic_call_link() {
    s124_selected_candidate_value("link", CandidateSelectionLeg::PolymorphicCall);
}

// spec: spec/08-modules.md §8.6.5 — ACT-1075 — select an imported polymorphic callable from two candidates
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/program/support.rs found=S124 fixed=S127 owner=/dev
#[test]
fn s124_1075_polymorphic_call_repl() {
    s124_selected_candidate_value("repl", CandidateSelectionLeg::PolymorphicCall);
}

// spec: spec/08-modules.md §8.6.5 — ACT-1075 — select an imported polymorphic value by the expected function type
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/program/support.rs found=S124 fixed=S127 owner=/dev
#[test]
fn s124_1075_polymorphic_value_run() {
    s124_selected_candidate_value("run", CandidateSelectionLeg::PolymorphicValue);
}

// spec: spec/08-modules.md §8.6.5 — ACT-1075 — select an imported polymorphic value by the expected function type
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/program/support.rs found=S124 fixed=S127 owner=/dev
#[test]
fn s124_1075_polymorphic_value_link() {
    s124_selected_candidate_value("link", CandidateSelectionLeg::PolymorphicValue);
}

// spec: spec/08-modules.md §8.6.5 — ACT-1075 — select an imported polymorphic value by the expected function type
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/program/support.rs found=S124 fixed=S127 owner=/dev
#[test]
fn s124_1075_polymorphic_value_repl() {
    s124_selected_candidate_value("repl", CandidateSelectionLeg::PolymorphicValue);
}

// spec: spec/08-modules.md §8.6.5 — ACT-1075 control — the same polymorphic callable with one candidate
#[test]
fn s124_1075_one_candidate_control_run() {
    s124_selected_candidate_value("run", CandidateSelectionLeg::OneCandidate);
}

// spec: spec/08-modules.md §8.6.5 — ACT-1075 control — the same polymorphic callable with one candidate
#[test]
fn s124_1075_one_candidate_control_link() {
    s124_selected_candidate_value("link", CandidateSelectionLeg::OneCandidate);
}

// spec: spec/08-modules.md §8.6.5 — ACT-1075 control — the same polymorphic callable with one candidate
#[test]
fn s124_1075_one_candidate_control_repl() {
    s124_selected_candidate_value("repl", CandidateSelectionLeg::OneCandidate);
}

// spec: spec/08-modules.md §8.6.5 — ACT-1075 control — select a monomorphic callable from two candidates
#[test]
fn s124_1075_monomorphic_control_run() {
    s124_selected_candidate_value("run", CandidateSelectionLeg::MonomorphicCall);
}

// spec: spec/08-modules.md §8.6.5 — ACT-1075 control — select a monomorphic callable from two candidates
#[test]
fn s124_1075_monomorphic_control_link() {
    s124_selected_candidate_value("link", CandidateSelectionLeg::MonomorphicCall);
}

// spec: spec/08-modules.md §8.6.5 — ACT-1075 control — select a monomorphic callable from two candidates
#[test]
fn s124_1075_monomorphic_control_repl() {
    s124_selected_candidate_value("repl", CandidateSelectionLeg::MonomorphicCall);
}

fn s124_mount_prelude_cycle(qualifier: &str, opt_out: bool) -> Cranelisp {
    let x = if opt_out {
        "(import [prelude []])\n(defn y [] 37)"
    } else {
        "(defn y [:PreludeType v] 37)"
    };
    Cranelisp::new()
        .prelude(&format!(
            "(import [p [f]])\n(deftype PreludeType P)\n(defn reach [] ({qualifier}/y P))"
        ))
        .file(
            "p.cl",
            "(import [prelude []])\n(export [(x s) []])\n(defn f [] 1)",
        )
        .file("x.cl", x)
        .timeout(Duration::from_secs(15))
}

// spec: spec/08-modules.md §8.5.4 item 6, §8.4.4 — a qualified dependency through a mount closes a prelude cycle
// defect: class=enumeration-miss locus=src/process_form/dependency.rs::prelude_reach_cycle found=S124 owner=/dev fixed=S124/2dec7450
// The prelude cycle walk had missed a qualified dependency through a mount.
#[test]
fn s124_prelude_cycle_through_nameless_export_mount_reports_cycle() {
    let out = s124_mount_prelude_cycle("p.s", false)
        .stdin("/quit\n")
        .output();
    let text = combined(&out);
    assert!(
        names_prelude_x_cycle(&text),
        "qualified p.s/y must report the x/prelude cycle rather than x's unresolved PreludeType; {text}"
    );
}

// spec: spec/08-modules.md §8.5.4 item 6 — direct qualifier control for the same cycle
#[test]
fn s124_prelude_cycle_direct_qualifier_control() {
    let out = s124_mount_prelude_cycle("x", false)
        .stdin("/quit\n")
        .output();
    assert!(names_prelude_x_cycle(&combined(&out)), "{}", combined(&out));
}

// spec: spec/08-modules.md §8.4.4, §8.3.7 — a name-less mount resolves qualified use without a cycle when x opts out
#[test]
fn s124_nameless_export_mount_without_prelude_cycle_control() {
    s124_mount_prelude_cycle("p.s", true)
        .prelude("(import [p [f]])\n(defn reach [] (p.s/y))")
        .stdin("(reach)\n/quit\n")
        .output()
        .assert_stdout_contains(":primitives/Int 37");
}

fn s124_unloaded_mount_owner(mode: &str, chain: bool, control: bool) {
    let imports = match (chain, control) {
        (false, false) => "",
        (false, true) | (true, false) => "(import [p [f]])",
        (true, true) => "(import [p [f]]) (import [q [g]])",
    };
    let (call, expected) = if chain { ("p.s.t/y", 37) } else { ("p.s/g", 5) };
    let cr = Cranelisp::new()
        .file("p.cl", "(export [(q s) []]) (defn f [] 1)")
        .file("q.cl", "(export [(x t) []]) (defn g [] 5)")
        .file("x.cl", "(defn y [] 37)")
        .file(
            "app.cl",
            &format!("{imports}\n(defn main [] (primitives/pure ({call})))"),
        );
    let out = match mode {
        "run" => cr.run("app.cl").output(),
        "link" => cr.link_then_run("app.cl").output(),
        _ => cr.cli_flag("app.cl").stdin("(main)\n/quit\n").output(),
    };
    if mode == "repl" {
        out.assert_ok()
            .assert_stdout_contains(&format!(":primitives/Int {expected}"))
            .assert_stdout_does_not_contain("[errors:");
    } else {
        out.assert_exit(expected);
    }
}

fn s124_chained_mount_prelude_cycle(opt_out: bool) -> Cranelisp {
    let cr = s124_mount_prelude_cycle("p.s.t", opt_out)
        .file(
            "p.cl",
            "(import [prelude []])\n(export [(q s) []])\n(defn f [] 1)",
        )
        .file(
            "q.cl",
            "(import [prelude []])\n(export [(x t) []])\n(defn g [] 5)",
        );
    if opt_out {
        cr.prelude("(import [p [f]])\n(defn reach [] (p.s.t/y))")
    } else {
        cr
    }
}

// spec: spec/08-modules.md §8.5.4 item 6 — REPRO-1079-c: follow a chain of mounts to the prelude cycle
// defect: class=enumeration-miss locus=src/process_form/dependency.rs::prelude_reach_cycle found=S124 owner=/dev
#[test]
fn s124_1079_c_chained_mount_reports_cycle_neg() {
    let out = s124_chained_mount_prelude_cycle(false)
        .stdin("/quit\n")
        .output();
    let text = combined(&out);
    assert!(
        names_prelude_x_cycle(&text),
        "the chained mount must name the x/prelude cycle; {text}"
    );
}

// spec: spec/08-modules.md §8.5.4 item 6 — REPRO-1079-c: opting out breaks the chain's prelude cycle
#[test]
fn s124_1079_c_opt_out_control() {
    s124_chained_mount_prelude_cycle(true)
        .stdin("(reach)\n/quit\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 37")
        .assert_stdout_does_not_contain("[errors:");
}

// spec: spec/08-modules.md §8.5.4, §8.6.6 — REPRO-1079-a: qualified mount with unloaded owner
// defect: class=wrong-reject locus=src/process_form/dependency.rs found=S124 owner=/dev
#[test]
fn s124_1079_a_subject_run() {
    s124_unloaded_mount_owner("run", false, false);
}

// spec: spec/08-modules.md §8.5.4, §8.6.6 — REPRO-1079-a: qualified mount with unloaded owner
// defect: class=wrong-reject locus=src/process_form/dependency.rs found=S124 owner=/dev
#[test]
fn s124_1079_a_subject_link() {
    s124_unloaded_mount_owner("link", false, false);
}

// spec: spec/08-modules.md §8.5.4, §8.6.6 — REPRO-1079-a: qualified mount with unloaded owner
// defect: class=wrong-reject locus=src/process_form/dependency.rs found=S124 owner=/dev
#[test]
fn s124_1079_a_subject_repl() {
    s124_unloaded_mount_owner("repl", false, false);
}

// spec: spec/08-modules.md §8.5.4, §8.6.6 — REPRO-1079-a: qualified mount with loaded owner
#[test]
fn s124_1079_a_control_run() {
    s124_unloaded_mount_owner("run", false, true);
}

// spec: spec/08-modules.md §8.5.4, §8.6.6 — REPRO-1079-a: qualified mount with loaded owner
#[test]
fn s124_1079_a_control_link() {
    s124_unloaded_mount_owner("link", false, true);
}

// spec: spec/08-modules.md §8.5.4, §8.6.6 — REPRO-1079-a: qualified mount with loaded owner
#[test]
fn s124_1079_a_control_repl() {
    s124_unloaded_mount_owner("repl", false, true);
}

// spec: spec/08-modules.md §8.5.4, §8.6.6 — REPRO-1079-b: qualified mount with unloaded owner
// defect: class=wrong-reject locus=src/process_form/dependency.rs found=S124 owner=/dev
#[test]
fn s124_1079_b_subject_run() {
    s124_unloaded_mount_owner("run", true, false);
}

// spec: spec/08-modules.md §8.5.4, §8.6.6 — REPRO-1079-b: qualified mount with unloaded owner
// defect: class=wrong-reject locus=src/process_form/dependency.rs found=S124 owner=/dev
#[test]
fn s124_1079_b_subject_link() {
    s124_unloaded_mount_owner("link", true, false);
}

// spec: spec/08-modules.md §8.5.4, §8.6.6 — REPRO-1079-b: qualified mount with unloaded owner
// defect: class=wrong-reject locus=src/process_form/dependency.rs found=S124 owner=/dev
#[test]
fn s124_1079_b_subject_repl() {
    s124_unloaded_mount_owner("repl", true, false);
}

// spec: spec/08-modules.md §8.5.4, §8.6.6 — REPRO-1079-b: qualified mount with loaded owner
#[test]
fn s124_1079_b_control_run() {
    s124_unloaded_mount_owner("run", true, true);
}

// spec: spec/08-modules.md §8.5.4, §8.6.6 — REPRO-1079-b: qualified mount with loaded owner
#[test]
fn s124_1079_b_control_link() {
    s124_unloaded_mount_owner("link", true, true);
}

// spec: spec/08-modules.md §8.5.4, §8.6.6 — REPRO-1079-b: qualified mount with loaded owner
#[test]
fn s124_1079_b_control_repl() {
    s124_unloaded_mount_owner("repl", true, true);
}

fn s124_declared_child_graph(returns_to_parent: bool) -> Cranelisp {
    s124_declared_child_graph_with_alias(returns_to_parent, false)
}

fn s124_declared_child_graph_with_alias(returns_to_parent: bool, alias: bool) -> Cranelisp {
    Cranelisp::new()
        .file("P.cl", "(mod c)\n(defn x [] 1)\n")
        .file(
            "P/c.cl",
            if alias {
                "(import [(z zz) []])\n(defn cf [] (zz/zf))\n"
            } else {
                "(import [z [zf]])\n(defn cf [] (zf))\n"
            },
        )
        .file(
            "z.cl",
            if returns_to_parent {
                "(import [P [x]])\n(defn zf [] (primitives/add-i64 (x) 10))\n"
            } else {
                "(defn zf [] 10)\n"
            },
        )
}

fn s124_declared_child_batch_outcomes(returns_to_parent: bool) -> Vec<bool> {
    s124_declared_child_batch_outcomes_with_alias(returns_to_parent, false)
}

fn s124_declared_child_batch_outcomes_with_alias(
    returns_to_parent: bool,
    alias: bool,
) -> Vec<bool> {
    [
        "(import [P [x]])",
        "(import [z [zf]])",
        "(import [P.c [cf]])",
    ]
    .iter()
    .map(|import| {
        let source = format!("{import}\n(defn main [] (primitives/pure (P.c/cf)))\n");
        let out = s124_declared_child_graph_with_alias(returns_to_parent, alias)
            .file("app.cl", &source)
            .run("app.cl")
            .output();
        let value = if returns_to_parent { 11 } else { 10 };
        let accepted = out.status.code() == Some(value);
        assert!(
            accepted
                || (out.status.code() == Some(1)
                    && (combined(&out).contains("circular dependency detected")
                        || (alias
                            && combined(&out)
                                .contains("module 'zz' referenced by 'zz/...' not found")))),
            "route {import} must produce the value or a recognized refusal: status={} {}",
            out.status,
            combined(&out)
        );
        if alias {
            eprintln!("route {import}: accepted={accepted} {}", combined(&out));
        }
        accepted
    })
    .collect()
}

// spec: spec/08-modules.md §8.10.2 — REPRO-1081: one graph has one batch outcome, independent of its entry route.
// defect: class=mode-divergence locus=src/scheduler.rs found=S124 owner=/dev fixed=S124/b8b6df58
// Entry routes formerly disagreed on the same graph or exposed a refused module on a later turn.
#[test]
fn s124_declared_child_graph_batch_routes_agree() {
    let outcomes = s124_declared_child_batch_outcomes(true);
    assert!(
        outcomes.iter().all(|outcome| *outcome),
        "the same graph must agree across P, z, P.c entry routes (true=value, false=cycle): {outcomes:?}"
    );
}

// spec: spec/08-modules.md §8.10.2 — REPRO-1081 control removes only z's return edge to P.
#[test]
fn s124_declared_child_graph_batch_acyclic_control() {
    assert_eq!(s124_declared_child_batch_outcomes(false), vec![true; 3]);
}

fn s124_declared_child_repl_outcomes(returns_to_parent: bool) -> Vec<bool> {
    s124_declared_child_repl_outcomes_with_alias(returns_to_parent, false)
}

fn s124_declared_child_repl_outcomes_with_alias(returns_to_parent: bool, alias: bool) -> Vec<bool> {
    ["(z/zf)", "(P.c/cf)"]
        .iter()
        .map(|first| {
            let out = s124_declared_child_graph_with_alias(returns_to_parent, alias)
                .stdin(&format!("{first}\n/quit\n"))
                .output()
                .assert_ok();
            let text = combined(&out);
            let accepted = text.contains(if returns_to_parent {
                ":primitives/Int 11"
            } else {
                ":primitives/Int 10"
            });
            assert!(
                accepted
                    || text.contains("circular dependency detected")
                    || (alias && text.contains("module 'zz' referenced by 'zz/...' not found")),
                "route {first} must produce the value or a recognized refusal: {text}"
            );
            if alias {
                eprintln!("route {first}: accepted={accepted} {text}");
            }
            accepted
        })
        .collect()
}

// spec: spec/08-modules.md §8.10.2 — REPRO-1081: cold REPL orders agree with each other and the batch routes.
// defect: class=mode-divergence locus=src/scheduler.rs found=S124 owner=/dev fixed=S124/b8b6df58
// Entry routes formerly disagreed on the same graph or exposed a refused module on a later turn.
#[test]
fn s124_declared_child_graph_repl_orders_agree() {
    let mut outcomes = s124_declared_child_repl_outcomes(true);
    outcomes.extend(s124_declared_child_batch_outcomes(true));
    assert!(
        outcomes.iter().all(|outcome| *outcome),
        "REPL z-first, child-first and batch routes must agree (true=value, false=cycle): {outcomes:?}"
    );
}

// spec: spec/08-modules.md §8.10.2 — REPRO-1081 control: both cold REPL orders produce 10 without the return edge.
#[test]
fn s124_declared_child_graph_repl_acyclic_control() {
    assert_eq!(s124_declared_child_repl_outcomes(false), vec![true; 2]);
}

// spec: spec/08-modules.md §8.10.2 — REPRO-1081: a cycle-refused module cannot evaluate next turn without a save.
// defect: class=mode-divergence locus=src/scheduler.rs found=S124 owner=/dev fixed=S124/b8b6df58
// Entry routes formerly disagreed on the same graph or exposed a refused module on a later turn.
#[test]
fn s124_declared_child_graph_neg_failed_module_evaluates_next_turn() {
    for first in ["(z/zf)", "(P.c/cf)"] {
        let out = s124_declared_child_graph(true)
            .stdin(&format!("{first}\n(P.c/cf)\n(z/zf)\n/quit\n"))
            .output()
            .assert_ok();
        let text = combined(&out);
        assert!(
            text.matches(":primitives/Int 11").count() == 3,
            "route must consistently accept or reach the cycle gate: {text}"
        );
        if text.contains("circular dependency detected") {
            assert!(
                !text.contains(":primitives/Int 11"),
                "cycle-refused module must not evaluate in a later turn without a save: {text}"
            );
        }
    }
}

fn s124_parent_path_and_super_exports(mode: &str) {
    let cr = Cranelisp::new()
        .file("p.cl", "(mod c)\n(defn x [] 40)\n(defn y [] 59)\n")
        .file("p/c.cl", "(export [p [x]])\n(export [super [y]])\n")
        .file(
            "app.cl",
            "(import [p.c [x y]])\n(defn main [] (primitives/pure (primitives/add-i64 (x) (y))))\n",
        );
    match mode {
        "run" => {
            cr.run("app.cl")
                .output()
                .assert_exit(99)
                .assert_stderr_empty();
        }
        "link" => {
            cr.link_then_run("app.cl").output().assert_exit(99);
        }
        _ => {
            cr.cli_flag("app.cl")
                .stdin("(main)\n/quit\n")
                .output()
                .assert_ok()
                .assert_stdout_contains(":primitives/Int 99")
                .assert_stdout_does_not_contain("Error:")
                .assert_stderr_empty();
        }
    }
}

// spec: spec/08-modules.md §8.4, §8.3.8 — readiness fence: full-path parent export beside super export.
#[test]
fn s124_parent_path_and_super_exports_run() {
    s124_parent_path_and_super_exports("run");
}

// spec: spec/08-modules.md §8.4, §8.3.8 — readiness fence: full-path parent export beside super export.
#[test]
fn s124_parent_path_and_super_exports_link() {
    s124_parent_path_and_super_exports("link");
}

// spec: spec/08-modules.md §8.4, §8.3.8 — readiness fence: full-path parent export beside super export.
#[test]
fn s124_parent_path_and_super_exports_repl() {
    s124_parent_path_and_super_exports("repl");
}

// spec: spec/08-modules.md §8.3.8; repl/spec/06-module-navigation.md §6.1; repl/spec/15-session-persistence.md §15.4 — readiness fence: parent turn after declaring two super-importing children, then restart.
#[test]
fn s124_parent_switch_definition_with_two_super_children_survives_restart() {
    let first = Cranelisp::new()
        .file("p.cl", "(mod a)\n(mod b)\n(defn x [] 40)\n")
        .file(
            "p/a.cl",
            "(import [super [x]])\n(defn af [] (primitives/add-i64 (x) 1))\n",
        )
        .file(
            "p/b.cl",
            "(import [super [x]])\n(defn bf [] (primitives/add-i64 (x) 2))\n",
        )
        .stdin("/mod p\n(defn fresh [] 16)\n/mod user\n(p.a/af)\n(p.b/bf)\n(p/fresh)\n/quit\n")
        .output()
        .assert_ok()
        .assert_stderr_empty();
    let values = |out: &helpers::e2e::CrOutput| {
        out.stdout
            .lines()
            .filter_map(|line| {
                line.find(":primitives/Int ")
                    .map(|start| line[start..].to_owned())
            })
            .collect::<Vec<_>>()
    };
    assert!(!first.stdout.contains("Error:"), "{}", first.stdout);
    assert_eq!(
        values(&first),
        [
            ":primitives/Int 41",
            ":primitives/Int 42",
            ":primitives/Int 16"
        ],
        "{}",
        first.stdout
    );
    let second = first
        .run_again()
        .stdin("(p.a/af)\n(p.b/bf)\n(p/fresh)\n/quit\n")
        .output()
        .assert_ok()
        .assert_stderr_empty();
    assert!(!second.stdout.contains("Error:"), "{}", second.stdout);
    assert_eq!(
        values(&second),
        [
            ":primitives/Int 41",
            ":primitives/Int 42",
            ":primitives/Int 16"
        ],
        "{}",
        second.stdout
    );
}

// spec: spec/08-modules.md §8.10.2 — ACT-1081 route agreement also holds for a file-local module alias.
// defect: class=mode-divergence locus=src/process_form/dependency.rs found=S124 owner=/dev fixed=S124/9580856a
// The aliased graph formerly disagreed across batch entry routes.
#[test]
fn s124_declared_child_alias_graph_batch_routes_agree() {
    let outcomes = s124_declared_child_batch_outcomes_with_alias(true, true);
    assert!(
        outcomes.iter().all(|outcome| *outcome == outcomes[0]),
        "aliased graph must agree across P, z, P.c entry routes (true=value, false=refused): {outcomes:?}"
    );
}

// spec: spec/08-modules.md §8.10.2 — ACT-1081 alias control removes only z's return edge to P.
#[test]
fn s124_declared_child_alias_graph_batch_acyclic_control() {
    assert_eq!(
        s124_declared_child_batch_outcomes_with_alias(false, true),
        vec![true; 3]
    );
}

// spec: spec/08-modules.md §8.10.2 — ACT-1081 aliased graph agrees across cold REPL orders and batch routes.
// defect: class=mode-divergence locus=cranelisp-typecheck::resolve_qualified found=S124 owner=/dev
// Open: ACT-1082 — one REPL order looks up the file-local alias as a module.
#[test]
fn s124_declared_child_alias_graph_repl_orders_agree() {
    let mut outcomes = s124_declared_child_repl_outcomes_with_alias(true, true);
    outcomes.extend(s124_declared_child_batch_outcomes_with_alias(true, true));
    assert!(
        outcomes.iter().all(|outcome| *outcome == outcomes[0]),
        "aliased REPL z-first, child-first and batch routes must agree (true=value, false=refused): {outcomes:?}"
    );
}

// spec: spec/08-modules.md §8.10.2 — ACT-1081 alias control gives 10 in both cold REPL orders.
#[test]
fn s124_declared_child_alias_graph_repl_acyclic_control() {
    assert_eq!(
        s124_declared_child_repl_outcomes_with_alias(false, true),
        vec![true; 2]
    );
}

// §8.5.4 edge 4: "If the module loads but does not export the named member,
// the error is \"module X has no member Y\"". The import proves zz is present;
// only the reference's qualifier differs between subject and control.
fn s124_missing_member_diagnostic(mode: &str, alias: bool) {
    let qualifier = if alias { "z" } else { "zz" };
    let builder = Cranelisp::new().file("zz.cl", "(defn zf [] 7)\n");
    let import = "(import [(zz z) [zf]])";
    let call = format!("({qualifier}/nope)");
    let out = match mode {
        "repl" => builder
            .stdin(&format!("{import}\n{call}\n/quit\n"))
            .output()
            .assert_ok(),
        "run" | "link" => {
            let builder = builder.file(
                "app.cl",
                &format!("{import}\n(defn main [] (primitives/pure {call}))\n"),
            );
            let out = if mode == "run" {
                builder.run("app.cl")
            } else {
                builder.link("app.cl")
            }
            .output();
            assert_eq!(out.status.code(), Some(1), "{}", combined(&out));
            out
        }
        _ => unreachable!(),
    };
    let text = combined(&out);
    assert!(
        text.contains("module 'zz' has no member 'nope'"),
        "{mode} {qualifier}/nope must report the absent member of zz: {text}"
    );
    assert!(!text.contains("referenced by 'z/...' not found"), "{text}");
}

// spec: spec/08-modules.md §8.5.4 edge 4; §8.6.6 — absent member after alias substitution.
// defect: class=wrong-scope-lookup locus=cranelisp-typecheck::resolve_qualified found=S124 owner=/dev
// Open: ACT-1082 — the resolution gap names the written alias instead of its module.
#[test]
fn s124_missing_member_alias_neg_run() {
    s124_missing_member_diagnostic("run", true);
}

// spec: spec/08-modules.md §8.5.4 edge 4; §8.6.6 — absent member after alias substitution.
#[test]
fn s124_missing_member_unaliased_control_run() {
    s124_missing_member_diagnostic("run", false);
}

// spec: spec/08-modules.md §8.5.4 edge 4; §8.6.6 — absent member after alias substitution.
// defect: class=wrong-scope-lookup locus=cranelisp-typecheck::resolve_qualified found=S124 owner=/dev
// Open: ACT-1082 — the resolution gap names the written alias instead of its module.
#[test]
fn s124_missing_member_alias_neg_link() {
    s124_missing_member_diagnostic("link", true);
}

// spec: spec/08-modules.md §8.5.4 edge 4; §8.6.6 — absent member after alias substitution.
#[test]
fn s124_missing_member_unaliased_control_link() {
    s124_missing_member_diagnostic("link", false);
}

// spec: spec/08-modules.md §8.5.4 edge 4; §8.6.6 — absent member after alias substitution.
// defect: class=wrong-scope-lookup locus=cranelisp-typecheck::resolve_qualified found=S124 owner=/dev
// Open: ACT-1082 — the resolution gap names the written alias instead of its module.
#[test]
fn s124_missing_member_alias_neg_repl() {
    s124_missing_member_diagnostic("repl", true);
}

// spec: spec/08-modules.md §8.5.4 edge 4; §8.6.6 — absent member after alias substitution.
#[test]
fn s124_missing_member_unaliased_control_repl() {
    s124_missing_member_diagnostic("repl", false);
}

fn s124_qualified_in_flight_repl(returns_to_parent: bool) {
    for attempt in 1..=3 {
        let out = s124_declared_child_graph(returns_to_parent)
            .file("P/c.cl", "(defn cf [] (z/zf))\n")
            .timeout(std::time::Duration::from_secs(10))
            .stdin("(z/zf)\n/quit\n")
            .output()
            .assert_ok();
        let expected = if returns_to_parent {
            ":primitives/Int 11"
        } else {
            ":primitives/Int 10"
        };
        assert!(
            out.stdout.contains(expected),
            "attempt {attempt}: the first qualified turn must evaluate: {}",
            combined(&out)
        );
        assert!(!combined(&out).contains("Error"), "{}", combined(&out));
    }
}

// spec: spec/08-modules.md §8.5.4 edges 1 and 6 — a qualified reference waits for an in-flight module.
// defect: class=shared-state-write-race locus=src/process_form.rs::qualified-dependency-drive found=S124 owner=/dev fixed=S124/9580856a
// The qualified child formerly requeued forever when z's table existed but was not ready.
#[test]
fn s124_declared_child_qualified_in_flight_repl_completes() {
    s124_qualified_in_flight_repl(true);
}

// spec: spec/08-modules.md §8.5.4 — removing z's return edge to P still evaluates the qualified turn.
#[test]
fn s124_declared_child_qualified_in_flight_repl_acyclic_control() {
    s124_qualified_in_flight_repl(false);
}

fn s124_child_project() -> Cranelisp {
    Cranelisp::new().use_workspace_platforms()
        .with_prelude(PreludeVariant::None)
        .lib_dir("lib")
        .file("lib/m.cl", "(mod- t)\n(import [m.t [v]])\n(defn f [] (v))\n")
        .file("lib/m/t.cl", "(defn v [] 5)\n")
        .file(
            "proj/main.cl",
            "(platform stdio)\n(import [platform.stdio [print]])\n(import [primitives [pure]])\n(import [m [f]])\n(defn main [] (primitives/bind (print (primitives/int-to-string (f))) (fn [_] (primitives/pure (f)))))\n",
        )
}

// spec: spec/08-modules.md §8.2.5 — T-MOD-CHILD fresh run
// defect: class=wrong-scope-lookup locus=src/process_form/dependency.rs::enrol_declared_submodule found=S124 owner=/dev (ACT-1096) fixed=S127
// The fix deleted the historical locus.
#[test]
fn s124_declared_child_run_not_replaced_by_project_file() {
    s124_child_project()
        .file("proj/m/t.cl", "(defn v [] 6)\n")
        .run("proj/main.cl")
        .cli_flag("--no-cache")
        .output()
        .assert_exit(5)
        .assert_stdout_contains("5");
}

// spec: spec/08-modules.md §8.2.5 — T-MOD-CHILD linked execution
// defect: class=wrong-scope-lookup locus=src/process_form/dependency.rs::enrol_declared_submodule found=S124 owner=/dev (ACT-1096) fixed=S127
// The fix deleted the historical locus.
#[test]
fn s124_declared_child_link_not_replaced_by_project_file() {
    s124_child_project()
        .file("proj/m/t.cl", "(defn v [] 6)\n")
        .link_then_run("proj/main.cl")
        .output()
        .assert_exit(5)
        .assert_stdout_contains("5");
}

// spec: spec/08-modules.md §8.2.5 — T-MOD-CHILD cached launch
// defect: class=wrong-scope-lookup locus=src/process_form/dependency.rs::enrol_declared_submodule found=S124 owner=/dev (ACT-1096) fixed=S127
// The fix deleted the historical locus.
#[test]
fn s124_declared_child_cached_not_replaced_by_new_project_file() {
    let warm = s124_child_project()
        .run("proj/main.cl")
        .output()
        .assert_exit(5)
        .assert_stdout_contains("5");
    assert!(
        warm.tmp_exists("proj/.cranelisp-cache/m.o"),
        "library object must be cached"
    );
    warm.run_again()
        .use_workspace_platforms()
        .lib_dir("lib")
        .file("proj/m/t.cl", "(defn v [] 6)\n")
        .run("proj/main.cl")
        .output()
        .assert_exit(5)
        .assert_stdout_contains("5");
}

// spec: spec/08-modules.md §8.2.5 — T-MOD-CHILD earlier library directory
// defect: class=wrong-scope-lookup locus=src/process_form/dependency.rs::enrol_declared_submodule found=S124 owner=/dev (ACT-1096) fixed=S127
// The fix deleted the historical locus.
#[test]
fn s124_declared_child_not_replaced_by_earlier_library_file() {
    let project = s124_child_project();
    let path = format!(
        "{}:{}",
        project.tmpdir_path().join("early").display(),
        project.tmpdir_path().join("lib").display()
    );
    project
        .env("CRANELISP_LIB", &path)
        .file("early/m/t.cl", "(defn v [] 6)\n")
        .run("proj/main.cl")
        .cli_flag("--no-cache")
        .output()
        .assert_exit(5)
        .assert_stdout_contains("5");
}

// spec: spec/08-modules.md §8.11.2 — T-MOD-CHILD project override control
#[test]
fn s124_declared_child_project_module_override_control() {
    s124_child_project()
        .file(
            "proj/m.cl",
            "(mod- t)\n(import [m.t [v]])\n(defn f [] (v))\n",
        )
        .file("proj/m/t.cl", "(defn v [] 6)\n")
        .run("proj/main.cl")
        .output()
        .assert_exit(6);
}

// spec: spec/08-modules.md §8.5.4, §8.6.6
#[test]
fn s125_1079_missing_mount_neg_located_once() {
    let out = Cranelisp::new()
        .file("owner.cl", "(defn value [] 1)")
        .user(
            "(import [owner [value]])
(defn main [] (primitives/pure (owner.absent/f)))
",
        )
        .run("user.cl")
        .timeout(std::time::Duration::from_secs(5))
        .output();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert_eq!(out.status.code(), Some(1), "missing mount refused: {diag}");
    assert!(
        diag.contains("user.cl:2:") && diag.contains("absent"),
        "refusal located at reference: {diag}"
    );
    assert_eq!(
        diag.matches("error:").count(),
        1,
        "one refusal, no retries: {diag}"
    );
}

// spec: spec/08-modules.md §8.10.1, §8.10.2
#[test]
fn s125_1081_import_cycle_p_neg() {
    let out = s124_declared_child_graph(true)
        .file("P.cl", "(mod c)\n(import [P.c [cf]])\n(defn x [] 1)\n")
        .user("(import [P []]) (defn main [] (primitives/pure (P.c/cf)))")
        .run("user.cl")
        .output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "import cycle refused: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(
        combined(&out).contains("circular dependency"),
        "{}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.10.1, §8.10.2
#[test]
fn s125_1081_import_cycle_z_neg() {
    let out = s124_declared_child_graph(true)
        .file("P.cl", "(mod c)\n(import [P.c [cf]])\n(defn x [] 1)\n")
        .user("(import [z []]) (defn main [] (primitives/pure (P.c/cf)))")
        .run("user.cl")
        .output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "import cycle refused: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(
        combined(&out).contains("circular dependency"),
        "{}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.10.1, §8.10.2
#[test]
fn s125_1081_import_cycle_p_c_neg() {
    let out = s124_declared_child_graph(true)
        .file("P.cl", "(mod c)\n(import [P.c [cf]])\n(defn x [] 1)\n")
        .user("(import [P.c []]) (defn main [] (primitives/pure (P.c/cf)))")
        .run("user.cl")
        .output();
    assert_eq!(
        out.status.code(),
        Some(1),
        "import cycle refused: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(
        combined(&out).contains("circular dependency"),
        "{}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/08-modules.md §8.10.1, §8.10.2
#[test]
fn s125_1081_import_cycle_parent_first_neg() {
    let out = s124_declared_child_graph(true)
        .file("P.cl", "(mod c)\n(import [P.c [cf]])\n(defn x [] 1)\n")
        .stdin("(z/zf)\n")
        .output()
        .assert_ok();
    assert!(
        combined(&out).contains("circular dependency"),
        "{}{}",
        out.stdout,
        out.stderr
    );
    out.assert_stdout_does_not_contain(":primitives/Int 11");
}

// spec: spec/08-modules.md §8.10.1, §8.10.2
#[test]
fn s125_1081_import_cycle_child_first_neg() {
    let out = s124_declared_child_graph(true)
        .file("P.cl", "(mod c)\n(import [P.c [cf]])\n(defn x [] 1)\n")
        .stdin("(P.c/cf)\n")
        .output()
        .assert_ok();
    assert!(
        combined(&out).contains("circular dependency"),
        "{}{}",
        out.stdout,
        out.stderr
    );
    out.assert_stdout_does_not_contain(":primitives/Int 11");
}

// spec: spec/08-modules.md §8.10.1, §8.10.2
#[test]
fn s125_1081_save_restart_agrees_with_cold() {
    let out = s124_declared_child_graph(true)
        .stdin(
            "(import [P.c [cf]])
(defn f [] (cf))
(f)
",
        )
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 11");
    assert!(out.read_tmp("user.cl").contains("(defn f"), "session saved");
    out.run_again()
        .stdin(
            "(f)
",
        )
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 11");
}

// spec: spec/08-modules.md §8.10.1, §8.10.2
#[test]
fn s125_1081_import_cycle_restart_stays_refused() {
    let first = s124_declared_child_graph(true)
        .file("P.cl", "(mod c)\n(import [P.c [cf]])\n(defn x [] 1)\n")
        .stdin(
            "(import [P.c [cf]])
(defn retained [] 7)
",
        )
        .output()
        .assert_ok();
    assert!(
        combined(&first).contains("circular dependency"),
        "refuse before restart: {}",
        combined(&first)
    );
    let next = first
        .run_again()
        .stdin(
            "(P.c/cf)
",
        )
        .output()
        .assert_ok();
    assert!(
        combined(&next).contains("circular dependency"),
        "refuse after restart: {}",
        combined(&next)
    );
    next.assert_stdout_does_not_contain(":primitives/Int 11");
}

fn s127_mount_route(route: &str, mode: &str) {
    let cr = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("cs.cl", "(defn split [] 42)\n(defn other [] 7)\n")
        .file("a.cl", "(export [(cs str) [other]])\n")
        .file("bridge.cl", "(export [a.str [split]])\n");
    let (imports, expression) = match route {
        "import_cold" => ("(import [a.str [split]])", "(split)"),
        "import_warm" => ("(import [a [other]])\n(import [a.str [split]])", "(split)"),
        "export" => ("(import [bridge [split]])", "(split)"),
        "qualified_control" => ("", "(a.str/split)"),
        _ => unreachable!(),
    };
    let out = if mode == "run" {
        cr.file(
            "main.cl",
            &format!("{imports}\n(defn main [] (primitives/pure {expression}))\n"),
        )
        .run("main.cl")
        .output()
    } else {
        cr.stdin(&format!("{imports}\n{expression}\n/quit\n"))
            .output()
    };
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !text.to_lowercase().contains("error"),
        "{route}/{mode}: {text}"
    );
    if mode == "run" {
        out.assert_exit(42);
    } else {
        out.assert_ok().assert_stdout_contains(":primitives/Int 42");
    }
}

// spec: spec/08-modules.md §8.4.4 — C-MOUNT-IMPORT import_cold
// defect: class=wrong-reject locus=src/process_form/dependency.rs::handle_import found=S127 owner=/dev — provisional
#[test]
fn s127_mount_import_cold_run() {
    s127_mount_route("import_cold", "run");
}

// spec: spec/08-modules.md §8.4.4 — C-MOUNT-IMPORT import_cold
// defect: class=wrong-reject locus=src/process_form/dependency.rs::handle_import found=S127 owner=/dev — provisional
#[test]
fn s127_mount_import_cold_repl() {
    s127_mount_route("import_cold", "repl");
}

// spec: spec/08-modules.md §8.4.4 — C-MOUNT-IMPORT import_warm
// defect: class=wrong-reject locus=src/process_form/dependency.rs::handle_import found=S127 owner=/dev — provisional
#[test]
fn s127_mount_import_warm_run() {
    s127_mount_route("import_warm", "run");
}

// spec: spec/08-modules.md §8.4.4 — C-MOUNT-IMPORT import_warm
// defect: class=wrong-reject locus=src/process_form/dependency.rs::handle_import found=S127 owner=/dev — provisional
#[test]
fn s127_mount_import_warm_repl() {
    s127_mount_route("import_warm", "repl");
}

// spec: spec/08-modules.md §8.4.4 — C-MOUNT-IMPORT export
// defect: class=wrong-reject locus=src/process_form/dependency.rs::handle_import found=S127 owner=/dev — provisional
#[test]
fn s127_mount_export_run() {
    s127_mount_route("export", "run");
}

// spec: spec/08-modules.md §8.4.4 — C-MOUNT-IMPORT export
// defect: class=wrong-reject locus=src/process_form/dependency.rs::handle_import found=S127 owner=/dev — provisional
#[test]
fn s127_mount_export_repl() {
    s127_mount_route("export", "repl");
}

// spec: spec/08-modules.md §8.4.4 — C-MOUNT-IMPORT qualified_control
#[test]
fn s127_mount_qualified_control_run() {
    s127_mount_route("qualified_control", "run");
}

// spec: spec/08-modules.md §8.4.4 — C-MOUNT-IMPORT qualified_control
#[test]
fn s127_mount_qualified_control_repl() {
    s127_mount_route("qualified_control", "repl");
}

fn s127_child_reference_no_wait(mode: &str) {
    let cr = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file(
            "P.cl",
            "(mod c)\n(import [z [answer]])\n(defn value [] (answer))\n",
        )
        .file("P/c.cl", "(defn f [] 42)\n")
        .file("z.cl", "(defn answer [] (P.c/f))\n");
    let out = if mode == "run" {
        cr.file("main.cl", "(defn main [] (primitives/pure (P/value)))\n")
            .run("main.cl")
            .output()
    } else {
        cr.stdin("(P/value)\n/quit\n").output()
    };
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !text.to_lowercase().contains("circular") && !text.to_lowercase().contains("error"),
        "SM-1 child reference is not a dependency cycle: {text}"
    );
    if mode == "run" {
        out.assert_exit(42);
    } else {
        out.assert_ok().assert_stdout_contains(":primitives/Int 42");
    }
}

// spec: spec/08-modules.md §8.10.1 — SM-1 no-wait safety fence, parent's import references its child
#[test]
fn s127_child_reference_no_wait_run() {
    s127_child_reference_no_wait("run");
}

// spec: spec/08-modules.md §8.10.1 — SM-1 no-wait safety fence, parent's import references its child
#[test]
fn s127_child_reference_no_wait_repl() {
    s127_child_reference_no_wait("repl");
}

// spec: spec/08-modules.md §8.1.1, §8.5.4 — declared absolute child autoloads without a preceding import.
#[test]
fn fq_ref_autoloads_declared_absolute_module_path_control() {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("util.cl", "(mod helper)\n")
        .file("util/helper.cl", "(defn val [] 13)\n")
        .file(
            "main.cl",
            "(defn main [] (primitives/pure (util.helper/val)))\n",
        )
        .run("main.cl")
        .output()
        .assert_exit(13);
}

// spec: spec/08-modules.md §8.5.2, §8.5.3 — condition 50, re-export inside qualified pattern.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/checker.rs::normalize_self_qualified found=S127 owner=/dev
#[test]
fn s127_dotted_reexport_inside_qualified_pattern() {
    s126_private_subtree_check(
        || {
            s126_private_subtree_project(
        "(deftype T (MkT [:primitives/Int v]))", "", "(defn main [] (primitives/pure (x/run)))")
        .file("x.cl", "(export [p [T]]) (defn run [] (match (T.MkT 4) [(x/T.MkT v) (primitives/add-i64 v 38)]))")
        },
        None,
    );
}

// spec: spec/08-modules.md §8.5.2, §8.5.3 — condition 50, re-export inside qualified method.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/checker.rs::normalize_self_qualified found=S127 owner=/dev
#[test]
fn s127_dotted_reexport_inside_qualified_trait_method() {
    s126_private_subtree_check(
        || {
            s126_private_subtree_project(
                "(deftrait Tr (tm [x] primitives/Int)) (impl Tr primitives/Int (defn tm [x] x))",
                "",
                "(defn main [] (primitives/pure (x/run)))",
            )
            .file(
                "x.cl",
                "(export [p [Tr]]) (defn run [] (primitives/add-i64 (x/Tr.tm 4) 38))",
            )
        },
        None,
    );
}

fn s127_import_beside_local(mode: &str, leg: usize) {
    let imported = if leg == 3 {
        "(defn f [:(primitives/Vec primitives/Int) x] (primitives/vec-len x))"
    } else if leg == 4 {
        "(defn f [x y] 41)"
    } else {
        "(defn f [:(primitives/Vec a) x] (primitives/vec-len x))"
    };
    let local = if leg == 1 { "g" } else { "f" };
    let call = if leg == 2 {
        "(m/f [1 2])"
    } else if leg == 4 {
        "(f true false)"
    } else {
        "(f [1 2])"
    };
    let forms =
        format!("(import [m [f]])\n(defn {local} [:primitives/Int x] (primitives/add-i64 x 100))");
    let c = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("m.cl", imported);
    let out = match mode {
        "repl" => c.stdin(&format!("{forms}\n{call}\n")).output(),
        "run" => c
            .file(
                "main.cl",
                &format!("{forms}\n(defn main [] (primitives/pure {call}))"),
            )
            .run("main.cl")
            .output(),
        "link" => c
            .file(
                "main.cl",
                &format!("{forms}\n(defn main [] (primitives/pure {call}))"),
            )
            .link_then_run("main.cl")
            .output(),
        _ => unreachable!(),
    };
    let diagnostics = format!("{}{}", out.stdout, out.stderr).to_lowercase();
    assert!(
        !diagnostics.contains("error") && !diagnostics.contains("warning"),
        "no diagnostic: {}{}",
        out.stdout,
        out.stderr
    );
    let expected = if leg == 4 { 41 } else { 2 };
    if mode == "repl" {
        out.assert_ok()
            .assert_stdout_contains(&format!(":primitives/Int {expected}"))
            .assert_stdout_does_not_contain("error");
    } else {
        out.assert_exit(expected);
    }
}

// spec: spec/08-modules.md §8.6.5 — 1075, imported polymorphic candidate beside local.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/program/support.rs found=S124 fixed=S127 owner=/dev
#[test]
fn s127_polymorphic_import_beside_local_selects_import() {
    s127_import_beside_local("run", 0);
}

// spec: spec/08-modules.md §8.6.5 — 1075, linked wrong-callee face.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/program/support.rs found=S124 fixed=S127 owner=/dev
#[test]
fn s127_polymorphic_import_beside_local_selects_import_link() {
    s127_import_beside_local("link", 0);
}

// spec: spec/08-modules.md §8.6.5 — 1075, REPL wrong-callee face.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/program/support.rs found=S124 fixed=S127 owner=/dev
#[test]
fn s127_polymorphic_import_beside_local_selects_import_repl() {
    s127_import_beside_local("repl", 0);
}

// spec: spec/08-modules.md §8.6.5 — 1075, each control removes one of the three factors.
#[test]
fn s127_polymorphic_import_beside_local_controls() {
    for leg in [1, 2, 3] {
        for mode in ["run", "link", "repl"] {
            s127_import_beside_local(mode, leg);
        }
    }
}

// spec: spec/08-modules.md §8.6.5 — 1075, arity selects the imported candidate.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-typecheck/src/program/support.rs found=S124 fixed=S127 owner=/dev
#[test]
fn s127_polymorphic_import_beside_local_by_arity() {
    s127_import_beside_local("run", 4);
}

fn check_cross_module_generic_overload(mode: &str, variant: &str) {
    let recursive = "(defn loop ([x] x) ([n x] (if (primitives/eq-i64 n 0) (loop x) (loop (primitives/sub-i64 n 1) x))))";
    let home = match variant {
        "nonrecursive" => "(defn loop ([x] x) ([n x] (loop x)))".to_owned(),
        "own_module" => format!("{recursive}\n(defn result [] (loop 1 73))"),
        _ => recursive.to_owned(),
    };
    let (imports, call) = match variant {
        "imported_bare" => ("(import [th [loop]])", "(loop 1 73)"),
        "two_instantiations" => (
            "",
            "(let [n (th/loop 1 73) s (th/loop 1 \"overload-string\")] (if (primitives/str-eq s \"overload-string\") n 91))",
        ),
        "own_module" => ("", "(th/result)"),
        _ => ("", "(th/loop 1 73)"),
    };
    let c = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("th.cl", &home);
    let out = match mode {
        "repl" => c.stdin(&format!("{imports}\n{call}\n")).output(),
        "run" | "link" => {
            let c = c.file(
                "user.cl",
                &format!("{imports}\n(defn main [] (primitives/pure {call}))\n"),
            );
            if mode == "run" {
                c.run("user.cl").output()
            } else {
                c.link_then_run("user.cl").output()
            }
        }
        _ => unreachable!(),
    };
    let diagnostics = format!("{}{}", out.stdout, out.stderr).to_lowercase();
    assert!(
        !diagnostics.contains("error") && !diagnostics.contains("warning"),
        "{variant} ({mode}) must compile without diagnostics: {}{}",
        out.stdout,
        out.stderr
    );
    if mode == "repl" {
        out.assert_ok()
            .assert_stdout_contains(":primitives/Int 73\n");
    } else {
        out.assert_exit(73);
    }
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — qualified recursive generic overload keeps its home instance.
#[test]
fn qualified_call_to_recursive_generic_overload_in_another_module() {
    check_cross_module_generic_overload("run", "qualified");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — qualified recursive generic overload keeps its home instance.
#[test]
fn qualified_call_to_recursive_generic_overload_in_another_module_link() {
    check_cross_module_generic_overload("link", "qualified");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — qualified recursive generic overload keeps its home instance.
#[test]
fn qualified_call_to_recursive_generic_overload_in_another_module_repl() {
    check_cross_module_generic_overload("repl", "qualified");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — bare imported recursive generic overload keeps its home instance.
#[test]
fn qualified_call_to_recursive_generic_overload_in_another_module_imported_bare() {
    check_cross_module_generic_overload("run", "imported_bare");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — bare imported recursive generic overload keeps its home instance.
#[test]
fn qualified_call_to_recursive_generic_overload_in_another_module_imported_bare_link() {
    check_cross_module_generic_overload("link", "imported_bare");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — bare imported recursive generic overload keeps its home instance.
#[test]
fn qualified_call_to_recursive_generic_overload_in_another_module_imported_bare_repl() {
    check_cross_module_generic_overload("repl", "imported_bare");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — recursive generic overload preserves both String and Int results.
#[test]
fn qualified_call_to_recursive_generic_overload_in_another_module_two_instantiations() {
    check_cross_module_generic_overload("run", "two_instantiations");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — recursive generic overload preserves both String and Int results.
#[test]
fn qualified_call_to_recursive_generic_overload_in_another_module_two_instantiations_link() {
    check_cross_module_generic_overload("link", "two_instantiations");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — recursive generic overload preserves both String and Int results.
#[test]
fn qualified_call_to_recursive_generic_overload_in_another_module_two_instantiations_repl() {
    check_cross_module_generic_overload("repl", "two_instantiations");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — nonrecursive cross-module overload control.
#[test]
fn qualified_call_to_nonrecursive_generic_overload_in_another_module() {
    check_cross_module_generic_overload("run", "nonrecursive");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — nonrecursive cross-module overload control.
#[test]
fn qualified_call_to_nonrecursive_generic_overload_in_another_module_link() {
    check_cross_module_generic_overload("link", "nonrecursive");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — nonrecursive cross-module overload control.
#[test]
fn qualified_call_to_nonrecursive_generic_overload_in_another_module_repl() {
    check_cross_module_generic_overload("repl", "nonrecursive");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — recursive home-module overload control.
#[test]
fn recursive_generic_overload_called_in_its_own_module() {
    check_cross_module_generic_overload("run", "own_module");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — recursive home-module overload control.
#[test]
fn recursive_generic_overload_called_in_its_own_module_link() {
    check_cross_module_generic_overload("link", "own_module");
}

// spec: spec/08-modules.md §8.6, spec/03-types.md §3.5 — recursive home-module overload control.
#[test]
fn recursive_generic_overload_called_in_its_own_module_repl() {
    check_cross_module_generic_overload("repl", "own_module");
}

// spec: spec/08-modules.md §8.5.2, §8.5.3 — condition 50, own parent and bare re-export controls.
#[test]
fn s127_dotted_reexport_inside_qualified_controls() {
    for body in [
        "(export [p [T]]) (deftype U (MkU [:primitives/Int v])) (defn run [] (match (x/U.MkU 4) [(x/U.MkU v) (primitives/add-i64 v 38)]))",
        "(export [p [Tr]]) (defn run [] (primitives/add-i64 (Tr.tm 4) 38))",
    ] {
        s126_private_subtree_check(
            || {
                s126_private_subtree_project(
            "(deftype T (MkT [:primitives/Int v])) (deftrait Tr (tm [x] primitives/Int)) (impl Tr primitives/Int (defn tm [x] x))", "", "(defn main [] (primitives/pure (x/run)))")
            .file("x.cl", body)
            },
            None,
        );
    }
}

fn s127_member_program(c: Cranelisp, expr: &str, mode: &str) -> helpers::e2e::CrOutput {
    match mode {
        "repl" => c.stdin(&format!("{expr}\n")).output(),
        "run" => c
            .file(
                "main.cl",
                &format!("(defn main [] (primitives/pure {expr}))\n"),
            )
            .run("main.cl")
            .output(),
        "link" => c
            .file(
                "main.cl",
                &format!("(defn main [] (primitives/pure {expr}))\n"),
            )
            .link_then_run("main.cl")
            .output(),
        _ => unreachable!(),
    }
}

fn s127_member_value(o: &helpers::e2e::CrOutput, mode: &str, expected: i32) {
    let text = format!("{}{}", o.stdout, o.stderr);
    assert!(
        !text.to_lowercase().contains("error") && !text.to_lowercase().contains("warning"),
        "no diagnostic: {text}"
    );
    assert_eq!(
        o.status.code(),
        Some(if mode == "repl" { 0 } else { expected }),
        "value status: {text}"
    );
    if mode == "repl" {
        assert!(
            o.stdout.contains(&format!(":primitives/Int {expected}")),
            "value: {text}"
        );
    }
}

fn s127_member_refused(
    o: &helpers::e2e::CrOutput,
    mode: &str,
    member: &str,
    private_home: Option<&str>,
    forbidden: i32,
) {
    let text = format!("{}{}", o.stdout, o.stderr);
    let checks = [
        (
            o.status.code() == Some(if mode == "repl" { 0 } else { 1 }),
            "refusal status",
        ),
        (
            text.to_lowercase().contains("error") && text.contains(member),
            "refusal names member",
        ),
        (
            private_home.is_none_or(|home| text.contains("private") && text.contains(home)),
            "private home named",
        ),
        (
            !o.stdout.contains(&format!(":primitives/Int {forbidden}"))
                && o.status.code() != Some(forbidden),
            "private code did not yield value",
        ),
    ];
    let failed: Vec<_> = checks
        .iter()
        .filter(|(ok, _)| !ok)
        .map(|(_, label)| *label)
        .collect();
    assert!(
        failed.is_empty(),
        "clauses failed: {}\n{text}",
        failed.join("; ")
    );
}

fn s127_private_accessor(mode: &str) {
    let o = s127_member_program(
        Cranelisp::new().with_prelude(PreludeVariant::None).file(
            "m.cl",
            "(deftype- P [:primitives/Int v])\n(defn give [] (P 5))\n",
        ),
        "(m/P.v (m/give))",
        mode,
    );
    s127_member_refused(&o, mode, "P.v", Some("m"), 5);
}

// spec: spec/08-modules.md §8.7.3 — private canonical accessor is inaccessible outside its subtree.
// defect: class=silent-accept locus=crates/cranelisp-typecheck/src/adt.rs::synthesise_one_accessor found=S127 owner=/dev
#[test]
fn private_product_accessor_not_reachable_from_outside_neg() {
    s127_private_accessor("run");
}

// spec: spec/08-modules.md §8.7.3 — private canonical accessor, linked route.
// defect: class=silent-accept locus=crates/cranelisp-typecheck/src/adt.rs::synthesise_one_accessor found=S127 owner=/dev
#[test]
fn private_product_accessor_not_reachable_from_outside_neg_link() {
    s127_private_accessor("link");
}

// spec: spec/08-modules.md §8.7.3 — private canonical accessor, REPL route.
// defect: class=silent-accept locus=crates/cranelisp-typecheck/src/adt.rs::synthesise_one_accessor found=S127 owner=/dev
#[test]
fn private_product_accessor_not_reachable_from_outside_neg_repl() {
    s127_private_accessor("repl");
}

// spec: spec/08-modules.md §8.7.3 — public accessor and private accessor in a child remain accessible; private sum constructor is refused outside.
#[test]
fn private_product_accessor_access_controls() {
    for mode in ["run", "link", "repl"] {
        for child in [false, true] {
            let source = if child {
                "(mod c)\n(deftype- P [:primitives/Int v])\n(defn give [] (P 5))\n"
            } else {
                "(deftype P [:primitives/Int v])\n(defn give [] (P 5))\n"
            };
            let c = Cranelisp::new()
                .with_prelude(PreludeVariant::None)
                .file("m.cl", source)
                .file("m/c.cl", "(defn read [] (m/P.v (m/give)))\n");
            let o = s127_member_program(
                c,
                if child {
                    "(m.c/read)"
                } else {
                    "(m/P.v (m/give))"
                },
                mode,
            );
            s127_member_value(&o, mode, 5);
        }
        let o = s127_member_program(
            Cranelisp::new()
                .with_prelude(PreludeVariant::None)
                .file("m.cl", "(deftype- P (Mk [:primitives/Int v]))\n"),
            "(match (m/P.Mk 5) [(m/P.Mk v) v])",
            mode,
        );
        s127_member_refused(&o, mode, "P.Mk", Some("m"), 5);
    }
}

// spec: spec/08-modules.md §8.7.3 — re-export makes a private type's qualified member public through the exporter.
#[test]
fn reexported_private_type_member_through_exporter() {
    for mode in ["run", "link", "repl"] {
        for keyword in ["deftype-", "deftype"] {
            let o = s127_member_program(
                Cranelisp::new()
                    .with_prelude(PreludeVariant::None)
                    .file(
                        "k.cl",
                        &format!("({keyword} P (Mk [:primitives/Int v]))\n(mod c)\n"),
                    )
                    .file("k/c.cl", "(export [k [P]])\n"),
                "(match (k.c/P.Mk 7) [(k.c/P.Mk v) v])",
                mode,
            );
            s127_member_value(&o, mode, 7);
        }
    }
}

// spec: spec/08-modules.md §8.7.3 — a private import exposes no member outside the importing module.
#[test]
fn private_import_is_not_an_exposure_neg() {
    for mode in ["run", "link", "repl"] {
        let o = s127_member_program(
            Cranelisp::new()
                .with_prelude(PreludeVariant::None)
                .file("k.cl", "(deftype- P (Mk [:primitives/Int v]))\n(mod c)\n")
                .file("k/c.cl", "(import [k [P]])\n"),
            "(match (k.c/P.Mk 7) [(k.c/P.Mk v) v])",
            mode,
        );
        s127_member_refused(&o, mode, "P.Mk", None, 7);
    }
}

// spec: spec/08-modules.md §8.7.3 — a public constructor's spelling does not expose a private type's members.
#[test]
fn public_value_spelled_like_private_type_exposes_no_member_neg() {
    for mode in ["run", "link", "repl"] {
        let o = s127_member_program(
            Cranelisp::new().with_prelude(PreludeVariant::None).file(
                "m.cl",
                "(deftype- P (Mk [:primitives/Int v]))\n(deftype T (P [:primitives/Bool w]))\n",
            ),
            "(match (m/P.Mk 7) [(m/P.Mk v) v])",
            mode,
        );
        s127_member_refused(&o, mode, "P.Mk", Some("m"), 7);
    }
}

fn check_qualified_constrained_namesake(mode: &str, imported: bool) {
    let c = Cranelisp::new().with_prelude(PreludeVariant::None)
        .file("traits.cl", "(deftrait Pass (pass [x] self))\n(impl Pass primitives/Int (defn pass [x] x))\n")
        .file("m.cl", "(import [traits [Pass pass]])\n(defn f [:primitives/Bool b :Pass x] (let [ignored (pass x)] 71))\n");
    let call = if imported {
        "(m/f true 1)"
    } else {
        "(test/f 0 1)"
    };
    let forms = "(import [traits [Pass pass] m [f]])\n(defn f [:primitives/Int a :Pass x] (let [ignored (pass x)] 41))";
    let c = c.file(
        "test.cl",
        &format!("{forms}\n(defn result [] {call})\n(defn main [] (primitives/pure (result)))\n"),
    );
    let out = match mode {
        "run" => c.run("test.cl").output(),
        "link" => c.link_then_run("test.cl").output(),
        "repl" => c.stdin("(test/result)\n").output(),
        _ => unreachable!(),
    };
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !text.to_lowercase().contains("error") && !text.to_lowercase().contains("warning"),
        "qualified constrained call must compile: {text}"
    );
    let expected = if imported { 71 } else { 41 };
    if mode == "repl" {
        out.assert_exit(0)
            .assert_stdout_contains(&format!(":primitives/Int {expected}\n"));
    } else {
        out.assert_exit(expected);
    }
}

// spec: spec/08-modules.md §8.6.5 — a qualified local constrained call keeps its specialisation beside an imported namesake.
#[test]
fn qualified_constrained_call_beside_imported_namesake() {
    check_qualified_constrained_namesake("run", false);
}

// spec: spec/08-modules.md §8.6.5 — the qualified local constrained call links to its own body.
#[test]
fn qualified_constrained_call_beside_imported_namesake_link() {
    check_qualified_constrained_namesake("link", false);
}

// spec: spec/08-modules.md §8.6.5 — the qualified local constrained call executes when loaded by the REPL.
#[test]
fn qualified_constrained_call_beside_imported_namesake_repl() {
    check_qualified_constrained_namesake("repl", false);
}

// spec: spec/08-modules.md §8.6.5 — the qualified imported twin selects the other constrained body.
#[test]
fn qualified_constrained_call_imported_twin() {
    check_qualified_constrained_namesake("run", true);
}

// spec: spec/08-modules.md §8.6.5 — the qualified imported twin links to the other constrained body.
#[test]
fn qualified_constrained_call_imported_twin_link() {
    check_qualified_constrained_namesake("link", true);
}

// spec: spec/08-modules.md §8.6.5 — the qualified imported twin executes when loaded by the REPL.
#[test]
fn qualified_constrained_call_imported_twin_repl() {
    check_qualified_constrained_namesake("repl", true);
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

// spec: spec/08-modules.md §8.8.3; §8.5.4 — absent primitive members are named
#[test]
fn empty_prelude_has_no_result_type() {
    let mut errors = Vec::new();
    for mode in ["run", "repl"] {
        for (expression, member) in [
            (
                "(match (primitives/Ok 1) [(primitives/Ok x) x (primitives/Err e) (primitives/str-len e)])",
                "Ok",
            ),
            (
                "((fn [:(primitives/Result primitives/Int primitives/String) x] 1) 0)",
                "Result",
            ),
        ] {
            let o = s130_capture("", expression, mode);
            s130_record(
                &mut errors,
                expression,
                s130_refusal(&o, &["module 'primitives' has no member", member]),
                &o,
            );
        }
        let o = s130_capture(
            "",
            "(match (primitives/Some 1) [(primitives/Some x) x primitives/None 0])",
            mode,
        );
        s130_record(&mut errors, "Option remains", s130_value(&o, mode, 1), &o);
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/08-modules.md §8.8.3; §8.5.4 — absent primitive members are named
#[test]
fn empty_prelude_has_no_race() {
    let mut errors = Vec::new();
    for mode in ["run", "repl"] {
        let o = s130_capture(
            "",
            "(primitives/race (primitives/pure 1) (primitives/pure 1))",
            mode,
        );
        s130_record(
            &mut errors,
            "race is absent",
            s130_refusal(&o, &["module 'primitives' has no member", "race"]),
            &o,
        );
        let o = s130_capture(
            "",
            "(primitives/select [(primitives/pure 1) (primitives/pure 1)])",
            mode,
        );
        // Batch capture wraps this IO description in pure, so its exit is zero.
        s130_record(
            &mut errors,
            "select remains",
            s130_value(&o, mode, if mode == "repl" { 1 } else { 0 }),
            &o,
        );
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

fn s130_path_project(top: bool) -> Cranelisp {
    let child = "(mod r)\n(defn g [] 11)\n(deftype T [:primitives/Int v])\n(deftrait Tr (tr [x] primitives/Int))\n";
    let mut cr = Cranelisp::new()
        .env("CRANELISP_NO_LENIENT", "1")
        .file("a/q.cl", child)
        .file("a/q/r.cl", "(defn h [] 11)\n");
    if top {
        cr = cr
            .file("q.cl", &child.replace("11", "99"))
            .file("q/r.cl", "(defn h [] 99)\n");
    }
    cr
}
fn s130_path_run(cr: Cranelisp, a: &str, expr: &str) -> helpers::e2e::CrOutput {
    cr.file("a.cl", a)
        .user(&format!("(defn main [] (primitives/pure {expr}))\n"))
        .run("user.cl")
        .output()
}

// spec: spec/08-modules.md §8.11.2.1, §8.6.6, §8.2.1
// defect: class=wrong-scope-lookup locus=src/ found=S130 owner=/dev
#[test]
fn s130_declared_child_installs_no_short_name() {
    let mut errors = Vec::new();
    for declaration in [
        "(mod q)",
        "(mod- q)",
        "(mod q (mod r) (defn g [] 11) (deftype T [:primitives/Int v]) (deftrait Tr (tr [x] primitives/Int)))",
        "last",
    ] {
        for (forms, expr, n) in [
            ("(defn value [] (q/g))", "(a/value)", 99),
            ("(defn value [] (q.r/h))", "(a/value)", 99),
            ("(import [q [g]])\n(defn value [] (g))", "(a/value)", 99),
            (
                "(import [(q qq) [g]])\n(defn value [] (g))",
                "(a/value)",
                99,
            ),
            ("(export [q [g]])", "(a/g)", 99),
            ("(defn value [:q/T t] (q/T.v t))", "(a/value (q/T 99))", 99),
            (
                "(deftype Local L0)\n(impl q/Tr Local (defn tr [x] 99))",
                "(q/tr a/L0)",
                99,
            ),
            ("(defn value [] (a.q/g))", "(a/value)", 11),
            ("(defn value [] (a.q.r/h))", "(a/value)", 11),
            ("(import [a.q.r [h]])\n(defn value [] (h))", "(a/value)", 11),
            (
                "(import [(a.q lq) []])\n(defn value [] (lq/g))",
                "(a/value)",
                11,
            ),
            (
                "(import [(a.q lq) []])\n(defn value [] (lq.r/h))",
                "(a/value)",
                11,
            ),
        ] {
            let source = if declaration == "last" {
                format!("{forms}\n(mod q)\n")
            } else {
                format!("{declaration}\n{forms}\n")
            };
            let o = s130_path_run(s130_path_project(true), &source, expr);
            s130_record(
                &mut errors,
                &format!("{declaration}: {forms}"),
                s130_value(&o, "run", n),
                &o,
            );
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/08-modules.md §8.11.2.1, §8.3.8
// defect: class=wrong-scope-lookup locus=src/ found=S130 owner=/dev
#[test]
fn s130_child_named_as_an_ancestor_captures_no_path() {
    let mut errors = Vec::new();
    for child in ["a", "z"] {
        for nested in [false, true] {
            let cr = Cranelisp::new()
                .env("CRANELISP_NO_LENIENT", "1")
                .file(&format!("a/{child}.cl"), "(defn g [] 11)\n")
                .file(&format!("a/b/{child}.cl"), "(defn g [] 11)\n");
            let cr = if nested {
                cr.file("a.cl", "(mod b)\n(defn g [] 99)\n").file(
                    "a/b.cl",
                    &format!("(mod {child})\n(import [super [g]])\n(defn value [] (g))\n"),
                )
            } else {
                cr.file(
                    "a.cl",
                    &format!("(mod {child})\n(defn g [] 99)\n(defn value [] (a/g))\n"),
                )
            };
            let expr = if nested { "(a.b/value)" } else { "(a/value)" };
            let o = cr
                .user(&format!("(defn main [] (primitives/pure {expr}))\n"))
                .run("user.cl")
                .output();
            s130_record(&mut errors, child, s130_value(&o, "run", 99), &o);
        }
    }
    for nested in [false, true] {
        let cr = Cranelisp::new()
            .env("CRANELISP_NO_LENIENT", "1")
            .file("a.cl", "(mod a)\n(mod b)\n(defn g [] 99)\n")
            .file("a/a.cl", "(defn g [] 11)\n")
            .file(
                "a/b.cl",
                "(mod a)\n(import [super [g]])\n(defn value [] (g))\n",
            )
            .file("a/b/a.cl", "(defn g [] 11)\n");
        let expr = if nested { "(a.b.a/g)" } else { "(a.a/g)" };
        let o = cr
            .user(&format!("(defn main [] (primitives/pure {expr}))\n"))
            .run("user.cl")
            .output();
        s130_record(
            &mut errors,
            "full child path control",
            s130_value(&o, "run", 11),
            &o,
        );
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/08-modules.md §8.11.2.1
// defect: class=silent-accept locus=src/ found=S130 owner=/dev
#[test]
fn s130_child_short_name_with_no_top_level_module_is_refused_neg() {
    let mut errors = Vec::new();
    for (forms, expr) in [
        ("", "(q/g)"),
        ("", "(q.r/h)"),
        ("(import [q [g]])", "(g)"),
        ("(import [q.r [h]])", "(h)"),
        ("(export [q.r [h]])", "(h)"),
    ] {
        for control in [false, true] {
            let forms = if control {
                forms.replace("q", "a.q")
            } else {
                forms.to_string()
            };
            let expr = if control {
                expr.replace("q", "a.q")
            } else {
                expr.to_string()
            };
            let a = format!("(mod q)\n{forms}\n(defn value [] {expr})\n");
            let cr = s130_path_project(false)
                .file("a.cl", &a)
                .user("(defn main [] (primitives/pure (a/value)))\n")
                .run("user.cl")
                .timeout(std::time::Duration::from_secs(3));
            match cr.try_output() {
                Ok(o) => s130_record(
                    &mut errors,
                    &a,
                    if control {
                        s130_value(&o, "run", 11)
                    } else {
                        s130_refusal(&o, &["q", "not found"])
                    },
                    &o,
                ),
                Err(e) => errors.push(format!("{a}: {e}")),
            }
        }
    }
    for control in [false, true] {
        let path = if control { "user.q.r" } else { "q.r" };
        let o = Cranelisp::new()
            .env("CRANELISP_NO_LENIENT", "1")
            .user("")
            .file("user/q.cl", "(mod r)\n(defn g [] 11)\n")
            .file("user/q/r.cl", "(defn h [] 11)\n")
            .stdin(&format!("(mod q)\n(import [{path} [h]])\n(h)\n/quit\n"))
            .output();
        let saved = o.read_tmp("user.cl");
        s130_record(
            &mut errors,
            "prompt import",
            if control {
                s130_value(&o, "repl", 11)
            } else {
                s130_refusal(&o, &["not found"]) && !saved.contains("(import [q.r")
            },
            &o,
        );
    }
    for (form, expression) in [
        ("", "(q/g)"),
        ("", "(q.r/h)"),
        ("(import [q [g]])", "(g)"),
        ("(import [q.r [h]])", "(h)"),
        ("(export [q.r [h]])", "(user/h)"),
    ] {
        for control in [false, true] {
            let form = if control {
                form.replace("q", "user.q")
            } else {
                form.to_string()
            };
            let expression = if control {
                expression
                    .replace("(q/", "(user.q/")
                    .replace("(q.r/", "(user.q.r/")
            } else {
                expression.to_string()
            };
            let o = Cranelisp::new()
                .env("CRANELISP_NO_LENIENT", "1")
                .user("(mod q)\n")
                .file("user/q.cl", "(mod r)\n(defn g [] 11)\n")
                .file("user/q/r.cl", "(defn h [] 11)\n")
                .stdin(&format!("{form}\n{expression}\n/quit\n"))
                .output();
            let saved = o.read_tmp("user.cl");
            s130_record(
                &mut errors,
                &format!("prompt {form} {expression}"),
                if control {
                    s130_value(&o, "repl", 11)
                } else {
                    s130_refusal(&o, &["q", "not found"])
                        && (form.is_empty() || !saved.contains(&form))
                },
                &o,
            );
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/08-modules.md §8.11.2.1, §8.6.6
// defect: class=resolver-mirror locus=src/ found=S130 owner=/dev
#[test]
fn s130_alias_led_import_path_reads_through_the_alias() {
    let mut errors = Vec::new();
    for (target, n) in [("b", 12), ("a.q", 11)] {
        for (body, expr) in [
            ("(import [p.r [h]])", "(h)"),
            ("(import [p [g]])", "(g)"),
            ("(export [p.r [h]])", "(a/h)"),
            ("", "(p.r/h)"),
            ("(import [b.r [h]])", "(h)"),
        ] {
            for late in [false, true] {
                let alias = format!("(import [({target} p) []])");
                let body = if late {
                    format!("{body}\n{alias}")
                } else {
                    format!("{alias}\n{body}")
                };
                let a = format!("(mod q)\n{body}\n(defn value [] {expr})\n");
                let expected = if body.contains("[b.r") { 12 } else { n };
                let cr = s130_path_project(false)
                    .file("b.cl", "(mod r)\n(defn g [] 12)\n")
                    .file("b/r.cl", "(defn h [] 12)\n")
                    .file("a.cl", &a)
                    .user("(defn main [] (primitives/pure (a/value)))\n")
                    .run("user.cl")
                    .timeout(std::time::Duration::from_secs(2));
                match cr.try_output() {
                    Ok(o) => s130_record(&mut errors, &a, s130_value(&o, "run", expected), &o),
                    Err(e) => errors.push(format!("{a}: {e}")),
                }
            }
        }
    }
    let o = Cranelisp::new()
        .env("CRANELISP_NO_LENIENT", "1")
        .file("b.cl", "(mod r)\n(defn g [] 12)\n")
        .file("b/r.cl", "(defn h [] 12)\n")
        .stdin("(import [(b p) []])\n(import [p.r [h]])\n(h)\n/quit\n")
        .output();
    s130_record(
        &mut errors,
        "alias at prompt",
        s130_value(&o, "repl", 12),
        &o,
    );
    // A mount is a declared alias too; keep the mounted target outside the project tier.
    let o = Cranelisp::new()
        .env("CRANELISP_NO_LENIENT", "1")
        .file("b.cl", "(mod r)\n")
        .file("b/r.cl", "(defn h [] 12)\n")
        .file("mount.cl", "(export [(b p) []])\n")
        .user("(import [mount.p.r [h]])\n(defn main [] (primitives/pure (h)))\n")
        .run("user.cl")
        .timeout(std::time::Duration::from_secs(2))
        .try_output();
    match o {
        Ok(o) => s130_record(&mut errors, "mount alias", s130_value(&o, "run", 12), &o),
        Err(e) => errors.push(e.to_string()),
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/08-modules.md §8.3.8, §8.6.6
// defect: class=wrong-reject locus=crates/cranelisp-types found=S130 owner=/arch
#[test]
fn s130_super_qualifier_names_the_parent() {
    let mut errors = Vec::new();
    let parent = "(mod b)\n(defn f [] 7)\n(deftype T (K [:primitives/Int v]))\n(deftrait Tr (tr [x] primitives/Int))\n";
    for alias in [false, true] {
        for super_file in [false, true] {
            for (forms, expr) in [
                ("", "(super/f)"),
                ("(import [super [K]])", "(match (K 7) [(super/K v) v])"),
                (
                    "(import [super [K]])\n(defn read [:super/T t] 7)",
                    "(read (K 7))",
                ),
                (
                    "(deftype Local L0)\n(impl super/Tr Local (defn tr [x] 7))",
                    "(super/tr L0)",
                ),
                ("", "(a/f)"),
                ("(import [super [f]])", "(f)"),
                ("(import [(super p) []])", "(p/f)"),
            ] {
                let cr = Cranelisp::new()
                    .env("CRANELISP_NO_LENIENT", "1")
                    .file("a.cl", parent)
                    .file("x.cl", "(defn f [] 99)\n");
                let cr = if super_file {
                    cr.file("super.cl", "(defn f [] 42)\n")
                } else {
                    cr
                };
                if alias && expr == "(a/f)" {
                    continue;
                }
                let alias = if alias { "(import [(x a) []])" } else { "" };
                let o = cr
                    .file(
                        "a/b.cl",
                        &format!("{alias}\n{forms}\n(defn value [] {expr})\n"),
                    )
                    .user("(defn main [] (primitives/pure (a.b/value)))\n")
                    .run("user.cl")
                    .output();
                s130_record(&mut errors, expr, s130_value(&o, "run", 7), &o);
            }
        }
    }
    for super_file in [false, true] {
        for (forms, expr) in [
            ("", "(super/f)"),
            ("(defn read [:super/T t] 7)", "7"),
            (
                "(deftype T (K [:primitives/Int v]))",
                "(match (K 7) [(super/K v) v])",
            ),
            ("", "(super/mm)"),
        ] {
            let cr = Cranelisp::new()
                .env("CRANELISP_NO_LENIENT", "1")
                .env("CRANELISP_MODULE_TRACE", "1");
            let cr = if super_file {
                cr.file(
                    "super.cl",
                    "(defn f [] 42)\n(deftype T (K [:primitives/Int v]))\n(defmacro mm [] (macros/SexpInt 42))\n",
                )
            } else {
                cr
            };
            let o = cr
                .user(&format!(
                    "{forms}\n(defn main [] (primitives/pure {expr}))\n"
                ))
                .run("user.cl")
                .output();
            let t = format!("{}{}", o.stdout, o.stderr);
            s130_record(
                &mut errors,
                "parentless super is a located error",
                s130_refusal(&o, &["super"])
                    && t.contains("user.cl:")
                    && !t.contains("unknown")
                    && !t.contains("undefined")
                    && !o.tmp_exists(".cranelisp-cache/super.meta.json"),
                &o,
            );
        }
    }
    let o = Cranelisp::new()
        .env("CRANELISP_NO_LENIENT", "1")
        .file("a.cl", parent)
        .file("a/b.cl", "")
        .stdin("/mod a.b\n/sig super/f\n/quit\n")
        .output();
    s130_record(
        &mut errors,
        "signature in child",
        o.stdout.contains("a/f") && !o.stdout.to_lowercase().contains("unknown"),
        &o,
    );
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/08-modules.md §8.6.6, §8.11.2.1; repl/spec/05-error-presentation.md §5.1
// defect: class=resolver-mirror locus=src/process_form/dependency.rs found=S130 owner=/dev
#[test]
fn s130_drive_alias_identity_run_and_repl() {
    let mut errors = Vec::new();
    for mode in ["run", "repl"] {
        for present in [false, true] {
            let forms = "(import [(p.x p) []])\n(import [p.r [h]])";
            let mut cr = Cranelisp::new()
                .with_prelude(PreludeVariant::None)
                .env("CRANELISP_NO_LENIENT", "1")
                .file("p.cl", "(mod x)\n")
                .file("p/x.cl", "(mod r)\n")
                .timeout(std::time::Duration::from_secs(5));
            if present {
                cr = cr.file("p/x/r.cl", "(defn h [] 17)\n");
            }
            let o = if mode == "run" {
                cr.user(&format!("{forms}\n(defn main [] (primitives/pure (h)))\n"))
                    .run("user.cl")
                    .output()
            } else {
                cr.stdin(&format!("{forms}\n(h)\n/quit\n")).output()
            };
            let text = format!("{}{}", o.stdout, o.stderr);
            let ok = if present {
                s130_value(&o, mode, 17)
            } else {
                s130_refusal(&o, &["not found", "p.x.r"])
                    && o.status.code() == Some(if mode == "run" { 1 } else { 0 })
                    && text.contains("p/x.cl")
                    && text.contains("at 0..7:")
            };
            s130_record(
                &mut errors,
                &format!("self-led {mode}, present={present}"),
                ok,
                &o,
            );
        }
        for expr in ["(h)", "(p.r/h)"] {
            let forms = "(import [(b p) []])\n(import [(c b) []])\n(import [p.r [h]])";
            let cr = Cranelisp::new()
                .with_prelude(PreludeVariant::None)
                .env("CRANELISP_NO_LENIENT", "1")
                .file("b.cl", "(mod r)\n")
                .file("c.cl", "(mod r)\n")
                .file("b/r.cl", "(defn h [] 23)\n")
                .file("c/r.cl", "(defn h [] 47)\n")
                .timeout(std::time::Duration::from_secs(5));
            let o = if mode == "run" {
                cr.user(&format!(
                    "{forms}\n(defn main [] (primitives/pure {expr}))\n"
                ))
                .run("user.cl")
                .output()
            } else {
                cr.stdin(&format!("{forms}\n{expr}\n/quit\n")).output()
            };
            s130_record(
                &mut errors,
                &format!("chained {mode} {expr}"),
                s130_value(&o, mode, 23),
                &o,
            );
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/08-modules.md §8.6.6; repl/spec/05-error-presentation.md §5.1
// defect: class=unbounded-search locus=src/process_form/dependency.rs::follow_mounts found=S130 owner=/dev
#[test]
fn s130_self_extending_mount_is_a_located_refusal_run_and_repl() {
    let mut errors = Vec::new();
    for mode in ["run", "repl"] {
        for target in ["p.s.a", "p.k"] {
            let cr = Cranelisp::new()
                .with_prelude(PreludeVariant::None)
                .env("CRANELISP_NO_LENIENT", "1")
                .file("p.cl", &format!("(export [({target} s) []])\n"))
                .timeout(std::time::Duration::from_secs(5));
            let cr = if mode == "run" {
                cr.user("(import [p.s [h]])\n(defn main [] (primitives/pure (h)))\n")
                    .run("user.cl")
            } else {
                cr.stdin("(import [p.s [h]])\n/quit\n")
            };
            match cr.try_output() {
                Ok(o) => {
                    let text = format!("{}{}", o.stdout, o.stderr);
                    let reason = if target == "p.s.a" {
                        text.contains("export mounts do not settle")
                            && text.contains("p.s -> p.s.a -> p.s.a.a")
                    } else {
                        !text.contains("do not settle") && !text.contains("form a cycle")
                    };
                    let located = text.contains("at 9..16:")
                        && (mode == "repl" || text.contains("user.cl:1:10:"));
                    s130_record(
                        &mut errors,
                        &format!("{mode} {target}"),
                        s130_refusal(
                            &o,
                            &[if target == "p.k" { "p.k" } else { "p.s" }, "not found"],
                        ) && reason
                            && located
                            && o.status.code() == Some(if mode == "run" { 1 } else { 0 }),
                        &o,
                    );
                }
                Err(e) => errors.push(format!("{mode} {target}: {e}")),
            }
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/08-modules.md §8.1.1, §8.3, §8.5 — DE1: an ancestor may use a dotted entry's members, imports and types at startup.
// QA: tests/plan/s130-evidence-delta.md §13.21, §13.23, §13.29. This holds the composed shape, not the registration-order race.
#[test]
fn s130_de1_dotted_entry_members_are_available_to_its_ancestor() {
    let mut failures = Vec::new();
    for (leg, ancestor) in [
        ("qualified", "(defn g [] (a.b/f))"),
        ("import", "(import [a.b [f]])\n(defn g [] (f))"),
        (
            "type",
            "(defn take [:a.b/Token x] (match x [(a.b/Token n) n]))\n(defn g [] (take (a.b/Token 7)))",
        ),
    ] {
        for declaration_first in [true, false] {
            let ancestor = if declaration_first {
                format!("(mod b)\n{ancestor}\n")
            } else {
                format!("{ancestor}\n(mod b)\n")
            };
            for mode in ["run", "link", "repl"] {
                let cr = Cranelisp::new()
                    .with_prelude(PreludeVariant::None)
                    .env("CRANELISP_NO_LENIENT", "1")
                    .timeout(Duration::from_secs(20))
                    .file("a.cl", &ancestor)
                    .file("a/b.cl", "(deftype Token (Token [:primitives/Int n]))\n(defn f [] 7)\n(defn main [] (primitives/pure (f)))\n");
                let out = match mode {
                    "run" => cr.run("a.b").output(),
                    "link" => cr.link("a.b").cli_flag("-o").cli_flag("de1-entry").output(),
                    "repl" => cr
                        .repl()
                        .cli_flag("a.b")
                        .stdin("(f)\n919191\n/quit\n")
                        .output(),
                    _ => unreachable!(),
                };
                let value_ok = if mode == "link" {
                    if out.status.success() && out.tmp_exists("de1-entry") {
                        let linked = std::process::Command::new(out.tmpdir.join("de1-entry"))
                            .current_dir(&out.tmpdir)
                            .stdin(std::process::Stdio::null())
                            .output()
                            .inspect(|out| {
                                helpers::e2e::assert_no_concrete_instance_demand(
                                    &String::from_utf8_lossy(&out.stdout),
                                    &String::from_utf8_lossy(&out.stderr),
                                )
                            })
                            .expect("run DE1's explicit output path");
                        let ok = linked.status.code() == Some(7)
                            && linked.stdout.is_empty()
                            && linked.stderr.is_empty();
                        if !ok {
                            failures.push(format!("DE1 {leg} declaration_first={declaration_first} executable: {linked:?}"));
                        }
                        ok && !format!("{}{}", out.stdout, out.stderr)
                            .to_lowercase()
                            .contains("error")
                    } else {
                        false
                    }
                } else {
                    s130_value(&out, mode, 7)
                        && (mode != "repl" || out.stdout.contains(":primitives/Int 919191"))
                };
                s130_record(
                    &mut failures,
                    &format!("DE1 {leg} declaration_first={declaration_first} {mode}"),
                    value_ok,
                    &out,
                );
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

// spec: spec/08-modules.md §8.1.1 — a dotted entry must compile its ancestor and report a failure there.
// spec: repl/spec/00-cli-invocation.md §0.2.1.1, §0.5.6 — DE1's explicit output path preserves dotted entry resolution.
// QA: tests/plan/s130-evidence-delta.md §13.29 — detects bypassing the ancestor by linking the file target.
#[test]
fn s130_de1_dotted_link_entry_neg_refuses_an_error_in_its_ancestor() {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .env("CRANELISP_NO_LENIENT", "1")
        .timeout(Duration::from_secs(20))
        .file("a.cl", "(mod b)\n(defn g [] missing-in-ancestor)\n")
        .file(
            "a/b.cl",
            "(defn f [] 7)\n(defn main [] (primitives/pure (f)))\n",
        )
        .link("a.b")
        .cli_flag("-o")
        .cli_flag("de1-entry")
        .output();
    assert_eq!(out.status.code(), Some(1), "{}\n{}", out.stdout, out.stderr);
    assert!(
        s130_refusal(&out, &["missing-in-ancestor"])
            && format!("{}{}", out.stdout, out.stderr).contains("a.cl:2:"),
        "the ancestor error must be located in a.cl:2; stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
    assert!(
        !out.tmp_exists("de1-entry"),
        "a refused link must not produce an executable"
    );
}

#[path = "helpers/s130.rs"]
mod s130_evidence;

const S130_TL1_INSTANCE_LIB: &str = "(deftype (Opt a) Nn (Sm [:a v]))\n(deftrait D (dd [self] primitives/Int))\n(impl D (Opt a) (defn dd [x] 7))\n(defn e1 [x] (dd Nn))\n(defn ea ([x] (dd Nn)) ([x y] 0))\n";

// spec: repl/spec/05-error-presentation.md §5.3; spec/07-traits.md §7.1.5 — a determined default result used as String is refused at the importing call.
// QA: tests/plan/s130-evidence-delta.md §13.187 — step-1 control; no foreign-instance refusal or step-10 claim.
#[test]
fn s130_tl1_old_default_result_mismatch_is_at_importing_call() {
    use s130_evidence as e;
    let lib = "(deftrait Z (zz [self] 7))\n(impl Z primitives/Int)\n(defn ea ([x] (ea x x)) ([x y] (zz x)))\n(defn e1 [x] (zz x))\n";
    let mut ev = e::Evidence::default();
    for name in ["ea", "e1"] {
        for mode in ["run", "link", "repl"] {
            let mut default_diagnostic = None;
            for &plain in if name == "e1" {
                &[false, true][..]
            } else {
                &[false][..]
            } {
                for twin in [false, true] {
                    let call = format!("({name} 3)");
                    let expr = if twin {
                        format!("(primitives/add-i64 1 {call})")
                    } else {
                        format!("(use-str {call})")
                    };
                    let prefix = format!(
                        "(import [lib [{name}]])\n(defn use-str [:primitives/String x] (primitives/str-len x))\n;; {}\n",
                        "p".repeat(600)
                    );
                    let source = format!("{prefix}(defn main [] (primitives/pure {expr}))\n");
                    let turn = format!("(let [padding \"{}\"] {expr})", "p".repeat(600));
                    let plain_lib = lib.replace("(defn e1 [x] (zz x))", "(defn e1 [x] 7)");
                    let cr = e::bare()
                        .file("lib.cl", if plain { &plain_lib } else { lib })
                        .file("main.cl", &source);
                    let o = match mode {
                        "run" => cr.run("main.cl").output(),
                        "link" => cr.link_then_run("main.cl").output(),
                        _ => cr.stdin(&format!("{prefix}\n{turn}\n/quit\n")).output(),
                    };
                    let t = e::text(&o);
                    if twin {
                        ev.leg(
                            &format!("old TL1 {name} {mode} twin answers 8"),
                            e::clean(&t)
                                && o.status.code() == Some(if mode == "repl" { 0 } else { 8 })
                                && (mode != "repl" || e::value(&t, 8)),
                            &o,
                        );
                    } else {
                        let refused = e::mismatch(&t)
                            && t.contains("String")
                            && t.contains("Int")
                            && o.status.code() == Some(if mode == "repl" { 0 } else { 1 });
                        ev.leg(&format!("old TL1 {name} {mode} mismatch"), refused, &o);
                        let subject = if name == "e1" { &expr } else { &call };
                        let place = if mode == "repl" {
                            let start = turn.find(subject).unwrap();
                            format!("at {start}..{}:", start + subject.len())
                        } else {
                            format!(
                                "main.cl:4:{}:",
                                source.lines().nth(3).unwrap().find(subject).unwrap() + 1
                            )
                        };
                        let span = if mode == "repl" {
                            place.clone()
                        } else {
                            let start = source.find(subject).unwrap();
                            format!("at {start}..{}:", start + subject.len())
                        };
                        ev.leg(&format!("step-1 control {name} {mode} plain={plain} importing use {place} {span}"),
                        refused && t.contains(&place) && t.contains(&span) && !t.contains("lib.cl"), &o);
                        if name == "e1" {
                            let diagnostic = t.lines().find_map(|line| {
                                line.find("error:")
                                    .or_else(|| line.find("Error:"))
                                    .map(|at| {
                                        line[at..].replace(
                                            o.tmpdir.to_string_lossy().as_ref(),
                                            "<PROJECT>",
                                        )
                                    })
                            });
                            if plain {
                                ev.leg(&format!("step-1 control e1 {mode} plain-function twin has identical words"),
                                diagnostic.is_some() && diagnostic == default_diagnostic, &o);
                            } else {
                                default_diagnostic = diagnostic;
                            }
                        }
                    }
                }
            }
        }
    }
    ev.finish();
}

// spec: repl/spec/05-error-presentation.md §5.3; design/typecheck/traits.md §7.0.10 PL1, PL5 — foreign instance ambiguity belongs to the importing call, local ambiguity to the template.
// defect: class=unanchored-expansion-diagnostic locus=crates/cranelisp-typecheck/src/traits/monomorphise.rs found=S130 owner=/dev
#[test]
fn s130_tl1_imported_template_ambiguity_is_at_the_call() {
    use s130_evidence as e;
    let mut ev = e::Evidence::default();
    for name in ["e1", "ea"] {
        for mode in ["run", "link", "repl"] {
            let call = format!("({name} 3)");
            let prefix = format!(
                "(import [lib [{name}]])\n;; padding\n(defn unrelated [] \"{}\")\n",
                "p".repeat(600)
            );
            let source = format!("{prefix}(defn main [] (primitives/pure {call}))\n");
            let template = S130_TL1_INSTANCE_LIB
                .find(&format!("(defn {name}"))
                .unwrap();
            let unrelated = source.find("(defn unrelated").unwrap();
            assert!(
                template > unrelated && S130_TL1_INSTANCE_LIB.len() < prefix.len(),
                "old template offsets must fall in the unrelated form"
            );
            let turn = format!("(let [padding \"{}\"] {call})", "p".repeat(600));
            let cr = e::bare()
                .file("lib.cl", S130_TL1_INSTANCE_LIB)
                .file("main.cl", &source);
            let o = match mode {
                "run" => cr.run("main.cl").output(),
                "link" => cr.link_then_run("main.cl").output(),
                _ => cr
                    .stdin(&format!("(import [lib [{name}]])\n{turn}\n/quit\n"))
                    .output(),
            };
            let text = e::text(&o);
            let place = if mode == "repl" {
                let start = turn.find(&call).unwrap();
                format!("at {start}..{}:", start + call.len())
            } else {
                format!(
                    "main.cl:4:{}:",
                    source.lines().nth(3).unwrap().find(&call).unwrap() + 1
                )
            };
            let refused = text.to_lowercase().contains("ambiguous")
                && text.matches(&format!("lib/{name}")).count() == 1;
            ev.leg(
                &format!("TL1 {name} {mode} intended ambiguity and one name"),
                refused,
                &o,
            );
            ev.leg(
                &format!("TL1 {name} {mode} call location {place}"),
                refused && text.contains(&place),
                &o,
            );
            // No instance is demanded by this import-only consumer.
            let cr = e::bare()
                .file("lib.cl", S130_TL1_INSTANCE_LIB)
                .user("(import [lib []])\n(defn main [] (primitives/pure 0))\n");
            let control = if mode == "link" {
                cr.link_then_run("user.cl").output()
            } else if mode == "run" {
                cr.run("user.cl").output()
            } else {
                cr.stdin("0\n/quit\n").output()
            };
            ev.leg(
                &format!("TL1 {name} {mode} library accepted alone"),
                control.status.success() && e::clean(&e::text(&control)),
                &control,
            );
            let local = format!("{S130_TL1_INSTANCE_LIB}(defn main [] (primitives/pure {call}))\n");
            let cr = e::bare().file("local.cl", &local);
            let control = if mode == "link" {
                cr.link_then_run("local.cl").output()
            } else if mode == "run" {
                cr.run("local.cl").output()
            } else {
                cr.stdin(&format!("(begin {S130_TL1_INSTANCE_LIB}{call})\n/quit\n"))
                    .output()
            };
            let text = e::text(&control);
            let clause = if name == "e1" {
                "(defn e1 [x] (dd Nn))"
            } else {
                "([x] (dd Nn))"
            };
            let start = S130_TL1_INSTANCE_LIB.find(clause).unwrap();
            let place = if mode == "repl" {
                format!("at {}..{}:", start + 7, start + 7 + clause.len())
            } else {
                let line = S130_TL1_INSTANCE_LIB[..start]
                    .bytes()
                    .filter(|c| *c == b'\n')
                    .count()
                    + 1;
                let column = S130_TL1_INSTANCE_LIB[..start]
                    .rsplit('\n')
                    .next()
                    .unwrap()
                    .len()
                    + 1;
                format!("local.cl:{line}:{column}:")
            };
            ev.leg(
                &format!("TL1 {name} {mode} local template control"),
                text.to_lowercase().contains("ambiguous") && text.contains(&place),
                &control,
            );
        }
    }
    ev.finish();
}

// spec: repl/spec/05-error-presentation.md §5.3; spec/07-traits.md §7.1.5 — TL2, an inherited imported default's refusal is at the impl form.
// defect: class=unanchored-expansion-diagnostic locus=crates/cranelisp-typecheck/src/traits/impl_check.rs found=S130 owner=/dev
#[test]
fn s130_tl2_imported_inherited_default_refusal_is_at_impl() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    let lib = "(deftrait Y (yy [self] primitives/Int))\n(impl Y primitives/Int (defn yy [x] 5))\n(deftrait Z (zz [self] (yy self)))\n";
    for mode in ["run", "link", "repl"] {
        for wrong in [false, true] {
            let implementation = format!(
                "(impl Z primitives/{})",
                if wrong { "String" } else { "Int" }
            );
            let source = format!(
                "(import [lib [Z zz]])\n(defn padpad [] \"{}\")\n{implementation}\n(defn main [] (primitives/pure (zz 3)))\n",
                "x".repeat(180)
            );
            let c = e::bare().file("lib.cl", lib).file("main.cl", &source);
            let o = match mode {
                "run" => c.run("main.cl").output(),
                "link" => c.link_then_run("main.cl").output(),
                _ => c
                    .stdin(&format!(
                        "(import [lib [Z zz]])\n{implementation}\n(zz 3)\n/quit\n"
                    ))
                    .output(),
            };
            let t = e::text(&o);
            let ok = if wrong {
                let diagnostic = if mode == "repl" { e::turn(&o, 1) } else { &t };
                let place = if mode == "repl" {
                    format!("at 0..{}:", implementation.len())
                } else {
                    "main.cl:3:1:".to_owned()
                };
                let message = "impl of trait `Z` for `primitives/String`: method `zz` does not conform: no impl of trait lib/Y for type String";
                diagnostic.contains(&format!("{message}\n"))
                    && diagnostic.contains(&place)
                    && !diagnostic.contains(&format!(
                        "at {}..{}:",
                        lib.find("(yy self)").unwrap(),
                        lib.find("(yy self)").unwrap() + "(yy self)".len()
                    ))
                    && !diagnostic.contains("internal")
            } else {
                s130_value(&o, mode, 5) && e::clean(&t)
            };
            evidence.leg(&format!("TL2 {mode} wrong={wrong}"), ok, &o);
        }
    }
    evidence.finish();
}

// spec: spec/03-types.md §3.11; repl/spec/05-error-presentation.md §5.3 — a user-written binder keeps its name in an ambiguity diagnostic.
// defect: class=wrong-diagnostic locus=crates/cranelisp-typecheck/src/program/finalize/ambiguity.rs found=S130 owner=/dev
#[test]
fn s130_tl2_user_binder_beginning_with_underscores_is_named() {
    use s130_evidence as e;
    let mut evidence = e::Evidence::default();
    for mode in ["run", "link", "repl"] {
        for name in ["k", "__k"] {
            let definition = format!("(defn main [] ((fn [{name}] (cst {name})) []))");
            let start = definition.rfind(name).unwrap();
            let message = format!(
                "ambiguous type: the parameter `{name}` in `main` remains unpinned after inference — the equivalent standalone function would also fail to infer it (spec §3.11); add a `:Type` annotation to `{name}`"
            );
            let old = "ambiguous type; add an annotation to pin the type of the polymorphic value bound in `main` (spec §3.11)";
            let cr = e::bare().file("main.cl", &format!("(defn cst [x] 3)\n{definition}\n"));
            let out = match mode {
                "run" => cr.run("main.cl").output(),
                "link" => cr.link("main.cl").output(),
                _ => e::bare()
                    .stdin(&format!("(defn cst [x] 3)\n{definition}\n/quit\n"))
                    .output(),
            };
            let text = e::text(&out);
            let diagnostic = if mode == "repl" {
                e::turn(&out, 1)
            } else {
                &text
            };
            let place = if mode == "repl" {
                format!("at {start}..{}:", start + name.len())
            } else {
                format!("main.cl:2:{}:", start + 1)
            };
            evidence.leg(
                &format!("TL2 binder {name} {mode} full text and place"),
                diagnostic.contains(&format!("{message}\n"))
                    && diagnostic.contains(&place)
                    && !diagnostic.contains(old),
                &out,
            );
        }
    }
    evidence.finish();
}

// spec: spec/07-traits.md §7.3.5; repl/spec/05-error-presentation.md §5.3 — RS1: form-time and settlement-time parameter refusals have the same conformance prefix.
// defect: class=wrong-diagnostic locus=crates/cranelisp-typecheck/src/program/finalize.rs found=S130 owner=/dev
#[test]
fn s130_tl2_rs1_late_parameter_refusal_keeps_conformance_prefix() {
    use s130_evidence as e;
    let setup = "(deftype (Box a) (Bx [:a v])) (deftrait V (vv [self] primitives/Int)) (impl V primitives/Int (defn vv [x] 1)) (deftrait E (ee [self] primitives/Int)) (deftrait W (ww [self] primitives/Int))";
    let bound = "(impl E (Box a) (defn ee [x] (match x [(Bx v) (vv v)])))";
    let subject = "(impl W (Box primitives/Bool) (defn ww [:E x] 5))";
    let mut evidence = e::Evidence::default();
    for mode in ["run", "link", "repl"] {
        let module = if mode == "repl" { "user" } else { "main" };
        let reason = format!(
            "no impl of trait `{module}/V` for type `primitives/Bool`, which the implementation of `{module}/E` for `({module}/Box a)` requires (the bound on parameter `x`)"
        );
        let prefix =
            format!("impl of trait `W` for `{module}/Box`: method `ww` does not conform: ");
        for late in [false, true] {
            let forms = if late {
                format!("{setup} {subject} {bound}")
            } else {
                format!("{setup} {bound} {subject}")
            };
            let input = format!("(begin {forms})");
            let start = input.find("(defn ww").unwrap();
            let cr = e::bare().file(
                "main.cl",
                &format!("{input}\n(defn main [] (primitives/pure 0))\n"),
            );
            let out = match mode {
                "run" => cr.run("main.cl").output(),
                "link" => cr.link("main.cl").output(),
                _ => e::bare().stdin(&format!("{input}\n/quit\n")).output(),
            };
            let text = e::text(&out);
            let diagnostic = if mode == "repl" {
                e::turn(&out, 0)
            } else {
                &text
            };
            let place = if mode == "repl" {
                format!("at {start}..{}:", start + "(defn ww [:E x] 5)".len())
            } else {
                format!("main.cl:1:{}:", start + 1)
            };
            evidence.leg(
                &format!("RS1 {mode} late={late} exact text and place"),
                diagnostic.contains(&format!("{prefix}{reason}\n"))
                    && diagnostic.contains(&place)
                    && !diagnostic.contains(&format!("type error: {reason}\n"))
                    && !diagnostic.contains(&format!(
                        "at {start}..{}: {reason}\n",
                        start + "(defn ww [:E x] 5)".len()
                    )),
                &out,
            );
        }
    }
    evidence.finish();
}

#[path = "helpers/s130_imports.rs"]
mod s130_imports;

#[path = "helpers/s130.rs"]
mod s130_mod_evidence;

// spec: spec/08-modules.md §8.5.4; repl/spec/15-session-persistence.md §15.1 — MD1: a refused child declaration never spoils later turns or the saved entry.
// defect: class=partial-record-update locus=src/eval.rs found=S130 owner=/dev
#[test]
fn s130_md1_refused_mod_preserves_session_and_retry() {
    use s130_mod_evidence as e;
    let mut evidence = e::Evidence::default();
    for cached in [false, true] {
        for bad in [false, true] {
            let good = "(defn c [] 3)\n";
            let mut cr = e::bare();
            if cached {
                let o = cr
                    .file("user/m.cl", good)
                    .stdin("(mod m)\n(user.m/c)\n/quit\n")
                    .output();
                evidence.leg("MD1 cached setup", e::value(&o.stdout, 3), &o);
                cr = o.run_again().file("user.cl", "");
            }
            if bad {
                cr = cr.file("user/m.cl", "(defn c [] (bad))\n");
            } else if cached {
                cr = cr.file("user/m.cl", "");
            }
            let script = if !bad && cached {
                format!(
                    "/sh rm '{}'\n(mod m)\n1\n(defn k [] 7)\n(k)\n/quit\n",
                    cr.tmpdir_path().join("user/m.cl").display()
                )
            } else {
                "(mod m)\n1\n(defn k [] 7)\n(k)\n/quit\n".to_string()
            };
            let o = cr.stdin(&script).output();
            let t = e::text(&o);
            evidence.leg(
                &format!("MD1 bad={bad} cached={cached} refuses and continues"),
                o.status.success()
                    && t.to_lowercase().contains("error")
                    && e::value(&o.stdout, 1)
                    && e::value(&o.stdout, 7),
                &o,
            );
            evidence.leg(
                "MD1 saved source",
                o.tmp_exists("user.cl")
                    && !o.read_tmp("user.cl").contains("(mod m)")
                    && o.read_tmp("user.cl").contains("(defn k [] 7)"),
                &o,
            );
            let o = e::restart(o, "(k)");
            evidence.leg(
                "MD1 restart clean",
                e::clean(&e::text(&o)) && e::value(&o.stdout, 7),
                &o,
            );
            let o = o
                .run_again()
                .file("user/m.cl", good)
                .stdin("(mod m)\n(user.m/c)\n(k)\n/quit\n")
                .output();
            evidence.leg(
                "MD1 retry accepts created or mended child",
                e::clean(&e::text(&o))
                    && e::value(&o.stdout, 3)
                    && e::value(&o.stdout, 7)
                    && o.read_tmp("user.cl").contains("(mod m)"),
                &o,
            );
        }
    }
    let o = e::bare()
        .file("user/m.cl", "(defn c [] 3)\n")
        .stdin("(mod m)\n(defn k [] 7)\n(user.m/c)\n(k)\n/quit\n")
        .output();
    evidence.leg(
        "MD1 existing-child control",
        e::clean(&e::text(&o)) && e::value(&o.stdout, 3) && e::value(&o.stdout, 7),
        &o,
    );
    evidence.finish();
}

// spec: spec/08-modules.md §8.2.2, §8.5.4; repl/spec/15-session-persistence.md §15.1; repl/spec/14-file-watching.md §14.5 — Q-0087: failing typed bodies remain on disk, declare the child and lock until a compiling save.
#[test]
fn s130_md1_inline_failure_keeps_failing_body_and_locks() {
    use helpers::e2e::Stage::*;
    use s130_mod_evidence as e;
    let mut evidence = e::Evidence::default();
    for existing in [false, true] {
        let mut cr = e::bare();
        if existing {
            cr = cr.file("user/ii.cl", ";; user's broken file\n(defn c [] (bad))\n");
        }
        let o = cr.staged_output(&[
            Line("(mod ii (defn c [] (bad)))"),
            Line("1"),
            Line("(defn k [] 7)"),
            Observe(|root| {
                assert_eq!(
                    std::fs::read_to_string(root.join("user/ii.cl")).unwrap(),
                    "(defn c [] (bad))"
                );
                let parent = std::fs::read_to_string(root.join("user.cl")).unwrap();
                assert!(
                    parent.contains("(mod ii)") && !parent.contains("defn k"),
                    "{parent}"
                );
                Ok(())
            }),
            Write("user/ii.cl", b"(defn c [] 4)"),
            LineUntilOutput("", "[updated: ii.cl]"),
            Line("(user.ii/c)"),
            Line("/quit"),
        ]);
        evidence.leg(
            &format!("MD1 inline existing={existing} locks then recovers"),
            !e::value(&o.stdout, 1)
                && e::text(&o).contains("[errors: ii.cl]")
                && e::value(&o.stdout, 4),
            &o,
        );
        let mut cr = o.run_again();
        for cold in [false, true] {
            if cold {
                cr = cr.cli_flag("--no-cache");
            }
            let next = cr.stdin("(user.ii/c)\n/quit\n").output();
            evidence.leg(
                "MD1 recovered restart",
                e::clean(&e::text(&next)) && e::value(&next.stdout, 4),
                &next,
            );
            cr = next.run_again();
        }
    }
    evidence.finish();
}

#[cfg(unix)]
fn s130_md1_refuse_inline_write(root: &std::path::Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    std::fs::copy(root.join("user.cl"), root.join("before.cl")).map_err(|e| e.to_string())?;
    std::fs::remove_file(root.join("user/ii.cl")).map_err(|e| e.to_string())?;
    std::fs::set_permissions(root.join("user"), std::fs::Permissions::from_mode(0o500))
        .map_err(|e| e.to_string())
}
#[cfg(unix)]
fn s130_md1_allow_inline_write(root: &std::path::Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(root.join("user"), std::fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())
}

// Control for part P: green on cranelisp-src-exp.
// spec: spec/08-modules.md §8.5.4; repl/spec/15-session-persistence.md §15.1 — MD1 review finding: refusal restores an earlier accepted declaration, including one loaded from a file.
#[cfg(unix)]
#[test]
fn s130_md1_refused_redeclaration_keeps_accepted_inline_child() {
    use helpers::e2e::Stage::*;
    use s130_mod_evidence as e;
    let mut evidence = e::Evidence::default();
    for from_file in [false, true] {
        let mut cr = e::bare();
        if from_file {
            cr = cr.user("(mod ii)\n").file("user/ii.cl", "(defn c [] 3)\n");
        }
        let mut stages = vec![];
        if !from_file {
            stages.push(Line("(mod ii (defn c [] 3))"));
        }
        stages.extend([
            Line("(user.ii/c)"),
            Observe(s130_md1_refuse_inline_write),
            Line("(mod ii (defn c [] 4))"),
            Observe(s130_md1_allow_inline_write),
            Line("818181"),
            Line("(defn k [] 7)"),
            Line("(user.ii/c)"),
        ]);
        let o = cr.staged_output(&stages);
        let t = e::text(&o);
        evidence.leg(
            &format!("MD1 prior declaration from_file={from_file}"),
            t.contains("Permission denied")
                && e::value(&o.stdout, 818181)
                && !t.contains("[errors:")
                && e::value(&o.stdout, 3)
                && o.read_tmp("before.cl").contains("(mod ii)")
                && o.read_tmp("user.cl").contains("(mod ii)")
                && !o.read_tmp("user.cl").contains("(mod ii (defn c [] 4))"),
            &o,
        );
        let o = o
            .run_again()
            .file("user/ii.cl", "(defn c [] 3)\n")
            .stdin("(user.ii/c)\n(k)\n/quit\n")
            .output();
        evidence.leg(
            "MD1 retained child restart",
            e::clean(&e::text(&o)) && e::value(&o.stdout, 3) && e::value(&o.stdout, 7),
            &o,
        );
    }
    evidence.finish();
}

#[path = "helpers/s130_prelude.rs"]
mod s130_prelude;
