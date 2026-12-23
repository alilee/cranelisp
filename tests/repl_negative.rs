// repl_negative.rs — REPL negative paths (Sprint 64 Wave 3 Batch 7).
//
// Carries forward the negative-coverage assertions from the integration-tier
// `repl_negative.rs` (~31 tests), `repl_experience.rs` (error subset),
// and `ring3_repl.rs` (defmacro negative paths). Per
// the [current mode-canonicalisation guidance](plan/PLAN.md#mode-canonicalisation--repl-is-the-canonical-surface-for-language-conformance), REPL is canonical.
//
// What this file covers (per `repl/spec.md §5` error model):
//   - Type errors at the REPL produce clear messages mentioning expected/actual
//   - Parse errors produce clear messages with source location
//   - Unbound symbols / functions produce clear messages
//   - Wrong arity calls produce clear messages
//   - Constructor pattern shape errors (wrong arg count, undefined, etc.)
//   - Defmacro shape errors (missing params, missing body, numeric name, ...)
//   - Type-error categorisation (display does NOT contain qualified symbols
//     where unqualified is required, etc.)
//
// The negative tests assert that error messages mention enough information
// to fix the problem (substring matches), and that the REPL session
// continues alive after each error (assert_ok on the binary exit).

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::Cranelisp;

// Test-authoring shortcuts: see `tests/helpers/e2e.rs`
// `Cranelisp::repl_capture` / `repl_prims_capture`.
fn repl(lines: &str) -> helpers::e2e::CrOutput {
    Cranelisp::repl_capture(lines)
}
fn repl_prims(lines: &str) -> helpers::e2e::CrOutput {
    Cranelisp::repl_prims_capture(lines)
}

// =============================================================================
// Type errors — repl/spec.md §5.1
// =============================================================================

// spec: repl/spec.md §5.1 — type error mentions the issue
#[test]
fn type_error_arg_mismatch() {
    let out = repl_prims("(add-i64 1 \"hello\")\n");
    assert!(
        out.stdout.contains("type error") || out.stdout.contains("Error"),
        "type error must surface a 'type error' message; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// spec: repl/spec.md §5.1 — if-condition wrong type
#[test]
fn type_error_if_condition_wrong_type() {
    let out = repl_prims("(if 5 1 0)\n");
    assert!(
        out.stdout.to_lowercase().contains("error"),
        "if with non-Bool condition must error; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// spec: repl/spec.md §5.1 — if-branch type mismatch
#[test]
fn type_error_if_branches_mismatch() {
    let out = repl_prims("(if (eq-i64 1 1) 1 \"two\")\n");
    assert!(
        out.stdout.to_lowercase().contains("error"),
        "if with mismatched branches must error; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// =============================================================================
// §5.3 Type Error Quality — type errors MUST name expected + actual types
// (fully qualified) AND carry a source location.
// =============================================================================

// spec: repl/spec.md §5.3 — a type error MUST carry the SOURCE LOCATION of the
// mismatch. The REPL emits `type error at START..END: ...` — the span pins the
// offending form. Positive companion to the FQ-type guards below (location is
// the part that already works). Distinct from `parse_error_has_location` which
// only covers PARSE errors.
#[test]
fn type_error_has_source_location() {
    let out = repl_prims("(add-i64 1 \"hello\")\n");
    assert!(
        out.stdout.contains("type error at") && out.stdout.contains(".."),
        "a type error MUST include an `at START..END` source location per \
         repl/spec.md §5.3; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// spec: repl/spec.md §5.3 — a type error MUST name the ACTUAL (inferred) type,
// FULLY QUALIFIED. Passing a String where Int is expected must report the
// actual type as `primitives/String` (not the bare `String`). The §5.3
// requirement is explicit: "The actual (inferred) type (fully qualified)".
//
// FAILING-NOT-IGNORED defect guard (resolver: /typecheck): the current REPL emits
// `type mismatch: expected Int, got String` — the actual type IS named but is
// NOT fully qualified (`String`, not `primitives/String`). Spec↔impl divergence
// in type-error formatting (owner /int — the error renderer; cross-ref /repl
// for the §5.3 contract). Flips GREEN when error types are rendered FQ.
#[test]
fn type_error_names_actual_type_fully_qualified() {
    let out = repl_prims("(add-i64 1 \"hello\")\n");
    // Precondition: an error with the actual type bare-named already surfaces.
    assert!(
        out.stdout.contains("String"),
        "type error must at least name the actual type `String`; got:\n{}",
        out.stdout
    );
    // The defect: it MUST be fully qualified.
    assert!(
        out.stdout.contains("primitives/String"),
        "the ACTUAL type in a type error MUST be fully qualified \
         (`primitives/String`) per repl/spec.md §5.3; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// spec: repl/spec.md §5.3 — a type error MUST name the EXPECTED type, FULLY
// QUALIFIED. The §5.3 requirement: "The expected type (fully qualified)".
//
// FAILING-NOT-IGNORED defect guard (resolver: /typecheck): the current REPL emits
// `expected Int` (bare), not `expected primitives/Int`. Same divergence as the
// actual-type guard above. Flips GREEN when error types are rendered FQ.
#[test]
fn type_error_names_expected_type_fully_qualified() {
    let out = repl_prims("(add-i64 1 \"hello\")\n");
    // Precondition: the expected type is named (bare) today.
    assert!(
        out.stdout.contains("Int"),
        "type error must at least name the expected type `Int`; got:\n{}",
        out.stdout
    );
    // The defect: it MUST be fully qualified.
    assert!(
        out.stdout.contains("primitives/Int"),
        "the EXPECTED type in a type error MUST be fully qualified \
         (`primitives/Int`) per repl/spec.md §5.3; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// =============================================================================
// Parse errors — repl/spec.md §5.1
// =============================================================================

// spec: repl/spec.md §5.1 — stray closing paren is a parse error
#[test]
fn parse_error_stray_close() {
    let out = repl(")bad\n");
    assert!(
        out.stdout.to_lowercase().contains("parse error"),
        "stray close paren must produce parse error; got:\n{}",
        out.stdout
    );
}

// spec: repl/spec.md §5.1 — parse error has source location
#[test]
fn parse_error_has_location() {
    let out = repl(")bad\n");
    // Error format: `parse error at SPAN: ...`
    assert!(
        out.stdout.contains("parse error at"),
        "parse error must include 'at SPAN' location; got:\n{}",
        out.stdout
    );
}

// =============================================================================
// Unbound symbol errors — repl/spec.md §5.1
// =============================================================================

// spec: repl/spec.md §5.1 — unbound symbol produces clear error
#[test]
fn unbound_symbol_clear_error() {
    let out = repl_prims("(this-name-does-not-exist 42)\n");
    assert!(
        out.stdout.to_lowercase().contains("error"),
        "unbound symbol must produce error; got:\n{}",
        out.stdout
    );
    // Either "undefined" or the name itself in the error message.
    assert!(
        out.stdout.contains("this-name-does-not-exist") || out.stdout.contains("undefined"),
        "unbound error must mention the name or 'undefined'; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// spec: repl/spec.md §5.1 — unbound bare symbol produces error
#[test]
fn unbound_bare_symbol_error() {
    let out = repl("nonexistent-bare\n");
    assert!(
        out.stdout.to_lowercase().contains("error") || out.stdout.contains("undefined"),
        "bare unbound symbol must error or report undefined; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// =============================================================================
// Arity errors — repl/spec.md §5.1
// =============================================================================

// spec: repl/spec.md §5.1 — too many args produces clear error
#[test]
fn wrong_arity_too_many_args() {
    let out = repl_prims(
        "(defn foo [x] x)
(foo 1 2 3)
",
    );
    assert!(
        out.stdout.to_lowercase().contains("error"),
        "wrong arity must error; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// spec: repl/spec.md §5.1 — too few args produces auto-curry (NOT an error)
#[test]
fn auto_curry_too_few_args_not_error() {
    let out = repl_prims(
        "(defn add [x y] (add-i64 x y))
(add 1)
",
    );
    // `add 1` partial application returns a closure — the type display has Fn.
    assert!(
        out.stdout.contains("Fn"),
        "auto-curry must produce a Fn closure, not an error; got:\n{}",
        out.stdout
    );
}

// =============================================================================
// Constructor errors — repl/spec.md §5.1
// =============================================================================

// spec: repl/spec.md §5.1 — undefined constructor produces clear error
#[test]
fn undefined_constructor_error() {
    let out = repl(
        "(deftype Color Red Green Blue)
NotAConstructor
",
    );
    assert!(
        out.stdout.to_lowercase().contains("error") || out.stdout.contains("undefined"),
        "undefined constructor must error; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// spec: repl/spec.md §5.1 — constructor wrong arg count
#[test]
fn constructor_wrong_arg_count_error() {
    let out = repl(
        "(deftype Pair [:Int a :Int b])
(Pair 1)
",
    );
    assert!(
        out.stdout.to_lowercase().contains("error"),
        "constructor with wrong arg count must error; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// =============================================================================
// defmacro shape errors — spec/09-macros.md §9.9 (Macro Errors)
// =============================================================================

// spec: spec/09-macros.md §9.9 — defmacro missing params is an error
#[test]
fn defmacro_missing_params_error() {
    let out = repl("(defmacro double)\n");
    assert!(
        out.stdout.to_lowercase().contains("error"),
        "defmacro without params must error; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// spec: spec/09-macros.md §9.9 — defmacro with numeric name is an error
#[test]
fn defmacro_numeric_name_error() {
    let out = repl("(defmacro 42 [] `42)\n");
    assert!(
        out.stdout.to_lowercase().contains("error"),
        "defmacro with numeric name must error; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// spec: spec/09-macros.md §9.9 — defmacro missing body is an error
#[test]
fn defmacro_missing_body_error() {
    let out = repl("(defmacro foo [x])\n");
    assert!(
        out.stdout.to_lowercase().contains("error"),
        "defmacro without body must error; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// =============================================================================
// Macro call errors — spec/09-macros.md §9.9
// =============================================================================

// spec: spec/09-macros.md §9.9 — macro call with wrong arity
#[test]
fn macro_wrong_arity_error() {
    let out = repl(
        "(defmacro double [x] `(add-i64 ~x ~x))
(double 1 2)
",
    );
    assert!(
        out.stdout.to_lowercase().contains("error"),
        "macro with wrong arity must error; got:\n{}",
        out.stdout
    );
}

// =============================================================================
// /list category boundaries — repl/spec.md §3.3 (negative)
// =============================================================================

// spec: repl/spec.md §3.3 (neg) — /list MUST NOT show primitives in user module
#[test]
fn list_neg_no_primitives_in_user() {
    // Empty user module — primitives belong in primitives module, not user.
    repl("/list\n")
        .assert_stdout_does_not_contain("add-i64")
        .assert_stdout_does_not_contain("mul-i64");
}

// spec: repl/spec.md §3.3 (neg) — /list does NOT include the constructor in Fns
#[test]
fn list_neg_constructors_not_in_fns() {
    let out = repl(
        "(deftype Color Red Green Blue)
/list
",
    );
    // Constructors should NOT appear under "Fns:" label.
    let stdout = out.stdout.clone();
    if let Some(fns_pos) = stdout.find("Fns:") {
        let after_fns = &stdout[fns_pos..];
        assert!(
            !after_fns.contains("Red"),
            "/list Fns: section MUST NOT contain constructor 'Red'; got:\n{}",
            stdout
        );
    }
    // (If there's no Fns section at all, the test trivially passes — the
    // intent is that 'Red' is NOT classified as a Fn.)
}

// =============================================================================
// Display format — repl/spec.md §1.2 (negative)
// =============================================================================

// spec: repl/spec.md §1.2 (neg) — Bool display is a word, not a number
#[test]
fn display_neg_bool_not_numeric() {
    // The display must contain "true" word (this expression evaluates to true),
    // and MUST NOT show raw `:primitives/Bool 1` or `:primitives/Bool 0`.
    repl_prims("(eq-i64 1 1)\n")
        .assert_stdout_contains(":primitives/Bool true")
        .assert_stdout_does_not_contain(":primitives/Bool 1")
        .assert_stdout_does_not_contain(":primitives/Bool 0");
}

// spec: repl/spec.md §1.3 (neg) — defn display does NOT say "closure"
#[test]
fn display_neg_defn_not_closure() {
    let out = repl_prims("(defn foo [] 42)\n");
    assert!(
        !out.stdout.contains("closure"),
        "top-level defn MUST NOT display as 'closure'; got:\n{}",
        out.stdout
    );
}

// spec: repl/spec.md §1.3 (neg) — type vars are normalized (no t0/t1/etc.)
#[test]
fn display_neg_type_vars_normalized() {
    // Internal type vars t0, t1, ... must NOT leak into display.
    // Use space-prefixed needle to avoid false-match against words like
    // `t01` if a future renderer used dense numbering.
    repl("(defn id [x] x)\n")
        .assert_stdout_does_not_contain(" t0")
        .assert_stdout_does_not_contain(" t1");
}

// =============================================================================
// REPL must continue alive after errors — repl/spec.md §5.2
// =============================================================================

// spec: repl/spec.md §5.2 — REPL exits 0 even after errors
#[test]
fn repl_exits_clean_after_errors() {
    repl_prims(
        "(undefined-name)
)bad
(this-also-fails)
",
    )
    .assert_ok();
}

// spec: repl/spec.md §5.2 — error followed by valid form: form succeeds
#[test]
fn error_then_valid_form_succeeds() {
    let out = repl_prims(
        "(undefined-name)
(add-i64 1 2)
",
    );
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "after error, next valid form must succeed; got:\n{}",
        out.stdout
    );
}

// spec: repl/spec.md §5.2 — typecheck-path error recovery (vs the parse-path
// covered by `error_then_valid_form_succeeds`). A type error from
// `(add-i64 1 true)` MUST not corrupt the session; the next valid form
// succeeds. Distinct from the parse-error recovery shape because the error
// arises in the type-checker, not the reader.
// (carry: legacy/sketch_port.rs::sketch_repl_type_error_recovers)
#[test]
fn type_error_recovery_continues_session() {
    let out = repl_prims(
        "(add-i64 1 true)
(add-i64 1 2)
",
    );
    assert!(
        out.stdout.to_lowercase().contains("error"),
        "type error MUST surface a diagnostic; got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "after type error, next valid form must succeed; got:\n{}",
        out.stdout
    );
}

// =============================================================================
// S108 (Increment 3) — E7: a multi-form REPL line SWALLOWS per-form errors,
// surfacing a silent `:primitives/Int 0`. Default/no-agent build — reproduces
// WITHOUT the agent feature (this is a general REPL-eval defect, not agent-
// related). Per /arch P2 the multi-form arm of `src/eval.rs::eval` (~L185-208)
// DOES raise the per-form error but wraps it as a fake `EvalResult::Val { 0 }`
// carrying the error as a warning, then clobbers the warning (L207) — so the line
// surfaces only the last value (or the fake `0`) and the per-form error is
// dropped. The §17.1 unified user ruling (2026-07-12): with no agent, a multi-form
// line is evaluated form-by-form and ABANDONS on the first error, surfacing it.
//
// defect: class=error-swallow locus=src/eval.rs::eval (multi-form arm fake-Val + warning-clobber) found=S108 owner=/dev
// =============================================================================

// spec: repl/spec.md §17.1 (sequential-eval-abandon, no-agent path) + Design
// Principle "self-documenting REPL — No valid language construct should produce
// an opaque error" — a multi-form line of two undefined bare symbols (`foo bar`)
// MUST surface `undefined variable: foo`, never a silent `:primitives/Int 0`.
// RED on HEAD: the fake-`Val{0}` + warning-clobber swallows the error and the
// line prints `:primitives/Int 0`.
#[test]
fn multi_form_line_surfaces_first_error_not_silent_zero() {
    let out = repl("foo bar\n");
    assert!(
        out.stdout.contains("undefined variable: foo"),
        "a multi-form line `foo bar` MUST surface the first per-form error \
         `undefined variable: foo` (§17.1 abandon-on-first-error), not swallow it; \
         got:\n{}",
        out.stdout
    );
    // The load-bearing negative: the swallow's silent `:Int 0` MUST be gone.
    assert!(
        !out.stdout.contains(":primitives/Int 0"),
        "the swallowed-error fake `:primitives/Int 0` MUST NOT appear — the error \
         is surfaced, not wrapped as a bogus zero value (E7); got:\n{}",
        out.stdout
    );
    out.assert_no_internal_artifacts();
}

// spec: repl/spec.md §17.1 — abandon-on-FIRST: `2 foo` — a green form (`2`)
// precedes the error, and the undefined-`foo` error MUST still surface; no
// fabricated trailing value line. RED on HEAD: the line prints a silent
// `:primitives/Int 0` (the fake value) and the error is swallowed.
#[test]
fn multi_form_error_after_green_form_still_surfaces_not_swallowed_neg() {
    let out = repl("2 foo\n");
    assert!(
        out.stdout.contains("undefined variable: foo"),
        "`2 foo` MUST surface `undefined variable: foo` even though a green form \
         precedes it (§17.1 abandon-on-first-error); got:\n{}",
        out.stdout
    );
    // NEG: no fabricated `:primitives/Int 0` result line (the swallowed-error zero).
    assert!(
        !out.stdout.contains(":primitives/Int 0"),
        "`2 foo` MUST NOT surface a fabricated `:primitives/Int 0` — the error is \
         surfaced, not wrapped into a bogus zero (E7); got:\n{}",
        out.stdout
    );
}

// spec: repl/spec.md §17.1 — first-error selection: `foo bar` abandons on the
// FIRST error and reports `foo` (the first undefined), NOT `bar`. RED on HEAD
// (`:primitives/Int 0`; post-fix this pins WHICH error surfaces).
#[test]
fn multi_form_abandons_on_first_error_reports_first_undefined() {
    let out = repl("foo bar\n");
    assert!(
        out.stdout.contains("undefined variable: foo"),
        "`foo bar` MUST report the FIRST error (`foo`), abandoning before `bar` \
         (§17.1 abandon-on-first-error); got:\n{}",
        out.stdout
    );
    assert!(
        !out.stdout.contains("undefined variable: bar"),
        "`foo bar` MUST abandon on the FIRST error and NOT reach/report `bar` \
         (§17.1); got:\n{}",
        out.stdout
    );
}

// spec: repl/spec.md §17.1 — all-green multi-form control: `1 2 3` evaluates
// without error. §17.1 pins the ERROR path but is SILENT on what an all-green
// multi-form no-agent line DISPLAYS (today: the last value, `:primitives/Int 3`),
// so this control asserts ONLY "no error surfaced" — the display shape is NOT
// pinned until `/repl` scribes it (flagged to /repl as a non-blocking spec gap).
// GREEN control — Wave C must not change the green path; this catches it if it does.
#[test]
fn multi_form_all_green_line_evaluates_without_error() {
    let out = repl("1 2 3\n").assert_ok();
    assert!(
        !out.stdout.to_lowercase().contains("undefined variable"),
        "an all-green multi-form line `1 2 3` MUST NOT surface any error; got:\n{}",
        out.stdout
    );
    assert!(
        !out.stdout.to_lowercase().contains("error:"),
        "an all-green multi-form line `1 2 3` MUST NOT surface any error; got:\n{}",
        out.stdout
    );
}

// spec: repl/spec.md §5.1 — bare reference to a constrained polymorphic
// function as a first-class value (without an instantiating call site at
// the reference) MUST error. The compiler restriction: a constrained fn
// must be called with arguments at its reference site so the constraint
// can be instantiated; binding it to a let and calling later loses the
// instantiation context. Diagnostic per the implementation: "constrained
// function '<name>' cannot be used as a value — it must be called with
// arguments". REPL session continues after the error.
// (carry: legacy/sketch_port.rs::sketch_constrained_fn_as_value_errors)
#[test]
fn constrained_fn_as_value_neg() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(helpers::e2e::PreludeVariant::TestStandard)
        .stdin("(defn add [x y] (+ x y))\n(let [f add] (f 1 2))\n")
        .output();
    assert!(
        out.stdout.to_lowercase().contains("error")
            || out.stdout.contains("cannot be used as a value")
            || out.stdout.contains("constrained"),
        "constrained fn as let-bound value MUST error per the compiler \
         restriction; got:\n{}",
        out.stdout
    );
}

// =============================================================================
// Slash command negative paths — repl/spec.md §5.2
// =============================================================================

// spec: repl/spec.md §5.2 — unknown slash command is graceful
#[test]
fn unknown_slash_command_graceful() {
    let out = repl("/this-is-not-a-command\n").assert_ok();
    assert!(
        out.stdout.to_lowercase().contains("unknown") || out.stdout.contains("/help"),
        "unknown slash command must produce a guidance message; got:\n{}",
        out.stdout
    );
}

// spec: repl/spec.md §3.1 — /sig of unknown name does not crash
#[test]
fn sig_unknown_name_graceful() {
    repl("/sig nonexistent-name\n")
        .assert_ok()
        .assert_no_internal_artifacts(); // L-N2 retrofit (S102)
}

// spec: repl/spec.md §3.1 — /info of unknown name does not crash
#[test]
fn info_unknown_name_graceful() {
    repl("/info nonexistent-name\n")
        .assert_ok()
        .assert_no_internal_artifacts(); // L-N2 retrofit (S102)
}

// spec: repl/spec.md §3.1 — /doc of unknown name does not crash
#[test]
fn doc_unknown_name_graceful() {
    repl("/doc nonexistent-name\n")
        .assert_ok()
        .assert_no_internal_artifacts(); // L-N2 retrofit (S102)
}

// =============================================================================
// Slash command nonexistent-name graceful handling — Wave 5.5 GAP-COVER
//
// Each of /source /sexp /ast /clif /disasm must handle nonexistent symbol
// gracefully (no crash, no SIGILL). Coverage was previously held only in
// tests/legacy/e2e.rs.
// =============================================================================

// spec: repl/spec.md §3.1 — /source of unknown name does not crash
// (carry: legacy/e2e.rs::e2e_s3_1_source_neg_nonexistent)
#[test]
fn source_unknown_name_graceful() {
    repl("/source nonexistent-name\n")
        .assert_ok()
        .assert_no_internal_artifacts(); // L-N2 retrofit (S102)
}

// spec: repl/spec.md §3.1 — /sexp of unknown name does not crash
// (carry: legacy/e2e.rs::e2e_s3_1_sexp_neg_nonexistent)
#[test]
fn sexp_unknown_name_graceful() {
    repl("/sexp nonexistent-name\n")
        .assert_ok()
        .assert_no_internal_artifacts(); // L-N2 retrofit (S102)
}

// spec: repl/spec.md §3.1 — /ast of unknown name does not crash
// (carry: legacy/e2e.rs::e2e_s3_1_ast_neg_nonexistent)
#[test]
fn ast_unknown_name_graceful() {
    repl("/ast nonexistent-name\n")
        .assert_ok()
        .assert_no_internal_artifacts(); // L-N2 retrofit (S102)
}

// spec: repl/spec.md §3.1 — /clif of unknown name does not crash
// (carry: legacy/e2e.rs::e2e_s3_1_clif_neg_nonexistent)
#[test]
fn clif_unknown_name_graceful() {
    repl("/clif nonexistent-name\n")
        .assert_ok()
        .assert_no_internal_artifacts(); // L-N2 retrofit (S102)
}

// spec: repl/spec.md §3.1 — /disasm of unknown name does not crash
// (carry: legacy/e2e.rs::e2e_s3_1_disasm_neg_nonexistent)
#[test]
fn disasm_unknown_name_graceful() {
    repl("/disasm nonexistent-name\n")
        .assert_ok()
        .assert_no_internal_artifacts(); // L-N2 retrofit (S102)
}

// =============================================================================
// Failed defn must NOT register — repl/spec.md §5.2
// =============================================================================

// spec: repl/spec.md §5.2 (neg) — failed defn does NOT enter symbol table
#[test]
fn failed_defn_neg_no_partial_binding() {
    let out = repl_prims(
        "(defn broken [x] (add-i64 x \"oops\"))
(broken 5)
",
    );
    // Calling broken should produce an "undefined" error, not run the defn.
    assert!(
        !out.stdout.contains(":primitives/Int"),
        "failed defn must not register; got:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// spec: repl/spec.md §5.2 (neg) — failed redefn preserves original
#[test]
fn failed_redefn_neg_original_preserved() {
    let out = repl_prims(
        "(defn foo [x] (add-i64 x 1))
(defn foo [x] (add-i64 x \"oops\"))
(foo 10)
",
    );
    // After the failed redef, original `foo` (x+1) survives.
    assert!(
        out.stdout.contains(":primitives/Int 11"),
        "failed redef must preserve original; got:\n{}",
        out.stdout
    );
}

// =============================================================================
// Duplicate parameter names — Wave 5.6 dedupe-recovery carry
// =============================================================================

// spec: spec/05-definitions.md §5.1.1 — `(defn f [x x] ...)` rejected: a
// parameter list MUST NOT contain duplicate names. The REPL surfaces an
// error diagnostic and does NOT register a binding for `bad`.
// (carry: legacy/ring0.rs::error_duplicate_param_names)
#[test]
fn duplicate_param_names_neg() {
    let out = repl_prims(
        "(defn bad [x x] (add-i64 x x))
(bad 1)
",
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    // The defn must fail with a diagnostic (not silently bind one of
    // the params). The follow-up `(bad 1)` then errors on unbound name.
    assert!(
        combined.to_lowercase().contains("error")
            || combined.to_lowercase().contains("duplicate")
            || combined.to_lowercase().contains("undefined")
            || combined.to_lowercase().contains("unbound"),
        "duplicate parameter names MUST produce a diagnostic; got:\n\
         stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
    // Negative-of-binding: the failed defn does NOT register; calling
    // `bad` returns no `:primitives/Int 2` result.
    assert!(
        !out.stdout.contains(":primitives/Int 2"),
        "duplicate-param defn must NOT register; got stdout:\n{}",
        out.stdout
    );
    // L-N2 retrofit (S102): diagnostic output carries no internal artifacts.
    out.assert_no_internal_artifacts();
}

// =============================================================================
// Unclosed paren — Wave 5.6 dedupe-recovery supplement
// =============================================================================

// =============================================================================
// Wave 5.6 file 6 e2e.rs chunk-1 GAP-COVER carry-forward — Sprint 61
// Slice 5 H neg-coverage promotion (#1) on §5.1 stderr-leak prevention
// + session survival.
// =============================================================================

// spec: repl/spec.md §5.1 — REGRESSION-GUARD: error bodies (e.g. "type
// mismatch", "Error:") MUST be on stdout, not stderr. Stderr is reserved
// for traces (which are silent in the harness's clean-env default). The
// REPL session MUST survive an error and process subsequent valid input.
// This is the negative companion to `type_error_arg_mismatch` (positive
// path: error on stdout) and `type_error_recovery_continues_session`
// (recovery path): the explicit stderr-clean assertion plus end-to-end
// recovery in one test.
// (carry: legacy/e2e.rs::e2e_s5_1_errors_on_stdout_neg_stderr_empty)
#[test]
fn type_error_neg_stderr_empty_and_session_survives() {
    let out = repl_prims(
        "(add-i64 2 true)
(add-i64 1 2)
",
    );
    // (a) Error body MUST NOT appear on stderr.
    assert!(
        !out.stderr.contains("type mismatch"),
        "Error body 'type mismatch' leaked to stderr — spec §5.1 mandates \
         errors on stdout. stderr:\n{}\nstdout:\n{}",
        out.stderr,
        out.stdout
    );
    assert!(
        !out.stderr.contains("Error:"),
        "`Error:` prefix leaked to stderr — spec §5.1 reserves stderr for \
         traces. stderr:\n{}\nstdout:\n{}",
        out.stderr,
        out.stdout
    );
    // (b) Session survives the error and processes the subsequent valid
    // expression. `(add-i64 1 2)` = 3.
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "Session MUST NOT crash on error per §5.1 last clause. \
         Expected `:primitives/Int 3` after recovery; stdout:\n{}\nstderr:\n{}",
        out.stdout,
        out.stderr
    );
}

// spec: repl/spec.md §5.1 — unclosed `(` is a parse error, distinct from
// the stray-close paren case (covered by `parse_error_stray_close`). The
// REPL's parser must report a parse error rather than silently consuming
// further input or executing the partial form.
// (carry: legacy/ring0.rs::error_parse_error_unclosed_paren)
// FIXME(/int): see design/arch/fixmes/0142-int-repl-unclosed-paren-on-eof-silent.md —
// REPL silently exits on EOF when an unclosed `(` is pending, instead of
// flushing the accumulated input through the parser and emitting a
// parse-error diagnostic. Asymmetric vs `parse_error_stray_close` (which
// passes). Failing un-ignored per parity rule.
#[test]
fn parse_error_unclosed_paren_neg() {
    // Unclosed `(`: REPL multi-line continuation will keep reading until
    // EOF. Pipe a single line with one open paren and no matching close.
    let out = repl_prims("(add-i64 1 2\n");
    let combined = format!("{}{}", out.stdout, out.stderr).to_lowercase();
    // The unclosed form must produce a parse error diagnostic, not a
    // successful evaluation result.
    assert!(
        combined.contains("parse error")
            || combined.contains("unexpected eof")
            || combined.contains("unclosed")
            || combined.contains("error"),
        "unclosed `(` must produce a parse error; got:\nstdout={}\nstderr={}",
        out.stdout,
        out.stderr
    );
    // Negative-of-success: the partial expression must NOT evaluate to 3.
    assert!(
        !out.stdout.contains(":primitives/Int 3"),
        "unclosed `(` must NOT evaluate to a result; got stdout:\n{}",
        out.stdout
    );
}

// Coverage preserved from `tests/legacy/repl_negative_old.rs` is expressed here
// through public REPL observations. Current evidence navigation follows
// the [current coverage-preservation guidance](plan/PLAN.md#coverage-preservation-and-evidence-navigation); each
// retained witness carries its own spec trace and legacy `carry:` annotation.

// spec: repl/spec.md §3.3 (neg) — no symbol appears in two /list categories.
// A defn classifies under Fns ONLY; a deftype name under Types ONLY. The two
// must be disjoint: 'foo' must not leak into the Types section, 'Color' must
// not leak into the Fns section.
// (carry: legacy/repl_negative_old.rs::list_neg_no_item_in_two_categories)
#[test]
fn list_neg_no_item_in_two_categories() {
    let out = repl_prims(
        "(defn foo [x] x)
(deftype Color Red Green Blue)
/list
",
    );
    let stdout = out.stdout.clone();
    // Isolate the Types section (from "Types:" up to the next category header).
    let types_section = stdout
        .find("Types:")
        .map(|i| {
            let rest = &stdout[i..];
            let end = rest[1..].find("Fns:").map(|j| j + 1).unwrap_or(rest.len());
            &rest[..end]
        })
        .unwrap_or("");
    assert!(
        !types_section.contains("foo"),
        "function 'foo' MUST NOT appear in the Types section of /list; got:\n{}",
        stdout
    );
    // Isolate the Fns section (from "Fns:" to end).
    let fns_section = stdout.find("Fns:").map(|i| &stdout[i..]).unwrap_or("");
    assert!(
        !fns_section.contains("Color"),
        "type 'Color' MUST NOT appear in the Fns section of /list; got:\n{}",
        stdout
    );
}

// spec: repl/spec.md §1.4 (neg) — type names in a definition display MUST be
// fully qualified; a bare unqualified `Int` MUST NOT appear in type position.
// (carry: legacy/repl_negative_old.rs::display_neg_type_always_qualified
//        + display_neg_defn_monomorphic_fully_qualified)
#[test]
fn display_neg_type_always_qualified() {
    let out = repl_prims(
        "(import [primitives [mul-i64]])
(defn double [x] (mul-i64 x 2))
",
    );
    // Positive: the qualified form appears.
    assert!(
        out.stdout.contains("primitives/Int"),
        "defn display MUST use qualified 'primitives/Int'; got:\n{}",
        out.stdout
    );
    // Negative: with every qualified occurrence stripped, no bare 'Int' remains.
    let stripped = out.stdout.replace("primitives/Int", "");
    assert!(
        !stripped.contains("Int"),
        "defn display MUST NOT contain a bare unqualified 'Int'; got:\n{}",
        out.stdout
    );
}

// spec: repl/spec.md §1.4 (neg) — defn returning Bool shows BOTH param and
// return types fully qualified (`primitives/Int`, `primitives/Bool`).
// (carry: legacy/repl_negative_old.rs::display_neg_defn_bool_return_fully_qualified)
#[test]
fn display_neg_defn_bool_return_fully_qualified() {
    let out = repl_prims(
        "(import [primitives [gt-i64]])
(defn is-pos [x] (gt-i64 x 0))
",
    );
    out.assert_stdout_contains("primitives/Bool")
        .assert_stdout_contains("primitives/Int");
}

// spec: repl/spec.md §1.4 (neg) — a multi-parameter polymorphic defn normalizes
// ALL type variables to consecutive letters; no internal `tN` names leak.
// (carry: legacy/repl_negative_old.rs::display_neg_type_vars_normalized_multi_param)
#[test]
fn display_neg_type_vars_normalized_multi_param() {
    let out = repl("(defn konst [x y] x)\n");
    let stdout = out.stdout.clone();
    for i in 0..20 {
        assert!(
            !stdout.contains(&format!("t{i}")),
            "multi-param poly defn MUST NOT show internal var 't{i}'; got:\n{}",
            stdout
        );
    }
    // Positive: the normalized scheme is present (two distinct letters).
    assert!(
        stdout.contains("user/konst"),
        "defn display should name 'user/konst'; got:\n{}",
        stdout
    );
}

// spec: repl/spec.md §1.4 (neg) — a polymorphic function returning an ADT MUST
// NOT show raw type-variable ids (`tN`) in its display.
// (carry: legacy/repl_negative_old.rs::display_neg_polymorphic_adt_return_no_raw_vars)
#[test]
fn display_neg_polymorphic_adt_return_no_raw_vars() {
    let out = repl(
        "(deftype (Option a) None (Some [:a val]))
(defn wrap [x] (Some x))
",
    );
    let stdout = out.stdout.clone();
    for i in 0..30 {
        assert!(
            !stdout.contains(&format!("t{i}")),
            "polymorphic ADT-return defn MUST NOT show raw var 't{i}'; got:\n{}",
            stdout
        );
    }
}

// spec: repl/spec.md §1.3 (neg) — an enum `deftype` display shows the type name,
// NOT a function-like `(Fn ...)` type. (A product-type ctor legitimately shows a
// constructor `(Fn ...)` per S79 dual-facet — only the enum case is asserted
// here; the legacy product-type Fn-absence assertion is superseded by design.)
// (carry: legacy/repl_negative_old.rs::display_neg_deftype_not_function
//        + display_neg_deftype_with_fields_not_function [positive part only])
#[test]
fn display_neg_deftype_enum_not_function() {
    let out = repl("(deftype Color Red Green Blue)\n");
    out.assert_stdout_contains(":user/Color ; deftype")
        .assert_stdout_does_not_contain("(Fn")
        .assert_stdout_does_not_contain("closure");
}

// spec: repl/spec.md §1.3 — a product `deftype` display names the qualified type.
// (carry: legacy/repl_negative_old.rs::display_neg_deftype_with_fields_not_function)
#[test]
fn display_deftype_with_fields_qualified_name() {
    // `repl_prims` brings primitive type names (`Int`) into scope so the
    // product-type field annotations resolve.
    repl_prims("(deftype Point [:Int x :Int y])\n").assert_stdout_contains("user/Point");
}

// spec: repl/spec.md §5.1 (neg) — using a type name as a function MUST error,
// and the error MUST NOT corrupt the session (the next expression succeeds).
// (carry: legacy/repl_negative_old.rs::module_neg_type_name_not_callable)
#[test]
fn module_neg_type_name_not_callable() {
    let out = repl_prims(
        "(Int 42)
42
",
    );
    let combined = format!("{}{}", out.stdout, out.stderr).to_lowercase();
    assert!(
        combined.contains("error"),
        "calling a type name 'Int' as a function MUST error; got:\nstdout={}\nstderr={}",
        out.stdout,
        out.stderr
    );
    // Session survives: the following bare integer still evaluates.
    out.assert_stdout_contains(":primitives/Int 42");
}

// spec: repl/spec.md §3.3 (neg) — a parameterized data constructor (`Some`,
// taking a field) MUST NOT appear under the Fns category of /list, even though
// it is function-like in application position.
// (carry: legacy/repl_negative_old.rs::list_neg_data_constructor_not_in_functions)
#[test]
fn list_neg_data_constructor_not_in_fns() {
    let out = repl(
        "(deftype (Option a) None (Some [:a val]))
/list
",
    );
    let stdout = out.stdout.clone();
    if let Some(fns_pos) = stdout.find("Fns:") {
        let after_fns = &stdout[fns_pos..];
        for ctor in ["None", "Some"] {
            assert!(
                !after_fns.contains(ctor),
                "/list Fns: section MUST NOT contain data constructor '{ctor}'; got:\n{}",
                stdout
            );
        }
    }
    // (If there's no Fns section at all, the intent — ctors are not Fns — holds.)
}

// spec: repl/spec.md §1.4 — /list normalizes type variables, no raw tN
// FIXME 0352: `/list` rendered polymorphic schemes with raw internal
// type-variable ids (`id : (Fn [t1] t1)`) and unqualified primitive names
// (`double : (Fn [Int] Int)`) instead of the normalized `(Fn [a] a)` +
// fully-qualified `primitives/Int` that `/sig` / definition-display produce.
// Root: `handle_list` formatted `scheme.ty` via the raw `Type::Display`
// rather than the normalize+qualify renderer. Both the `t1`→`a` and
// `Int`→`primitives/Int` leaks are closed by routing through the shared
// `display::format_scheme_type` renderer.
#[test]
fn list_neg_no_raw_type_vars() {
    let out = repl_prims(
        "(defn id [x] x)\n\
         (defn twice [x] (add-i64 x x))\n\
         /list\n",
    );
    // No raw internal type variable ids leak into /list output.
    assert!(
        !out.stdout.contains("t1"),
        "/list leaked a raw internal type var `t1` (violates §1.4 \
         normalization); got:\n{}",
        out.stdout
    );
    // Polymorphic scheme normalized to consecutive lowercase letters.
    assert!(
        out.stdout.contains("(Fn [a] a)"),
        "/list MUST render the polymorphic identity scheme normalized as \
         `(Fn [a] a)` per §1.4; got:\n{}",
        out.stdout
    );
    // Monomorphic case: primitive type names are fully qualified.
    assert!(
        out.stdout.contains("primitives/Int"),
        "/list MUST render primitive type names fully-qualified as \
         `primitives/Int` per §1.4, not bare `Int`; got:\n{}",
        out.stdout
    );
}

fn s124_return_diagnostic_roles(mode: &str, leg: &str) {
    let (program, expected, actual) = match leg {
        "int_annotation" => ("(defn f [] :primitives/Int 3.5)", "Int", "Float"),
        "float_annotation" => ("(defn h [] :primitives/Float 3)", "Float", "Int"),
        "if_condition" => ("(if 1 2 3)", "Bool", "Int"),
        "value_annotation" => ("(let [x :primitives/Float 1] x)", "Float", "Int"),
        "argument_control" => ("(defn g [:primitives/Int x] x)\n(g 3.5)", "Int", "Float"),
        _ => unreachable!(),
    };
    let cr = Cranelisp::new();
    let out = if mode == "run" {
        let program = match leg {
            "if_condition" | "value_annotation" => format!("(defn probe [] {program})"),
            "argument_control" => {
                "(defn g [:primitives/Int x] x)\n(defn probe [] (g 3.5))".to_string()
            }
            _ => program.to_string(),
        };
        cr.file(
            "app.cl",
            &format!("{program}\n(defn main [] (primitives/pure 0))"),
        )
        .run("app.cl")
        .output()
    } else {
        cr.stdin(&format!("{program}\n/quit\n")).output()
    };
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(
        text.contains("type mismatch"),
        "the fixture must reach type unification; {text}"
    );
    assert!(
        text.contains(&format!(
            "expected primitives/{expected}, got primitives/{actual}"
        )),
        "expected must name the annotation/parameter, got must name the inferred type; {text}"
    );
    if mode == "run" {
        out.assert_exit(1);
    }
}

// spec: repl/spec/05-error-presentation.md §5.3 — REPRO-1080: expected and inferred type roles
// defect: class=diagnostic-role-swap locus=cranelisp-typecheck return-annotation unification found=S124 owner=/dev
#[test]
fn s124_1080_int_annotation_repl() {
    s124_return_diagnostic_roles("repl", "int_annotation");
}

// spec: repl/spec/05-error-presentation.md §5.3 — REPRO-1080: expected and inferred type roles
// defect: class=diagnostic-role-swap locus=cranelisp-typecheck return-annotation unification found=S124 owner=/dev
#[test]
fn s124_1080_int_annotation_run() {
    s124_return_diagnostic_roles("run", "int_annotation");
}

// spec: repl/spec/05-error-presentation.md §5.3 — REPRO-1080: expected and inferred type roles
// defect: class=diagnostic-role-swap locus=cranelisp-typecheck return-annotation unification found=S124 owner=/dev
#[test]
fn s124_1080_float_annotation_repl() {
    s124_return_diagnostic_roles("repl", "float_annotation");
}

// spec: repl/spec/05-error-presentation.md §5.3 — REPRO-1080: expected and inferred type roles
// defect: class=diagnostic-role-swap locus=cranelisp-typecheck return-annotation unification found=S124 owner=/dev
#[test]
fn s124_1080_float_annotation_run() {
    s124_return_diagnostic_roles("run", "float_annotation");
}

// spec: repl/spec/05-error-presentation.md §5.3 — REPRO-1080: expected and inferred type roles
#[test]
fn s124_1080_argument_control_repl() {
    s124_return_diagnostic_roles("repl", "argument_control");
}

// spec: repl/spec/05-error-presentation.md §5.3 — REPRO-1080: expected and inferred type roles
#[test]
fn s124_1080_argument_control_run() {
    s124_return_diagnostic_roles("run", "argument_control");
}

// spec: repl/spec/05-error-presentation.md §5.3 — ACT-1080 expected and inferred type roles
// defect: class=diagnostic-role-swap locus=cranelisp-typecheck return-annotation unification found=S124 owner=/dev
#[test]
fn s127_1080_if_condition_repl() {
    s124_return_diagnostic_roles("repl", "if_condition");
}

// spec: repl/spec/05-error-presentation.md §5.3 — ACT-1080 expected and inferred type roles
// defect: class=diagnostic-role-swap locus=cranelisp-typecheck return-annotation unification found=S124 owner=/dev
#[test]
fn s127_1080_if_condition_run() {
    s124_return_diagnostic_roles("run", "if_condition");
}

// spec: repl/spec/05-error-presentation.md §5.3 — ACT-1080 expected and inferred type roles
// defect: class=diagnostic-role-swap locus=cranelisp-typecheck return-annotation unification found=S124 owner=/dev
#[test]
fn s127_1080_value_annotation_repl() {
    s124_return_diagnostic_roles("repl", "value_annotation");
}

// spec: repl/spec/05-error-presentation.md §5.3 — ACT-1080 expected and inferred type roles
// defect: class=diagnostic-role-swap locus=cranelisp-typecheck return-annotation unification found=S124 owner=/dev
#[test]
fn s127_1080_value_annotation_run() {
    s124_return_diagnostic_roles("run", "value_annotation");
}

// spec: repl/spec/05-error-presentation.md §5.1 — Q-0062 B, including batch presentation
// defect: class=display-envelope-mirror locus=cranelisp-types::CranelispError::Display found=S130 owner=/dev
// Numeric spans previously counted UTF-8 bytes (S130 condition 101).
#[test]
fn s130_presented_spans_count_unicode_scalars() {
    use helpers::e2e::{PreludeVariant, Stage};
    let mut errors = Vec::new();
    for character in ["é", "e"] {
        let source = format!("(begin \"{character}\" missing)");
        for mode in ["prompt", "file", "run"] {
            let cr = Cranelisp::new()
                .with_prelude(PreludeVariant::None)
                .env("CRANELISP_NO_LENIENT", "1");
            let module = format!("(defn bad [] (let [s \"{character}\"] missing))\n");
            let expected = if mode == "prompt" { "11..18" } else { "26..33" };
            let o = match mode {
                "prompt" => cr.stdin(&format!("{source}\n/quit\n")).output(),
                "file" => cr.file("m.cl", &module).stdin("/mod m\n/quit\n").output(),
                _ => cr
                    .user(&format!("{module}(defn main [] (primitives/pure 0))\n"))
                    .run("user.cl")
                    .output(),
            };
            let text = format!("{}{}", o.stdout, o.stderr);
            eprintln!("{mode} {source}: {text}");
            if o.status.code() != Some(if mode == "run" { 1 } else { 0 })
                || !text.contains(&format!("at {expected}:"))
                || !text.contains("undefined variable: missing")
                || (mode == "run" && !text.contains("user.cl:1:27:"))
            {
                errors.push(format!("{mode} {source}: expected {expected}\n{text}"));
            }
        }
    }
    let o = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .env("CRANELISP_NO_LENIENT", "1")
        .file("m.cl", "(defn bad [] (let [s \"é\"] missing))\n")
        .staged_output(&[
            Stage::Line("/mod m"),
            Stage::Write(
                "m.cl",
                ";;𝄞\n(defn bad [] (let [s \"é\"] missing))\n".as_bytes(),
            ),
            Stage::LineUntilOutput("", "[errors: m.cl]"),
            Stage::Line("/quit"),
        ]);
    let text = format!("{}{}", o.stdout, o.stderr);
    eprintln!("later save: {text}");
    let (before_save, after_save) = text.split_once("[errors: m.cl]").unwrap_or(("", ""));
    if !o.status.success()
        || !before_save.contains("at 26..33:")
        || !after_save.contains("at 30..37:")
        || !after_save.contains("undefined variable: missing")
        || !after_save.contains("m.cl")
    {
        errors.push(format!(
            "later save: original 26..33 and saved 30..37 required\n{text}"
        ));
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: repl/spec/05-error-presentation.md §5.1 — SP1, a failed import retains its source position.
// defect: class=display-envelope-mirror locus=cranelisp-types::CranelispError::Display found=S130 owner=/dev
#[test]
fn s130_sp1_failed_import_counts_scalars() {
    s130_span_site("SP1");
}

// spec: repl/spec/05-error-presentation.md §5.1 — SP2, a failed ancestor uses one span unit.
// defect: class=display-envelope-mirror locus=cranelisp-types::CranelispError::Display found=S130 owner=/dev
#[test]
fn s130_sp2_failed_ancestor_counts_scalars() {
    s130_span_site("SP2");
}

// spec: repl/spec/05-error-presentation.md §5.1 — SP3, the entry reader retains text before loading.
// defect: class=display-envelope-mirror locus=cranelisp-types::CranelispError::Display found=S130 owner=/dev
#[test]
fn s130_sp3_entry_reader_counts_scalars() {
    s130_span_site("SP3");
}

// spec: repl/spec/05-error-presentation.md §5.1, §5.5 — SP4, one scalar span on a macro refusal.
// defect: class=display-envelope-mirror locus=cranelisp-types::MacroInvokeError::Display found=S130 owner=/dev
#[test]
fn s130_sp4_macro_refusal_counts_scalars_once() {
    s130_span_site("SP4");
}

// spec: repl/spec/05-error-presentation.md §5.1 — SP5, the batch entry gate retains text.
// defect: class=display-envelope-mirror locus=cranelisp-types::CranelispError::Display found=S130 owner=/dev
#[test]
fn s130_sp5_main_shape_counts_scalars() {
    s130_span_site("SP5");
}

fn s130_span_site(site: &str) {
    use helpers::e2e::PreludeVariant;
    let mut failures = Vec::new();
    for character in ["e", "é"] {
        let modes: &[&str] = match site {
            "SP3" => &["run", "startup"],
            "SP5" => &["run", "link"],
            _ => &["prompt"],
        };
        for mode in modes {
            let cr = Cranelisp::new().with_prelude(PreludeVariant::None);
            let bad = format!("(defn bad [] (let [s \"{character}\"] missing))\n");
            let (out, span, byte_span, subject) = match site {
                "SP1" => (
                    cr.file("m.cl", &bad)
                        .stdin("(import [m [bad]])\n/quit\n")
                        .output(),
                    "26..33",
                    "27..34",
                    "m.cl",
                ),
                "SP2" => (
                    cr.file("p.cl", &format!("(mod c)\n{bad}"))
                        .file("p/c.cl", "(defn f [] 1)\n")
                        .stdin("(import [p.c [f]])\n/quit\n")
                        .output(),
                    "34..41",
                    "35..42",
                    "p.cl",
                ),
                "SP3" => {
                    let cr = cr.user(&format!(";{character}\n(defn main [] (pure 0)"));
                    let out = if *mode == "run" {
                        cr.run("user.cl").output()
                    } else {
                        cr.stdin("/quit\n").output()
                    };
                    (out, "3..25", "4..26", "user.cl")
                }
                "SP4" => (
                    cr.stdin(&format!(
                        "(defmacro one [a] a)\n(begin \"{character}\" (one 1 2))\n/quit\n"
                    ))
                    .output(),
                    "11..20",
                    "12..21",
                    "one",
                ),
                "SP5" => {
                    let cr = cr.user(&format!(";{character}\n(defn main [] 1)\n"));
                    let out = if *mode == "run" {
                        cr.run("user.cl").output()
                    } else {
                        cr.link("user.cl").output()
                    };
                    (out, "3..19", "4..20", "user.cl")
                }
                _ => unreachable!(),
            };
            let text = format!("{}{}", out.stdout, out.stderr);
            let located = format!("at {span}:");
            let expected_exit = if ["run", "link"].contains(mode) { 1 } else { 0 };
            let valid = out.status.code() == Some(expected_exit)
                && text.contains(&located)
                && text.contains(subject)
                && !text.contains(&format!("at {byte_span}:"))
                && (site != "SP4" || text.matches(&located).count() == 1)
                && (site != "SP3"
                    || if *mode == "run" {
                        text.contains("user.cl:2:1:")
                    } else {
                        text.contains("[errors: user.cl]")
                    })
                && (site != "SP5" || text.contains("user.cl:2:1:"));
            eprintln!("{site} {character} {mode}: status={}\n{text}", out.status);
            if !valid {
                failures.push(format!("{site} {character} {mode}: expected {located}, subject {subject}, exit {expected_exit}\n{text}"));
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

// spec: repl/spec/05-error-presentation.md §5.5 — SP6, one located category prefix per diagnostic.
// defect: class=display-envelope-mirror locus=src/session_v4/settle.rs::chained_failure found=S130 owner=/dev
#[test]
fn s130_sp6_failed_ancestor_has_one_located_prefix() {
    use helpers::e2e::PreludeVariant;
    let bad = "(defn bad [] (let [s \"e\"] missing))\n";
    let mut failures = Vec::new();
    for ancestor in [false, true] {
        let cr = Cranelisp::new().with_prelude(PreludeVariant::None);
        let out = if ancestor {
            cr.file("p.cl", &format!("(mod c)\n{bad}"))
                .file("p/c.cl", "(defn f [] 1)\n")
                .stdin("(import [p.c [f]])\n/quit\n")
                .output()
        } else {
            cr.file("m.cl", bad)
                .stdin("(import [m [bad]])\n/quit\n")
                .output()
        };
        let text = format!("{}{}", out.stdout, out.stderr);
        let line = text
            .lines()
            .find(|line| line.contains("undefined variable: missing"))
            .expect("the fixture must reach the missing variable");
        let count = regex::Regex::new(r"\bat \d+\.\.\d+:")
            .unwrap()
            .find_iter(line)
            .count();
        eprintln!("SP6 ancestor={ancestor}: {line}");
        if !out.status.success() || count != 1 {
            failures.push(format!(
                "ancestor={ancestor}: expected one located prefix, got {count}: {line}"
            ));
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}
