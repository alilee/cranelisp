// spec_11_stdlib.rs — Stdlib conformance, REPL canonical
// (Sprint 64 Wave 2 Batch 5; re-ported under REPL canonical in Wave 2.5).
//
// This file is the named exception to the no-stdlib rule (root AGENTS.md
// §"Design Principles" — Stdlib separation): it loads the workspace stdlib
// via the `use_workspace_stdlib_for_stdlib_conformance_only()` gate. No
// other test file may use that gate.
//
// Wave 2.5 architecture pivot (per the [current mode-canonicalisation guidance](plan/PLAN.md#mode-canonicalisation--repl-is-the-canonical-surface-for-language-conformance)):
// bulk language-conformance tests run in REPL mode,
// not `--run`. The REPL prints `:Type value` per top-level expression
// (`repl/spec.md §1.2`); each test pipes one expression and asserts the
// stdout contains the expected `:Type value` substring. This validates
// BOTH the value AND the type in one assertion — closer to the legacy
// integration-tier `(value, ty)` shape than the Wave 2 `--run` exit-code
// witness was.
//
// The legacy `tests/stdlib.rs` integration-tier suite (54 tests) used
// `ReplSession::eval(src) -> (i64, Type)`. The Wave 2 port packed each
// assertion as `(defn main [] expr-or-Bool-witness)` returning Int via
// the process exit code. Wave 2.5 retains every assertion's spec
// coverage but routes through REPL canonical instead.
//
// ADT match-witness rationale (per Wave 3.5 audit, Part C §"Maintainability"):
// Several Option/Result tests below use a `match` expression as the witness
// (e.g., `(match (Some 7) [(Some x) (= x 7) None false])`) rather than
// constructing the bare ADT and asserting on its display. This is deliberate
// for two reasons:
//   1. At top-level REPL, an unconstrained type variable in `(Some 7)` would
//      need explicit annotation to fix the `b` in `Result a b` (or the unused
//      None arm in Option). The match-arm body uses `=` / a pinned type to
//      anchor the type variable, so no annotation is required at the surface.
//   2. The test asserts `:primitives/Bool true` — a single deterministic
//      output line — which keeps each test small and the assertion tight.
// The shape looks more complex than it is; per-test comments explain the
// witness arm where it is non-obvious. See also the
// [current mode-canonicalisation guidance](plan/PLAN.md#mode-canonicalisation--repl-is-the-canonical-surface-for-language-conformance).

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::Cranelisp;

// =============================================================================
// Helpers — keep the per-test boilerplate small.
// =============================================================================

/// Pipe `expr` to a fresh REPL session under the workspace stdlib and assert
/// stdout contains `expected` (typically `:Type value`).
fn assert_repl_eval_contains(expr: &str, expected: &str) {
    Cranelisp::new()
        .use_workspace_stdlib_for_stdlib_conformance_only()
        .repl()
        .stdin(&format!("{expr}\n"))
        .output()
        .assert_ok()
        .assert_stdout_contains(expected);
}

/// Pipe `expr` to a fresh REPL session under the workspace stdlib and assert
/// stdout contains EVERY substring in `expected`. Useful for multi-form
/// scripts where each form's display matters.
fn assert_repl_lines_contain(forms: &[&str], expected: &[&str]) {
    let stdin = forms.join("\n") + "\n";
    let out = Cranelisp::new()
        .use_workspace_stdlib_for_stdlib_conformance_only()
        .repl()
        .stdin(&stdin)
        .output()
        .assert_ok();
    for needle in expected {
        if !out.stdout.contains(needle) {
            panic!("stdout missing '{}'\nstdout:\n{}", needle, out.stdout);
        }
    }
}

// =============================================================================
// a. Prelude loads without errors
// =============================================================================

// spec: spec/09-macros.md §9.5 — prelude loads successfully (a trivial
// arithmetic form succeeds at the REPL → prelude loaded).
#[test]
fn prelude_loads_without_errors() {
    assert_repl_eval_contains("(+ 0 0)", ":primitives/Int 0");
}

// spec: spec/09-macros.md §9.6 + §9.10.2 and repl/spec.md §1.3 — a statement
// that emits several definitions confirms every emitted binding in order.
// defect: class=display-envelope-mirror locus=src/repl.rs::definition-result found=S115 owner=/dev
#[test]
fn def_definition_echo_lists_every_emitted_definition_in_order() {
    let out = Cranelisp::new()
        .use_workspace_stdlib_for_stdlib_conformance_only()
        .repl()
        .stdin("(def n 42)\n")
        .output();
    let backing = out.stdout.find("user/n-def ; defn");
    let macro_binding = out.stdout.find(":(Fn [] macros/Sexp) user/n ; defmacro");
    assert!(
        matches!((backing, macro_binding), (Some(left), Some(right)) if left < right),
        "`def` MUST list its backing function then its macro binding; got:\n{}",
        out.stdout
    );
}

// spec: spec/09-macros.md §9.5 + §9.10.2 and repl/spec.md §11.2 — `def`
// introduces a zero-argument macro binding. Introspection describes that
// binding; evaluating the bare name expands it and produces the runtime value.
// defect: class=display-envelope-mirror locus=src/repl.rs::symbol_introspection found=S115 owner=/dev
#[test]
fn def_info_and_sig_describe_macro_while_bare_use_expands_value() {
    let out = Cranelisp::new()
        .use_workspace_stdlib_for_stdlib_conformance_only()
        .repl()
        .stdin("(def n 42)\n/info n\n/sig n\nn\n")
        .output();
    assert!(
        out.stdout
            .matches(":(Fn [] macros/Sexp) user/n ; defmacro")
            .count()
            >= 3,
        "definition echo, `/info`, and `/sig` MUST describe `n` as a macro; got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":primitives/Int 42"),
        "evaluating bare `n` MUST expand the macro and run its backing function; got:\n{}",
        out.stdout
    );
}

// spec: spec/05-definitions.md §5.7 + spec/09-macros.md §9.5/§9.10.2 — a
// `def` name is a zero-argument macro. Bare expansion may yield a function
// value, while list-head use with arguments is a macro-arity error. A local
// value binding is the ordinary callable control under spec/04 §4.6.2.
#[test]
fn function_valued_def_retains_zero_argument_macro_semantics() {
    let out = Cranelisp::new()
        .use_workspace_stdlib_for_stdlib_conformance_only()
        .repl()
        .stdin(
            "(defn mk [n] (fn [a b] (+ n (+ a b))))\n\
             (def k (mk 10))\n\
             k\n\
             (k 1 2)\n\
             (defn local-control [] (let [g (mk 10)] ((g 1) 2)))\n\
             (local-control)\n",
        )
        .output();
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "the REPL must continue through the specified macro-arity rejection; {details}"
    );
    assert!(
        out.stdout
            .contains(":(Fn [primitives/Int primitives/Int] primitives/Int) #closure"),
        "bare `k` must expand to its function value; {details}"
    );
    assert!(
        out.stdout.contains("macro `user/k`")
            && out.stdout.contains("2 argument(s)")
            && out.stdout.contains("accept 0 argument(s)"),
        "argument-bearing `(k 1 2)` must report the zero-argument macro contract; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 13"),
        "the equivalent local function value must remain callable; {details}"
    );
}

// spec: repl/spec.md §18.1 — a successful generic stdlib call leaves the REPL
// ready to evaluate the next independent literal.
#[test]
fn successful_vec_flatten_then_following_literal_completes_session() {
    let out = Cranelisp::new()
        .use_workspace_stdlib_for_stdlib_conformance_only()
        .repl()
        .stdin(
            "(import [collections.vec [vec-flatten]])\n\
             (vec-flatten [[1 2] [3 4]])\n\
             42\n",
        )
        .output();
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "successful vec-flatten and the following literal must leave the child successful; {details}"
    );
    assert!(
        out.stdout
            .contains(":(primitives/Vec primitives/Int) [1 2 3 4]"),
        "vec-flatten must complete before the next turn; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 42"),
        "the following independent literal must evaluate; {details}"
    );
}

// spec: repl/spec.md §18.1 — a successful generic stdlib call leaves the REPL
// ready to register, publish, and evaluate a later definition.
#[test]
fn successful_vec_flatten_then_following_definition_and_call_completes_session() {
    let out = Cranelisp::new()
        .use_workspace_stdlib_for_stdlib_conformance_only()
        .repl()
        .stdin(
            "(import [collections.vec [vec-flatten]])\n\
             (vec-flatten [[1 2] [3 4]])\n\
             (defn alive [] 42)\n\
             (alive)\n",
        )
        .output();
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "successful vec-flatten and the following definition/call must leave the child successful; {details}"
    );
    assert!(
        out.stdout
            .contains(":(primitives/Vec primitives/Int) [1 2 3 4]"),
        "vec-flatten must complete before the later definition; {details}"
    );
    assert!(
        out.stdout
            .contains(":(Fn [] primitives/Int) user/alive ; defn"),
        "the following definition must publish; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 42"),
        "the following definition must evaluate; {details}"
    );
}

// spec: repl/spec/18-redefinition.md §18.1 — a caller-free generic callable
// may atomically replace a different language type; later lookup sees only the
// replacement body and type.
// The scalar sibling below separately exposes an exit-success/prior-value
// outcome; this subject keeps unexpected signal termination visible.
#[test]
fn successful_vec_flatten_then_same_name_generic_redefinition_completes_session() {
    let out = Cranelisp::new()
        .use_workspace_stdlib_for_stdlib_conformance_only()
        .repl()
        .stdin(
            "(import [collections.vec [vec-flatten]])\n\
             (defn redefinition-subject [v] (vec-flatten v))\n\
             (redefinition-subject [[1 2] [3 4]])\n\
             (defn redefinition-subject [_] 42)\n\
             (redefinition-subject 0)\n\
             /info redefinition-subject\n",
        )
        .output();
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "same-session successful redefinition must leave the REPL child successful; {details}"
    );
    assert!(
        out.stdout
            .contains(":(primitives/Vec primitives/Int) [1 2 3 4]"),
        "the initial vec-flatten realization must complete before replacement; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 42"),
        "the replacement call must evaluate after the successful first realization; {details}"
    );
    assert!(
        out.stdout
            .matches(":(Fn [a] primitives/Int) user/redefinition-subject ; defn")
            .count()
            >= 2,
        "the replacement confirmation and /info must both expose its generic Int type; {details}"
    );
}

// spec: repl/spec/18-redefinition.md §18.1 — control for the same-session
// generic-to-generic/Int redefinition shape, without the vec-flatten first
// body used by the subject above.
// It is intentionally separate from the monomorphic GREEN control: its
// assertions distinguish an exit-success stale-value result from a crash.
#[test]
fn same_session_generic_redefinition_identity_first_body_control() {
    let out = Cranelisp::new()
        .use_workspace_stdlib_for_stdlib_conformance_only()
        .repl()
        .stdin(
            "(import [collections.vec [vec-flatten]])\n\
             (defn redefinition-control [v] v)\n\
             (redefinition-control 7)\n\
             (defn redefinition-control [_] 42)\n\
             (redefinition-control 0)\n\
             /info redefinition-control\n",
        )
        .output();
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "same-session redefinition control must leave the REPL child successful; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 7"),
        "the control's initial generic call must complete before replacement; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 42"),
        "the control replacement call must evaluate; {details}"
    );
    assert!(
        out.stdout
            .matches(":(Fn [a] primitives/Int) user/redefinition-control ; defn")
            .count()
            >= 2,
        "the control replacement confirmation and /info must both expose its generic Int type; {details}"
    );
}

// spec: repl/spec/18-redefinition.md §18.1 — the reduced same-session
// caller-free generic-to-generic/Int redefinition remains observable without
// the workspace vec import.
// This removes both vec-flatten and its import while retaining the scalar
// exit-success/prior-value observation boundary.
#[test]
fn same_session_generic_redefinition_without_vec_import() {
    let out = Cranelisp::new()
        .use_workspace_stdlib_for_stdlib_conformance_only()
        .repl()
        .stdin(
            "(defn redefinition-no-import [v] v)\n\
             (redefinition-no-import 7)\n\
             (defn redefinition-no-import [_] 42)\n\
             (redefinition-no-import 0)\n\
             /info redefinition-no-import\n",
        )
        .output();
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "no-import generic redefinition must leave the REPL child successful; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 7"),
        "the no-import initial generic call must complete before replacement; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 42"),
        "the no-import replacement call must evaluate; {details}"
    );
    assert!(
        out.stdout
            .matches(":(Fn [a] primitives/Int) user/redefinition-no-import ; defn")
            .count()
            >= 2,
        "the no-import replacement confirmation and /info must expose its generic Int type; {details}"
    );
}

// spec: repl/spec/18-redefinition.md §18.1 — a caller-free generic callable
// with no existing concrete realization may change type; the first later call
// observes only the replacement body and type.
#[test]
fn generic_redefinition_without_prior_realization_uses_replacement_control() {
    let out = Cranelisp::repl_capture(
        "(defn replacement-without-realization [v] v)\n\
         (defn replacement-without-realization [_] 42)\n\
         (replacement-without-realization 0)\n\
         /info replacement-without-realization\n",
    );
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "replacement without a prior realization must leave the child successful; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 42"),
        "the first concrete call must observe the replacement body; {details}"
    );
    assert!(
        out.stdout
            .matches(":(Fn [a] primitives/Int) user/replacement-without-realization ; defn")
            .count()
            >= 2,
        "replacement confirmation and /info must expose the new generic Int type; {details}"
    );
}

// spec: repl/spec/18-redefinition.md §18.1 — redefining a caller-free generic
// callable with the same language type publishes the replacement body even
// when the prior body has a concrete realization.
#[test]
fn same_type_generic_redefinition_after_realization_uses_replacement() {
    let out = Cranelisp::repl_capture(
        "(defn same-type-replacement [_] 7)\n\
         (same-type-replacement 0)\n\
         (defn same-type-replacement [_] 42)\n\
         (same-type-replacement 0)\n",
    );
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "same-type generic replacement must leave the child successful; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 7"),
        "the prior body must be realized before replacement; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 42"),
        "the call after same-type replacement must observe the new body; {details}"
    );
}

// spec: repl/spec/18-redefinition.md §18.1 — control: the same generic body
// replacement succeeds when the prior body has no concrete realization.
#[test]
fn same_type_generic_redefinition_without_prior_realization_control() {
    let out = Cranelisp::repl_capture(
        "(defn same-type-replacement-control [_] 7)\n\
         (defn same-type-replacement-control [_] 42)\n\
         (same-type-replacement-control 0)\n",
    );
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "same-type replacement without prior realization must leave the child successful; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 42"),
        "the first call after same-type replacement must observe the new body; {details}"
    );
}

// spec: repl/spec/18-redefinition.md §18.1 — control: an ordinary
// same-session, same-name monomorphic redefinition publishes the replacement
// body and is available to later lookup and `/info`.
#[test]
fn same_session_monomorphic_redefinition_control_publishes_replacement() {
    let out = Cranelisp::new()
        .use_workspace_stdlib_for_stdlib_conformance_only()
        .repl()
        .stdin(
            "(defn redefinition-monomorphic [] 7)\n\
             (redefinition-monomorphic)\n\
             (defn redefinition-monomorphic [] 42)\n\
             (redefinition-monomorphic)\n\
             /info redefinition-monomorphic\n",
        )
        .output();
    let details = format!(
        "status={:?}\nstdout:\n{}\nstderr:\n{}",
        out.status, out.stdout, out.stderr
    );
    assert!(
        out.status.success(),
        "monomorphic redefinition control must leave the REPL child successful; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 7"),
        "the monomorphic initial call must evaluate; {details}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 42"),
        "the monomorphic replacement call must observe the new body; {details}"
    );
    assert!(
        out.stdout
            .matches(":(Fn [] primitives/Int) user/redefinition-monomorphic ; defn")
            .count()
            >= 2,
        "the monomorphic replacement confirmation and /info must expose its current type; {details}"
    );
}

// =============================================================================
// b. Arithmetic operators (Num trait)
// =============================================================================

// spec: spec/07-traits.md §7.1 — Num trait: Int addition
#[test]
fn arithmetic_add_int() {
    assert_repl_eval_contains("(+ 1 2)", ":primitives/Int 3");
}

// spec: spec/07-traits.md §7.1 — Num trait: Int subtraction
#[test]
fn arithmetic_sub_int() {
    assert_repl_eval_contains("(- 5 3)", ":primitives/Int 2");
}

// spec: spec/07-traits.md §7.1 — Num trait: Int multiplication
#[test]
fn arithmetic_mul_int() {
    assert_repl_eval_contains("(* 2 3)", ":primitives/Int 6");
}

// spec: spec/appendix-a-builtins.md §A.3 — integer division returns Option
#[test]
fn arithmetic_div_int() {
    assert_repl_eval_contains(
        "(import [primitives [div-i64]]) (match (div-i64 10 2) [None -91 (Some q) q])",
        ":primitives/Int 5",
    );
}

// =============================================================================
// c. Float arithmetic (canonical form: print `:primitives/Float 3`)
// =============================================================================

// spec: spec/07-traits.md §7.1 — Num trait: Float addition
#[test]
fn arithmetic_add_float() {
    assert_repl_eval_contains("(+ 1.0 2.0)", ":primitives/Float 3");
}

// =============================================================================
// d. Comparison operators (Eq / Ord)
// =============================================================================

// spec: spec/07-traits.md §7.1 — Eq trait: Int equality
#[test]
fn comparison_eq_int() {
    assert_repl_eval_contains("(= 1 1)", ":primitives/Bool true");
}

// spec: spec/07-traits.md §7.1 — Ord trait: Int less-than
#[test]
fn comparison_lt_int() {
    assert_repl_eval_contains("(< 1 2)", ":primitives/Bool true");
}

// spec: spec/07-traits.md §7.1 — Ord trait: Int greater-than
#[test]
fn comparison_gt_int() {
    assert_repl_eval_contains("(> 2 1)", ":primitives/Bool true");
}

// =============================================================================
// e. Boolean equality
// =============================================================================

// spec: spec/07-traits.md §7.1 — Eq trait: Bool equality
#[test]
fn comparison_eq_bool() {
    assert_repl_eval_contains("(= true true)", ":primitives/Bool true");
}

// =============================================================================
// f. String equality
// =============================================================================

// spec: spec/07-traits.md §7.1 — Eq trait: String equality
#[test]
fn comparison_eq_string() {
    assert_repl_eval_contains(r#"(= "hi" "hi")"#, ":primitives/Bool true");
}

// =============================================================================
// g. Display trait: show
// =============================================================================

// spec: spec/07-traits.md §7.1 — Display trait: show Int
#[test]
fn display_show_int() {
    assert_repl_eval_contains("(show 42)", ":primitives/String \"42\"");
}

// =============================================================================
// h. Option type
// =============================================================================

// spec: spec/05-definitions.md §5.2 (deftype) + spec/06-pattern-matching.md §6.1 — Option Some constructor (witness via match)
#[test]
fn option_some_constructs() {
    assert_repl_eval_contains(
        "(match (Some 7) [(Some x) (= x 7) None false])",
        ":primitives/Bool true",
    );
}

// spec: spec/05-definitions.md §5.2 (deftype) + spec/06-pattern-matching.md §6.1 — Option None constructor (witness: a fn body
// pins Option's type variable via the Some arm; calling with None hits
// the None arm).
#[test]
fn option_none_exists() {
    assert_repl_lines_contain(
        &[
            "(defn unwrap-or-zero [opt] (match opt [(Some x) x None 0]))",
            "(unwrap-or-zero None)",
        ],
        &[":primitives/Int 0"],
    );
}

// =============================================================================
// i. Macros: do, bind!
// (the `when` cases live in section s — "Prelude macros: when")
// =============================================================================

// spec: spec/10-io.md §10.4 — do macro sequences IO actions, returns last
#[test]
fn macro_do_returns_last() {
    assert_repl_eval_contains(
        "(import [primitives [pure]]) (do (primitives/pure 1) (primitives/pure 2) (primitives/pure 3))",
        ":primitives/Int 3",
    );
}

// spec: spec/10-io.md §10.5 — bind! macro: single binding desugars to
// `(bind (primitives/pure 42) (fn [x] (primitives/pure x)))`, body returns the bound value.
// (harvest: legacy/io.rs::io_bind_bang_single_binding_desugared)
#[test]
fn macro_bind_bang_single_binding() {
    assert_repl_eval_contains(
        "(import [primitives [pure]]) (bind! [x (primitives/pure 42)] (primitives/pure x))",
        ":primitives/Int 42",
    );
}

// spec: spec/10-io.md §10.5 — bind! macro: multiple bindings desugar to nested
// binds; later bindings see earlier ones.
// (harvest: legacy/io.rs::io_bind_bang_multiple_bindings_desugared
//  + io_bind_bang_sequential_reference_desugared)
#[test]
fn macro_bind_bang_multiple_bindings() {
    assert_repl_eval_contains(
        "(import [primitives [pure add-i64]]) \
         (bind! [x (primitives/pure 10) y (primitives/pure 20)] (primitives/pure (add-i64 x y)))",
        ":primitives/Int 30",
    );
}

// spec: spec/10-io.md §10.5.2 — bind! later bindings reference earlier bindings.
#[test]
fn macro_bind_bang_sequential_reference() {
    assert_repl_eval_contains(
        "(import [primitives [pure add-i64]]) \
         (bind! [x (primitives/pure 5) y (primitives/pure (add-i64 x x))] (primitives/pure y))",
        ":primitives/Int 10",
    );
}

// =============================================================================
// j. cond macro
// =============================================================================

// spec: spec/09-macros.md §9.5 — cond macro multi-way conditional fallthrough
#[test]
fn macro_cond_fallthrough() {
    assert_repl_eval_contains("(cond (= 1 2) 0 1)", ":primitives/Int 1");
}

// =============================================================================
// k. Result type
// =============================================================================

// spec: spec/05-definitions.md §5.2 (deftype) + spec/06-pattern-matching.md §6.1 — Result Ok constructor.
// spec: spec/03-types.md §3.11.1 — `(Ok 42)` has type `(Result Int b)`: the
// `Int` is determined by the payload, but the `Err`-arm payload var `b` is a
// PHANTOM (unused-ctor-position) free var. Under the tightened
// full-concreteness verdict any residual free var — occurring OR phantom — at a
// codegen-reaching value position is ambiguous (USER RULED strict, phantom not
// exempt), so the construction MUST be pinned `:(Result Int String) (Ok 42)`.
// The annotation is pinned in value position (a `let` binding) rather than the
// `match` scrutinee, which has a separate frontend parse bug (FIXME 0389);
// matching on the bound var keeps the test's pattern-dispatch semantics.
#[test]
fn result_ok_constructs() {
    assert_repl_eval_contains(
        r#"(let [r :(Result Int String) (Ok 42)] (match r [(Ok x) (= x 42) (Err _) false]))"#,
        ":primitives/Bool true",
    );
}

// spec: spec/05-definitions.md §5.2 (deftype) + spec/06-pattern-matching.md §6.1 — Result Err constructor.
// spec: spec/03-types.md §3.11.1 — `(Err "oops")` has type `(Result a String)`:
// the `String` is determined by the payload, but the `Ok`-arm payload var `a`
// is a PHANTOM free var. The strict verdict rejects it unpinned, so the
// construction is pinned `:(Result Int String) (Err "oops")` (value position,
// then matched on the bound var — sidestepping the FIXME-0389 scrutinee parse
// bug).
#[test]
fn result_err_constructs() {
    assert_repl_eval_contains(
        r#"(let [r :(Result Int String) (Err "oops")] (match r [(Ok _) false (Err _) true]))"#,
        ":primitives/Bool true",
    );
}

// =============================================================================
// l. Inequality operator
// =============================================================================

// spec: spec/07-traits.md §7.1 — Eq trait: != true case
#[test]
fn comparison_neq_int() {
    assert_repl_eval_contains("(!= 1 2)", ":primitives/Bool true");
}

// spec: spec/07-traits.md §7.1 — Eq trait: != false case
#[test]
fn comparison_neq_int_false() {
    assert_repl_eval_contains("(!= 1 1)", ":primitives/Bool false");
}

// =============================================================================
// m. Ord operator coverage
// =============================================================================

// spec: spec/07-traits.md §7.1 — Ord trait: <= operator
#[test]
fn comparison_le_int() {
    assert_repl_eval_contains("(<= 1 1)", ":primitives/Bool true");
}

// spec: spec/07-traits.md §7.1 — Ord trait: >= operator
#[test]
fn comparison_ge_int() {
    assert_repl_eval_contains("(>= 2 1)", ":primitives/Bool true");
}

// spec: spec/07-traits.md §7.1 — Ord trait: Float less-than
#[test]
fn comparison_lt_float() {
    assert_repl_eval_contains("(< 1.0 2.0)", ":primitives/Bool true");
}

// =============================================================================
// n. Display trait coverage
// =============================================================================

// spec: spec/07-traits.md §7.1 — Display trait: show Bool
#[test]
fn display_show_bool() {
    assert_repl_eval_contains("(show true)", ":primitives/String \"true\"");
}

// spec: spec/07-traits.md §7.1 — Display trait: show String
#[test]
fn display_show_string() {
    assert_repl_eval_contains(r#"(show "hello")"#, ":primitives/String \"hello\"");
}

// =============================================================================
// o. Multi-module loading (transitive prelude re-exports)
// =============================================================================

// spec: spec/08-modules.md §8.2 — prelude loads domain submodules
#[test]
fn domain_modules_traits_available() {
    assert_repl_eval_contains("(+ (- 10 3) (* 2 3))", ":primitives/Int 13");
}

// =============================================================================
// p. Prelude macros: cond
// =============================================================================

// spec: spec/09-macros.md §9.5 — cond first branch match
#[test]
fn macro_cond_first_match() {
    assert_repl_eval_contains("(cond (= 1 1) 10 20)", ":primitives/Int 10");
}

// spec: spec/09-macros.md §9.5 — cond second branch match
#[test]
fn macro_cond_second_match() {
    assert_repl_eval_contains("(cond (= 1 2) 10 (= 2 2) 20 30)", ":primitives/Int 20");
}

// spec: spec/09-macros.md §9.5 — cond default (all conditions false)
#[test]
fn macro_cond_default() {
    assert_repl_eval_contains("(cond (= 1 2) 10 (= 3 4) 20 99)", ":primitives/Int 99");
}

// spec: spec/09-macros.md §9.5 — cond with comparison expression
#[test]
fn macro_cond_with_comparison() {
    assert_repl_eval_contains("(cond (> 5 10) 1 (< 5 10) 2 3)", ":primitives/Int 2");
}

// =============================================================================
// q. Prelude macros: case
// =============================================================================

// spec: spec/09-macros.md §9.5 — case first match
#[test]
fn macro_case_first_match() {
    assert_repl_eval_contains("(case 1 1 10 2 20 99)", ":primitives/Int 10");
}

// spec: spec/09-macros.md §9.5 — case second match
#[test]
fn macro_case_second_match() {
    assert_repl_eval_contains("(case 2 1 10 2 20 99)", ":primitives/Int 20");
}

// spec: spec/09-macros.md §9.5 — case default fallthrough
#[test]
fn macro_case_default() {
    assert_repl_eval_contains("(case 3 1 10 2 20 99)", ":primitives/Int 99");
}

// =============================================================================
// r. Prelude macros: do (IO semantics)
// =============================================================================

// spec: spec/10-io.md §10.4 — do single expression passes through
#[test]
fn macro_do_single() {
    assert_repl_eval_contains("(do 42)", ":primitives/Int 42");
}

// spec: spec/10-io.md §10.4 — do multi-expression sequences IO actions
#[test]
fn macro_do_multi() {
    assert_repl_eval_contains(
        "(import [primitives [pure]]) (do (primitives/pure 1) (primitives/pure 2) (primitives/pure 3) (primitives/pure 42))",
        ":primitives/Int 42",
    );
}

// =============================================================================
// s. Prelude macros: when
// =============================================================================

// `when`/`unless` are prelude macros supplied by `stdlib/control.cl`; their
// contract is the docstring "Conditional returning (Some body) when test
// holds, else None" — the body is wrapped UNCONDITIONALLY, so the two `if`
// branches unify at `(Option a)` for ANY body type `a`. Prior to S115 the
// expansion was `(if ~test ~body None)` (no wrap), which only typechecked when
// the body was ALREADY an Option; `(when true 5)` failed outright. The three
// tests below pin the post-fix contract: a non-Option body (the regression
// shape), the None branch, and an Option body (the wrap is not special-cased —
// an already-`Some` body nests).
//
// `when`/`unless` are specified directly by §9.10.12. The §5.5, §9.4.3, and
// Appendix B examples use the same unconditional `Some`/`None` expansion.

// spec: spec/09-macros.md §9.10.12 — `when` with a true test wraps a non-Option
// body in `Some` (the S115 regression shape).
#[test]
fn macro_when_true() {
    assert_repl_eval_contains(
        "(match (when true 42) [(Some x) (= x 42) None false])",
        ":primitives/Bool true",
    );
}

// spec: spec/09-macros.md §9.10.12 — `when` with a false test yields `None`.
#[test]
fn macro_when_false_none() {
    assert_repl_eval_contains(
        "(match (when false 42) [(Some _) false None true])",
        ":primitives/Bool true",
    );
}

// spec: spec/09-macros.md §9.10.12 — the `Some` wrap is unconditional: a body that
// is already an `Option` nests, giving `(Some (Some 42))`. (This is precisely
// what the pre-S115 duplicate pair asserted the WRONG way round — it read the
// outer `Some` as the body's own and expected `x : Int`.)
#[test]
fn macro_when_option_body_nests_the_wrap() {
    assert_repl_eval_contains(
        "(match (when true (Some 42)) \
           [(Some inner) (match inner [(Some x) (= x 42) None false]) None false])",
        ":primitives/Bool true",
    );
}

// =============================================================================
// t. Prelude macros: vec
// =============================================================================

// spec: spec/09-macros.md §9.5 — vec macro creates vector (length witness)
#[test]
fn macro_vec_elements() {
    assert_repl_eval_contains(
        "(import [primitives [vec-len]]) (vec-len (vec 10 20 30))",
        ":primitives/Int 3",
    );
}

// spec: spec/03-types.md §3.11.1 — a fully-empty vector `(vec)` / `[]` has
// type `(Vec a)`; with the element type `a` unpinned and the `vec-len`
// application reaching codegen (the §3.11.1 `(id [])` worked example), it is
// ambiguous and MUST error. User ruling 2026-07-12: `(vec-len (vec))` on a
// fully-empty vector with no element-type witness is ambiguous, not length 0.
// (Re-baselined from a former false-green that asserted `:primitives/Int 0`;
// the Wave-C error-swallow fix unmasked it.) Message wording per §3.11.4.
#[test]
fn macro_vec_empty_neg_ambiguous_element_type() {
    assert_repl_eval_contains(
        "(import [primitives [vec-len]]) (vec-len (vec))",
        "ambiguous type",
    );
}

// spec: spec/03-types.md §3.11.1 — pinning the element type concrete resolves
// the ambiguity: an annotated empty vector has a determined `(Vec Int)` type,
// so `vec-len` computes length 0. This is the §3.11.1 fix form
// (`(id :(Vec Int) [])`) and the positive witness that empty-vec length stays
// computable once the element type is witnessed.
#[test]
fn macro_vec_empty_pinned_ok() {
    assert_repl_eval_contains(
        "(import [primitives [Vec vec-len]]) (vec-len :(Vec Int) (vec))",
        ":primitives/Int 0",
    );
}

// spec: spec/09-macros.md §9.5 — vec macro element access
#[test]
fn macro_vec_access() {
    assert_repl_eval_contains(
        "(import [primitives [vec-get]]) (vec-get (vec 10 20 30) 1)",
        ":(primitives/Option primitives/Int) (Option.Some 20)",
    );
}

// =============================================================================
// u. Prelude macros: str
// =============================================================================

// spec: spec/09-macros.md §9.5 — str macro empty
#[test]
fn macro_str_empty() {
    assert_repl_eval_contains(r#"(str)"#, ":primitives/String \"\"");
}

// spec: spec/09-macros.md §9.5 — str macro single argument
#[test]
fn macro_str_single() {
    assert_repl_eval_contains(r#"(str "hello")"#, ":primitives/String \"hello\"");
}

// spec: spec/09-macros.md §9.5 — str macro concatenation
#[test]
fn macro_str_multi() {
    assert_repl_eval_contains(
        r#"(str "hello" " " "world")"#,
        ":primitives/String \"hello world\"",
    );
}

// =============================================================================
// v. Prelude macros: const
// =============================================================================

// spec: spec/09-macros.md §9.5 — const defines bare-symbol macro
#[test]
fn macro_const_int() {
    assert_repl_lines_contain(
        &["(const MY-CONST 42)", "MY-CONST"],
        &[":primitives/Int 42"],
    );
}

// spec: spec/09-macros.md §9.5 — const with string value
#[test]
fn macro_const_string() {
    assert_repl_lines_contain(
        &[r#"(const GREETING "hi")"#, "GREETING"],
        &[":primitives/String \"hi\""],
    );
}

// =============================================================================
// w. Prelude macros: def
// =============================================================================

// spec: spec/09-macros.md §9.5 — def creates named value
#[test]
fn macro_def_basic() {
    assert_repl_lines_contain(&["(def MY-VAL 42)", "MY-VAL"], &[":primitives/Int 42"]);
}

// spec: spec/09-macros.md §9.5 — def with expression
#[test]
fn macro_def_expression() {
    assert_repl_lines_contain(
        &[
            "(import [primitives [add-i64]])",
            "(def MY-SUM (add-i64 1 2))",
            "MY-SUM",
        ],
        &[":primitives/Int 3"],
    );
}

// =============================================================================
// x. Prelude macros: -> (thread-first)
// =============================================================================

// spec: spec/09-macros.md §9.5 — thread-first single form: (-> 5 (+ 3)) => 8
#[test]
fn macro_thread_first_single() {
    assert_repl_eval_contains("(-> 5 (+ 3))", ":primitives/Int 8");
}

// spec: spec/09-macros.md §9.5 — thread-first bare symbol: (-> 5 show) => "5"
#[test]
fn macro_thread_first_bare() {
    assert_repl_eval_contains("(-> 5 show)", ":primitives/String \"5\"");
}

// spec: spec/09-macros.md §9.5 — thread-first multi-form: (-> 1 (+ 2) (* 3)) => 9
#[test]
fn macro_thread_first_multi() {
    assert_repl_eval_contains("(-> 1 (+ 2) (* 3))", ":primitives/Int 9");
}

// =============================================================================
// y. Prelude macros: ->> (thread-last)
// =============================================================================

// spec: spec/09-macros.md §9.5 — thread-last single form: (->> 5 (+ 3)) => 8
#[test]
fn macro_thread_last_single() {
    assert_repl_eval_contains("(->> 5 (+ 3))", ":primitives/Int 8");
}

// spec: spec/09-macros.md §9.5 — thread-last bare symbol: (->> 5 show) => "5"
#[test]
fn macro_thread_last_bare() {
    assert_repl_eval_contains("(->> 5 show)", ":primitives/String \"5\"");
}

// spec: spec/09-macros.md §9.5 — thread-last multi-form: (->> 1 (+ 2) (* 3)) => 9
#[test]
fn macro_thread_last_multi() {
    assert_repl_eval_contains("(->> 1 (+ 2) (* 3))", ":primitives/Int 9");
}

// =============================================================================
// Sprint 109 W1-prep — AN-1(b) prelude-cascade availability smoke.
// [Historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md), S109 D.1 AN-1.
// =============================================================================

// spec: spec/08-modules.md §8.6.2 + root AGENTS.md stdlib-separation exception —
// AN-1(b): each core prelude name `do`/`pure`/`cond`/`when`/`case`/`vec`/`list`/
// `def` is available (the cascade that took them ALL down via one submodule's
// one-hop miss must not recur). GREEN today; invariance pin + commit-2 acceptance.
// Gated stdlib-conformance entry (the sole sanctioned workspace-stdlib use).
#[test]
fn workspace_prelude_core_names_all_available() {
    let out = Cranelisp::new()
        .use_workspace_stdlib_for_stdlib_conformance_only()
        .repl()
        .stdin(
            "(do (pure 1) (pure 42))\n\
             (cond (= 1 1) 10 20)\n\
             (when true (Some 7))\n\
             (case 2 1 100 2 200 999)\n\
             (vec 1 2 3)\n\
             (list 1 2 3)\n\
             (def answer 55)\n\
             answer\n",
        )
        .output()
        .assert_ok();
    // Cascade guard: NONE of the core names may be undefined.
    for name in ["do", "pure", "cond", "when", "case", "vec", "list", "def"] {
        assert!(
            !out.stdout.contains(&format!("undefined variable: {name}")),
            "core prelude name `{name}` MUST be available (AN-1 cascade guard); \
             got:\n{}",
            out.stdout
        );
    }
    // Positive witnesses that a representative macro + `def` actually evaluate.
    assert!(
        out.stdout.contains(":primitives/Int 42") // (do (pure 1) (pure 42))
            && out.stdout.contains(":primitives/Int 10") // (cond (= 1 1) 10 20)
            && out.stdout.contains(":primitives/Int 200") // (case 2 … 2 200 …)
            && out.stdout.contains(":primitives/Int 55"), // (def answer 55) ; answer
        "the core prelude names MUST evaluate to their expected values \
         (AN-1 availability); got:\n{}",
        out.stdout
    );
}
