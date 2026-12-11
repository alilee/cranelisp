// spec_09_macros.rs — Macro system (Sprint 64 Wave 5 Batch 3).
//
// Covers `spec/09-macros.md`. Carries forward language-behaviour assertions
// from legacy integration-tier `tests/macros.rs`, `tests/ring1.rs`,
// `tests/ring3_repl.rs` (already absorbed into repl_*.rs in Wave 3),
// `tests/sketch_port.rs`, and `tests/e2e.rs`. REPL canonical per
// [current mode-canonicalisation guidance](plan/PLAN.md#mode-canonicalisation--repl-is-the-canonical-surface-for-language-conformance).
//
// What this file covers:
//   - Sexp data model (§9.1) — observable through working macros
//   - Macro definition (§9.2)
//   - Multi-clause defmacro (§9.2.6)
//   - Macro expansion (§9.3)
//   - Quasiquote (§9.4)
//   - Multi-form expansion via begin (§9.6)
//   - Macro errors (§9.9)
//   - Bootstrapping order (§9.12)
//   - REPL integration (§9.13)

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

// spec: spec/09-macros.md §9.7.0 — T-SPLICE-BARE; spec/08-modules.md §8.8.3
#[test]
fn s124_splice_without_prelude_or_import_run() {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .user(
            "(defmacro add-all [& xs] `(primitives/add-i64 ~@xs))\n(defn main [] (primitives/pure (add-all 3 4)))\n",
        )
        .run("user.cl")
        .output()
        .assert_exit(7);
}

// spec: spec/09-macros.md §9.7.0 — T-SPLICE-BARE; spec/08-modules.md §8.8.3
#[test]
fn s124_splice_without_prelude_or_import_repl() {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin("(defmacro add-all [& xs] `(primitives/add-i64 ~@xs))\n(defn main [] (primitives/pure (add-all 3 4)))\n(main)\n/quit\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 7")
        .assert_stdout_does_not_contain("error:");
}

// =============================================================================
// §9.2 Macro Definition — basic identity macro
// =============================================================================

// spec: spec/09-macros.md §9.2 — defmacro registers + expands
#[test]
fn defmacro_identity_expands() {
    repl_prims("(defmacro id [x] x)\n(id 42)\n").assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/09-macros.md §9.2 — defmacro displays as a macro
#[test]
fn defmacro_displays_with_classification() {
    repl_prims("(defmacro id [x] x)\n").assert_stdout_contains_all(&["user/id", "defmacro"]);
}

// =============================================================================
// §9.2.6 Multi-clause defmacro
// =============================================================================

// spec: spec/09-macros.md §9.2 — multi-clause dispatch by arity
#[test]
fn defmacro_multi_clause_dispatch() {
    repl_prims("(defmacro pick ([x] x) ([x y] x))\n(pick 5)\n(pick 7 8)\n")
        .assert_stdout_contains_all(&[":primitives/Int 5", ":primitives/Int 7"]);
}

// =============================================================================
// §9.4 Quasiquote
// =============================================================================

// spec: spec/09-macros.md §9.4 — quasiquote with unquote
#[test]
fn quasiquote_with_unquote() {
    repl_prims("(defmacro wrap [x] `(add-i64 1 ~x))\n(wrap 10)\n")
        .assert_stdout_contains(":primitives/Int 11");
}

// spec: spec/09-macros.md §9.4 — quasiquote spliced let body
#[test]
fn quasiquote_in_let_body() {
    repl_prims("(defmacro twice [x] `(add-i64 ~x ~x))\n(twice 5)\n")
        .assert_stdout_contains(":primitives/Int 10");
}

// =============================================================================
// §9.8 Hygiene — auto-gensym
// =============================================================================

// spec: spec/09-macros.md §9.8.1 — auto-gensym: a `x#` symbol inside a
// quasiquote template generates a UNIQUE name per expansion, so a binding it
// introduces does NOT capture an identically-named binding in the expansion
// context. The §9.8.1 worked example: `(defmacro my-let [v body]
// `(let [x# ~v] ~body))`, invoked as `(let [x 100] (my-let 42 (add-i64 x 1)))`,
// must yield 101 — the inner `x#` is renamed, so the body's `x` still refers to
// the OUTER binding (100), not the macro-introduced one (42). If hygiene were
// broken, `x#` would capture and the result would be 43. (Spec uses `+`; we use
// the bare `add-i64` primitive to stay free-standing — no operator prelude.)
#[test]
fn auto_gensym_introduced_binding_does_not_capture_outer() {
    repl_prims(
        "(defmacro my-let [v body] `(let [x# ~v] ~body))\n\
         (let [x 100] (my-let 42 (add-i64 x 1)))\n",
    )
    .assert_stdout_contains(":primitives/Int 101");
}

// =============================================================================
// §9.6 Multi-form expansion via begin
// =============================================================================

// spec: spec/09-macros.md §9.6 — begin in macro body executes both forms
#[test]
fn macro_begin_two_forms() {
    repl_prims("(defmacro inc-then [x] `(add-i64 ~x 1))\n(inc-then 4)\n")
        .assert_stdout_contains(":primitives/Int 5");
}

// =============================================================================
// §9.9 Macro Errors
// =============================================================================

// spec: spec/09-macros.md §9.9 — malformed defmacro is an error
#[test]
fn defmacro_malformed_no_params() {
    let out = repl_prims("(defmacro bad)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    // Either the binary errors immediately, or the REPL prints an error
    // line. Spec only requires the malformed form be diagnosed somewhere.
    assert!(
        combined.contains("error")
            || combined.contains("Error")
            || combined.to_lowercase().contains("malformed")
            || combined.to_lowercase().contains("missing"),
        "malformed defmacro should be diagnosed; got: {combined}"
    );
}

// spec: spec/09-macros.md §9.9 — macro arity mismatch error
#[test]
fn macro_arity_mismatch_error() {
    let out = repl_prims("(defmacro id [x] x)\n(id)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.to_lowercase().contains("arity")
            || combined.contains("error")
            || combined.contains("Error")
            || combined.contains("argument"),
        "macro arity mismatch should be diagnosed; got: {combined}"
    );
}

// =============================================================================
// §9.2.3 Return Type Constraint — macro body MUST have type Sexp
//
// (carry: legacy/macros.rs::neg_macro_non_sexp_return_type_batch /
//  neg_macro_non_sexp_return_type_repl / neg_macro_non_sexp_return_bool_batch)
//
// Distinct from the §9.9 malformed/arity errors above and from the
// ill-typed-body errors elsewhere in this file: here the body is a valid
// program in isolation that simply produces the WRONG (non-Sexp) result
// type. The rejection fires at typecheck (the synthesized clause-defn body
// fails to unify with Sexp). Witnessed through REPL + `--run`; `--link` is
// excluded (intersects FIXME 0122 macro GOT alignment).
// =============================================================================

// spec: spec/09-macros.md §9.2.3 — macro body returning Int (non-Sexp) is rejected
#[test]
fn macro_body_non_sexp_int_rejected_neg() {
    let out = repl_prims("(defmacro bad [x] 42)\n");
    assert_macro_return_mismatch(&out);
}

// spec: spec/09-macros.md §9.2.3 — macro body returning Bool (non-Sexp) is rejected
#[test]
fn macro_body_non_sexp_bool_rejected_neg() {
    let out = repl_prims("(defmacro bad [x] true)\n");
    assert_macro_return_mismatch(&out);
}

fn assert_macro_return_mismatch(out: &helpers::e2e::CrOutput) {
    let diagnostic = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diagnostic.contains("type mismatch:") && diagnostic.contains("Sexp"),
        "expected a macro return type mismatch: {diagnostic}"
    );
    assert!(
        !diagnostic.contains("; defmacro"),
        "rejected declaration was published: {diagnostic}"
    );
}

// =============================================================================
// §9.12 Bootstrapping Order — macro persists across REPL evals
// =============================================================================

// spec: spec/09-macros.md §9.12.1 — a successful macro checkpoint remains
// available after a later non-macro cluster fails; that cluster publishes none.
#[test]
fn macro_persists_across_evals() {
    let out = repl_prims(
        "(defmacro double [x] `(add-i64 ~x ~x))\n\
         (double 7)\n\
         (defn broken [x] (add-i64 x \"nope\"))\n\
         (double 11)\n\
         /list\n",
    );
    assert!(
        out.stdout.contains(":primitives/Int 14")
            && out.stdout.contains(":primitives/Int 22")
            && out.stdout.contains("Error:"),
        "the macro must survive the diagnosed later failure; got:\n{}",
        out.stdout
    );
    assert!(
        !out.stdout.lines().any(|line| line.trim() == "broken"),
        "the failed ordinary definition must not appear in /list; got:\n{}",
        out.stdout
    );
}

// =============================================================================
// §9.13 REPL Integration — macros visible alongside fns
// =============================================================================

// spec: spec/09-macros.md §9.13 — defmacro display includes signature line
#[test]
fn defmacro_display_clause_signature() {
    // Multi-clause defmacro display includes one typed transform signature per
    // clause, so both source arities remain visible.
    let out = repl_prims("(defmacro pick ([x] x) ([x y] x))\n");
    let stdout = &out.stdout;
    assert!(
        stdout.contains(":(Fn [macros/Sexp] macros/Sexp) user/pick ; defmacro")
            && stdout.contains(":(Fn [macros/Sexp macros/Sexp] macros/Sexp) user/pick",),
        "expected both compile-time transform signatures; got: {stdout}"
    );
}

// =============================================================================
// Wave 5.6 carry-forwards from legacy/macros.rs (11 tests)
//
// Per the Wave 5.6 dedupe audit, 11 GAP-COVER tests recovered
// from legacy/macros.rs (1 dropped as
// DUPLICATE-IN-LEGACY: batch_defmacro_quasiquote, canonical = batch_
// defmacro_simple via mode_equiv_macro_user_defined). The §9.2.3
// non-Sexp-macro-body negatives (the FIXME 0137 residual) are authored
// above as macro_body_non_sexp_{int,bool}_rejected_neg.
//
// Mode discipline: REPL canonical for the REPL-flavoured tests; `--run`
// mode-specific for the batch tests. `--link` not used (would intersect
// FIXME 0122 GOT alignment defect for macros).
// =============================================================================

// spec: spec/09-macros.md §9.2 — macro emits `if`, both branches exercised
// (carry: legacy/macros.rs::repl_macro_produces_if)
#[test]
fn repl_macro_produces_if_both_branches() {
    // The macro expands to a primitive `if` form; both branches must be
    // reachable depending on the condition.
    repl_prims(
        "(defmacro my-if [c t e] `(if ~c ~t ~e))\n\
         (my-if true 1 2)\n\
         (my-if false 1 2)\n",
    )
    .assert_stdout_contains_all(&[":primitives/Int 1", ":primitives/Int 2"]);
}

// spec: spec/09-macros.md §9.2 — macro emits `let` binding form
// (carry: legacy/macros.rs::repl_macro_produces_let)
#[test]
fn repl_macro_produces_let_binding_form() {
    repl_prims(
        "(defmacro my-let [n v body] `(let [~n ~v] ~body))\n\
         (my-let x 10 (add-i64 x 5))\n",
    )
    .assert_stdout_contains(":primitives/Int 15");
}

// spec: spec/09-macros.md §9.6 — macro emits `(begin (defn ...) (call))`
// (carry: legacy/macros.rs::repl_macro_begin_splicing)
#[test]
fn repl_macro_begin_splicing_defn_then_call() {
    // The macro produces a begin form containing a (defn ...) followed by
    // a call to the new function. Both the defn and the call must be
    // processed and the call's value must be the final expression value.
    repl_prims(
        "(defmacro define-and-call [name val] \
           `(begin (defn ~name [] ~val) (~name)))\n\
         (define-and-call my-fn 99)\n",
    )
    .assert_stdout_contains(":primitives/Int 99");
}

// spec: spec/09-macros.md §9.6 + repl/spec.md §1.3 — when one macro
// invocation emits several definitions, the REPL confirms every definition in
// emitted order. The unrelated names prevent a `def`/`-def` naming shortcut
// from satisfying the result contract.
#[test]
fn macro_emitted_definition_batch_lists_all_definitions_in_order() {
    let out = repl_prims(
        "(defmacro make-two [left right] \
           `(begin (defn ~left [] 1) (defn ~right [] 2)))\n\
         (make-two alpha omega)\n",
    );
    let alpha = out.stdout.find("user/alpha ; defn");
    let omega = out.stdout.find("user/omega ; defn");
    assert!(
        matches!((alpha, omega), (Some(left), Some(right)) if left < right),
        "the definition result MUST list alpha then omega; got:\n{}",
        out.stdout
    );
}

// spec: spec/09-macros.md §9.6 + spec/08-modules.md §8.2 — expanded
// top-level definitions are spliced and registered in source order.
// defect: class=wrong-reject locus=src/session_v4.rs::macro-expanded-definition-registration found=S115 owner=/dev
#[test]
fn macro_expanded_begin_deftype_then_impl_registers_in_source_order() {
    let out = repl_prims(
        "(deftrait Show (show [self] Int))\n\
         (defmacro define-shown [name ctor]\n\
           `(begin (deftype ~name ~ctor)\n\
                   (impl Show ~name (defn show [_] 41))))\n\
         (define-shown Token MkToken)\n\
         (show MkToken)\n",
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        out.stdout.contains(":primitives/Int 41"),
        "the impl MUST see the deftype immediately preceding it in expanded begin order; got:\n{combined}"
    );
}

// spec: spec/05-definitions.md §5.13.1; spec/09-macros.md §9.6 — expanded cluster forward visibility
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/register.rs::register_cluster found=S127 owner=/dev — provisional (ACT-0985 item 2)
#[test]
fn macro_expanded_begin_impl_before_deftype_dispatches() {
    repl_prims(
        "(deftrait Show (show [self] Int))\n\
         (defmacro reverse-shown [name ctor]\n\
           `(begin (impl Show ~name (defn show [_] 41))\n\
                   (deftype ~name ~ctor)))\n\
         (reverse-shown Token MkToken)\n\
         (show MkToken)\n",
    )
    .assert_stdout_contains(":primitives/Int 41");
}

// spec: spec/09-macros.md §9.6 — macro-expanded and directly written
// top-level sequences use the same registrar and have the same result.
// defect: class=wrong-reject locus=src/session_v4.rs::macro-expanded-definition-registration found=S115 owner=/dev
#[test]
fn expanded_and_literal_begin_registration_are_twins() {
    let expanded = repl_prims(
        "(deftrait Show (show [self] Int))\n\
         (defmacro define-shown []\n\
           `(begin (deftype Token MkToken)\n\
                   (impl Show Token (defn show [_] 41))))\n\
         (define-shown)\n\
         (show MkToken)\n",
    );
    let literal = repl_prims(
        "(deftrait Show (show [self] Int))\n\
         (begin (deftype Token MkToken)\n\
                (impl Show Token (defn show [_] 41)))\n\
         (show MkToken)\n",
    );
    for (label, out) in [("expanded", expanded), ("literal", literal)] {
        assert!(
            out.stdout.contains(":primitives/Int 41"),
            "{label} begin registration MUST dispatch identically; stdout:\n{}\nstderr:\n{}",
            out.stdout,
            out.stderr
        );
    }
}

// spec: spec/09-macros.md §9.6 + spec/07-traits.md §7.1.5 — expanded
// declaration staging is uniform across a required-method trait and a trait
// with a synthesized default sibling; the trait must not select a registrar.
// defect: class=wrong-reject locus=src/session_v4.rs::macro-expanded-definition-registration found=S115 owner=/dev
#[test]
fn expanded_begin_trait_family_registration_is_uniform() {
    let required = repl_prims(
        "(deftrait Required (value [self] Int))\n\
         (defmacro make-required []\n\
           `(begin (deftype R MkR)\n\
                   (impl Required R (defn value [_] 40))))\n\
         (make-required)\n\
         (value MkR)\n",
    );
    let defaulted = repl_prims(
        "(deftrait Defaulted\n\
           (value [self] Int)\n\
           (plus-one [x] (add-i64 (value x) 1)))\n\
         (defmacro make-defaulted []\n\
           `(begin (deftype D MkD)\n\
                   (impl Defaulted D (defn value [_] 40))))\n\
         (make-defaulted)\n\
         (plus-one MkD)\n",
    );
    assert!(
        required.stdout.contains(":primitives/Int 40"),
        "required-method trait expansion MUST register in source order; stdout:\n{}\nstderr:\n{}",
        required.stdout,
        required.stderr
    );
    assert!(
        defaulted.stdout.contains(":primitives/Int 41"),
        "default-sibling trait expansion MUST use the same registrar; stdout:\n{}\nstderr:\n{}",
        defaulted.stdout,
        defaulted.stderr
    );
}

// spec: spec/09-macros.md §9.6 + §9.12.1 — a generated macro checkpoint
// remains available after a later non-macro cluster fails.
// (carry: legacy/macros.rs::repl_defmacro_in_results)
#[test]
fn repl_defmacro_in_results_macro_generates_macro() {
    // The outer macro emits (begin (defmacro ~name [x] x)). After the outer
    // macro is invoked, the inner identity macro must be defined and
    // callable.
    let out = repl_prims(
        "(defmacro make-id-macro [name] `(begin (defmacro ~name [x] x)))\n\
         (make-id-macro gen-id)\n\
         (defn broken-generated [x] (add-i64 x \"nope\"))\n\
         (gen-id 42)\n\
         /list\n",
    );
    assert!(
        out.stdout.contains(":primitives/Int 42") && out.stdout.contains("Error:"),
        "the generated macro must survive the diagnosed later failure; got:\n{}",
        out.stdout
    );
    assert!(
        !out.stdout
            .lines()
            .any(|line| line.trim() == "broken-generated"),
        "the failed ordinary definition must not appear in /list; got:\n{}",
        out.stdout
    );
}

// spec: spec/09-macros.md §9.6 — begin-splicing in batch mode
// (carry: legacy/macros.rs::batch_defmacro_begin_splicing)
//
// `--run` mode-specific (do NOT use `--link` — intersects FIXME 0122).
#[test]
fn batch_defmacro_begin_splicing() {
    Cranelisp::new()
        .run("user.cl")
        .with_prelude(PreludeVariant::None)
        .user(
            "(import [primitives [add-i64 pure]])\n\
             (defmacro define-pair [name a b] \
               `(begin (defn ~name [] (add-i64 ~a ~b))))\n\
             (define-pair add-them 20 22)\n\
             (defn main [] (primitives/pure (add-them)))",
        )
        .output()
        .assert_exit(42);
}

// spec: spec/09-macros.md §9.2 — macro composition (macro2 calls macro1) — batch
// (carry: legacy/macros.rs::batch_macro_uses_earlier_macro)
//
// `--run` mode-specific. Per §9.3.4, macros are module-wide; per §9.3.3,
// expansion re-runs to fixed point so macro2's emitted (inc ...) calls
// expand into add-i64 calls.
#[test]
fn batch_macro_uses_earlier_macro() {
    Cranelisp::new()
        .run("user.cl")
        .with_prelude(PreludeVariant::None)
        .user(
            "(import [primitives [add-i64 pure]])\n\
             (defmacro inc [x] `(add-i64 ~x 1))\n\
             (defmacro inc2 [x] `(inc (inc ~x)))\n\
             (defn main [] (primitives/pure (inc2 40)))",
        )
        .output()
        .assert_exit(42);
}

// spec: spec/09-macros.md §9.2 — macro composition (m2 calls m1) — REPL angle
// (carry: legacy/macros.rs::repl_multiple_macros_sequential)
#[test]
fn repl_multiple_macros_sequential_composition() {
    // Distinct from the batch flavour: REPL processes forms one at a time,
    // and §9.3.3 fixed-point expansion must still resolve m2's nested m1
    // calls when (m2 40) is evaluated.
    repl_prims(
        "(defmacro m1 [x] `(add-i64 ~x 1))\n\
         (defmacro m2 [x] `(m1 (m1 ~x)))\n\
         (m2 40)\n",
    )
    .assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/09-macros.md §9.9.2 — expansion limit exceeded
// (carry: legacy/macros.rs::neg_macro_expansion_depth_limit_exceeded)
//
// Mutually recursive macros — `(ping x)` -> `(pong x)` -> `(ping x)` ad
// infinitum — must hit the implementation's expansion iteration limit
// and produce a compile-time error per §9.9.2 / §12.7.1.
#[test]
fn neg_macro_expansion_depth_limit_exceeded() {
    let out = repl_prims(
        "(defmacro ping [x] `(pong ~x))\n\
         (defmacro pong [x] `(ping ~x))\n\
         (ping 42)\n",
    );
    let combined = format!("{}{}", out.stdout, out.stderr).to_lowercase();
    assert!(
        combined.contains("depth")
            || combined.contains("limit")
            || combined.contains("expansion")
            || combined.contains("diverged"),
        "mutually recursive macros must produce an expansion-limit error \
         mentioning depth/limit/expansion/diverged; got combined output:\n{}",
        format!("{}{}", out.stdout, out.stderr)
    );
}

// spec: spec/09-macros.md §9.2.2–§9.2.3 + §9.4.2 — every clause has the
// canonical Sexp ABI; the selected rest-param clause performs ~@ splicing.
// (carry: legacy/macros.rs::repl_defmacro_rest_splice)
//
// Multi-clause macro with rest param; the [x &rest] clause's `~@rest` splice
// generates a macros/sconcat call in the compiled clause body. High-value
// REGRESSION-GUARD: the original test was authored to cover a specific
// expansion-pipeline bug.
#[test]
fn repl_defmacro_rest_splice() {
    repl_prims(
        "(defmacro my-begin ([] (macros/SexpInt 0)) ([x &rest] `(begin ~x ~@rest)))\n\
         (my-begin 42)\n",
    )
    .assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/09-macros.md §9.12.1 + §9.14 — a failed defmacro publishes no
// partial binding, so the name remains undefined and a clean attempt can publish.
// (carry: legacy/macros.rs::repl_error_recovery_no_partial_macro)
//
// Macro flavour of failed-defn-no-partial-binding.
#[test]
fn repl_error_recovery_no_partial_macro() {
    let out = repl_prims(
        "(defmacro bad-mac [x] (add-i64 1 \"hello\"))\n\
         (bad-mac 1)\n\
         (defmacro bad-mac [x] x)\n\
         (bad-mac 42)\n",
    );
    assert!(
        out.stdout.contains("undefined") && out.stdout.contains("bad-mac"),
        "the failed macro name must remain unavailable before a clean retry; got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":primitives/Int 42"),
        "a clean same-name defmacro must publish after the failed attempt; got:\n{}",
        out.stdout
    );
}

// spec: spec/09-macros.md §9.12.1 — a failed macro redefinition preserves the
// complete prior generation.
#[test]
fn failed_macro_redefinition_preserves_prior_generation() {
    let out = repl_prims(
        "(defmacro stable [x] (macros/SexpInt 7))\n\
         (stable 0)\n\
         (defmacro stable [x] (add-i64 1 \"nope\"))\n\
         (stable 0)\n",
    );
    assert!(
        out.stdout.matches(":primitives/Int 7").count() >= 2,
        "both invocations must use the complete prior macro generation; got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.to_lowercase().contains("error"),
        "the invalid redefinition must be diagnosed; got:\n{}",
        out.stdout
    );
}

// spec: spec/09-macros.md §9.3.4 + §9.12.1 — macro invocation and
// introspection are valid, but a macro parent is not a language value.
#[test]
fn macro_parent_in_value_position_is_rejected_neg() {
    let out = repl_prims(
        "(defmacro keep [x] x)\n\
         (keep 42)\n\
         /info keep\n\
         (defn take [x] x)\n\
         (take keep)\n",
    );
    assert!(
        out.stdout.contains(":primitives/Int 42") && out.stdout.contains("defmacro"),
        "macro invocation and introspection must remain valid controls; got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.to_lowercase().contains("error") && out.stdout.contains("keep"),
        "passing the macro parent as a language value must be rejected; got:\n{}",
        out.stdout
    );
}

// spec: spec/09-macros.md §9.14 — bad macro body doesn't corrupt session
// (carry: legacy/macros.rs::repl_error_recovery_bad_macro)
//
// Distinct from the no-partial-registration test above: this verifies the
// session continues to evaluate primitive expressions after the bad
// defmacro is rejected (an error is emitted, not silent acceptance).
#[test]
fn repl_error_recovery_bad_macro() {
    let out = repl_prims(
        "(defmacro bad [x] (add-i64 1 \"hello\"))\n\
         42\n",
    );
    let combined = format!("{}{}", out.stdout, out.stderr).to_lowercase();
    assert!(
        combined.contains("error") || combined.contains("type"),
        "bad defmacro body must be diagnosed; got:\n{}",
        format!("{}{}", out.stdout, out.stderr)
    );
    assert!(
        out.stdout.contains(":primitives/Int 42"),
        "session must keep evaluating primitive expressions after failed \
         defmacro body; got:\n{}",
        out.stdout
    );
}

// =============================================================================
// Wave 5.6 file 6 e2e.rs chunk-2 GAP-COVER carry-forward.
// =============================================================================

// =============================================================================
// §9.2.5 Macro body capabilities — single-file batch witnesses
// (carry-forward: legacy/v4_pipeline.rs §D — Wave 6 batch 6)
//
// These tests use `--run` mode (mode-specific exception per
// [current mode-canonicalisation guidance](plan/PLAN.md#mode-canonicalisation--repl-is-the-canonical-surface-for-language-conformance)) — the canonical
// observation for §9.2.5 capabilities (macro body calls helper, calls
// another macro, transitive call graph) is the exit-code witness from
// the batch driver. The REPL form is awkward for single-file
// multi-form macro programs because the macro expansion + helper
// dispatch happens at evaluation time per-form.
// =============================================================================

// spec: spec/09-macros.md §9.2.5 — macro body may call a helper fn defined
// before the defmacro form
// (carry: legacy/v4_pipeline.rs::v4_macro_calls_helper_function)
#[test]
fn macro_body_calls_helper_function_in_run_mode() {
    Cranelisp::new()
        .user(
            "(import [primitives [pure]])\n\
             (defn make-seven [] 7)\n\
             (defmacro lucky [] `(make-seven))\n\
             (defn main [] (primitives/pure (lucky)))",
        )
        .run("user.cl")
        .output()
        .assert_exit(7);
}

// spec: spec/09-macros.md §9.3.3 — re-expansion to fixed point: a macro
// body may expand to a call that uses another macro, and the expander
// must reach a fixed point.
// (carry: legacy/v4_pipeline.rs::v4_macro_calls_another_macro)
#[test]
fn macro_calls_another_macro_reaches_fixed_point() {
    Cranelisp::new()
        .user(
            "(import [primitives [pure]])\n\
             (defmacro wrap-add [a b] `(primitives/add-i64 ~a ~b))\n\
             (defmacro add-three [x] `(wrap-add ~x 3))\n\
             (defn main [] (primitives/pure (add-three 39)))",
        )
        .run("user.cl")
        .output()
        .assert_exit(42);
}

// spec: spec/09-macros.md §9.2 + spec/05-definitions.md §5.5 — multiple
// defmacros with interleaved defns; source-order processing makes each
// macro available from the next form onward.
// (carry: legacy/v4_pipeline.rs::v4_macro_multiple_macros_interleaved)
#[test]
fn multiple_macros_interleaved_with_defns_compose() {
    Cranelisp::new()
        .user(
            "(import [primitives [pure]])\n\
             (defn triple [x] (primitives/add-i64 x (primitives/add-i64 x x)))\n\
             (defmacro apply-triple [x] `(triple ~x))\n\
             (defn six [] (apply-triple 2))\n\
             (defmacro make-six [] `(six))\n\
             (defn main [] (primitives/pure (make-six)))",
        )
        .run("user.cl")
        .output()
        .assert_exit(6);
}

// spec: spec/09-macros.md §9.3.4 — defmacro-before-use is NORMATIVE: a macro
// MUST be defined before it is used in source order. A use of a name that
// appears textually BEFORE its `defmacro` is NOT a macro call — it is an
// ordinary reference that passes through to the AST builder and fails name
// resolution there. Macros are NOT hoisted. This INVERTS the retired
// `macro_used_before_defmacro_form_is_hoisted` (carry:
// legacy/v4_pipeline.rs::v4_macro_forward_reference_succeeds), which asserted
// the pre-S76 (wrong) hoisting behavior.
//
// FAILING-NOT-IGNORED: as built, the forward use is (wrongly) treated as a
// macro call against the later `defmacro`, then fails expansion with an
// internal "clause 0 is not in memory (orchestrator-sequencing bug)" message
// and exits 0 — instead of a clean unresolved-reference diagnostic naming
// `nope` with a non-zero exit per §9.3.4. Owning skill: /int + /typecheck
// (macro-availability three-pass; see s76_macro_availability.rs).
#[test]
fn macro_used_before_defmacro_is_unresolved() {
    let out = Cranelisp::new()
        .user(
            "(defn main [] (nope 42))\n\
             (defmacro nope [x] x)",
        )
        .run("user.cl")
        .output();
    assert!(
        out.status.code() != Some(42) && out.status.code() != Some(0),
        "forward macro use MUST NOT be hoisted/expanded; it is a plain \
         unresolved reference per §9.3.4. exit={:?} stdout={} stderr={}",
        out.status.code(),
        out.stdout,
        out.stderr,
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.to_lowercase().contains("nope")
            && (combined.contains("error") || combined.contains("Error")),
        "expected an unresolved-reference diagnostic naming `nope` per §9.3.4; \
         stdout={} stderr={}",
        out.stdout,
        out.stderr,
    );
}

// spec: spec/09-macros.md §9.2.5 — macro body invokes fn b which itself
// calls fn a; transitive call graph must compile before macro runs.
// (carry: legacy/v4_pipeline.rs::v4_macro_complex_call_graph)
#[test]
fn macro_body_drives_three_level_call_graph() {
    Cranelisp::new()
        .user(
            "(import [primitives [pure]])\n\
             (defn a [] 10)\n\
             (defn b [] (primitives/add-i64 (a) 11))\n\
             (defmacro get-b [] `(b))\n\
             (defn main [] (primitives/pure (get-b)))",
        )
        .run("user.cl")
        .output()
        .assert_exit(21);
}

// =============================================================================
// §9.2.5 + §8.12 Cross-module Macro Dependencies
// (carry-forward: legacy/v4_pipeline.rs §H — Wave 6 batch 6)
//
// Sprint 45 worker.rs:762 fix regression-guard cluster. The fix area:
// `compile_dep_symbol_inline` was looking up macro-body-call dependencies
// from the **current module's** symbol table when the dep actually lives
// in **another module's** symbol table. The 6 tests below partition this
// surface (helper, transitive, qualified ref, transitive call graph,
// dep-error, private not accessible).
// =============================================================================

// spec: spec/09-macros.md §9.2.5 + spec/08-modules.md §8.12 — macro in
// module B calls helper from module A.
// (carry: legacy/v4_pipeline.rs::v4_cross_module_macro_calls_helper)
// REGRESSION-GUARD: Sprint 45 worker.rs:762 fix.
#[test]
fn cross_module_macro_calls_helper_in_other_module() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [macmod [wrap-seven]])\n(import [primitives [pure]])\n(defn main [] (primitives/pure (wrap-seven)))",
        )
        .file(
            "macmod.cl",
            "(import [helper [make-seven]])\n\
             (defmacro wrap-seven [] `(make-seven))",
        )
        .file("helper.cl", "(defn make-seven [] 7)")
        .run("main.cl")
        .output()
        .assert_exit(7);
}

// spec: spec/09-macros.md §9.2.5 + spec/08-modules.md §8.10.1 — A→B→C→D
// transitive: macro module imports through a re-export module to reach
// helper in the base module.
// (carry: legacy/v4_pipeline.rs::v4_cross_module_macro_transitive)
// REGRESSION-GUARD.
#[test]
fn cross_module_macro_transitive_via_reexport_chain() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [macmod [get-val]])\n(import [primitives [pure]])\n(defn main [] (primitives/pure (get-val)))",
        )
        .file(
            "macmod.cl",
            "(import [relay [base-val]])\n\
             (defmacro get-val [] `(base-val))",
        )
        .file(
            "relay.cl",
            "(import [base [base-val]])\n\
             (export [base [base-val]])",
        )
        .file("base.cl", "(defn base-val [] 99)")
        .run("main.cl")
        .output()
        .assert_exit(99);
}

// spec: spec/09-macros.md §9.4 + spec/08-modules.md §8.5.1 — macro body
// generates a qualified reference to a function in another module.
// (carry: legacy/v4_pipeline.rs::v4_cross_module_macro_qualified_ref)
#[test]
fn cross_module_macro_emits_qualified_reference() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [macmod [call-util]])\n(import [primitives [pure]])\n(defn main [] (primitives/pure (call-util)))",
        )
        .file(
            "macmod.cl",
            "(import [util [add-ten]])\n\
             (defmacro call-util [] `(util/add-ten 5))",
        )
        .file(
            "util.cl",
            "(defn add-ten [x] (primitives/add-i64 x 10))",
        )
        .run("main.cl")
        .output()
        .assert_exit(15);
}

// spec: spec/09-macros.md §9.2.5 — macro→helper.compute→helper.base
// transitive call graph WITHIN macro execution. All deps must compile
// before the macro can run.
// (carry: legacy/v4_pipeline.rs::v4_cross_module_macro_transitive_call_graph)
// REGRESSION-GUARD.
#[test]
fn cross_module_macro_drives_transitive_call_graph() {
    Cranelisp::new()
        .file(
            "main.cl",
            "(import [macmod [get-result]])\n(import [primitives [pure]])\n(defn main [] (primitives/pure (get-result)))",
        )
        .file(
            "macmod.cl",
            "(import [helpers [compute]])\n\
             (defmacro get-result [] `(compute))",
        )
        .file(
            "helpers.cl",
            "(defn base [] 10)\n\
             (defn compute [] (primitives/add-i64 (base) 11))",
        )
        .run("main.cl")
        .output()
        .assert_exit(21);
}

// spec: spec/09-macros.md §9.9 + design/int/step9-error-cascade.md §4.1 —
// type error in a macro module's dependency cascades up through the
// macro layer.
// (carry: legacy/v4_pipeline.rs::v4_cross_module_macro_dep_type_error)
// REGRESSION-GUARD.
#[test]
fn cross_module_macro_dependency_type_error_cascades_neg() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(import [macmod [get-val]])\n(defn main [] (get-val))",
        )
        .file(
            "macmod.cl",
            "(import [broken [bad-fn]])\n\
             (defmacro get-val [] `(bad-fn))",
        )
        .file("broken.cl", "(defn bad-fn [] (add-i64 1 true))")
        .run("main.cl")
        .output();
    assert!(
        out.status.code() != Some(0),
        "type error in macro dep should fail; got stderr: {}",
        out.stderr
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("error")
            || combined.contains("Error")
            || combined.contains("type")
            || combined.contains("Type"),
        "should report an error for type error in macro dependency; got stderr: {}",
        out.stderr
    );
}

// spec: spec/09-macros.md §9.2.5 + spec/08-modules.md §8.7 — `defn-` in
// module A is NOT importable; a macro in module B trying to use that
// private name MUST fail.
// (carry: legacy/v4_pipeline.rs::v4_cross_module_macro_private_not_accessible)
#[test]
fn cross_module_macro_cannot_use_private_helper_neg() {
    let out = Cranelisp::new()
        .file(
            "main.cl",
            "(import [macmod [call-secret]])\n(defn main [] (call-secret))",
        )
        .file(
            "macmod.cl",
            "(import [secret [hidden]])\n\
             (defmacro call-secret [] `(hidden))",
        )
        .file("secret.cl", "(defn- hidden [] 42)")
        .run("main.cl")
        .output();
    assert!(
        out.status.code() != Some(0),
        "private fn must not be importable; got stderr: {}",
        out.stderr
    );
}

// =============================================================================
// S111 §C — Quasiquote/quote "legal wherever an expression is legal" (0613).
//
// spec/09-macros.md §9.4 (esp. §9.4.4 — the user-settled ruling): quote (`'`),
// quasiquote (`` ` ``), unquote (`~`), unquote-splicing (`~@`) are reader
// sugar that desugars to `macros`-module constructor calls; the result is an
// ordinary `Sexp`-typed expression, legal in ANY position — not just defmacro
// clause bodies.
//
// RESOLVED (0613, fold landed S111): the desugar was folded into
// `build_form`/`build_forms`, with int's macro expander gaining a quote SHIELD in
// the same wave (§C interaction rows). These rows are now REGRESSION GUARDS
// (GREEN) — a quote/quasiquote in a `defn`/`defn-`/top-level position desugars to
// an ordinary `Sexp` rather than dying at `build_form` with "unexpected
// quote/quasiquote form — should have been expanded". The `// defect:` notation is
// retained (greppable class-frequency signal over GREEN repros — see
// tests/AGENTS.md §"Defect-repro notation").
//
// A `Sexp` value renders `:macros/Sexp (Sexp.SexpXxx …)`; datum survival is
// asserted on that render (`Sexp.SexpSym "m"` etc.). `run_prims` gives the
// `--run` face (the desugar is mode-uniform — a frontend desugar).
// =============================================================================

fn run_prims(src: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .run("user.cl")
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .user(src)
        .output()
}

// QQ-1 — quasiquote+unquote in a `defn` body. `~x` splices the Sexp argument
// into an `(if …)` template; the fn returns the constructed Sexp.
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn quasiquote_in_defn_body_desugars() {
    repl_prims(
        "(defn helper [x] `(if ~x 1 0))\n\
         (helper (macros/SexpInt 5))\n",
    )
    .assert_stdout_contains(":macros/Sexp")
    .assert_stdout_contains("Sexp.SexpSym \"if\"")
    .assert_stdout_does_not_contain("should have been expanded");
}

// QQ-2 — quote in a `defn` body. `'(1 2)` is a Sexp literal.
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn quote_in_defn_body_desugars() {
    repl_prims("(defn f [] '(1 2))\n(f)\n")
        .assert_stdout_contains(":macros/Sexp")
        .assert_stdout_contains("Sexp.SexpInt 1")
        .assert_stdout_does_not_contain("should have been expanded");
}

// QQ-3 — unquote-splicing in a `defn-` (private) body, exercised via a public
// caller. `~@xs` splices a `(SList Sexp)` into a `(begin …)` template.
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn unquote_splicing_in_private_defn_body_desugars() {
    repl_prims(
        "(defn- g [xs] `(begin ~@xs))\n\
         (defn call-g [] (g (macros/SCons (macros/SexpInt 7) macros/SNil)))\n\
         (call-g)\n",
    )
    .assert_stdout_contains(":macros/Sexp")
    .assert_stdout_contains("Sexp.SexpSym \"begin\"")
    .assert_stdout_contains("Sexp.SexpInt 7")
    .assert_stdout_does_not_contain("should have been expanded");
}

// QQ-4a — quote at top level (REPL).
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn quote_at_top_level_desugars() {
    repl_prims("'(1 2)\n")
        .assert_stdout_contains(":macros/Sexp")
        .assert_stdout_contains("Sexp.SexpInt 1")
        .assert_stdout_does_not_contain("should have been expanded");
}

// QQ-4b — quasiquote+unquote at top level (REPL).
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn quasiquote_unquote_at_top_level_desugars() {
    repl_prims("`(a ~(macros/SexpInt 7))\n")
        .assert_stdout_contains(":macros/Sexp")
        .assert_stdout_contains("Sexp.SexpSym \"a\"")
        .assert_stdout_contains("Sexp.SexpInt 7")
        .assert_stdout_does_not_contain("should have been expanded");
}

// QQ-4c — unquote-splicing at top level (REPL).
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn unquote_splicing_at_top_level_desugars() {
    repl_prims(
        "`(a ~@(macros/SCons (macros/SexpInt 1) (macros/SCons (macros/SexpInt 2) macros/SNil)))\n",
    )
    .assert_stdout_contains(":macros/Sexp")
    .assert_stdout_contains("Sexp.SexpInt 1")
    .assert_stdout_contains("Sexp.SexpInt 2")
    .assert_stdout_does_not_contain("should have been expanded");
}

// QQ-4 (--run face) — the desugar is mode-uniform; a quote in a `defn` body
// compiles under `--run` too. The desugar folds into `build_form`, so `f`'s body
// is desugared at build regardless of being called and `assert_ok` holds (GREEN
// regression guard since the 0613 fold landed).
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn quote_desugars_in_run_mode() {
    run_prims("(defn f [] '(1 2))\n(defn main [] (primitives/pure 0))\n").assert_ok();
}

// QQ-5 — GREEN control: quasiquote in a defmacro clause body keeps working
// (the fold is a fixpoint; `macro_clause.rs`'s desugar caller becomes
// idempotent). Must-hold across the wave.
// spec: spec/09-macros.md §9.4
#[test]
fn quasiquote_in_defmacro_body_still_expands() {
    repl_prims(
        "(defmacro my-when [c body] `(if ~c ~body 0))\n\
         (my-when true 42)\n",
    )
    .assert_stdout_contains(":primitives/Int 42");
}

// -----------------------------------------------------------------------------
// §C interaction rows (arch §3) — the fold-WITHOUT-shield negatives. Fixture:
// a registered macro `m` whose body `(macros/SexpInt 999)` is a well-typed
// `Sexp` (a valid defmacro per §9.5 — a bare `999` would type-error at the
// `defmacro`), expanding to the literal `999` — observably distinct from the
// preserved 2-element datum `(m x)`. If the fold lands without int's quote
// shield, a macro-call-shaped list inside quoted DATA is expanded before the
// desugar sees it → the quoted literal is silently corrupted to `999`.
// -----------------------------------------------------------------------------

// QQ-I1 — `(m x)` under quote in a defn body: MUST NOT expand. The datum
// survives as the 2-element Sexp list with head symbol `m`; `999` must NOT
// appear. GREEN (fold+shield landed, 0613); if `999` ever appears the fold has
// regressed PAST the shield — the corruption alarm.
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn macro_call_under_quote_in_defn_body_not_expanded() {
    repl_prims(
        "(defmacro m [x] (macros/SexpInt 999))\n\
         (defn f [] '(m x))\n\
         (f)\n",
    )
    .assert_stdout_contains(":macros/Sexp")
    .assert_stdout_contains("Sexp.SexpSym \"m\"")
    .assert_stdout_does_not_contain("999")
    .assert_stdout_does_not_contain("should have been expanded");
}

// QQ-I1b — same, at top level.
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn macro_call_under_quote_at_top_level_not_expanded() {
    repl_prims("(defmacro m [x] (macros/SexpInt 999))\n'(m x)\n")
        .assert_stdout_contains(":macros/Sexp")
        .assert_stdout_contains("Sexp.SexpSym \"m\"")
        .assert_stdout_does_not_contain("999")
        .assert_stdout_does_not_contain("should have been expanded");
}

// QQ-I2 — `(m x)` under quasiquote OUTSIDE any unquote: MUST NOT expand (the
// datum is preserved). Both contexts folded into one fixture (defn body + top
// level share the same shield path).
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn macro_call_under_quasiquote_outside_unquote_not_expanded() {
    repl_prims("(defmacro m [x] (macros/SexpInt 999))\n`(m x)\n")
        .assert_stdout_contains(":macros/Sexp")
        .assert_stdout_contains("Sexp.SexpSym \"m\"")
        .assert_stdout_does_not_contain("999")
        .assert_stdout_does_not_contain("should have been expanded");
}

// QQ-I3 — a macro under unquote MUST expand (ordinary expression position).
// NOTE: unquote requires a `Sexp` result (§9.4.2). The macro body must return
// the constructor-CALL sexp, `(quote (macros/SexpInt 999))`, NOT the raw value
// `(macros/SexpInt 999)`: the raw value expands `~(me 1)` to a bare Int, which
// then type-errors as an unquote result (an Int is not a Sexp). Expanding the
// quoted call form, `~(me 1)` becomes `~(macros/SexpInt 999)`, which evaluates
// to the `Sexp` value `SexpInt 999` and splices in cleanly. Result:
// `SexpList (SCons (SexpSym "a") (SCons (SexpInt 999) SNil))`.
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn macro_call_under_unquote_expands() {
    repl_prims(
        "(defmacro me [x] (quote (macros/SexpInt 999)))\n\
         `(a ~(me 1))\n",
    )
    .assert_stdout_contains(":macros/Sexp")
    .assert_stdout_contains("Sexp.SexpInt 999")
    .assert_stdout_does_not_contain("should have been expanded");
}

// QQ-I4 — a macro under unquote-splicing MUST expand and splice. `~@` requires
// an `(SList Sexp)` result (§9.4.2). The macro body must return the quoted
// `SCons`-producing CALL, `(quote (macros/SCons ...))` — a `Sexp` value (a
// valid defmacro per §9.5) — NOT a body of type `(SList Sexp)` (which
// type-errors at the `defmacro`). Expanding the quoted call, `~@(m2 1)` becomes
// `~@(macros/SCons (SexpInt 7) (SCons (SexpInt 8) SNil))`, which evaluates to an
// `(SList Sexp)` whose two elements (7, 8) are spliced into the list.
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn macro_call_under_unquote_splicing_expands_and_splices() {
    repl_prims(
        "(defmacro m2 [x] (quote (macros/SCons (macros/SexpInt 7) (macros/SCons (macros/SexpInt 8) macros/SNil))))\n\
         `(a ~@(m2 1))\n",
    )
    .assert_stdout_contains(":macros/Sexp")
    .assert_stdout_contains("Sexp.SexpInt 7")
    .assert_stdout_contains("Sexp.SexpInt 8")
    .assert_stdout_does_not_contain("should have been expanded");
}

// QQ-I5 — nested quasiquote depth: a macro-call-shaped list inside a NESTED
// quasiquote must stay shielded (the shield tracks nesting depth). If depth is
// not tracked, `m` expands to 999. GREEN (fold+depth-tracking shield landed,
// 0613); if `999` appears the shield has stopped tracking depth — the alarm.
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn macro_call_inside_nested_quasiquote_not_expanded() {
    repl_prims("(defmacro m [x] (macros/SexpInt 999))\n`(a `(m x))\n")
        .assert_stdout_contains(":macros/Sexp")
        .assert_stdout_does_not_contain("999")
        .assert_stdout_does_not_contain("should have been expanded");
}

// QQ-I6 — macro ARGUMENTS stay raw (the arch ruling: desugar-at-build runs
// AFTER expansion dispatch, so a macro receives the `(quote …)` sexp the user
// wrote). An identity macro returns its arg unchanged; the quoted datum
// round-trips to the Sexp `(1 2)`. GREEN (the quote desugar landed, 0613).
// spec: spec/09-macros.md §9.4
// defect: class=wrong-reject locus=crates/cranelisp-frontend found=S110 owner=/dev
#[test]
fn macro_argument_stays_raw_quote_datum() {
    repl_prims(
        "(defmacro raw [x] x)\n\
         (raw '(1 2))\n",
    )
    .assert_stdout_contains(":macros/Sexp")
    .assert_stdout_contains("Sexp.SexpInt 1")
    .assert_stdout_contains("Sexp.SexpInt 2")
    .assert_stdout_does_not_contain("should have been expanded");
}

// S-5 — nested-quasiquote DEPTH AGREEMENT (int quote-shield ↔ frontend desugar
// fold, /review CS-3 S-5). QQ-I5 pins that a macro call in nested-quoted DATA
// stays shielded; this row pins the other side of the same seam — a macro call
// at the correct COMBINED unquote depth MUST expand, and one unquote short of
// live (belonging to the INNER quasiquote) MUST NOT. The two polarities share
// the SAME registered, well-formed nullary macro `mm` (body `(quote
// (macros/SexpInt 777))` → the constructor-call sexp, so a live `~~(mm)`
// expands to `(macros/SexpInt 777)` which evaluates to a `Sexp`), so the only
// difference between the cells is unquote depth — an unforgiving pin on the
// shield↔frontend depth math (closes the silent-divergence residual).
//   `~~(mm)` : outer ` (d1) inner ` (d2) ~ (d1) ~ (d0=live)  → mm EXPANDS (777)
//   `~(mm)`  : outer ` (d1) inner ` (d2) ~ (d1, inner-qq datum) → mm PRESERVED
// spec: spec/09-macros.md §9.4.2
#[test]
fn nested_quasiquote_depth_agreement_double_unquote_expands_single_does_not() {
    // Double unquote reaches live depth 0 — mm expands, 777 appears, no `mm`.
    repl_prims("(defmacro mm [] (quote (macros/SexpInt 777)))\n`(a `(b ~~(mm)))\n")
        .assert_stdout_contains(":macros/Sexp")
        .assert_stdout_contains("Sexp.SexpInt 777")
        .assert_stdout_does_not_contain("SexpSym \"mm\"")
        .assert_stdout_does_not_contain("should have been expanded");
    // Single unquote belongs to the inner quasiquote — mm stays a datum symbol,
    // 777 never appears.
    repl_prims("(defmacro mm [] (quote (macros/SexpInt 777)))\n`(a `(b ~(mm)))\n")
        .assert_stdout_contains(":macros/Sexp")
        .assert_stdout_contains("Sexp.SexpSym \"mm\"")
        .assert_stdout_does_not_contain("777")
        .assert_stdout_does_not_contain("should have been expanded");
}

// K-9 / ACT-1057; allocation: plan/s123-evidence-delta.md §8.10.
fn unused_macro_run(declaration: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .file(
            "app.cl",
            &format!("{declaration}\n(defn main [] (primitives/pure 0))\n"),
        )
        .run("app.cl")
        .with_prelude(PreludeVariant::None)
        .output()
}

fn assert_unused_macro_rejected(declaration: &str) {
    let out = unused_macro_run(declaration);
    assert!(
        out.status.code().is_some(),
        "compiler aborted: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(
        !out.status.success(),
        "accepted unused non-Sexp macro (exit {}): {}{}",
        out.status,
        out.stdout,
        out.stderr
    );
    assert_macro_return_mismatch(&out);
}

// spec: spec/09-macros.md §9.2.3, §9.9.1 — reject non-Sexp bodies even when unused
// defect: class=wrong-accept locus=crates/cranelisp-frontend/src/defmacro.rs::synthesize_macro_clause_defn found=S123 owner=/dev fixed=S124/4dcf6cca
#[test]
fn macro_nullary_non_sexp_rejected_at_definition_neg() {
    assert_unused_macro_rejected("(defmacro bad [] 3.14)");
}

// spec: spec/09-macros.md §9.2.3, §9.9.1 — reject non-Sexp bodies even when unused
// defect: class=wrong-accept locus=crates/cranelisp-frontend/src/defmacro.rs::synthesize_macro_clause_defn found=S123 owner=/dev fixed=S124/4dcf6cca
#[test]
fn macro_rest_only_non_sexp_rejected_at_definition_neg() {
    assert_unused_macro_rejected("(defmacro bad [& xs] 3.14)");
}

// spec: spec/09-macros.md §9.2.3, §9.9.1 — reject non-Sexp bodies even when unused
// defect: class=wrong-accept locus=crates/cranelisp-frontend/src/defmacro.rs::synthesize_macro_clause_defn found=S123 owner=/dev fixed=S124/4dcf6cca
#[test]
fn macro_multi_clause_nullary_non_sexp_rejected_at_definition_neg() {
    assert_unused_macro_rejected("(defmacro bad ([] 42) ([x] (quote 1)))");
}

// spec: spec/09-macros.md §9.9.1 — locate the mismatch at the defmacro form
// defect: class=wrong-accept locus=crates/cranelisp-frontend/src/defmacro.rs::synthesize_macro_clause_defn found=S123 owner=/dev fixed=S124/4dcf6cca
#[test]
fn macro_return_mismatch_located_at_definition_neg() {
    let out = unused_macro_run("(defmacro bad [x]\n 42)");
    assert!(
        !out.status.success(),
        "non-Sexp macro accepted: {}{}",
        out.stdout,
        out.stderr
    );
    assert_macro_return_mismatch(&out);
    let diagnostic = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diagnostic.contains("app.cl:2:"),
        "mismatch must name the body on line 2: {diagnostic}"
    );
}

// spec: spec/09-macros.md §9.2.3, §9.9.1 — REPL rejects the declaration and remains usable
// defect: class=wrong-accept locus=crates/cranelisp-frontend/src/defmacro.rs::synthesize_macro_clause_defn found=S123 owner=/dev fixed=S124/4dcf6cca
#[test]
fn macro_nullary_non_sexp_repl_rejects_without_publication_neg() {
    let out = Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::None)
        .stdin("(defmacro bad [] 3.14)\n42\n")
        .output();
    assert!(
        out.status.success(),
        "REPL did not survive: {}{}",
        out.stdout,
        out.stderr
    );
    assert_macro_return_mismatch(&out);
    out.assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/09-macros.md §9.2.3 — quoted nullary macro body is a valid Sexp
#[test]
fn macro_nullary_quoted_body_control() {
    Cranelisp::new()
        .file(
            "app.cl",
            "(defmacro good [] (quote 7))\n(defn main [] (primitives/pure (good)))",
        )
        .run("app.cl")
        .with_prelude(PreludeVariant::None)
        .output()
        .assert_exit(7);
}

fn s124_value(cr: helpers::e2e::Cranelisp, program: &str, mode: &str, expected: i32) {
    let cr = cr
        .env("CRANELISP_RC_STATS", "1")
        .env("CRANELISP_RC_DEC_CHECK", "1")
        .linked_environment(&[("CRANELISP_RC_STATS", "1"), ("CRANELISP_RC_DEC_CHECK", "1")]);
    let out = match mode {
        "run" => cr.file("p.cl", program).run("p.cl").output(),
        "link" => cr.file("p.cl", program).link_then_run("p.cl").output(),
        _ => cr
            .file("p.cl", program)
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
        assert_eq!(out.status.code(), Some(expected % 256), "{diag}");
    }
    let stats = if mode == "link" {
        out.linked_stderr.as_deref().expect("linked execution")
    } else {
        &out.stderr
    };
    let line = stats
        .lines()
        .find(|line| line.contains("[RC_STATS]"))
        .expect("armed run must report RC statistics");
    let count = |key: &str| {
        line.split_whitespace()
            .find_map(|field| field.strip_prefix(key).and_then(|n| n.parse::<i64>().ok()))
            .expect("RC counter")
    };
    assert_eq!(count("allocs="), count("deallocs="), "{stats}");
    assert!(
        !diag.contains("undefined function") && !diag.contains("GOT-slot carrier"),
        "{diag}"
    );
}

// spec: spec/09-macros.md §9.11.1
// defect: class=check-domain-overreach locus=crates/cranelisp-intrinsics/src/drop.rs::atomic_dec_rc found=S124 owner=/dev
#[test]
fn s124_1066_scalar_run() {
    s124_value(
        Cranelisp::new(),
        r#"(import [primitives [*]]) (import [macros [*]])
(defn k [s] (match s [(SexpList xs) 5 _ 99]))
(defn main [] (primitives/pure (k (quote-sexp (SexpInt 3)))))"#,
        "run",
        5,
    );
}

// spec: spec/09-macros.md §9.11.1
// defect: class=check-domain-overreach locus=crates/cranelisp-intrinsics/src/drop.rs::atomic_dec_rc found=S124 owner=/dev
#[test]
fn s124_1066_scalar_link() {
    s124_value(
        Cranelisp::new(),
        r#"(import [primitives [*]]) (import [macros [*]])
(defn k [s] (match s [(SexpList xs) 5 _ 99]))
(defn main [] (primitives/pure (k (quote-sexp (SexpInt 3)))))"#,
        "link",
        5,
    );
}

// spec: spec/09-macros.md §9.11.1
// defect: class=check-domain-overreach locus=crates/cranelisp-intrinsics/src/drop.rs::atomic_dec_rc found=S124 owner=/dev
#[test]
fn s124_1066_scalar_repl() {
    s124_value(
        Cranelisp::new(),
        r#"(import [primitives [*]]) (import [macros [*]])
(defn k [s] (match s [(SexpList xs) 5 _ 99]))
(defn main [] (primitives/pure (k (quote-sexp (SexpInt 3)))))"#,
        "repl",
        5,
    );
}

// spec: spec/09-macros.md §9.11.1
#[test]
fn s124_1066_string_control_run() {
    s124_value(
        Cranelisp::new(),
        r#"(import [primitives [*]]) (import [macros [*]])
(defn k [s] (match s [(SexpList xs) 5 _ 99]))
(defn main [] (primitives/pure (k (quote-sexp (SexpStr "abc")))))"#,
        "run",
        5,
    );
}

// spec: spec/09-macros.md §9.11.1
#[test]
fn s124_1066_string_control_link() {
    s124_value(
        Cranelisp::new(),
        r#"(import [primitives [*]]) (import [macros [*]])
(defn k [s] (match s [(SexpList xs) 5 _ 99]))
(defn main [] (primitives/pure (k (quote-sexp (SexpStr "abc")))))"#,
        "link",
        5,
    );
}

// spec: spec/09-macros.md §9.11.1
#[test]
fn s124_1066_string_control_repl() {
    s124_value(
        Cranelisp::new(),
        r#"(import [primitives [*]]) (import [macros [*]])
(defn k [s] (match s [(SexpList xs) 5 _ 99]))
(defn main [] (primitives/pure (k (quote-sexp (SexpStr "abc")))))"#,
        "repl",
        5,
    );
}

// spec: spec/09-macros.md §9.11.1
#[test]
fn s124_1066_value_control_run() {
    s124_value(
        Cranelisp::new(),
        r#"(import [primitives [*]]) (import [macros [*]])
(defn k [s] (match s [(SexpList xs) 5 _ 99]))
(defn main [] (primitives/pure (k (let [q quote-sexp] (q (SexpInt 3))))))"#,
        "run",
        5,
    );
}

// spec: spec/09-macros.md §9.11.1
#[test]
fn s124_1066_value_control_link() {
    s124_value(
        Cranelisp::new(),
        r#"(import [primitives [*]]) (import [macros [*]])
(defn k [s] (match s [(SexpList xs) 5 _ 99]))
(defn main [] (primitives/pure (k (let [q quote-sexp] (q (SexpInt 3))))))"#,
        "link",
        5,
    );
}

// spec: spec/09-macros.md §9.11.1
#[test]
fn s124_1066_value_control_repl() {
    s124_value(
        Cranelisp::new(),
        r#"(import [primitives [*]]) (import [macros [*]])
(defn k [s] (match s [(SexpList xs) 5 _ 99]))
(defn main [] (primitives/pure (k (let [q quote-sexp] (q (SexpInt 3))))))"#,
        "repl",
        5,
    );
}

// spec: spec/09-macros.md §9.2.2
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/defmacro.rs found=S124 owner=/dev fixed=S124/4dcf6cca
#[test]
fn s124_r1_trailing() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m [] (quote 7) (quote 9))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    assert!(
        !out.status.success(),
        "malformed macro accepted: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(out.stderr.contains("p.cl:1:"), "{}", out.stderr);
}

// spec: spec/09-macros.md §9.2.2
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/defmacro.rs found=S124 owner=/dev fixed=S124/4dcf6cca
#[test]
fn s124_r1_rest_tail() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m [&r x] (quote 1))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    assert!(
        !out.status.success(),
        "malformed macro accepted: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(out.stderr.contains("p.cl:1:"), "{}", out.stderr);
}

// spec: spec/09-macros.md §9.2.2
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/defmacro.rs found=S124 owner=/dev fixed=S124/4dcf6cca
#[test]
fn s124_r1_spaced_rest() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m [& r x] (quote 1))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    assert!(
        !out.status.success(),
        "malformed macro accepted: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(out.stderr.contains("p.cl:1:"), "{}", out.stderr);
}

// spec: spec/09-macros.md §9.2.2
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/defmacro.rs found=S124 owner=/dev fixed=S124/4dcf6cca
#[test]
fn s124_r1_two_rest() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m [&r &s] (quote 1))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    assert!(
        !out.status.success(),
        "malformed macro accepted: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(out.stderr.contains("p.cl:1:"), "{}", out.stderr);
}

// spec: spec/09-macros.md §9.2.2
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/defmacro.rs found=S124 owner=/dev fixed=S124/4dcf6cca
#[test]
fn s124_r1_nested_tail() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m [[&r x]] (quote 1))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    assert!(
        !out.status.success(),
        "malformed macro accepted: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(out.stderr.contains("p.cl:1:"), "{}", out.stderr);
}

// spec: spec/09-macros.md §9.2.2
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/defmacro.rs found=S124 owner=/dev fixed=S124/4dcf6cca
#[test]
fn s124_r1_nested_two() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m [[&r &s]] (quote 1))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    assert!(
        !out.status.success(),
        "malformed macro accepted: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(out.stderr.contains("p.cl:1:"), "{}", out.stderr);
}

// spec: spec/09-macros.md §9.2.2
#[test]
fn s124_r1_clause_control() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m ([] (quote 1) 2))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    assert!(
        !out.status.success(),
        "malformed macro accepted: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(out.stderr.contains("p.cl:1:"), "{}", out.stderr);
}

// spec: spec/09-macros.md §9.2.2
#[test]
fn s124_r1_missing_name_control() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m [x &] (quote 1))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    assert!(
        !out.status.success(),
        "malformed macro accepted: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(out.stderr.contains("p.cl:1:"), "{}", out.stderr);
}

// spec: spec/09-macros.md §9.2.2
#[test]
fn s124_r1_rest_destructure_control() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m [& [a b]] (quote 7))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    assert!(
        !out.status.success(),
        "malformed macro accepted: {}{}",
        out.stdout,
        out.stderr
    );
    assert!(out.stderr.contains("p.cl:1:"), "{}", out.stderr);
}

// spec: spec/09-macros.md §9.2.2
#[test]
fn s124_r1_destructure_control() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m [[a b] & r] (quote 7))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    out.assert_exit(0);
}

// spec: spec/09-macros.md §9.2.2
#[test]
fn s124_r1_rest_control() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m [x &r] (quote 1))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    out.assert_exit(0);
}

// spec: spec/09-macros.md §9.2.2
#[test]
fn s124_r1_nested_control() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m [[x &r]] (quote 1))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    out.assert_exit(0);
}

// spec: spec/09-macros.md §9.2.2
#[test]
fn s124_r1_zero_control() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m [] (quote 1))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    out.assert_exit(0);
}

// spec: spec/09-macros.md §9.9.1
// defect: class=wrong-accept locus=crates/cranelisp-frontend/src/defmacro.rs::synthesize_macro_clause_defn found=S124 owner=/dev fixed=S124/4dcf6cca
#[test]
fn s124_q3_clauses() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro m
 ([] (quote 7))
 ([x]
 42)
 ([x y] (quote 9)))
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    assert!(!out.status.success(), "{}{}", out.stdout, out.stderr);
    assert!(out.stderr.contains("p.cl:4:"), "{}", out.stderr);
}

// spec: spec/09-macros.md §9.9.1
// defect: class=wrong-accept locus=crates/cranelisp-frontend/src/defmacro.rs::synthesize_macro_clause_defn found=S124 owner=/dev fixed=S124/4dcf6cca
#[test]
fn s124_q3_shorthand() {
    let out = Cranelisp::new()
        .file(
            "p.cl",
            r#"(defmacro n [x]
 42)
(defn main [] (primitives/pure 0))"#,
        )
        .run("p.cl")
        .output();
    assert!(!out.status.success(), "{}{}", out.stdout, out.stderr);
    assert!(out.stderr.contains("p.cl:2:"), "{}", out.stderr);
}

// spec: spec/03-types.md §3.2.1 — REPRO-1063 sconcat
// defect: class=carrier-loss locus=crates/cranelisp-backend::fn_as_value found=S124 owner=/dev fixed=S124/777412a7
#[test]
fn s124_1063_sconcat_value() {
    Cranelisp::new()
        .stdin("(import [macros [*]])\n(let [c sconcat] (c SNil SNil))\n")
        .output()
        .assert_ok()
        .assert_stdout_contains("SList.SNil")
        .assert_stdout_does_not_contain("GOT-slot carrier");
}

// spec: spec/03-types.md §3.2.1 — REPRO-1063 sconcat
#[test]
fn s124_1063_sconcat_direct_control() {
    Cranelisp::new()
        .stdin("(import [macros [*]])\n(sconcat SNil SNil)\n")
        .output()
        .assert_ok()
        .assert_stdout_contains("SList.SNil")
        .assert_stdout_does_not_contain("GOT-slot carrier");
}

// spec: spec/03-types.md §3.2.1 — REPRO-1063 sconcat
#[test]
fn s124_1063_sconcat_partial_control() {
    Cranelisp::new()
        .stdin("(import [macros [*]])\n(let [c (sconcat SNil)] (c SNil))\n")
        .output()
        .assert_ok()
        .assert_stdout_contains("SList.SNil")
        .assert_stdout_does_not_contain("GOT-slot carrier");
}

// spec: spec/09-macros.md §9.11.1 — REPRO-1066 scalar variants
// defect: class=check-domain-overreach locus=crates/cranelisp-intrinsics/src/drop.rs::atomic_dec_rc found=S124 owner=/dev
#[test]
fn s124_1066_large_int_repl() {
    let out = Cranelisp::new()
        .stdin(
            r#"(import [primitives [*]]) (import [macros [*]])
(quote-sexp (SexpInt 3000))
"#,
        )
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains("Sexp.SexpList"),
        "{}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/09-macros.md §9.11.1 — REPRO-1066 scalar variants
// defect: class=check-domain-overreach locus=crates/cranelisp-intrinsics/src/drop.rs::atomic_dec_rc found=S124 owner=/dev
#[test]
fn s124_1066_bool_repl() {
    let out = Cranelisp::new()
        .stdin(
            r#"(import [primitives [*]]) (import [macros [*]])
(quote-sexp (SexpBool true))
"#,
        )
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains("Sexp.SexpList"),
        "{}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/09-macros.md §9.11.1 — REPRO-1066 scalar variants
// defect: class=check-domain-overreach locus=crates/cranelisp-intrinsics/src/drop.rs::atomic_dec_rc found=S124 owner=/dev
#[test]
fn s124_1066_float_repl() {
    let out = Cranelisp::new()
        .stdin(
            r#"(import [primitives [*]]) (import [macros [*]])
(quote-sexp (SexpFloat 1.5))
"#,
        )
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains("Sexp.SexpList"),
        "{}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/09-macros.md §9.11.1 — REPRO-1066 scalar variants
// defect: class=check-domain-overreach locus=crates/cranelisp-intrinsics/src/drop.rs::atomic_dec_rc found=S124 owner=/dev
#[test]
fn s124_1066_let_repl() {
    let out = Cranelisp::new()
        .stdin(
            r#"(import [primitives [*]]) (import [macros [*]])
(let [s (SexpInt 3)] (quote-sexp s))
"#,
        )
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains("Sexp.SexpList"),
        "{}{}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/09-macros.md §9.11.1 — REPRO-1066 scalar variants
#[test]
fn s124_1066_sym_control_repl() {
    let out = Cranelisp::new()
        .stdin(
            r#"(import [primitives [*]]) (import [macros [*]])
(quote-sexp (SexpSym "a"))
"#,
        )
        .output()
        .assert_ok();
    assert!(
        out.stdout.contains("Sexp.SexpList"),
        "{}{}",
        out.stdout,
        out.stderr
    );
}

fn s124_macro_sibling(mode: &str, outer: &str, control: &str) {
    let library = r#"(import [primitives [Int add-i64]])
(import [macros [SexpList SexpSym SCons SNil]])
(defmacro inner [x] `(add-i64 ~x 1))
(defmacro outerq [x] `(inner ~x))
(defmacro outer [x] (SexpList (SCons (SexpSym "inner") (SCons x SNil))))
"#;
    let names = if control == "glob" { "*" } else { outer };
    let call = if control == "qualified" {
        "d/inner"
    } else {
        outer
    };
    let import = format!("(import [d [{names}]])");
    let cr = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .lib_dir("lib")
        .file("lib/d.cl", library);
    match mode {
        "repl" => {
            cr.stdin(&format!("{import}\n({call} 2)\n"))
                .output()
                .assert_ok()
                .assert_stdout_contains(":primitives/Int 3");
        }
        "run" | "link" => {
            let cr = cr.file(
                "app.cl",
                &format!("{import}\n(defn main [] (primitives/pure ({call} 2)))\n"),
            );
            let out = if mode == "run" {
                cr.run("app.cl").output()
            } else {
                cr.link_then_run("app.cl").output()
            };
            out.assert_exit(3);
        }
        _ => unreachable!(),
    }
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING subject
// defect: class=wrong-scope-lookup locus=src/process_form/macro_resolution.rs found=S124 owner=/dev
#[test]
fn s124_macro_sibling_outerq_subject_repl() {
    s124_macro_sibling("repl", "outerq", "subject");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING subject
// defect: class=wrong-scope-lookup locus=src/process_form/macro_resolution.rs found=S124 owner=/dev
#[test]
fn s124_macro_sibling_outerq_subject_run() {
    s124_macro_sibling("run", "outerq", "subject");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING subject
// defect: class=wrong-scope-lookup locus=src/process_form/macro_resolution.rs found=S124 owner=/dev
#[test]
fn s124_macro_sibling_outerq_subject_link() {
    s124_macro_sibling("link", "outerq", "subject");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING glob
#[test]
fn s124_macro_sibling_outerq_glob_repl() {
    s124_macro_sibling("repl", "outerq", "glob");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING glob
#[test]
fn s124_macro_sibling_outerq_glob_run() {
    s124_macro_sibling("run", "outerq", "glob");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING glob
#[test]
fn s124_macro_sibling_outerq_glob_link() {
    s124_macro_sibling("link", "outerq", "glob");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING qualified
#[test]
fn s124_macro_sibling_outerq_qualified_repl() {
    s124_macro_sibling("repl", "outerq", "qualified");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING qualified
#[test]
fn s124_macro_sibling_outerq_qualified_run() {
    s124_macro_sibling("run", "outerq", "qualified");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING qualified
#[test]
fn s124_macro_sibling_outerq_qualified_link() {
    s124_macro_sibling("link", "outerq", "qualified");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING subject
// defect: class=wrong-scope-lookup locus=src/process_form/macro_resolution.rs found=S124 owner=/dev
#[test]
fn s124_macro_sibling_outer_subject_repl() {
    s124_macro_sibling("repl", "outer", "subject");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING subject
// defect: class=wrong-scope-lookup locus=src/process_form/macro_resolution.rs found=S124 owner=/dev
#[test]
fn s124_macro_sibling_outer_subject_run() {
    s124_macro_sibling("run", "outer", "subject");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING subject
// defect: class=wrong-scope-lookup locus=src/process_form/macro_resolution.rs found=S124 owner=/dev
#[test]
fn s124_macro_sibling_outer_subject_link() {
    s124_macro_sibling("link", "outer", "subject");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING glob
#[test]
fn s124_macro_sibling_outer_glob_repl() {
    s124_macro_sibling("repl", "outer", "glob");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING glob
#[test]
fn s124_macro_sibling_outer_glob_run() {
    s124_macro_sibling("run", "outer", "glob");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING glob
#[test]
fn s124_macro_sibling_outer_glob_link() {
    s124_macro_sibling("link", "outer", "glob");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING qualified
#[test]
fn s124_macro_sibling_outer_qualified_repl() {
    s124_macro_sibling("repl", "outer", "qualified");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING qualified
#[test]
fn s124_macro_sibling_outer_qualified_run() {
    s124_macro_sibling("run", "outer", "qualified");
}

// spec: spec/09-macros.md §9.3.4 — T-MACRO-SIBLING qualified
#[test]
fn s124_macro_sibling_outer_qualified_link() {
    s124_macro_sibling("link", "outer", "qualified");
}

const S124_SCONCAT_MAIN: &str = "(defn slen [xs] (match xs [macros/SNil 0 (macros/SCons x tail) (primitives/add-i64 1 (slen tail))]))\n(defn main [] (primitives/pure (slen (macros/sconcat (macros/SCons (macros/SexpInt 1) macros/SNil) (macros/SCons (macros/SexpInt 2) macros/SNil)))))\n";

// spec: spec/09-macros.md §9.7.3 — T-SCONCAT-PUBLIC no prelude or import, run
#[test]
fn s124_sconcat_public_no_import_run() {
    Cranelisp::new()
        .file("main.cl", S124_SCONCAT_MAIN)
        .run("main.cl")
        .output()
        .assert_exit(2);
}

// spec: spec/09-macros.md §9.7.3 — T-SCONCAT-PUBLIC no prelude or import, linked
#[test]
fn s124_sconcat_public_no_import_link() {
    Cranelisp::new()
        .file("main.cl", S124_SCONCAT_MAIN)
        .link_then_run("main.cl")
        .output()
        .assert_exit(2);
}

// spec: spec/09-macros.md §9.7.3 — T-SCONCAT-PUBLIC public scheme
#[test]
fn s124_sconcat_public_info() {
    Cranelisp::new().stdin("/info macros/sconcat\n").output().assert_ok()
        .assert_stdout_contains("(Fn [(macros/SList macros/Sexp) (macros/SList macros/Sexp)] (macros/SList macros/Sexp))");
}

// spec: spec/09-macros.md §9.3.4
#[test]
fn s125_q4_macro_private_outside_run() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            r#"(defmacro- helper [x] `(primitives/add-i64 ~x 1))
(defmacro outer [x] `(m/helper ~x))
"#,
        )
        .file(
            "m/child.cl",
            "(import [super [outer]]) (defn value [] (outer 41))",
        );
    let cr = cr.user(r#"(import [m [outer]]) (defn main [] (primitives/pure (outer 41)))"#);
    let out = cr.run("user.cl").output();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("private") && diag.contains("helper"),
        "private expansion reference refused: {diag}"
    );
}

// spec: spec/09-macros.md §9.3.4
#[test]
fn s125_q4_macro_private_submodule_run() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            r#"(mod child)
(defmacro- helper [x] `(primitives/add-i64 ~x 1))
(defmacro outer [x] `(m/helper ~x))
"#,
        )
        .file(
            "m/child.cl",
            "(import [super [outer]]) (defn value [] (outer 41))",
        );
    let cr = cr.user(r#"(import [m.child [value]]) (defn main [] (primitives/pure (value)))"#);
    let out = cr.run("user.cl").output();
    out.assert_exit(42);
}

// spec: spec/09-macros.md §9.3.4
#[test]
fn s125_q4_macro_public_run() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            r#"(defmacro helper [x] `(primitives/add-i64 ~x 1))
(defmacro outer [x] `(m/helper ~x))
"#,
        )
        .file(
            "m/child.cl",
            "(import [super [outer]]) (defn value [] (outer 41))",
        );
    let cr = cr.user(r#"(import [m [outer]]) (defn main [] (primitives/pure (outer 41)))"#);
    let out = cr.run("user.cl").output();
    out.assert_exit(42);
}

// spec: spec/09-macros.md §9.3.4
#[test]
fn s125_q4_function_private_outside_run() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            r#"(defn- helper [x] (primitives/add-i64 x 1))
(defmacro outer [x] `(m/helper ~x))
"#,
        )
        .file(
            "m/child.cl",
            "(import [super [outer]]) (defn value [] (outer 41))",
        );
    let cr = cr.user(r#"(import [m [outer]]) (defn main [] (primitives/pure (outer 41)))"#);
    let out = cr.run("user.cl").output();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("private") && diag.contains("helper"),
        "private expansion reference refused: {diag}"
    );
}

// spec: spec/09-macros.md §9.3.4
#[test]
fn s125_q4_function_private_submodule_run() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            r#"(mod child)
(defn- helper [x] (primitives/add-i64 x 1))
(defmacro outer [x] `(m/helper ~x))
"#,
        )
        .file(
            "m/child.cl",
            "(import [super [outer]]) (defn value [] (outer 41))",
        );
    let cr = cr.user(r#"(import [m.child [value]]) (defn main [] (primitives/pure (value)))"#);
    let out = cr.run("user.cl").output();
    out.assert_exit(42);
}

// spec: spec/09-macros.md §9.3.4
#[test]
fn s125_q4_function_public_run() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            r#"(defn helper [x] (primitives/add-i64 x 1))
(defmacro outer [x] `(m/helper ~x))
"#,
        )
        .file(
            "m/child.cl",
            "(import [super [outer]]) (defn value [] (outer 41))",
        );
    let cr = cr.user(r#"(import [m [outer]]) (defn main [] (primitives/pure (outer 41)))"#);
    let out = cr.run("user.cl").output();
    out.assert_exit(42);
}

// spec: spec/09-macros.md §9.3.4
#[test]
fn s125_q4_macro_private_outside_repl() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            r#"(defmacro- helper [x] `(primitives/add-i64 ~x 1))
(defmacro outer [x] `(m/helper ~x))
"#,
        )
        .file(
            "m/child.cl",
            "(import [super [outer]]) (defn value [] (outer 41))",
        );
    let cr = cr.user(r#"(import [m [outer]]) (defn main [] (primitives/pure (outer 41)))"#);
    let out = cr.stdin("(main)\n").output();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("private") && diag.contains("helper"),
        "private expansion reference refused: {diag}"
    );
}

// spec: spec/09-macros.md §9.3.4
#[test]
fn s125_q4_macro_private_submodule_repl() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            r#"(mod child)
(defmacro- helper [x] `(primitives/add-i64 ~x 1))
(defmacro outer [x] `(m/helper ~x))
"#,
        )
        .file(
            "m/child.cl",
            "(import [super [outer]]) (defn value [] (outer 41))",
        );
    let cr = cr.user(r#"(import [m.child [value]]) (defn main [] (primitives/pure (value)))"#);
    let out = cr.stdin("(main)\n").output();
    out.assert_ok().assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/09-macros.md §9.3.4
#[test]
fn s125_q4_macro_public_repl() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            r#"(defmacro helper [x] `(primitives/add-i64 ~x 1))
(defmacro outer [x] `(m/helper ~x))
"#,
        )
        .file(
            "m/child.cl",
            "(import [super [outer]]) (defn value [] (outer 41))",
        );
    let cr = cr.user(r#"(import [m [outer]]) (defn main [] (primitives/pure (outer 41)))"#);
    let out = cr.stdin("(main)\n").output();
    out.assert_ok().assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/09-macros.md §9.3.4
#[test]
fn s125_q4_function_private_outside_repl() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            r#"(defn- helper [x] (primitives/add-i64 x 1))
(defmacro outer [x] `(m/helper ~x))
"#,
        )
        .file(
            "m/child.cl",
            "(import [super [outer]]) (defn value [] (outer 41))",
        );
    let cr = cr.user(r#"(import [m [outer]]) (defn main [] (primitives/pure (outer 41)))"#);
    let out = cr.stdin("(main)\n").output();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("private") && diag.contains("helper"),
        "private expansion reference refused: {diag}"
    );
}

// spec: spec/09-macros.md §9.3.4
#[test]
fn s125_q4_function_private_submodule_repl() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            r#"(mod child)
(defn- helper [x] (primitives/add-i64 x 1))
(defmacro outer [x] `(m/helper ~x))
"#,
        )
        .file(
            "m/child.cl",
            "(import [super [outer]]) (defn value [] (outer 41))",
        );
    let cr = cr.user(r#"(import [m.child [value]]) (defn main [] (primitives/pure (value)))"#);
    let out = cr.stdin("(main)\n").output();
    out.assert_ok().assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/09-macros.md §9.3.4
#[test]
fn s125_q4_function_public_repl() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            r#"(defn helper [x] (primitives/add-i64 x 1))
(defmacro outer [x] `(m/helper ~x))
"#,
        )
        .file(
            "m/child.cl",
            "(import [super [outer]]) (defn value [] (outer 41))",
        );
    let cr = cr.user(r#"(import [m [outer]]) (defn main [] (primitives/pure (outer 41)))"#);
    let out = cr.stdin("(main)\n").output();
    out.assert_ok().assert_stdout_contains(":primitives/Int 42");
}

// spec: repl/spec.md §5.5, §16.6
#[test]
fn s125_1036_cold_written_location() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            "(defmacro make [] `(defn bad [] (primitives/discover-tests [])))

(make)
",
        )
        .file(
            "p.cl",
            "(import [m [bad]])
(defn main [] (primitives/pure 0))
",
        );
    let out = cr.run("p.cl").output();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert_eq!(
        out.status.code(),
        Some(1),
        "invalid runtime discover-tests refused: {diag}"
    );
    assert!(
        diag.contains("m.cl:3:"),
        "refusal uses written expansion origin: {diag}"
    );
    for offset in regex::Regex::new(r"at (\d+)\.\.(\d+)")
        .unwrap()
        .captures_iter(&diag)
    {
        assert!(
            offset[1].parse::<usize>().unwrap() < 1_000_000
                && offset[2].parse::<usize>().unwrap() < 1_000_000,
            "no synthetic offset: {diag}"
        );
    }
}

// spec: repl/spec.md §5.5, §16.6
// Written origins now travel through SymbolTable::written_origin.
// defect: class=error-swallow locus=crates/cranelisp-backend/src/cache/serialize.rs found=S125 owner=/dev fixed=S126/d9f9515a
#[test]
fn s125_1036_cached_written_location() {
    let cr = Cranelisp::new()
        .file(
            "m.cl",
            "(defmacro make [] `(defn bad [] (primitives/discover-tests [])))

(make)
",
        )
        .file(
            "p.cl",
            "(import [m [bad]])
(defn main [] (primitives/pure 0))
",
        );
    let first = cr
        .stdin(
            "(import [m [bad]])
",
        )
        .output()
        .assert_ok();
    assert!(
        first.tmp_exists(".cranelisp-cache/m.o"),
        "macro module cached: {}{}",
        first.stdout,
        first.stderr
    );
    let cr = first.run_again().env("CRANELISP_MODULE_TRACE", "1");
    let out = cr.run("p.cl").output();
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("module-trace: cache hit (.meta valid) for m"),
        "restore precondition: {diag}"
    );
    assert_eq!(
        out.status.code(),
        Some(1),
        "invalid runtime discover-tests refused: {diag}"
    );
    assert!(
        diag.contains("m.cl:3:"),
        "refusal uses written expansion origin: {diag}"
    );
    for offset in regex::Regex::new(r"at (\d+)\.\.(\d+)")
        .unwrap()
        .captures_iter(&diag)
    {
        assert!(
            offset[1].parse::<usize>().unwrap() < 1_000_000
                && offset[2].parse::<usize>().unwrap() < 1_000_000,
            "no synthetic offset: {diag}"
        );
    }
}

// spec: repl/spec.md §5.5; design/int/int.md §7.6.5 — regenerated and restored diagnostics locate the triggering written form
// defect: class=partial-record-update locus=src/session_v4/lifecycle.rs::write_backing_file found=S126 owner=/dev fixed=S126/fe06faba
#[test]
fn s126_meta_span_after_repl_backing_file_rewrite() {
    let original =
        "(defmacro make [] `(defn bad [] (primitives/discover-tests [])))\n\n\n\n\n\n\n\n(make)\n";
    let first = Cranelisp::new()
        .file("m.cl", original)
        .file(
            "p.cl",
            "(import [m [bad]])\n(defn main [] (primitives/pure 0))\n",
        )
        .stdin("(import [m [bad]])\n/mod m\n(defn extra [] 1)\n/quit\n")
        .output()
        .assert_ok();
    let rewritten = first.read_tmp("m.cl");
    assert_ne!(rewritten, original, "REPL definition must rewrite m.cl");
    assert!(
        first.tmp_exists(".cranelisp-cache/m.o"),
        "rewritten module must be cached: {}{}",
        first.stdout,
        first.stderr
    );
    let start = rewritten.find("(make)").expect("macro call retained");
    let line = rewritten[..start].bytes().filter(|&b| b == b'\n').count() + 1;
    let column = rewritten[..start]
        .rfind('\n')
        .map_or(start + 1, |newline| start - newline);
    let location = format!("m.cl:{line}:{column}: error:");
    let span = format!("at {start}..{}:", start + "(make)".len());

    let hot = first
        .run_again()
        .env("CRANELISP_MODULE_TRACE", "1")
        .run("p.cl")
        .output()
        .assert_exit(1);
    let hot_diag = format!("{}{}", hot.stdout, hot.stderr);
    assert!(
        hot_diag.contains("references `discover-tests`"),
        "{hot_diag}"
    );
    assert!(
        hot_diag.contains(&location) && hot_diag.contains(&span),
        "R-META-SPAN: cached refusal must locate the rewritten call at {location} {span}\n{hot_diag}"
    );
    assert!(
        !hot_diag.contains("module-trace: cache hit (.meta valid) for m"),
        "regenerated module must not restore m: {hot_diag}"
    );

    let settled = hot
        .run_again()
        .repl()
        .stdin("(import [m [bad]])\n/quit\n")
        .output()
        .assert_ok();
    let warm = settled
        .run_again()
        .env("CRANELISP_MODULE_TRACE", "1")
        .run("p.cl")
        .output()
        .assert_exit(1);
    let warm_diag = format!("{}{}", warm.stdout, warm.stderr);
    assert_eq!(warm.read_tmp("m.cl"), rewritten);
    assert!(
        warm_diag.contains("module-trace: cache hit (.meta valid) for m"),
        "unchanged warm run must restore m: {warm_diag}"
    );
    assert!(
        warm_diag.contains("references `discover-tests`"),
        "{warm_diag}"
    );
    assert!(
        warm_diag.contains(&location) && warm_diag.contains(&span),
        "warm restore must locate {location} {span}\n{warm_diag}"
    );

    // Only this case owns this regenerable cache; keep the rewritten source identical.
    std::fs::remove_dir_all(warm.tmpdir.join(".cranelisp-cache")).unwrap();
    let cold = warm
        .run_again()
        .env("CRANELISP_MODULE_TRACE", "1")
        .run("p.cl")
        .output()
        .assert_exit(1);
    let cold_diag = format!("{}{}", cold.stdout, cold.stderr);
    assert_eq!(cold.read_tmp("m.cl"), rewritten);
    assert!(
        !cold_diag.contains("module-trace: cache hit (.meta valid) for m"),
        "cold control must compile m: {cold_diag}"
    );
    assert!(
        cold_diag.contains("references `discover-tests`"),
        "{cold_diag}"
    );
    assert!(
        cold_diag.contains(&location) && cold_diag.contains(&span),
        "cold control must locate {location} {span}\n{cold_diag}"
    );
}

// spec: spec/09-macros.md §9.3.4
// defect: class=wrong-scope-lookup locus=src/process_form/macro_resolution.rs found=S125 owner=/dev
#[test]
fn s125_1100_expand_parity_preserves_user_argument() {
    let out = Cranelisp::new()
        .file(
            "d.cl",
            "(defmacro inner [x] `(primitives/add-i64 ~x 1))
(defmacro outer [x] `(inner ~x))
",
        )
        .stdin(
            "(import [d [outer]])
(defn local [] 41)
/expand (outer (local))
(outer (local))
",
        )
        .output()
        .assert_ok();
    let expansion = out.stdout.split("; user> ").nth(3).unwrap_or(&out.stdout);
    assert!(
        expansion.contains("local") && !expansion.contains("d/local"),
        "user argument stays bare: {}",
        out.stdout
    );
    out.assert_stdout_contains(":primitives/Int 42")
        .assert_stdout_does_not_contain("undefined");
}

// spec: spec/09-macros.md §9.3.4
// defect: class=wrong-scope-lookup locus=src/process_form/macro_resolution.rs found=S125 owner=/dev
#[test]
fn s125_1100_selective_derive_stdlib_conformance() {
    Cranelisp::new()
        .use_workspace_stdlib_for_stdlib_conformance_only()
        .stdin(
            "(import [derive [derive]])
(import [compare.eq [Eq =]])
(derive [Eq] (deftype Colour Red Blue))
(= Red Red)
",
        )
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Bool true")
        .assert_stdout_does_not_contain("undefined");
}

// spec: spec/09-macros.md §9.12.1 — T-0863: a shrinking checkpoint retires surplus clauses.
#[test]
fn shrinking_macro_redefinition_retires_surplus_clauses_neg() {
    let out = repl_prims(
        "(defmacro m ([x] (macros/SexpInt 11)) ([x y] (macros/SexpInt 22)))\n\
         (defmacro m [x] (macros/SexpInt 33))\n\
         (m 0)\n\
         (m 0 0)\n",
    )
    .assert_ok();
    let turns: Vec<_> = out.stdout.split("user>").collect();
    let call = turns.get(3).copied().unwrap_or("");
    let refused = turns.get(4).copied().unwrap_or("");
    assert!(
        call.contains(":primitives/Int 33"),
        "new clause must be active: {}",
        out.stdout
    );
    assert!(
        refused.contains("no matching clause")
            && refused.contains("clauses accept 1 argument(s)")
            && !refused.contains(":primitives/Int 22"),
        "surplus clause must be retired, leaving arity 1: {}",
        out.stdout
    );
}

// spec: spec/09-macros.md §9.12.1 — T-0863: a failed multi-clause checkpoint changes no prior clause.
#[test]
fn failed_multi_clause_macro_redefinition_keeps_every_prior_clause_neg() {
    let out = repl_prims(
        "(defmacro k ([x] (macros/SexpInt 11)) ([x y] (macros/SexpInt 22)))\n\
         (defmacro k ([x] (macros/SexpInt 33)) ([x y] (add-i64 1 \"nope\")) ([x y z] (macros/SexpInt 44)))\n\
         (k 0)\n\
         (k 0 0)\n\
         (k 0 0 0)\n",
    ).assert_ok();
    let turns: Vec<_> = out.stdout.split("user>").collect();
    let failed = turns.get(2).copied().unwrap_or("");
    let one = turns.get(3).copied().unwrap_or("");
    let two = turns.get(4).copied().unwrap_or("");
    let three = turns.get(5).copied().unwrap_or("");
    assert!(
        failed.to_lowercase().contains("error"),
        "candidate must fail its checkpoint: {}",
        out.stdout
    );
    assert!(
        one.contains(":primitives/Int 11") && !one.contains(":primitives/Int 33"),
        "first old clause must remain: {}",
        out.stdout
    );
    assert!(
        two.contains(":primitives/Int 22"),
        "second old clause must remain: {}",
        out.stdout
    );
    assert!(
        three.contains("no matching clause")
            && three.contains("1 or 2")
            && !three.contains(":primitives/Int 44"),
        "failed third clause must never publish: {}",
        out.stdout
    );
}

// spec: spec/09-macros.md §9.6; spec/08-modules.md §8.7.3 — T-0863: emitted definitions retain visibility.
#[test]
fn macro_emitted_private_definition_not_importable_neg() {
    let library = r#"(defmacro emit []
  `(begin (defn pub-a [] 1) (defn- priv-b [] 42) (defn pub-c [] (primitives/add-i64 (pub-a) (priv-b)))))
(emit)
"#;
    let make = || {
        Cranelisp::new()
            .with_prelude(PreludeVariant::PrimitivesOnly)
            .file("lib.cl", library)
    };
    make()
        .user("(import [lib [pub-c]]) (defn main [] (primitives/pure (pub-c)))")
        .run("user.cl")
        .output()
        .assert_exit(43);
    let refused = make()
        .user("(import [lib [priv-b]]) (defn main [] (primitives/pure (priv-b)))")
        .run("user.cl")
        .output();
    assert!(
        matches!(refused.status.code(), Some(c) if c != 0),
        "private import must fail without a signal: {:?}",
        refused.status
    );
    assert!(
        refused.stderr.contains("'priv-b' is not public in 'lib'"),
        "private emitted name must be refused: {}{}",
        refused.stdout,
        refused.stderr
    );
}

fn arg_scope_case(
    expression: &str,
    caller_imports_primitive: bool,
    run: bool,
) -> helpers::e2e::CrOutput {
    let caller_import = if caller_imports_primitive {
        "(import [primitives [add-i64]])\n"
    } else {
        ""
    };
    let cr = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("d.cl", "(import [primitives [add-i64]])\n(defmacro pass [x] x)\n(defmacro inc [x] `(add-i64 ~x 1))\n");
    if run {
        cr.user(&format!("(import [d [pass inc]])\n{caller_import}(defn main [] (primitives/pure {expression}))\n"))
            .run("user.cl").output()
    } else {
        cr.stdin(&format!(
            "(import [d [pass inc]])\n{caller_import}{expression}\n"
        ))
        .output()
    }
}

fn assert_arg_scope_refused(out: &helpers::e2e::CrOutput, expression: &str, run: bool) {
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        diag.contains("undefined variable: add-i64")
            && !out.stdout.contains(":primitives/Int 3")
            && out.status.code() == Some(if run { 1 } else { 0 }),
        "§8.6.1: an unimported caller argument must be refused, never evaluated as 3; status {:?}\n{diag}",
        out.status
    );
    if run {
        assert!(
            diag.contains("user.cl:2:") && !diag.contains("d.cl:"),
            "refusal must locate the caller's form: {diag}"
        );
    } else {
        let spans = regex::Regex::new(r"at (\d+)\.\.(\d+)").unwrap();
        let span = spans
            .captures(&diag)
            .unwrap_or_else(|| panic!("refusal must have a caller span: {diag}"));
        let start: usize = span[1].parse().unwrap();
        let end: usize = span[2].parse().unwrap();
        assert!(
            start < end && end <= expression.len(),
            "refusal span must lie in the caller's form: {diag}"
        );
    }
}

fn assert_arg_scope_three(out: helpers::e2e::CrOutput, run: bool) {
    let out = if run {
        out.assert_exit(3)
    } else {
        out.assert_ok().assert_stdout_contains(":primitives/Int 3")
    };
    let diag = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !diag.to_lowercase().contains("error:"),
        "valid expansion must evaluate without refusals: {diag}"
    );
}

// spec: spec/08-modules.md §8.6.1 — T-ARG-SCOPE
// defect: class=wrong-scope-lookup locus=src/process_form/macro_resolution.rs found=S125 owner=/dev
#[test]
fn s125_arg_scope_unimported_argument_refused_repl() {
    let expression = "(pass (add-i64 1 2))";
    let out = arg_scope_case(expression, false, false);
    assert_arg_scope_refused(&out, expression, false);
}

// spec: spec/08-modules.md §8.6.1 — T-ARG-SCOPE bare-call control
#[test]
fn s125_arg_scope_bare_call_refused_control_repl() {
    let expression = "(add-i64 1 2)";
    let out = arg_scope_case(expression, false, false);
    assert_arg_scope_refused(&out, expression, false);
}

// spec: spec/08-modules.md §8.6.1 — T-ARG-SCOPE caller-import control
#[test]
fn s125_arg_scope_caller_import_control_repl() {
    assert_arg_scope_three(arg_scope_case("(pass (add-i64 1 2))", true, false), false);
}

// spec: spec/09-macros.md §9.3.4 — T-ARG-SCOPE template-reference control
#[test]
fn s125_arg_scope_template_dependency_control_repl() {
    assert_arg_scope_three(arg_scope_case("(inc 2)", false, false), false);
}

// spec: spec/08-modules.md §8.6.1 — T-ARG-SCOPE
// defect: class=wrong-scope-lookup locus=src/process_form/macro_resolution.rs found=S125 owner=/dev
#[test]
fn s125_arg_scope_unimported_argument_refused_run() {
    let expression = "(pass (add-i64 1 2))";
    let out = arg_scope_case(expression, false, true);
    assert_arg_scope_refused(&out, expression, true);
}

// spec: spec/08-modules.md §8.6.1 — T-ARG-SCOPE bare-call control
#[test]
fn s125_arg_scope_bare_call_refused_control_run() {
    let expression = "(add-i64 1 2)";
    let out = arg_scope_case(expression, false, true);
    assert_arg_scope_refused(&out, expression, true);
}

// spec: spec/08-modules.md §8.6.1 — T-ARG-SCOPE caller-import control
#[test]
fn s125_arg_scope_caller_import_control_run() {
    assert_arg_scope_three(arg_scope_case("(pass (add-i64 1 2))", true, true), true);
}

// spec: spec/09-macros.md §9.3.4 — T-ARG-SCOPE template-reference control
#[test]
fn s125_arg_scope_template_dependency_control_run() {
    assert_arg_scope_three(arg_scope_case("(inc 2)", false, true), true);
}

fn s127_macro_diagnostic(source: &str, line: usize, expansion: bool) {
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("a.cl", source)
        .run("a.cl")
        .output();
    let t = format!("{}{}", out.stdout, out.stderr);
    assert_eq!(out.status.code(), Some(1), "{t}");
    assert!(
        t.contains(&format!("a.cl:{line}:")),
        "written form location: {t}"
    );
    if expansion {
        assert!(t.contains("in expansion of"), "expansion frame: {t}");
    }
}

// spec: spec/09-macros.md §9.3 — generated clause error is located at its macro call.
// defect: class=unanchored-expansion-diagnostic locus=src/process_form/macro_clause.rs found=S127 owner=/dev
#[test]
fn s127_generated_defmacro_clause_error_names_the_call() {
    s127_macro_diagnostic(
        "(defmacro bad [] `(defmacro k [] (let [x] x)))\n\n(bad)\n(defn main [] (primitives/pure 0))\n",
        3,
        true,
    );
}

// spec: spec/09-macros.md §9.3 — directly written malformed clause has its source location.
#[test]
fn s127_generated_defmacro_direct_clause_control() {
    s127_macro_diagnostic("(defmacro k [] (let [x] x))\n", 1, false);
}

// spec: spec/09-macros.md §9.3 — ordinary expanded form is re-anchored.
#[test]
fn s127_generated_defmacro_ordinary_expansion_control() {
    s127_macro_diagnostic(
        "(defmacro bad [] `(let [x] x))\n\n(bad)\n(defn main [] (primitives/pure 0))\n",
        3,
        true,
    );
}
