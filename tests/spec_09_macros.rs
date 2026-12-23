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

#[path = "helpers/s130.rs"]
mod s130_clause_evidence;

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
        .stdin("(import [m [bad]])\n/mod m\n(defmacro make [] (let [padding 12345] `(defn bad [] (primitives/discover-tests []))))\n(defn extra [] 1)\n/quit\n")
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
    assert_ne!(
        start,
        original.find("(make)").unwrap(),
        "re-entering the longer earlier macro must move the call"
    );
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

fn s130_macro_fixture(module: &str) -> Cranelisp {
    Cranelisp::new()
        .env("CRANELISP_NO_LENIENT", "1")
        .file(
            "h.cl",
            r#"(defn seven [] 7)
(defn word [] "template")
(deftype T [:primitives/Int v])
(defn get [:T t] (T.v t))
(deftrait Tr (tr [x] primitives/Int))
(deftrait Tr2 (tr2 [x] primitives/Int))
(defn pick [:primitives/Int x] 7)
(defmacro inner [] (macros/SexpInt 7))
"#,
        )
        .file(
            "o.cl",
            r#"(defn seven [] 3)
(defn pick [:primitives/String x] 3)
(defmacro inner [] (macros/SexpInt 3))
"#,
        )
        .file("m.cl", module)
}
fn s130_macro_case(
    module: &str,
    caller: &str,
    expression: &str,
    mode: &str,
) -> helpers::e2e::CrOutput {
    let cr = s130_macro_fixture(module);
    if mode == "repl" {
        cr.stdin(&format!("{caller}\n{expression}\n/quit\n"))
            .output()
    } else {
        let cr = cr.user(&format!(
            "{caller}\n(defn main [] (primitives/pure {expression}))\n"
        ));
        if mode == "link" {
            cr.link_then_run("user.cl").output()
        } else {
            cr.run("user.cl").output()
        }
    }
}

// spec: spec/09-macros.md §9.8, §9.3.4
// defect: class=wrong-scope-lookup locus=src/ found=S130 owner=/dev
#[test]
fn s130_template_bare_name_binds_in_the_defining_module() {
    let mut errors = Vec::new();
    for mode in ["run", "link", "repl"] {
        let o = s130_macro_case(
            r#"(import [h [seven]])
(defmacro mk [] `(seven))"#,
            r#"(import [m [mk]])
(defn seven [] 5)"#,
            "(mk)",
            mode,
        );
        s130_record(
            &mut errors,
            "bare template reference",
            s130_value(&o, mode, 7),
            &o,
        );
    }
    for mode in ["run", "link", "repl"] {
        let o = s130_macro_case(
            r#"(import [h [seven]])
(defmacro mk [] `(seven))"#,
            r#"(import [m [mk]])
(import [o [seven]])"#,
            "(mk)",
            mode,
        );
        s130_record(
            &mut errors,
            "bare template reference",
            s130_value(&o, mode, 7),
            &o,
        );
    }
    for mode in ["run", "link", "repl"] {
        let o = s130_macro_case(
            r#"(import [h [seven]])
(defmacro mk [] `(seven))"#,
            r#"(import [m [mk]])
(defn rival [] 5)"#,
            "(mk)",
            mode,
        );
        s130_record(
            &mut errors,
            "bare template reference",
            s130_value(&o, mode, 7),
            &o,
        );
    }
    for mode in ["run", "link", "repl"] {
        let o = s130_macro_case(
            "(import [h [inner]])\n(defmacro mk [] `(inner))",
            "(import [m [mk]])\n(defmacro inner [] (macros/SexpInt 5))",
            "(mk)",
            mode,
        );
        s130_record(
            &mut errors,
            "template macro head",
            s130_value(&o, mode, 7),
            &o,
        );
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/09-macros.md §9.8; spec/08-modules.md §8.3.8, §8.6.6
// defect: class=wrong-scope-lookup locus=src/ found=S130 owner=/dev
#[test]
fn s130_template_path_reads_the_defining_modules_aliases_and_parent() {
    let mut errors = Vec::new();
    for (module, caller) in [
        ("(defmacro mk [] `(h/seven))", "(import [(o h) []])"),
        ("(import [(h z) []])\n(defmacro mk [] `(z/seven))", ""),
        (
            "(import [(h z) []])\n(defmacro mk [] `(z/seven))",
            "(import [(o z) []])",
        ),
        ("(defmacro mk [] `(h/seven))", "(import [(o renamed) []])"),
    ] {
        for mode in ["run", "link", "repl"] {
            let o = s130_macro_case(
                module,
                &format!("(import [m [mk]])\n{caller}"),
                "(mk)",
                mode,
            );
            s130_record(&mut errors, "defining alias", s130_value(&o, mode, 7), &o);
        }
    }
    for argument in [false, true] {
        for mode in ["run", "link", "repl"] {
            let template = if argument {
                "(defmacro mk [x] x)"
            } else {
                "(defmacro mk [] `(super/f))"
            };
            let expression = if argument { "(mk (super/f))" } else { "(mk)" };
            let cr = Cranelisp::new()
                .env("CRANELISP_NO_LENIENT", "1")
                .file("x.cl", "(mod y)\n(defn f [] 7)\n")
                .file("x/y.cl", template)
                .file("u.cl", "(mod v)\n(defn f [] 3)\n")
                .file(
                    "u/v.cl",
                    &format!("(import [x.y [mk]])\n(defn value [] {expression})\n"),
                );
            let o = if mode == "repl" {
                cr.stdin("(u.v/value)\n/quit\n").output()
            } else {
                let cr = cr.user("(defn main [] (primitives/pure (u.v/value)))\n");
                if mode == "run" {
                    cr.run("user.cl").output()
                } else {
                    cr.link_then_run("user.cl").output()
                }
            };
            s130_record(
                &mut errors,
                "parent context",
                s130_value(&o, mode, if argument { 3 } else { 7 }),
                &o,
            );
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/09-macros.md §9.8, §9.4.2
// defect: class=wrong-scope-lookup locus=src/ found=S130 owner=/dev
#[test]
fn s130_template_type_names_read_the_defining_module() {
    let mut errors = Vec::new();
    for rival in [false, true] {
        for (template, caller, expression) in [
            (
                "(defmacro mk [name] `(defn ~name [:T t] (get t)))",
                "(mk read)",
                "(read (h/T 7))",
            ),
            (
                "(defmacro mk [name] `(deftype ~name [:T t]))",
                "(mk Box)",
                "(h/get (Box.t (Box (h/T 7))))",
            ),
            (
                "(defmacro mk [name] `(defn ~name [:Tr :Tr2 t] (tr t)))",
                "(mk read)\n(impl h/Tr h/T (defn tr [x] 7))\n(impl h/Tr2 h/T (defn tr2 [x] 7))",
                "(read (h/T 7))",
            ),
            (
                "(defmacro mk [] `(impl Tr T (defn tr [x] 7)))",
                "(mk)",
                "(h/tr (h/T 7))",
            ),
        ] {
            for mode in ["run", "link", "repl"] {
                let own = if rival {
                    "(deftype T [:primitives/String v])\n(deftrait Tr (tr [x] primitives/Int))\n(deftrait Tr2 (tr2 [x] primitives/Int))"
                } else {
                    ""
                };
                let o = s130_macro_case(
                    &format!("(import [h [T Tr Tr2 tr get]])\n{template}"),
                    &format!("(import [m [mk]])\n{own}\n{caller}"),
                    expression,
                    mode,
                );
                s130_record(&mut errors, template, s130_value(&o, mode, 7), &o);
            }
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/09-macros.md §9.8, §9.3.4
// defect: class=wrong-scope-lookup locus=src/ found=S130 owner=/dev
#[test]
fn s130_template_name_with_two_candidates_is_selected_by_type() {
    let mut errors = Vec::new();
    for (expr, value) in [("(mk 1)", 7), ("(mk \"s\")", 3), ("(mk true)", -1)] {
        for mode in ["run", "repl"] {
            let o = s130_macro_case(
                "(import [h [pick]])\n(import [o [pick]])\n(defmacro mk [x] `(pick ~x))",
                "(import [m [mk]])",
                expr,
                mode,
            );
            s130_record(
                &mut errors,
                expr,
                if value < 0 {
                    s130_refusal(&o, &["error"])
                } else {
                    s130_value(&o, mode, value)
                },
                &o,
            );
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/09-macros.md §9.8, §9.3.4
// defect: class=wrong-scope-lookup locus=src/ found=S130 owner=/dev
#[test]
fn s130_template_name_absent_from_its_module_is_refused_neg() {
    let mut errors = Vec::new();
    for mode in ["run", "repl"] {
        let o = s130_macro_case(
            "(defmacro mk [] `(seven))",
            "(import [m [mk]])\n(defn seven [] 5)",
            "(mk)",
            mode,
        );
        s130_record(
            &mut errors,
            "absent value",
            s130_refusal(&o, &["seven"]) && !o.stdout.contains(":primitives/Int 5"),
            &o,
        );
        let o = s130_macro_case(
            "(defmacro mk [] '(defn read [:T t] 7))",
            "(import [m [mk]])\n(deftype T [:primitives/Int v])\n(mk)",
            "(read (T 1))",
            mode,
        );
        s130_record(
            &mut errors,
            "absent type",
            s130_refusal(&o, &["T"]) && !o.stdout.contains(":primitives/Int 7"),
            &o,
        );
        let o = s130_macro_case(
            "(import [h [seven]])\n(defmacro mk [] `(seven))",
            "(import [m [mk]])\n(defn rival [] 5)",
            "(mk)",
            mode,
        );
        s130_record(&mut errors, "present control", s130_value(&o, mode, 7), &o);
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/09-macros.md §9.8, §9.3.6
#[test]
fn s130_argument_and_introduced_binding_keep_the_callers_context() {
    let mut errors = Vec::new();
    for (module, caller, expr, n) in [
        (
            "(defmacro pass [x] x)",
            "(import [m [pass]])\n(defn seven [] 5)",
            "(pass (seven))",
            5,
        ),
        (
            "(defmacro pass [x] x)",
            "(import [m [pass]])\n(import [(o a) []])",
            "(pass (a/seven))",
            3,
        ),
        (
            "(defmacro bind [x body] `(let [doubled ~x] ~body))",
            "(import [m [bind]])",
            "(bind 2 doubled)",
            2,
        ),
        (
            "(defmacro bind [body] `(let [doubled 2] ~body))",
            "(import [m [bind]])",
            "(bind (let [doubled 5] doubled))",
            5,
        ),
        (
            "(import [h [seven]])\n(defmacro mk [] `(n/wrap (seven)))",
            "(import [m [mk]])\n(import [o [seven]])",
            "(mk)",
            7,
        ),
    ] {
        for mode in ["run", "link", "repl"] {
            let cr = s130_macro_fixture(module).file("n.cl", "(defmacro wrap [x] x)\n");
            let o = if mode == "repl" {
                cr.stdin(&format!("{caller}\n{expr}\n/quit\n")).output()
            } else {
                let cr = cr.user(&format!(
                    "{caller}\n(defn main [] (primitives/pure {expr}))\n"
                ));
                if mode == "run" {
                    cr.run("user.cl").output()
                } else {
                    cr.link_then_run("user.cl").output()
                }
            };
            s130_record(&mut errors, expr, s130_value(&o, mode, n), &o);
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/09-macros.md §9.8, §9.3.6
#[test]
fn s130_reference_to_a_declaration_a_later_inner_macro_makes() {
    let mut errors = Vec::new();
    for shape in ["inner", "yield", "direct"] {
        let template = match shape {
            "inner" => {
                "(defmacro defb [] '(defn b [] 7))\n(defmacro mk [] '(begin (defn a [] (b)) (defb)))"
            }
            "yield" => "(defmacro mk [] '(begin (defn a [] (b)) (q/defb)))",
            _ => "(defmacro mk [] '(begin (defn a [] (b)) (defn b [] 7)))",
        };
        for mode in ["run", "repl", "begin"] {
            let cr =
                s130_macro_fixture(template).file("q.cl", "(defmacro defb [] '(defn b [] 7))\n");
            let o = if mode == "run" {
                cr.user("(import [m [mk]])\n(mk)\n(defn main [] (primitives/pure (a)))\n")
                    .run("user.cl")
                    .output()
            } else {
                cr.stdin(if mode == "begin" {
                    "(import [m [mk]])\n(begin (mk) (defn c [] (a)))\n(c)\n/quit\n"
                } else {
                    "(import [m [mk]])\n(mk)\n(a)\n/quit\n"
                })
                .output()
            };
            s130_record(
                &mut errors,
                &format!("{shape}: {mode}"),
                s130_value(&o, if mode == "run" { "run" } else { "repl" }, 7),
                &o,
            );
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/02-grammar.md §2.1; spec/08-modules.md §8.12.1; spec/05-definitions.md §5.13.2
// defect: class=wrong-reject locus=src/process_form/form_walk.rs found=S130 owner=/dev
#[test]
fn s130_macro_emitted_module_phase_declaration_is_refused_neg() {
    let mut errors = Vec::new();
    for (head, declaration) in [
        ("import", "(import [h [seven]])"),
        ("export", "(export [h [seven]])"),
        ("mod", "(mod child)"),
        ("mod-", "(mod- child)"),
        ("platform", "(platform stdio)"),
    ] {
        for begin in [false, true] {
            for inner in [false, true] {
                // §2.9 forbids `(defn import …)`, so a caller or defining-module
                // function with that name cannot bypass the refusal. Exercise a
                // foreign macro's emitted declaration without defining the head.
                for foreign in [false, true] {
                    for mode in ["run", "repl"] {
                        let emitted = if begin {
                            format!("(begin (defn emitted [] 7) {declaration})")
                        } else {
                            declaration.to_string()
                        };
                        let macros = if inner {
                            format!("(defmacro inn [] '{emitted})\n(defmacro mm [] '(inn))")
                        } else {
                            format!("(defmacro mm [] '{emitted})")
                        };
                        let forms = if foreign {
                            "(import [m [mm]])\n(mm)".to_string()
                        } else {
                            format!("{macros}\n(mm)")
                        };
                        let cr = Cranelisp::new()
                            .with_prelude(PreludeVariant::None)
                            .env("CRANELISP_NO_LENIENT", "1")
                            .file("m.cl", &macros);
                        let o = if mode == "repl" {
                            cr.stdin(&format!("{forms}\n(emitted)\n/quit\n")).output()
                        } else {
                            cr.user(&format!("{forms}\n(defn main [] (primitives/pure 0))\n"))
                                .run("user.cl")
                                .output()
                        };
                        let t = format!("{}{}", o.stdout, o.stderr);
                        let located = if mode == "run" {
                            t.contains("user.cl:")
                        } else {
                            t.contains("in expansion of") || t.contains("-->")
                        };
                        let diagnostic = t
                            .lines()
                            .find(|l| l.to_lowercase().contains("error"))
                            .unwrap_or("");
                        s130_record(
                            &mut errors,
                            &format!(
                                "{head}, begin={begin}, inner={inner}, foreign={foreign}, {mode}"
                            ),
                            s130_refusal(&o, &[head, "mm"])
                                && diagnostic.to_lowercase().contains("macro")
                                && diagnostic.contains("module")
                                && located
                                && !o.stdout.contains("user/emitted ; defn")
                                && !o.stdout.contains(":primitives/Int 7")
                                && (mode != "repl" || (t.contains("undefined variable: emitted"))),
                            &o,
                        );
                    }
                }
            }
        }
    }
    for mode in ["run", "repl"] {
        let o = s130_capture(
            "(defmacro f [x] (macros/SexpInt 7))\n(defmacro mm [] '(f import))",
            "(mm)",
            mode,
        );
        s130_record(
            &mut errors,
            "symbol argument named import",
            s130_value(&o, mode, 7),
            &o,
        );
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/09-macros.md §9.8, §9.4.2
#[test]
fn s130_inner_macro_returning_quoted_binder_keeps_outer_binding() {
    let mut errors = Vec::new();
    for mode in ["run", "repl"] {
        for inner in [false, true] {
            let template = if inner { "(unwrap (quote x))" } else { "x" };
            let module = format!(
                "(defmacro unwrap [q] (match q [(macros/SexpList l) (match l [(macros/SCons hd tl) (match tl [(macros/SCons inner rest) inner _ q]) _ q]) _ q]))\n\
                 (defmacro mk [] '(let [x 7] {template}))\n"
            );
            let out = s130_macro_case(&module, "(import [m [mk]])", "(let [x 3] (mk))", mode);
            s130_record(
                &mut errors,
                &format!("{mode}, inner={inner}"),
                s130_value(&out, mode, 7),
                &out,
            );
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/09-macros.md §9.8; spec/07-traits.md §7.1.5
#[test]
fn s130_template_trait_default_body_uses_its_own_parameter() {
    let mut errors = Vec::new();
    for mode in ["run", "repl"] {
        for rival in [false, true] {
            let caller = format!(
                "(import [m [mk]])\n{}\n(mk)\n(impl Identity primitives/Int)\n",
                if rival { "(defn x [] 3)" } else { "" }
            );
            let out = s130_macro_case(
                "(defmacro mk [] `(deftrait Identity (identity [x] :self x)))",
                &caller,
                "(identity 7)",
                mode,
            );
            s130_record(
                &mut errors,
                &format!("{mode}, rival={rival}"),
                s130_value(&out, mode, 7),
                &out,
            );
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/05-definitions.md §5.13.2; spec/09-macros.md §9.12.1
#[test]
fn s130_failed_held_member_withdraws_macro_across_dependency_yield_neg() {
    let mut errors = Vec::new();
    for mode in ["run", "repl"] {
        for fail in [false, true] {
            let first = if fail {
                "(primitives/add-i64 true 1)"
            } else {
                "1"
            };
            let cr = Cranelisp::new()
                .with_prelude(PreludeVariant::None)
                .env("CRANELISP_NO_LENIENT", "1")
                .file("q.cl", "(defmacro later [] '(defn after [] 1))\n")
                .file(
                    "m.cl",
                    &format!("(defmacro mk [] '(begin (defn before [] {first}) (defmacro kept [] '5) (q/later)))\n"),
                );
            let out = if mode == "run" {
                cr.user("(import [m [mk]])\n(mk)\n(defn main [] (primitives/pure (kept)))\n")
                    .run("user.cl")
                    .output()
            } else {
                cr.stdin("(import [m [mk]])\n(mk)\n(kept)\n/quit\n")
                    .output()
            };
            let ok = if !fail {
                s130_value(&out, mode, 5)
            } else {
                let text = format!("{}{}", out.stdout, out.stderr);
                text.contains("type error")
                    && text.contains("Bool")
                    && !text.contains("codegen")
                    && if mode == "repl" {
                        text.contains("undefined variable: kept")
                            && !out.stdout.contains(":primitives/Int 5")
                    } else {
                        out.status.code() == Some(1)
                    }
            };
            s130_record(&mut errors, &format!("{mode}, fail={fail}"), ok, &out);
        }
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

fn s130_xn3_answer(
    ev: &mut s130_clause_evidence::Evidence,
    label: &str,
    forms: &str,
    expression: &str,
    expected: i32,
) {
    for mode in ["run", "link", "repl"] {
        let out = s130_capture(forms, expression, mode);
        let first_ok = s130_value(&out, mode, expected);
        ev.leg(&format!("XN3 {label} {mode}"), first_ok, &out);
        if !first_ok {
            eprintln!("NOT RUN XN3 {label} {mode} cached restart: cold leg failed");
            continue;
        }
        let cr = out.run_again().expects_exit_without_reading_stdin();
        let out = match mode {
            "run" => cr.run("user.cl").output(),
            "link" => cr.link_then_run("user.cl").output(),
            _ => cr.stdin(&format!("{expression}\n/quit\n")).output(),
        };
        ev.leg(
            &format!("XN3 {label} {mode} cached restart"),
            s130_value(&out, mode, expected),
            &out,
        );
    }
}

// spec: spec/09-macros.md §9.2, §9.8.2 — legal parameters must remain distinct from the clause's generated locals.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-frontend/src/defmacro.rs found=S130 owner=/dev
#[test]
fn s130_xn3_tail_parameter_in_each_fixed_place() {
    let mut ev = s130_clause_evidence::Evidence::default();
    // CL1–CL3 own the place matrix and cached restarts; this is the
    // end-to-end fixed-parameter role, once in each mode.
    for mode in ["run", "link", "repl"] {
        let out = s130_capture(
            "(defmacro m [clause0-tail-1 y] clause0-tail-1)",
            "(m 7 3)",
            mode,
        );
        ev.leg(
            &format!("XN3 fixed parameter {mode}"),
            s130_value(&out, mode, 7),
            &out,
        );
    }
    ev.finish();
}

// spec: spec/09-macros.md §9.2, §9.8.2 — bracket and rest binders retain the program's own values (CL1–CL4 shapes).
// defect: class=wrong-scope-lookup locus=crates/cranelisp-frontend/src/defmacro.rs found=S130 owner=/dev
#[test]
fn s130_xn3_pattern_and_rest_names_keep_their_values() {
    let mut ev = s130_clause_evidence::Evidence::default();
    // CL1–CL3 own the places and cached restarts. Keep one leg per
    // binding role through each public execution mode here.
    for (role, forms, call) in [
        (
            "before-pattern",
            "(defmacro m [clause0-bracket-1 [a b]] clause0-bracket-1)",
            "(m 7 [1 2])",
        ),
        (
            "pattern",
            "(defmacro m [x [clause0-inner-tail-1 b]] clause0-inner-tail-1)",
            "(m 11 [7 3])",
        ),
        (
            "rest",
            "(defmacro m [x & clause0-args] (macros/SexpList clause0-args))",
            "(m 9 primitives/add-i64 3 4)",
        ),
        (
            "pattern-rest",
            "(defmacro m [[a & clause0-bracket-1-items] y] (macros/SexpList clause0-bracket-1-items))",
            "(m [9 primitives/add-i64 3 4] 11)",
        ),
        (
            "before-rest",
            "(defmacro m [__t0__ & q] __t0__)",
            "(m 7 3 4)",
        ),
    ] {
        for mode in ["run", "link", "repl"] {
            let out = s130_capture(forms, call, mode);
            ev.leg(
                &format!("XN3 {role} {mode}"),
                s130_value(&out, mode, 7),
                &out,
            );
        }
    }
    ev.finish();
}

// spec: spec/09-macros.md §9.2, §9.8.2 — ordinary-name twins, a zero-argument clause, and __args__ remain valid.
#[test]
fn s130_xn3_plain_twins_and_args_control() {
    let mut ev = s130_clause_evidence::Evidence::default();
    for (forms, expression) in [
        ("(defmacro m [] '7)", "(m)"),
        ("(defmacro m [q y] q)", "(m 7 3)"),
        ("(defmacro m [x q] q)", "(m 3 7)"),
        ("(defmacro m [q] q)", "(m 7)"),
        ("(defmacro m [x y z q] q)", "(m 1 2 3 7)"),
        ("(defmacro m [q [a b]] q)", "(m 7 [1 2])"),
        ("(defmacro m [[q b] y] q)", "(m [7 3] 11)"),
        ("(defmacro m [x [q b]] q)", "(m 11 [7 3])"),
        ("(defmacro m [[a b] [q d]] q)", "(m [1 2] [7 3])"),
        (
            "(defmacro m [x & q] (macros/SexpList q))",
            "(m 9 primitives/add-i64 3 4)",
        ),
        (
            "(defmacro m [[a & q] y] (macros/SexpList q))",
            "(m [9 primitives/add-i64 3 4] 11)",
        ),
        ("(defmacro m [q & r] q)", "(m 7 3 4)"),
        ("(defmacro m [__args__ y] __args__)", "(m 7 3)"),
    ] {
        s130_xn3_answer(&mut ev, forms, forms, expression, 7);
    }
    ev.finish();
}

// spec: spec/09-macros.md §9.2.3; spec/03-types.md §3.5.2 — a scalar macro parameter cannot become an argument-list tail.
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/defmacro.rs found=S130 owner=/dev
#[test]
fn s130_xn3_wrongly_typed_tail_twin_is_refused() {
    let mut ev = s130_clause_evidence::Evidence::default();
    for name in [
        "a",
        "__t0__",
        "__t1__",
        "__t2__",
        "__t3__",
        "clause0-tail-0",
        "clause0-tail-1",
        "clause0-tail-2",
        "clause0-tail-3",
    ] {
        for mode in ["run", "link", "repl"] {
            let forms = format!("(defmacro m [{name} f x y] (macros/SexpList {name}))");
            let out = s130_capture(&forms, "(m 9 primitives/add-i64 3 4)", mode);
            let ok = out.status.code() == Some(if mode == "repl" { 0 } else { 1 })
                && s130_refusal(&out, &["type mismatch", "macros/Sexp", "macros/SList"])
                && !s130_clause_evidence::value(&out.stdout, 7);
            ev.leg(&format!("XN3 wrongly typed {name} {mode}"), ok, &out);
        }
    }
    ev.finish();
}

// spec: spec/09-macros.md §9.3.4, §9.8.2 — a dependency's __args__ function is callable in a macro body (CL5).
// defect: class=wrong-scope-lookup locus=crates/cranelisp-frontend/src/defmacro.rs found=S130 owner=/dev
#[test]
fn s130_xn3_args_function_is_not_the_clause_argument() {
    let mut ev = s130_clause_evidence::Evidence::default();
    for name in ["plain", "__args__", "clause0-args"] {
        for mode in ["run", "link", "repl"] {
            let cr = Cranelisp::new().with_prelude(PreludeVariant::None)
                .file("lib.cl", &format!("(defn {name} [] (macros/SexpInt 7))\n"))
                .user(&format!("(import [lib [{name}]])\n(defmacro m [] ({name}))\n(defn main [] (primitives/pure (m)))\n"));
            let out = match mode {
                "run" => cr.run("user.cl").output(),
                "link" => cr.link_then_run("user.cl").output(),
                _ => cr.stdin("(m)\n/quit\n").output(),
            };
            let ok = s130_value(&out, mode, 7);
            ev.leg(&format!("XN3 function {name} {mode}"), ok, &out);
            if ok {
                let out = out.run_again().stdin("(m)\n/quit\n").output();
                ev.leg(
                    &format!("XN3 function {name} {mode} restart"),
                    s130_value(&out, "repl", 7),
                    &out,
                );
            }
        }
    }
    ev.finish();
}

// spec: spec/09-macros.md §9.3.4 — compiler locals cannot supply an undefined program reference (CL5).
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/defmacro.rs found=S130 owner=/dev
#[test]
fn s130_xn3_undefined_bracket_name_is_refused() {
    let mut ev = s130_clause_evidence::Evidence::default();
    for name in ["__bracket_1__", "clause0-bracket-1"] {
        for mode in ["run", "link", "repl"] {
            let out = s130_capture(
                &format!("(defmacro m [x [a b]] {name})"),
                "(m 9 [1 2])",
                mode,
            );
            ev.leg(
                &format!("XN3 undefined bracket {mode}"),
                out.status.code() == Some(if mode == "repl" { 0 } else { 1 })
                    && s130_refusal(&out, &[&format!("undefined variable: {name}")]),
                &out,
            );
        }
    }
    ev.finish();
}

const S130_HY1_MA: &str = "(defmacro ma [e] `(let [x# 1] (primitives/add-i64 x# ~e)))\n";

fn s130_hy1_cached(
    mode: &str,
    template: &str,
    priming: usize,
    cached: bool,
) -> helpers::e2e::CrOutput {
    let seed = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("a.cl", S130_HY1_MA)
        .file(
            "seed.cl",
            "(import [a [ma]])\n(defn main [] (primitives/pure (ma 5)))\n",
        )
        .run("seed.cl")
        .output()
        .assert_exit(6);
    assert!(
        seed.tmp_exists(".cranelisp-cache/a.meta.json") && seed.tmp_exists(".cranelisp-cache/a.o"),
        "HY1 requires a stored macro"
    );
    std::fs::remove_file(seed.tmpdir.join("seed.cl"))
        .expect("retire the case-owned seed entry before background indexing");
    if !cached {
        std::fs::remove_dir_all(seed.tmpdir.join(".cranelisp-cache"))
            .expect("remove this case's generated seed cache");
    }
    let mut prefix = String::new();
    for i in 0..priming {
        prefix.push_str(&format!("(defmacro z{i} [] `(let [x# 1] x#))\n"));
    }
    let source = format!(
        "{prefix}(import [a [ma]])\n(defmacro lit [e] `{template})\n(defn main [] (primitives/pure (lit 5)))\n"
    );
    let cr = seed
        .run_again()
        .user(&source)
        .env("CRANELISP_MODULE_TRACE", "1");
    let cr = if !cached && mode != "link" {
        cr.cli_flag("--no-cache")
    } else {
        cr
    };
    match mode {
        "run" => cr.run("user.cl").output(),
        "link" => cr.link_then_run("user.cl").output(),
        "repl" => cr.stdin("(lit 5)\n/quit\n").output(),
        _ => unreachable!(),
    }
}

// spec: spec/09-macros.md §9.8.1; spec/08-modules.md §8.3.8 — cached templates cannot capture a new template's generated name (AG5).
// defect: class=wrong-scope-lookup locus=crates/cranelisp-frontend/src/quasiquote.rs found=S130 owner=/dev
#[test]
fn s130_hy1_cached_macro_names_match_uncached_in_all_shapes() {
    let mut ev = s130_clause_evidence::Evidence::default();
    for (template, expected, control) in [
        ("(let [x# 100] (ma (primitives/add-i64 x# ~e)))", 106, false),
        ("(let [x# 100] (ma x#))", 101, false),
        ("(let [x# 100] (ma (ma x#)))", 102, false),
        ("(let [x# 100] (primitives/add-i64 x# (ma ~e)))", 106, true),
        ("(let [x# 100] (primitives/add-i64 (ma ~e) x#))", 106, true),
        (
            "(let [x# 100] (let [v (ma ~e)] (primitives/add-i64 x# v)))",
            106,
            true,
        ),
        (
            "(let [x# 100] (let [v x#] (primitives/add-i64 v (ma ~e))))",
            106,
            true,
        ),
    ] {
        for mode in ["run", "link", "repl"] {
            let cold = s130_hy1_cached(mode, template, 0, false);
            ev.leg(
                &format!("HY1 uncached {mode} {template}"),
                s130_value(&cold, mode, expected),
                &cold,
            );
            let cached = s130_hy1_cached(mode, template, 0, true);
            let cache_used = cached.stderr.contains("cache hit (.meta valid) for a");
            ev.leg(
                &format!("HY1 cache consumed {mode} {template}"),
                cache_used,
                &cached,
            );
            ev.leg(
                &format!("HY1 cached equals uncached control={control} {mode} {template}"),
                s130_value(&cached, mode, expected) && s130_value(&cold, mode, expected),
                &cached,
            );
        }
    }
    for priming in [1, 2] {
        for mode in ["run", "link", "repl"] {
            let cold = s130_hy1_cached(
                mode,
                "(let [x# 100] (ma (primitives/add-i64 x# ~e)))",
                priming,
                false,
            );
            let out = s130_hy1_cached(
                mode,
                "(let [x# 100] (ma (primitives/add-i64 x# ~e)))",
                priming,
                true,
            );
            ev.leg(
                &format!("HY1 primed control {priming} {mode}"),
                s130_value(&out, mode, 106) && s130_value(&cold, mode, 106),
                &out,
            );
        }
    }
    ev.finish();
}

// spec: spec/09-macros.md §9.8.1 — separate recursive invocations have separate generated locals (AG6).
// defect: class=wrong-scope-lookup locus=crates/cranelisp-frontend/src/quasiquote.rs found=S130 owner=/dev
#[test]
fn s130_hy1_recursive_macro_keeps_each_accumulator() {
    let mut ev = s130_clause_evidence::Evidence::default();
    for (control, forms) in [
        (
            false,
            "(defmacro w ([k] k) ([k a & r] `(let [x# ~a] (w (primitives/add-i64 ~k x#) ~@r))))",
        ),
        (
            true,
            "(defmacro w ([k] k) ([k a & r] `(let [x# (primitives/add-i64 ~k ~a)] (w x# ~@r))))",
        ),
    ] {
        for mode in ["run", "link", "repl"] {
            let out = s130_capture(forms, "(w 0 1 20 300)", mode);
            let ok = if mode == "repl" {
                s130_value(&out, mode, 321)
            } else {
                s130_value(&out, mode, 65)
            };
            ev.leg(&format!("HY1 recursive control={control} {mode}"), ok, &out);
        }
    }
    ev.finish();
}

fn s130_hy1_names(text: &str, stem: &str) -> std::collections::BTreeSet<String> {
    ::regex::Regex::new(&format!(r"{stem}__auto_[0-9a-z_]+"))
        .unwrap()
        .find_iter(text)
        .map(|m| m.as_str().to_owned())
        .collect()
}

// spec: spec/09-macros.md §9.6.1, §9.8.1; repl/spec/15-session-persistence.md §15.1 — two written calls define two names and save the calls (AG7).
// defect: class=wrong-scope-lookup locus=crates/cranelisp-frontend/src/quasiquote.rs found=S130 owner=/dev
#[test]
fn s130_hy1_generated_definitions_survive_both_restarts() {
    let mut ev = s130_clause_evidence::Evidence::default();
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin("(defmacro d [v] `(defn foo# [] ~v))\n(d 1)\n(d 2)\n/list\n/quit\n")
        .output();
    let names = s130_hy1_names(&out.stdout, "foo");
    ev.leg(
        "HY1 two distinct definitions",
        names.len() == 2 && !s130_refusal(&out, &["redefin"]),
        &out,
    );
    let saved = out.read_tmp("user.cl");
    ev.leg(
        "HY1 written calls saved",
        saved.contains("(d 1)") && saved.contains("(d 2)") && !saved.contains("__auto_"),
        &out,
    );
    let calls = names.iter().map(|n| format!("({n})\n")).collect::<String>();
    let out = out
        .run_again()
        .stdin(&format!("/list\n{calls}/quit\n"))
        .output();
    ev.leg(
        "HY1 cached restart definitions and values",
        names.len() == 2
            && s130_hy1_names(&out.stdout, "foo") == names
            && s130_value(&out, "repl", 1)
            && s130_value(&out, "repl", 2),
        &out,
    );
    let cache = out.tmpdir.join(".cranelisp-cache");
    if cache.exists() {
        std::fs::remove_dir_all(cache).expect("remove this case's generated cache");
    }
    let out = out
        .run_again()
        .cli_flag("--no-cache")
        .stdin(&format!("/list\n{calls}/quit\n"))
        .output();
    ev.leg(
        "HY1 uncached restart definitions and values",
        names.len() == 2
            && s130_hy1_names(&out.stdout, "foo") == names
            && s130_value(&out, "repl", 1)
            && s130_value(&out, "repl", 2),
        &out,
    );
    ev.finish();
}

// spec: spec/09-macros.md §9.6.1 — identical calls in one file may not define the same function twice (AG7 control).
#[test]
fn s130_hy1_identical_calls_in_one_file_refused() {
    let mut ev = s130_clause_evidence::Evidence::default();
    for mode in ["run", "link", "repl"] {
        let cr = Cranelisp::new().with_prelude(PreludeVariant::None).expects_exit_without_reading_stdin()
            .user("(defmacro d [v] `(defn foo# [] ~v))\n(d 1)\n(d 1)\n(defn main [] (primitives/pure 0))\n");
        let out = match mode {
            "run" => cr.run("user.cl").output(),
            "link" => cr.link("user.cl").output(),
            _ => cr.stdin("/quit\n").output(),
        };
        ev.leg(&format!("HY1 identical file calls {mode}"), out.status.code() == Some(if mode == "repl" {0} else {1})
            && s130_refusal(&out, &["illegal redefinition of `foo__auto_", "in one compilation cluster; use one multi-signature definition for multiple bodies"]), &out);
    }
    ev.finish();
}

/// The refusal names the symbol, says where it belongs, and is located at the
/// first `g#` of `source`, which starts `file`. The wording is otherwise free.
fn s130_hy1_refused_at_name(
    out: &helpers::e2e::CrOutput,
    mode: &str,
    file: &str,
    source: &str,
) -> bool {
    let start = source.find("g#").expect("the subject holds g#");
    assert!(
        !source[..start].contains('\n'),
        "the subject's g# is on line 1"
    );
    let place = if mode == "repl" {
        format!(" at {start}..{}", start + 2)
    } else {
        format!("{file}:1:{}: error:", start + 1)
    };
    out.status.code() == Some(if mode == "repl" { 0 } else { 1 })
        && s130_refusal(out, &["g#", "defmacro", &place])
}

// spec: spec/09-macros.md §9.8.1 — MX1: a misplaced `x#` in a macro call's argument is reported at the `x#`, as one written directly is.
// defect: class=wrong-diagnostic locus=macro-argument-place-after-expansion found=S130 owner=/dev
// QA: tests/plan/s130-evidence-delta.md §13, MX1. The locus is the symptom; the cause is open.
#[test]
fn s130_mx1_misplaced_generated_name_in_a_macro_argument_is_located() {
    let mut ev = s130_clause_evidence::Evidence::default();
    for mode in ["run", "link", "repl"] {
        for (label, forms) in [
            (
                "written directly, control",
                "(defmacro idm [x] x) (defn w4 [] `g#)",
            ),
            (
                "in a macro call's argument",
                "(defmacro idm [x] x) (defn w4 [] (idm `g#))",
            ),
        ] {
            let out = s130_capture(forms, "0", mode);
            ev.leg(
                &format!("MX1 {label} {mode}"),
                s130_hy1_refused_at_name(&out, mode, "user.cl", forms),
                &out,
            );
        }
    }
    ev.finish();
}

// spec: spec/09-macros.md §9.8.1 — HY1 (Q-0091 D): `x#` outside a macro's body, or in a `fn` inside one, is refused where it is written.
// defect: class=silent-accept locus=crates/cranelisp-frontend/src/quasiquote.rs found=S130 owner=/dev
// QA: tests/plan/s130-evidence-delta.md §13.215 item 1.
#[test]
fn s130_hy1_generated_name_outside_a_macro_body_is_refused() {
    let mut ev = s130_clause_evidence::Evidence::default();
    let lib = "(defn mk [] `g#)\n(defn mk2 [] `g#)\n";
    let in_fn = "(defmacro ff [] (let [k (fn [u] `g#) a (k 0) b (k 0)] `(let [~a 1 ~b 2] (primitives/add-i64 ~a ~b))))";
    let with_lib = |lib: &str, user: &str, mode: &str| {
        let cr = Cranelisp::new()
            .with_prelude(PreludeVariant::None)
            .file("lib.cl", lib)
            .user(&format!("{user}\n(defn main [] (primitives/pure (two)))\n"));
        match mode {
            "run" => cr.run("user.cl").output(),
            "link" => cr.link_then_run("user.cl").output(),
            _ => cr.stdin("(two)\n/quit\n").output(),
        }
    };
    for mode in ["run", "link", "repl"] {
        let out = with_lib(
            lib,
            "(import [lib [mk mk2]])\n(defmacro two [] (let [a (mk) b (mk2)] `(let [~a 1 ~b 2] (primitives/add-i64 ~a ~b))))",
            mode,
        );
        ev.leg(
            &format!("HY1 helper functions {mode}"),
            s130_hy1_refused_at_name(&out, mode, "lib.cl", lib)
                && s130_clause_evidence::text(&out).contains("lib.cl")
                && !s130_clause_evidence::value(&out.stdout, 3),
            &out,
        );
        let out = s130_capture(in_fn, "(ff)", mode);
        ev.leg(
            &format!("HY1 fn in a macro body {mode}"),
            s130_hy1_refused_at_name(&out, mode, "user.cl", in_fn)
                && !s130_clause_evidence::value(&out.stdout, 3)
                && !s130_clause_evidence::value(&out.stdout, 4),
            &out,
        );

        let out = with_lib(
            "(defn build [a b] `(let [~a 1 ~b 2] (primitives/add-i64 ~a ~b)))\n",
            "(import [lib [build]])\n(defmacro two [] (build `a# `b#))",
            mode,
        );
        ev.leg(
            &format!("HY1 names passed to a function control {mode}"),
            s130_value(&out, mode, 3),
            &out,
        );
        for (label, forms, call, value) in [
            (
                "template's own function",
                "(defmacro own [] `((fn [x#] x#) 7))",
                "(own)",
                7,
            ),
            (
                "produced macro",
                "(defmacro forge [] `(defmacro pp [v] `(let [x# ~v] x#)))\n(forge)",
                "(pp 7)",
                7,
            ),
            // A template in a macro call's argument is that macro's data.
            (
                "macro argument",
                "(defmacro keep [e] `(quote ~e))\n(deftrait T (m [self] (keep `(a x#))))\n(impl T primitives/Int)\n(defn f [] (keep `(a x#)))\n(defn n [e] (match e [(macros/SexpList _) 3 _ 0]))",
                "(primitives/add-i64 (n (f)) (primitives/mul-i64 2 (n (m 1))))",
                9,
            ),
        ] {
            let out = s130_capture(forms, call, mode);
            ev.leg(
                &format!("HY1 {label} control {mode}"),
                s130_value(&out, mode, value),
                &out,
            );
        }
    }
    let refused = "(defn h [] `g#)";
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin(&format!(
            "{refused}\nh\n(defn after [] 5)\n(after)\n/quit\n"
        ))
        .output();
    let saved = out.read_tmp("user.cl");
    ev.leg(
        "HY1 refused definition leaves no name and is not saved",
        s130_hy1_refused_at_name(&out, "repl", "user.cl", refused)
            && s130_clause_evidence::turn(&out, 1).contains("undefined variable: h")
            && s130_clause_evidence::value(&out.stdout, 5)
            && saved.contains("(defn after [] 5)")
            && !saved.contains("g#"),
        &out,
    );
    ev.finish();
}

// spec: spec/09-macros.md §9.4.2, §9.8.1 — HY2 (Q-0096 D): a symbol a macro builds from a string keeps its text, and a macro reads a generated name's final text.
// defect: class=unanchored-marker-match locus=src/expander/template_scope.rs found=S130 owner=/dev
// QA: tests/plan/s130-evidence-delta.md §13.215 item 1.
#[test]
fn s130_hy2_built_symbols_keep_their_text() {
    let mut ev = s130_clause_evidence::Evidence::default();
    let out = s130_capture(
        "(defmacro f [] `(quote ~(macros/SexpSym \"x#0123456789abcdef-0#\")))",
        "(f)",
        "repl",
    );
    ev.leg(
        "HY2 built symbol",
        out.status.success()
            && s130_clause_evidence::turn(&out, 1).contains("SexpSym \"x#0123456789abcdef-0#\"")
            && s130_clause_evidence::clean(&s130_clause_evidence::text(&out)),
        &out,
    );
    let out = s130_capture(
        "(defmacro g [] (let [n `x#] (match n [(macros/SexpSym s) `(let [~n 1] ~(macros/SexpStr s)) _ n])))",
        "/expand (g)",
        "repl",
    );
    let expansion = ::regex::Regex::new(r#"\(let \[(\S+) 1\] "([^"]*)"\)"#).unwrap();
    let parts = expansion.captures(s130_clause_evidence::turn(&out, 1));
    ev.leg(
        "HY2 text read by the macro is the bound name",
        out.status.success() && parts.is_some_and(|p| p[1] == p[2] && &p[1] != "x#"),
        &out,
    );
    ev.finish();
}

// spec: spec/09-macros.md §9.6.1, §9.8.1 — two calls emitted by one written call define two names, and the same written call entered again gives the same two (AG4b).
// defect: class=wrong-scope-lookup locus=src/expander/template_scope.rs found=S130 owner=/dev
#[test]
fn s130_hy1_two_emitted_calls_have_distinct_names() {
    let out = Cranelisp::new().with_prelude(PreludeVariant::None)
        .stdin("(defmacro d [v] `(defn foo# [] ~v))\n(defmacro both [] '(begin (d 1) (d 2)))\n(both)\n(both)\n/list\n/quit\n").output();
    let first = s130_hy1_names(s130_clause_evidence::turn(&out, 2), "foo");
    let again = s130_hy1_names(s130_clause_evidence::turn(&out, 3), "foo");
    let listed = s130_hy1_names(s130_clause_evidence::turn(&out, 4), "foo");
    assert!(
        out.status.success()
            && s130_clause_evidence::clean(&s130_clause_evidence::text(&out))
            && first.len() == 2
            && again == first
            && listed == first,
        "AG4b: one written call, two names, the same two when entered again: {}{}",
        out.stdout,
        out.stderr
    );
}

fn s130_hy1_expand_checks(
    out: &helpers::e2e::CrOutput,
    ev: &mut s130_clause_evidence::Evidence,
    label: &str,
) {
    let expanded: Vec<_> = out
        .stdout
        .lines()
        .filter(|l| l.contains("> (defn ") || l.contains("> (begin "))
        .collect();
    let ast: Vec<_> = out.stdout.split("; ast for ").skip(1).collect();
    assert_eq!(
        expanded.len(),
        3,
        "expand setup: {}{}",
        out.stdout,
        out.stderr
    );
    assert_eq!(ast.len(), 3, "ast setup: {}{}", out.stdout, out.stderr);
    let call = s130_hy1_names(expanded[0], "foo");
    let compiled_call = s130_hy1_names(
        &out.stdout
            .split("Fns:")
            .nth(1)
            .unwrap_or("")
            .split("/expand")
            .next()
            .unwrap_or(""),
        "foo",
    );
    ev.leg(
        &format!("AG8 {label} call matches compiled definition"),
        call.len() == 1 && call == compiled_call,
        out,
    );
    let defn = s130_hy1_names(expanded[1], "x");
    let compiled_defn = s130_hy1_names(ast[0], "x");
    ev.leg(
        &format!("AG8 {label} defn matches AST"),
        defn.len() == 1 && defn == compiled_defn,
        out,
    );
    let begin = s130_hy1_names(expanded[2], "x");
    let left = s130_hy1_names(ast[1], "x");
    let right = s130_hy1_names(ast[2], "x");
    let union = left
        .union(&right)
        .cloned()
        .collect::<std::collections::BTreeSet<_>>();
    ev.leg(
        &format!("AG8 {label} begin members match AST and differ"),
        begin.len() == 2 && left.len() == 1 && right.len() == 1 && left != right && begin == union,
        out,
    );
}

// spec: repl/spec/11-macro-introspection.md §11.1; spec/09-macros.md §9.8.1 — /expand agrees with compilation, fresh and cached, including each begin member (AG8).
// defect: class=wrong-scope-lookup locus=src/expander/template_scope.rs found=S130 owner=/dev
#[test]
fn s130_hy1_expand_names_match_compilation_fresh_and_cached() {
    let commands = "/expand (d 1)\n(d 1)\n/list\n/expand (defn f [] (m 7))\n(defn f [] (m 7))\n/expand (begin (defn g [] (m 8)) (defn h [] (m 9)))\n(begin (defn g [] (m 8)) (defn h [] (m 9)))\n/ast f\n/ast g\n/ast h\n/quit\n";
    let mut ev = s130_clause_evidence::Evidence::default();
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file(
            "lib.cl",
            "(defmacro m [v] `(let [x# ~v] x#))\n(defmacro d [v] `(defn foo# [] ~v))\n",
        )
        .stdin(&format!("(import [lib [m d]])\n{commands}"))
        .output();
    s130_hy1_expand_checks(&out, &mut ev, "fresh");
    let before: Vec<_> = out
        .stdout
        .lines()
        .filter(|l| l.contains("> (defn ") || l.contains("> (begin "))
        .map(|l| l.rsplit_once("> ").unwrap().1.to_owned())
        .collect();
    let out = out
        .run_again()
        .env("CRANELISP_MODULE_TRACE", "1")
        .stdin(commands)
        .output();
    ev.leg(
        "AG8 cached macro restored",
        out.stderr.contains("cache hit (.meta valid) for lib"),
        &out,
    );
    s130_hy1_expand_checks(&out, &mut ev, "cached");
    let after: Vec<_> = out
        .stdout
        .lines()
        .filter(|l| l.contains("> (defn ") || l.contains("> (begin "))
        .map(|l| l.rsplit_once("> ").unwrap().1.to_owned())
        .collect();
    ev.leg("AG8 cached expansion equals fresh", before == after, &out);
    ev.finish();
}

// spec: spec/09-macros.md §9.2, §9.8.2 — XN4: a generated parameter owns its argument even when its text met a compiler local.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-frontend/src/defmacro.rs found=S130 owner=/dev
#[test]
fn s130_xn4_forged_parameter_and_plain_and_written_twins() {
    let mut ev = s130_clause_evidence::Evidence::default();
    for name in ["(clause bracket 1)", "zz", "clause0-bracket-1"] {
        let forms = format!(
            "(defmacro forge [] (let [n (macros/SexpSym \"{name}\")] `(defmacro pp [~n [a b]] ~n)))\n(forge)\n"
        );
        s130_xn3_answer(
            &mut ev,
            &format!("XN4 forged {name}"),
            &forms,
            "(pp 7 [1 2])",
            7,
        );
    }
    s130_xn3_answer(
        &mut ev,
        "XN4 written parameter",
        "(defmacro pp [clause0-bracket-1 [a b]] clause0-bracket-1)",
        "(pp 7 [1 2])",
        7,
    );
    ev.finish();
}

// spec: spec/09-macros.md §9.2, §9.8.2 — XN4: program let and match binders and reader-short-form references keep their own meanings.
#[test]
fn s130_xn4_body_names_and_reader_short_form_keep_values() {
    let mut ev = s130_clause_evidence::Evidence::default();
    for (label, forms) in [
        (
            "let",
            "(defmacro pp [x [a b]] (let [clause0-bracket-1 x] clause0-bracket-1))",
        ),
        (
            "pattern",
            "(defmacro pp [x [a b]] (match x [clause0-bracket-1 clause0-bracket-1]))",
        ),
        (
            "reader-short-form",
            "(defn clause0-args [] 7)\n(defmacro pp [x [a b]] `(clause0-args))",
        ),
        ("gensym", "(defmacro pp [x [a b]] `(let [x# ~x] x#))"),
    ] {
        s130_xn3_answer(&mut ev, &format!("XN4 {label}"), forms, "(pp 7 [1 2])", 7);
    }
    ev.finish();
}

// spec: spec/09-macros.md §9.3.4; spec/03-types.md §3.5.2 — XN4: a wrongly typed binder has its plain twin's refusal, without compiler-local names.
// Wrongly typed twin of s130_xn4_body_names_and_reader_short_form_keep_values:
// this rejects an invalid body, but cannot detect a captured name because a
// body binder shadows the clause's already-open locals.
#[test]
fn s130_xn4_wrongly_typed_body_name_is_refused() {
    let mut ev = s130_clause_evidence::Evidence::default();
    let compiler_local = ::regex::Regex::new(r"\bclause[0-9]").unwrap();
    for mode in ["run", "link", "repl"] {
        let mut messages = Vec::new();
        for name in ["clause0-bracket-1", "zz"] {
            let o = s130_capture(
                &format!("(defmacro pp [x [a b]] (let [{name} x] (primitives/add-i64 {name} 1)))"),
                "(pp 7 [1 2])",
                mode,
            );
            let text = s130_clause_evidence::text(&o);
            let message = text.lines().find_map(|line| {
                line.split_once("type mismatch: ")
                    .map(|(_, rest)| format!("type mismatch: {rest}"))
            });
            ev.leg(
                &format!("XN4 wrongly typed body {name} {mode}"),
                message.is_some()
                    && !compiler_local.is_match(message.as_deref().unwrap_or(""))
                    && s130_refusal(&o, &["type mismatch"])
                    && o.status.code() == Some(if mode == "repl" { 0 } else { 1 })
                    && !s130_clause_evidence::value(&o.stdout, 7),
                &o,
            );
            if let Some(message) = message {
                messages.push(message);
            }
            let fitting = s130_capture(
                &format!("(defmacro pp [x [a b]] (let [{name} x] {name}))"),
                "(pp 7 [1 2])",
                mode,
            );
            ev.leg(
                &format!("XN4 fitting body {name} {mode}"),
                s130_value(&fitting, mode, 7),
                &fitting,
            );
        }
        if messages.len() != 2 || messages[0] != messages[1] {
            ev.problem(
                &format!("XN4 {mode} plain twin refusal after place"),
                &format!("{messages:?}"),
            );
        }
    }
    ev.finish();
}

// spec: spec/09-macros.md §9.4.4, §9.8; spec/08-modules.md §8.6.6 — RS2: an alias named `primitives` or `macros` changes the program's own qualified names and not the names the compiler writes for a macro or a quote (CN1, CN2).
// defect: class=wrong-scope-lookup locus=crates/cranelisp-frontend/src/quasiquote.rs found=S130 owner=/dev
// defect: class=wrong-scope-lookup locus=crates/cranelisp-frontend/src/defmacro.rs found=S130 owner=/dev
// QA: tests/plan/s130-evidence-delta.md §13.215 item 9.
#[test]
fn s130_rs2_compiler_names_ignore_the_programs_aliases() {
    let mut ev = s130_clause_evidence::Evidence::default();
    let project = |lib: &str| {
        s130_clause_evidence::bare().file("lib.cl", lib).file(
            "h.cl",
            "(defn io [x] (primitives/pure x))
(defn add [a b] (primitives/add-i64 a b))
(defn len [e] (match e [(macros/SexpList _) 3 _ 0]))
(defn val [e] (match e [(macros/SexpInt n) n _ 1]))
(defmacro mkm [n] `(defmacro ~n [e] `(add ~e 1)))
",
        )
    };

    for alias in ["primitives", "macros", "other"] {
        let forms = format!(
            "(import [(lib {alias}) [v] h [add len mkm]])
(defmacro one [e] `(add ~e 1))
(defmacro gen [e] `(let [x# ~e] x#))
(defmacro rst [[a b] & r] `(add ~a (add ~b ~@r)))
(mkm foo)
(defn q [] (quote (a 1)))
(defn via [] ({alias}/v))
"
        );
        let all = "(defn all [] (add (one 0) (add (gen 2) (add (rst [1 1] 2) (add (len (q)) (foo 0))))))\n";
        let files = || {
            project("(defn v [] 5)\n")
                .file("m.cl", &format!("{forms}{all}"))
                .user(
                    "(import [h [io add] m [one gen rst via all]])
(defn main [] (io (add (all) (add (one 0) (add (gen 2) (add (rst [1 1] 2) (via)))))))
",
                )
        };
        let out = files().run("user.cl").output();
        ev.leg(
            &format!("RS2 alias {alias} run"),
            s130_value(&out, "run", 23),
            &out,
        );
        let out = out
            .run_again()
            .env("CRANELISP_MODULE_TRACE", "1")
            .run("user.cl")
            .output();
        ev.leg(
            &format!("RS2 alias {alias} cached run"),
            out.stderr.contains("cache hit (.meta valid) for m") && s130_value(&out, "run", 23),
            &out,
        );
        let out = files().link_then_run("user.cl").output();
        ev.leg(
            &format!("RS2 alias {alias} link"),
            s130_value(&out, "link", 23),
            &out,
        );

        let calls = [
            ("(one 0)", 1),
            ("(gen 2)", 2),
            ("(rst [1 1] 2)", 4),
            ("(foo 0)", 1),
            ("(len (q))", 3),
            ("(via)", 5),
        ];
        let typed = calls.map(|(call, _)| call).join("\n");
        let out = project("(defn v [] 5)\n")
            .stdin(&format!("{forms}{typed}\n/quit\n"))
            .output();
        for (i, (call, value)) in calls.into_iter().enumerate() {
            let turn = s130_clause_evidence::turn(&out, forms.lines().count() + i);
            ev.leg(
                &format!("RS2 alias {alias} typed {call}"),
                out.status.success() && s130_clause_evidence::value(turn, value),
                &out,
            );
        }
    }

    // `lib` has the very name the compiler writes, so a wrong reading is a
    // wrong value and not a refusal.
    for (label, lib, forms, call) in [
        (
            "primitives",
            "(export [primitives [String]])\n(defn v [] 5)\n(defn str-concat [a b] \"same\")\n",
            "(import [(lib primitives) [v] h [io add]])\n(defmacro two [a b] `(let [x# ~a y# ~b] (add x# (add x# y#))))\n",
            "(two 1 5)",
        ),
        (
            "macros",
            "(defn v [] 5)\n(defn SexpInt [n] (macros/SexpInt 9))\n",
            "(import [(lib macros) [v] h [io val]])\n(defn q [] (quote 7))\n",
            "(val (q))",
        ),
    ] {
        for mode in ["run", "link", "repl"] {
            let cr = project(lib);
            let out = if mode == "repl" {
                cr.stdin(&format!("{forms}{call}\n/quit\n")).output()
            } else {
                let cr = cr.user(&format!("{forms}(defn main [] (io {call}))\n"));
                if mode == "run" {
                    cr.run("user.cl").output()
                } else {
                    cr.link_then_run("user.cl").output()
                }
            };
            ev.leg(
                &format!("RS2 own name through alias {label} {mode}"),
                s130_value(&out, mode, 7),
                &out,
            );
        }
    }
    ev.finish();
}
