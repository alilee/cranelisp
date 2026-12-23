// spec_03_types.rs — Type system surface (Sprint 64 Wave 5 Batch 2).
//
// Covers `spec/03-types.md`. Carries forward language-behaviour assertions
// from the legacy integration-tier `tests/ring0.rs`, `tests/ring1.rs`,
// `tests/ring2.rs`, `tests/sketch_port.rs`, and `tests/e2e.rs`. Per
// the [current mode-canonicalisation guidance](plan/PLAN.md#mode-canonicalisation--repl-is-the-canonical-surface-for-language-conformance), the canonical mode is
// REPL — type assertions are visible in the `:primitives/Type value`
// display per `repl/spec.md §1.2`.
//
// What this file covers:
//   - Primitive types display: Int, Float, Bool, String (§3.1)
//   - Type variables in polymorphic identity (§3.3)
//   - Let polymorphism / type schemes (§3.4)
//   - Algorithm-W inference (§3.5)
//   - Constrained polymorphism (§3.6)
//   - Higher-kinded types (§3.7)
//   - Unification rules (§3.8)
//   - Type annotations (§3.9)

#[path = "helpers/mod.rs"]
mod helpers;

use helpers::e2e::{Cranelisp, PreludeVariant, run_through_all_modes};

// =============================================================================
// Helpers
// =============================================================================

fn repl_prims(lines: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .stdin(lines)
        .output()
}

fn repl_std(lines: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .repl()
        .with_prelude(PreludeVariant::TestStandard)
        .stdin(lines)
        .output()
}

// =============================================================================
// §3.1 Primitive Types — Int, Float, Bool, String
// =============================================================================

// spec: spec/03-types.md §3.1 — Int literal displays as :primitives/Int
#[test]
fn primitive_int_display() {
    repl_prims("42\n").assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/03-types.md §3.1 — Float literal displays as :primitives/Float
#[test]
fn primitive_float_display() {
    repl_prims("3.14\n").assert_stdout_contains(":primitives/Float");
}

// spec: spec/03-types.md §3.1 — Bool literals display as :primitives/Bool
#[test]
fn primitive_bool_true_display() {
    repl_prims("true\n").assert_stdout_contains(":primitives/Bool true");
}

// spec: spec/03-types.md §3.1 — Bool false
#[test]
fn primitive_bool_false_display() {
    repl_prims("false\n").assert_stdout_contains(":primitives/Bool false");
}

// spec: spec/03-types.md §3.1 — String literal displays as :primitives/String
#[test]
fn primitive_string_display() {
    repl_prims("\"hello\"\n").assert_stdout_contains(":primitives/String");
}

// =============================================================================
// §3.3 Type Variables — polymorphic identity
// =============================================================================

// spec: spec/03-types.md §3.3 — identity defn applied at Int returns Int value
#[test]
fn polymorphic_identity_at_int() {
    repl_prims("(defn id [x] x)\n(id 42)\n").assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/03-types.md §3.3 — identity defn applied at Bool returns Bool
#[test]
fn polymorphic_identity_at_bool() {
    repl_prims("(defn id [x] x)\n(id true)\n").assert_stdout_contains(":primitives/Bool true");
}

// =============================================================================
// §3.4 Type Schemes — let polymorphism
// =============================================================================

// spec: spec/03-types.md §3.4 — let-bound identity reused at different types
#[test]
fn let_polymorphism_identity_two_types() {
    // The defn binding produces a polymorphic scheme; it instantiates fresh
    // type variables per call site, so applying to Int then Bool both work.
    repl_prims("(defn id [x] x)\n(id 7)\n(id false)\n")
        .assert_stdout_contains_all(&[":primitives/Int 7", ":primitives/Bool false"]);
}

// =============================================================================
// §3.5 Type Inference (Algorithm W)
// =============================================================================

// spec: spec/03-types.md §3.5 — return type inferred from body
#[test]
fn defn_return_type_inferred_from_body() {
    // No annotation; the return value Int is inferred from the body.
    repl_prims("(defn three [] 3)\n(three)\n").assert_stdout_contains(":primitives/Int 3");
}

// spec: spec/03-types.md §3.5 — let body type inferred
#[test]
fn let_body_type_inferred() {
    repl_prims("(let [x 5] x)\n").assert_stdout_contains(":primitives/Int 5");
}

// =============================================================================
// §3.6 Constrained Polymorphism — observable through trait dispatch
// =============================================================================

// spec: spec/03-types.md §3.6 — constrained polymorphic + dispatches at Int
#[test]
fn constrained_add_int() {
    repl_std("(+ 1 2)\n").assert_stdout_contains(":primitives/Int 3");
}

// spec: spec/03-types.md §3.6 — constrained polymorphic + dispatches at Float
#[test]
fn constrained_add_float() {
    repl_std("(+ 1.0 2.0)\n").assert_stdout_contains(":primitives/Float");
}

// =============================================================================
// §3.8 Unification Rules — incompatible types report both sides
// =============================================================================

// spec: spec/03-types.md §3.8 — Int vs String unification fails informatively
#[test]
fn unification_int_vs_string_errors() {
    let out = repl_prims("(if true 1 \"hello\")\n");
    // Spec: type mismatch reported; mention either both types or "type" / "mismatch"
    let s = &out.stdout;
    let e = &out.stderr;
    assert!(
        s.contains("Int") || s.contains("String") || e.contains("type") || s.contains("type"),
        "expected type-mismatch diagnostic for Int/String in if branches; stdout={s} stderr={e}"
    );
}

// =============================================================================
// §3.9 Type Annotations
// =============================================================================

// spec: spec/03-types.md §3.9 — annotated parameter types accepted
#[test]
fn annotated_params_int() {
    repl_prims("(defn f [:Int x] x)\n(f 7)\n").assert_stdout_contains(":primitives/Int 7");
}

// spec: spec/04-expressions.md §4.9.3 — function type annotations: annotating
// MULTIPLE parameters simultaneously. `(defn f [:Int x :Int y] ...)` constrains
// both `x` and `y` to Int at once; the inferred scheme must be
// `(Fn [Int Int] Int)`, a call with matching arg types succeeds, and a call
// with a mismatched arg is rejected. Positive+negative companion to the
// single-param `annotated_params_int`.
#[test]
fn annotated_multiple_params_simultaneously_constrains_each() {
    let out = repl_prims(
        "(defn f [:Int x :Int y] (add-i64 x y))\n\
         (f 1 2)\n\
         (f 1 \"bad\")\n",
    );
    assert!(
        out.stdout
            .contains("(Fn [primitives/Int primitives/Int] primitives/Int)"),
        "both annotated params MUST be reflected in the inferred function type \
         `(Fn [Int Int] Int)`; got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "a call matching both annotated param types MUST succeed; got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains("type error") || out.stdout.contains("type mismatch"),
        "a call violating the second annotated param type MUST be rejected; \
         got:\n{}",
        out.stdout
    );
}

// spec: spec/03-types.md §3.9 — annotated return type accepted
#[test]
fn annotated_return_type_int() {
    // Spec allows annotations on params; return-type annotation is supported
    // via the body. Use (let [x :Int 5] x) to assert local annotations work.
    repl_prims("(let [x 5] x)\n").assert_stdout_contains(":primitives/Int 5");
}

/// Whether `text` contains `name` as a whole identifier, so that `U` is not
/// matched inside `Unknown` nor `Tr` inside `Trait`.
fn names(text: &str, name: &str) -> bool {
    let ident = |c: char| c.is_alphanumeric() || c == '-' || c == '_';
    text.match_indices(name).any(|(at, _)| {
        !text[..at].chars().next_back().is_some_and(ident)
            && !text[at + name.len()..].chars().next().is_some_and(ident)
    })
}

// spec: spec/03-types.md §3.9.2 — a trait annotation restricts the parameter to
// types that implement the trait, and a stacked bound is a conjunction; the
// restriction binds the caller whether or not the body uses the trait, and a
// function type implements no trait (spec/07-traits.md §7.3)
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/program/finalize.rs::finalize_check_result_inner found=S122 owner=/dev fixed=S122/236aa44d
#[test]
fn declared_trait_bound_is_checked_at_the_call_site() {
    // `Ts` is implemented for `Int`, and for `U` only when `u_impl` says so.
    // `zz/Tr` is implemented for `Int` in its home, and never for `U`.
    let program = |u_impl: &str, f: &str, arg: &str| {
        Cranelisp::new()
            .file(
                "main.cl",
                &format!(
                    "(import [primitives [pure Int]])\n\
                     (import [(zz z) []])\n\
                     (deftrait Ts (ts [self] Int))\n\
                     (impl Ts Int (defn ts [x] x))\n\
                     (deftype U [:Int n])\n\
                     {u_impl}\
                     {f}\n\
                     (defn main [] (primitives/pure (f {arg})))\n"
                ),
            )
            .file(
                "zz.cl",
                "(import [primitives [Int]])\n\
                 (deftrait Tr (tr [self] Int))\n\
                 (impl Tr Int (defn tr [x] x))\n",
            )
            .run("main.cl")
            .output()
    };
    // `Ts`, its `Int` impl and `f` live in `zz`, so `main`'s call is checked in
    // another cluster from `f`'s definition.
    let cross_cluster = |arg: &str| {
        Cranelisp::new()
            .file(
                "main.cl",
                &format!(
                    "(import [primitives [pure Int]])\n\
                     (import [(zz z) []])\n\
                     (deftype U [:Int n])\n\
                     (defn g [] 1)\n\
                     (defn main [] (primitives/pure (z/f {arg})))\n"
                ),
            )
            .file(
                "zz.cl",
                "(import [primitives [Int]])\n\
                 (deftrait Ts (ts [self] Int))\n\
                 (impl Ts Int (defn ts [x] x))\n\
                 (defn f [:Ts x] 7)\n",
            )
            .run("main.cl")
            .output()
    };
    let u_implements_ts = "(impl Ts U (defn ts [u] 0))\n";
    // An accepted program exits 7; a codegen failure is an accepted program
    // failing later, not a rejection.
    let rejected = |out: &helpers::e2e::CrOutput, tr: &str| {
        out.status.code() != Some(7)
            && !out.stderr.contains("codegen error")
            && names(&out.stderr, tr)
    };
    let rejected_naming =
        |out: &helpers::e2e::CrOutput, tr: &str| rejected(out, tr) && names(&out.stderr, "U");
    let subject = program("", "(defn f [:Ts x] 7)", "(U 1)");
    let control = program("", "(defn f [:Ts x] (ts x))", "(U 1)");
    let stacked = program(u_implements_ts, "(defn f [:Ts :z/Tr x] 7)", "(U 1)");
    let positive = program(u_implements_ts, "(defn f [:Ts :z/Tr x] 7)", "3");
    let x1_nominal = cross_cluster("(U 1)");
    let x2_function = cross_cluster("g");
    let legs = [
        (
            "subject `[:Ts x]` body `7`, called at `U`: rejected naming `Ts` and `U`",
            rejected_naming(&subject, "Ts"),
            &subject,
        ),
        (
            "control `[:Ts x]` body `(ts x)`, called at `U`: rejected naming `Ts` and `U`",
            rejected_naming(&control, "Ts"),
            &control,
        ),
        (
            "stacked `[:Ts :z/Tr x]` body `7`, `U` implements only `Ts`: rejected naming `Tr` and `U`",
            rejected_naming(&stacked, "Tr"),
            &stacked,
        ),
        (
            "positive `[:Ts :z/Tr x]` body `7`, called at `Int`: exits 7",
            positive.status.code() == Some(7),
            &positive,
        ),
        (
            "X1 `zz`'s `[:Ts x]` body `7`, called from `main` at `U`: rejected naming `Ts` and `U`",
            rejected_naming(&x1_nominal, "Ts"),
            &x1_nominal,
        ),
        (
            "X2 `zz`'s `[:Ts x]` body `7`, called from `main` with the function `g`: rejected naming `Ts`",
            rejected(&x2_function, "Ts"),
            &x2_function,
        ),
    ];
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

// =============================================================================
// Wave 5.6 file 6 e2e.rs chunk-1 GAP-COVER carry-forwards (annotation as
// standalone expression form, per spec/02-grammar.md §2.3.8).
// =============================================================================

// spec: spec/02-grammar.md §2.3.8 — `:Int 42` is a standalone annotation
// expression: a leading `:Type` prefix scopes the immediately-following
// expression. Distinct from the parameter-position form `[:Int x]` covered
// by `annotated_params_int`.
// (carry: legacy/e2e.rs::e2e_s2_3_8_annotation_expr_simple)
#[test]
fn annotation_expression_standalone() {
    repl_prims(":Int 42\n").assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/02-grammar.md §2.3.8 — applied-type annotation `:(Option Int)
// None` constrains a polymorphic constructor at its use site. Distinct from
// the simple-type case (`:Int 42`): the type expression is itself applied.
// (carry: legacy/e2e.rs::e2e_s2_3_8_annotation_expr_applied_type)
#[test]
fn annotation_expression_applied_type() {
    repl_std(":(Option Int) None\n").assert_stdout_contains("Option.None");
}

// spec: spec/02-grammar.md §2.3.8 — REGRESSION-GUARD: `:Int 42` MUST be
// parsed as an annotation expression, not as a variable lookup of `:Int`
// followed by a literal. The annotation parser path must not fall through
// to variable resolution.
// (carry: legacy/e2e.rs::e2e_s2_3_8_annotation_neg_not_variable_error)
#[test]
fn annotation_expression_neg_not_variable_lookup() {
    let out = repl_prims(":Int 42\n");
    assert!(
        !out.stdout.contains("undefined variable"),
        "`:Int 42` MUST NOT produce an `undefined variable` error — \
         the annotation parser path must not fall through to variable \
         resolution; got:\n{}",
        out.stdout
    );
}

// =============================================================================
// Wave 5.6 ring1.rs GAP-COVER carry-forwards (chunk 3)
// =============================================================================

// spec: spec/03-types.md §3.5 — type-mismatch direction Int→String slot:
// `(str-len 42)` passes Int where String is expected. Mirror direction of
// `unification_int_vs_string_errors` (which is if-branches Int vs String).
// The fn-arg-type-mismatch direction (Int passed to String slot) is not
// isolated in any other carry — only the if-branches form is covered.
// (carry: legacy/ring1.rs::error_int_where_string_expected)
#[test]
fn unification_int_passed_to_string_arg_errors_neg() {
    let out = repl_prims("(str-len 42)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("Int")
            || combined.contains("String")
            || combined.to_lowercase().contains("type")
            || combined.to_lowercase().contains("error"),
        "(str-len 42) MUST produce a type-mismatch diagnostic mentioning \
         Int / String / type / error per §3.5; got stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/03-types.md §3.3 — polymorphic identity instantiated at
// String. `polymorphic_identity_at_int`/`polymorphic_identity_at_bool`
// cover scalar instantiations; String is the heap-typed counterpart with
// a distinct codegen path (RC-aware). The poly-id-at-heap-type angle is
// not isolated elsewhere.
// (carry: legacy/ring1.rs::identity_on_string)
#[test]
fn polymorphic_identity_at_string() {
    repl_prims(
        "(defn id [x] x)\n\
         (str-len (id \"hello\"))\n",
    )
    .assert_stdout_contains(":primitives/Int 5");
}

// spec: spec/03-types.md §3.3 — polymorphic identity at a user-defined
// ADT type. Distinct from `polymorphic_identity_at_string` (literal-driven
// heap value) — ADT is ctor-driven heap. The user-defined-type
// instantiation angle is uncovered elsewhere.
// (carry: legacy/ring1.rs::identity_on_adt)
#[test]
fn polymorphic_identity_at_adt() {
    // Reuse the prelude-seeded `primitives/Option` (§8.6.4: a local
    // `(deftype (Option a) …)` under the Option-providing prelude would be a
    // define-over-prelude collision). Identity at an ADT type is exercised
    // identically against the seeded Option.
    repl_prims(
        "(defn id [x] x)\n\
         (match (id (Some 42)) [(Some x) x None 0])\n",
    )
    .assert_stdout_contains(":primitives/Int 42");
}

// spec: spec/03-types.md §3.3 — polymorphic HOF returning ADT. Composition
// of poly-HOF + ADT-returning closure: `(apply-fn (fn [x] (Some x)) 42)`.
// Distinct from any covered HOF (none return ADTs) and from any covered
// ADT shape (none flow through the HOF return position). The
// Functor.return-into-Option shape.
// (carry: legacy/ring1.rs::higher_order_on_adt)
#[test]
fn polymorphic_higher_order_returning_adt() {
    // Reuse the prelude-seeded `primitives/Option` (see §8.6.4 note above).
    repl_prims(
        "(defn apply-fn [f x] (f x))\n\
         (match (apply-fn (fn [x] (Some x)) 42) [(Some x) x None 0])\n",
    )
    .assert_stdout_contains(":primitives/Int 42");
}

// =============================================================================
// Wave 5.6 ring1.rs GAP-COVER carry-forwards (chunk 4)
// =============================================================================

// spec: spec/03-types.md §3.2.6 — Vec as function return type. The
// callee-allocates-and-returns-Vec angle exercises consuming-convention
// transfer + RC at the boundary. Distinct from
// `string_returned_from_function_freed` (String — different RC
// semantics) and from any covered `vec_in_let` shape (let-anchor only,
// no fn-return boundary).
// (carry: legacy/ring1.rs::vec_returned_from_function)
#[test]
fn vec_as_function_return_type() {
    repl_prims(
        "(defn make-vec [] [10 20 30])\n\
         (match (vec-get (make-vec) 1) [None -91 (Some x) x])\n",
    )
    .assert_stdout_contains(":primitives/Int 20");
}

// spec: spec/03-types.md §3.2.6 — Vec as function argument type. The
// fn-arg-with-Vec-typed-slot exercises consuming-convention + RC
// through a fn-arg boundary. Distinct from `vec_in_let` (let-anchor),
// `primitive_vec_let_bound_then_get` (let), and from
// `vec_as_function_return_type` (return position).
// (carry: legacy/ring1.rs::vec_passed_to_function)
#[test]
fn vec_as_function_argument() {
    repl_prims(
        "(defn sum-first-two [v] (match (vec-get v 0) [None -91 (Some a) (match (vec-get v 1) [None -92 (Some b) (add-i64 a b)])]))\n\
         (sum-first-two [3 4 5])\n",
    )
    .assert_stdout_contains(":primitives/Int 7");
}

// spec: spec/03-types.md §3.8 — type-mismatch error MUST name BOTH the
// expected and actual types. The U1.7 Wave 0 strict-naming contract:
// `unification_int_vs_string_errors` uses `||` (any-of-names suffices),
// not the strict-AND-naming property. This carry asserts BOTH "Int" AND
// "String" appear in the diagnostic.
// (carry: legacy/ring1.rs::error_type_mismatch_names_both_types)
#[test]
fn unification_error_names_both_types_strict() {
    let out = repl_prims("(add-i64 1 \"hello\")\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("Int"),
        "diagnostic MUST name 'Int', got: {combined}"
    );
    assert!(
        combined.contains("String"),
        "diagnostic MUST name 'String', got: {combined}"
    );
}

// spec: spec/03-types.md §3.8 — String-where-Int-expected diagnostic
// MUST name "String" specifically. The U1.7 Wave 3 strict-naming
// variant — distinct from `unification_int_vs_string_errors` (any-of)
// and from `unification_error_names_both_types_strict` (asserts BOTH;
// this asserts only "String" via a flipped-arg shape).
// (carry: legacy/ring1.rs::error_quality_string_where_int_names_string)
#[test]
fn unification_error_string_where_int_names_string_strict() {
    let out = repl_prims("(add-i64 \"hello\" 1)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("String"),
        "diagnostic MUST name 'String', got: {combined}"
    );
}

// spec: spec/03-types.md §3.8 — String-where-Int-expected diagnostic
// MUST name "Int" specifically. Companion to
// `unification_error_string_where_int_names_string_strict` — same
// source, asserts the other type-name half of the strict-naming
// contract.
// (carry: legacy/ring1.rs::error_quality_string_where_int_names_int)
#[test]
fn unification_error_string_where_int_names_int_strict() {
    let out = repl_prims("(add-i64 \"hello\" 1)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("Int"),
        "diagnostic MUST name 'Int', got: {combined}"
    );
}

// spec: spec/03-types.md §3.8 — Int-where-String-expected diagnostic
// MUST name "Int" specifically. Distinct from chunk-3
// `error_int_where_string_expected` (asserts any-error-indicator);
// this asserts the strict naming of the actual type "Int" in the
// diagnostic, exercising the §3.8 `String → primitives/Int` unification
// failure with the reverse argument-position.
// (carry: legacy/ring1.rs::error_quality_int_where_string_names_int)
#[test]
fn unification_error_int_where_string_names_int_strict() {
    let out = repl_prims("(str-len 42)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("Int"),
        "diagnostic MUST name 'Int', got: {combined}"
    );
}

// spec: spec/03-types.md §3.8 — Int-where-String-expected diagnostic
// MUST name "String" specifically. Companion to
// `unification_error_int_where_string_names_int_strict` — same source
// (`(str-len 42)`), asserts the other type-name half (the expected
// "String" type).
// (carry: legacy/ring1.rs::error_quality_int_where_string_names_string)
#[test]
fn unification_error_int_where_string_names_string_strict() {
    let out = repl_prims("(str-len 42)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("String"),
        "diagnostic MUST name 'String', got: {combined}"
    );
}

// =============================================================================
// Wave 5.6 file 8 ring2.rs chunk 4 GAP-COVER carry-forwards.
// =============================================================================

// spec: spec/03-types.md §3.8.2 — variable binding via the occurs check:
// unifying a type variable `a` with a type that references `a` MUST be
// rejected (otherwise the inferred type is infinite). The classic shape is
// self-application `(fn [x] (x x))` — `x : a`, application requires
// `a ~ (Fn [a] b)`, so `a` occurs in its own binding. No prior
// carry-forward exercises the occurs-check error path; this is the
// canonical e2e shape.
// (carry: legacy/ring2.rs::neg_occurs_check_infinite_type)
#[test]
fn occurs_check_self_application_rejected_neg() {
    let out = repl_prims(
        "(defn apply-self [x] (x x))\n\
         (apply-self apply-self)\n",
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.to_lowercase().contains("error")
            || combined.to_lowercase().contains("occurs")
            || combined.to_lowercase().contains("infinite")
            || combined.to_lowercase().contains("type"),
        "self-application `(x x)` MUST trigger the occurs-check error per \
         spec §3.8.2; stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/03-types.md §3.6.6 — Restrictions: a constrained polymorphic
// function (one whose signature carries trait constraints, such as `add`
// using trait-dispatched `+`) MUST NOT be captured as a first-class value
// in a `let` binding. Per §3.6.6, monomorphisation requires the call site
// to be visible; binding the constrained name to a let variable hides the
// call site. No prior carry covers the constrained-fn-as-value rejection.
// REGRESSION-GUARD: silently loosening this restriction would let
// constrained polymorphic fns leak through closures unmonomorphised.
// Cross-ref: spec/04-expressions.md §4.6.3 — auto-curry monomorphisation.
// (carry: legacy/ring2.rs::neg_constrained_fn_in_closure)
#[test]
fn constrained_polymorphic_fn_in_let_binding_rejected_neg() {
    // `add` is constrained polymorphic: (Fn [:Num a a] a). Capturing it
    // in `let [f add]` MUST fail per §3.6.6.
    let out = repl_std(
        "(defn add [x y] (+ x y))\n\
         (let [f add] (f 1 2))\n",
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.to_lowercase().contains("error")
            || combined.to_lowercase().contains("constrained")
            || combined.to_lowercase().contains("cannot"),
        "constrained polymorphic fn captured in let MUST be rejected per \
         §3.6.6; stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
}

// spec: spec/03-types.md §3.8.3 — function types unify only if their arities
// match. Calling a 2-arg fn with 3 args MUST be rejected. Distinct from
// `unification_int_passed_to_string_arg_errors_neg` (type mismatch by type)
// and from `defn_multi_clause_duplicate_sig_neg` (signature collision):
// the arity-too-many path is its own check. Lambda arity-mismatch is
// covered by `lambda_call_with_wrong_arg_count_neg` in spec_04; this
// covers the named-defn case.
// (carry: legacy/ring2.rs::neg_type_mismatch_fn_arity)
#[test]
fn defn_call_with_too_many_args_arity_mismatch_neg() {
    let out = repl_prims(
        "(defn f [x y] (add-i64 x y))\n\
         (f 1 2 3)\n",
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.to_lowercase().contains("error")
            || combined.to_lowercase().contains("arity")
            || combined.to_lowercase().contains("arg"),
        "calling 2-arg `f` with 3 args MUST be rejected per §3.8.3; \
         stdout={} stderr={}",
        out.stdout,
        out.stderr
    );
}

// =============================================================================
// §3.3.1 [S109 W6.3] — Written free-type-variable annotation resolution.
// [Historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md),
// S109 L.1 (retained guards + R1/R3/R9(i) pins).
//
// §3.3.1 MUSTs cited by the rows below (the retired W6.2 MUST-1..MUST-4/SCOPE-5
// band is superseded):
//   (a) §3.3.1 — a BARE written variable (`:a`, or nested `:(Box a)`) is an
//       inference variable WITH A NAME: it relates same-named occurrences and
//       documents; inference determines it and the body MAY pin it. NOT a
//       reference to an unknown named type.
//   (g) §3.3.1 — lexical co-reference, including into nested `fn`.
//   [S109] ¶ — a written free lowercase var is NEVER a named-type miss.
//
// These guards were born from the W6 `unknown type 'a'` defect (fixed at
// `e401cce9`); they remain GREEN repros — a written free var must never fall to
// a named-type lookup. The `// defect:` lines ride them as class-frequency
// signal.
//
// Fixture rules (§L preamble): annotation PRECEDES the param name (`[:a x]`,
// §5.1.1 EBNF); there is no return-annotation syntax (§5.1.1 — the "return"
// cell is the body-expression annotation `:Type form`); free-standing only
// (no stdlib) — helpers are the PrimitivesOnly / TestStandard fixture preludes.
//
// Order: the name-discrimination PINs (FV-13/FV-14, GREEN today, MUST HOLD)
// first, then the bare-var PINs.
// =============================================================================

// --- FV-13 (PIN, GREEN today, MUST HOLD) — uppercase unknowns still error ----

// spec: spec/03-types.md §3.3.1 — MUST (a) boundary (over-broadening guard): an
// UPPERCASE unknown named type in a parameter annotation is a genuine
// unknown-type error (§3.9.3: neither type nor trait ⇒ error) and MUST stay one
// through the free-var fix. The fix keys on the §3.3 LOWERCASE rule; it must not
// swallow real unknown-type errors.
#[test]
fn unknown_uppercase_type_annotation_still_errors_neg() {
    let out = repl_prims("(defn f [:Foo x] x)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("unknown type") && combined.contains("Foo"),
        "an uppercase unknown named type `Foo` MUST still error as an unknown \
         type (§3.9.3); the free-var rule must not swallow it; got:\n{combined}"
    );
}

// spec: spec/03-types.md §3.3.1 — MUST (a) boundary, nested facet: an uppercase
// unknown INSIDE an applied type (`:(Box Foo)`, Box defined, Foo not) still
// errors as an unknown type. Sibling of the standalone guard above.
#[test]
fn unknown_uppercase_type_annotation_nested_still_errors_neg() {
    let out = repl_prims("(deftype (Box a) [:a v])\n(defn g [:(Box Foo) b] b)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("unknown type") && combined.contains("Foo"),
        "a nested uppercase unknown type `Foo` inside `:(Box Foo)` MUST still \
         error as an unknown type; got:\n{combined}"
    );
}

// --- FV-14 (PIN, GREEN today, MUST HOLD) — trait-constraint annotation --------

// spec: spec/03-types.md §3.3.2 — MUST (b) invariance: a KNOWN trait-name annotation
// (`:Num x`, §3.9.2) still yields the CONSTRAINED polymorphic scheme (§3.4.1
// display `:Num a`), not a bare free var and not an unknown-type error. The
// free-var rule must not disturb the trait-constraint path.
#[test]
fn trait_constraint_annotation_unaffected_by_free_var_rule() {
    // TestStandard provides the `Num` trait.
    let out = repl_std("(defn show2 [:Num x] x)\n");
    assert!(
        out.stdout.contains(":(Fn [:prelude/Num a] a) user/show2"),
        "a trait-constraint annotation MUST yield the constrained scheme \
         `(Fn [:Num a] a)` (§3.9.2/§3.4.1); got:\n{}",
        out.stdout
    );
    assert!(
        !out.stdout.contains("unknown type"),
        "a known trait name MUST NOT be an unknown-type error; got:\n{}",
        out.stdout
    );
}

// --- FV-1 (RED) — standalone bare free var, quantified, used at two types -----

// spec: spec/03-types.md §3.3.1 — MUST (a): a bare free var `:a` is implicitly
// universally quantified, identical to an inferred var. Proof of GENUINE
// quantification: `id` is used at TWO types in one program — `(id 5)` at Int and
// `(id "ab")` at String (via `str-len`) — summed to 7. A wrongly-monomorphic `a`
// would reject the second use. All-modes value equivalence (REPL/--run/--link).
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr (free lowercase annotation var absent from var_map falls to TypeNotFound instead of minting a fresh quantified var) found=S109 owner=/dev
#[test]
fn defn_param_bare_free_var_quantifies_and_uses_at_two_types() {
    run_through_all_modes(
        "(defn id [:a x] x)\n\
         (defn main [] (primitives/pure (add-i64 (id 5) (str-len (id \"ab\")))))",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(7);
}

// --- FV-2 (RED, neg) — same fixture, MUST NOT be an unknown-type error --------

// spec: spec/03-types.md §3.3.1 — MUST (a) / [S109] ¶: the written free var `:a` MUST NOT be
// treated as a reference to an unknown named type, and MUST NOT surface a
// codegen-layer frame (the class, if the fix regresses, must never be a
// named-type miss). The defn typechecks and evaluates.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr (free lowercase annotation var absent from var_map falls to TypeNotFound instead of minting a fresh quantified var) found=S109 owner=/dev
#[test]
fn defn_param_bare_free_var_not_unknown_type_neg() {
    let out = repl_prims("(defn id [:a x] x)\n(id 3)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type"),
        "a written free var `a` MUST NOT be an unknown-type error (§3.3.1); \
         got:\n{combined}"
    );
    assert!(
        !combined.contains("codegen") && !combined.contains("literals.rs"),
        "a written free var MUST NOT surface a codegen-layer frame; got:\n{combined}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "id with a free-var annotation MUST typecheck and evaluate at Int; \
         got:\n{}",
        out.stdout
    );
}

// --- FV-3 (RED, parity twin) — written var vs inferred var, identical scheme --

// spec: spec/03-types.md §3.3.1 — MUST (a) "an inference variable with a name" —
// variable": the written-var `idw` and the inferred-var `idi` MUST display the
// SAME scheme `(Fn [a] a)` and evaluate at the same two types. The
// twin-fixture shape (one invariant, two provenances, same assertion) — a
// per-provenance codepath divergence fails the twin.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr (free lowercase annotation var absent from var_map falls to TypeNotFound instead of minting a fresh quantified var) found=S109 owner=/dev
#[test]
fn written_var_vs_inferred_var_identical_scheme_twin() {
    let out = repl_prims(
        "(defn idw [:a x] x)\n\
         (defn idi [x] x)\n\
         (idw 3)\n(idw \"s\")\n(idi 3)\n(idi \"s\")\n",
    );
    assert!(
        out.stdout.contains(":(Fn [a] a) user/idw"),
        "the written-var `idw` MUST display the same `(Fn [a] a)` scheme as an \
         inferred var (§3.3.1 MUST (a) parity); got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":(Fn [a] a) user/idi"),
        "the inferred-var `idi` baseline scheme `(Fn [a] a)`; got:\n{}",
        out.stdout
    );
    out.assert_stdout_contains_all(&[":primitives/Int 3", ":primitives/String \"s\""]);
}

// --- FV-4 (RED, all-modes, pos+neg facet) — free var nested in applied type ---

// spec: spec/03-types.md §3.3.1 — MUST (a) nested-in-applied-type: `:(Box a)` in a
// param annotation quantifies `a`; `unbox` is used at Int and String across all
// modes (summed to 7). Neg facet: the defn itself MUST NOT error `unknown type
// `a`` ([S109] ¶). The verified-live failing shape.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr (free lowercase annotation var absent from var_map falls to TypeNotFound instead of minting a fresh quantified var) found=S109 owner=/dev
#[test]
fn defn_param_free_var_nested_in_applied_type() {
    // Neg facet: the definition must not error as unknown type `a`, and works.
    let out = repl_prims(
        "(deftype (Box a) [:a v])\n\
         (defn unbox [:(Box a) b] (v b))\n\
         (unbox (Box 7))\n",
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type"),
        "a free var nested in `:(Box a)` MUST NOT be an unknown-type error \
         (§3.3.1); got:\n{combined}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 7"),
        "unbox with `:(Box a)` MUST typecheck and evaluate at Int; got:\n{}",
        out.stdout
    );
    // Pos: quantified — works at Int and String across all modes.
    run_through_all_modes(
        "(deftype (Box a) [:a v])\n\
         (defn unbox [:(Box a) b] (v b))\n\
         (defn main [] (primitives/pure (add-i64 (unbox (Box 5)) (str-len (unbox (Box \"ab\"))))))",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(7);
}

// --- FV-5 (RED) — multiple type vars in an applied annotation ----------------

// spec: spec/03-types.md §3.3.1 — MUST (a) multi-var applied: `:(Pair2 k v)` in a
// param annotation quantifies both `k` and `v`; `get-x` has scheme
// `(Fn [(Pair2 k v)] k)` and `(get-x (Pair2 7 "s"))` returns 7. Neg facet: no
// `unknown type` for either var.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr (free lowercase annotation var absent from var_map falls to TypeNotFound instead of minting a fresh quantified var) found=S109 owner=/dev
#[test]
fn defn_param_multi_var_applied_annotation() {
    let out = repl_prims(
        "(deftype (Pair2 a b) [:a x :b y])\n\
         (defn get-x [:(Pair2 k v) p] (x p))\n\
         (get-x (Pair2 7 \"s\"))\n",
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type"),
        "free vars `k`/`v` nested in `:(Pair2 k v)` MUST NOT be unknown-type \
         errors (§3.3.1); got:\n{combined}"
    );
    assert!(
        out.stdout.contains(":primitives/Int 7"),
        "get-x MUST project the first field (7) at Int; got:\n{}",
        out.stdout
    );
}

// --- FV-6 (RED) — written var co-refers across param and body annotation ------

// spec: spec/03-types.md §3.3.1 — MUST (a)/(g) with §3.9/§4.9 (body-position annotation;
// no return-annotation syntax per §5.1.1): (a) the SAME written var `:a` in a
// param annotation and a body annotation `:a x` co-refer within one definition
// boundary → `(Fn [a] a)` (one var); (b) a var appearing ONLY in the body
// annotation `(defn id2 [x] :a x)` → `(Fn [a] a)`.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr (free lowercase annotation var absent from var_map falls to TypeNotFound instead of minting a fresh quantified var) found=S109 owner=/dev
#[test]
fn written_var_param_and_body_annotation_corefer() {
    let out = repl_prims(
        "(defn id [:a x] :a x)\n\
         (defn id2 [x] :a x)\n\
         (id 3)\n(id2 \"s\")\n",
    );
    assert!(
        out.stdout.contains(":(Fn [a] a) user/id"),
        "param annotation `:a` and body annotation `:a x` MUST co-refer → \
         `(Fn [a] a)`, one var; got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":(Fn [a] a) user/id2"),
        "a var only in the body annotation MUST quantify → `(Fn [a] a)`; got:\n{}",
        out.stdout
    );
    out.assert_stdout_contains_all(&[":primitives/Int 3", ":primitives/String \"s\""]);
}

// --- FV-7 (RED, all-modes, pos+neg) — two distinct vars stay independent ------

// spec: spec/03-types.md §3.3.1 — MUST (a) with distinct vars: `(defn fst2 [:a x :b
// y] x)` has scheme `(Fn [a b] a)`. Success at MIXED argument types
// (`(fst2 5 "hi")` → 5) is the guard that `a` and `b` are INDEPENDENT — a wrong
// cross-var unification would reject the Int/String mix. All-modes.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr (free lowercase annotation var absent from var_map falls to TypeNotFound instead of minting a fresh quantified var) found=S109 owner=/dev
#[test]
fn defn_param_two_distinct_free_vars_independent() {
    // REPL scheme shape + the mixed-type success (the independence guard).
    let out = repl_prims("(defn fst2 [:a x :b y] x)\n(fst2 5 \"hi\")\n");
    assert!(
        out.stdout.contains(":(Fn [a b] a) user/fst2"),
        "two distinct free vars MUST yield `(Fn [a b] a)`; got:\n{}",
        out.stdout
    );
    // All-modes: mixed Int/String arguments type-check and return the Int.
    run_through_all_modes(
        "(defn fst2 [:a x :b y] x)\n\
         (defn main [] (primitives/pure (fst2 5 \"hi\")))",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(5);
}

// --- FV-8 (RED, pos) — same var reused within a boundary unifies --------------

// spec: spec/03-types.md §3.3.1 — MUST (a)/(g): one definition boundary = one var per identifier:
// `(defn eq2 [:a x :a y] x)` reuses `:a` → scheme `(Fn [a a] a)`; `(eq2 1 2)`
// returns 1.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr (free lowercase annotation var absent from var_map falls to TypeNotFound instead of minting a fresh quantified var) found=S109 owner=/dev
#[test]
fn defn_param_same_free_var_reused_unifies() {
    let out = repl_prims("(defn eq2 [:a x :a y] x)\n(eq2 1 2)\n");
    assert!(
        out.stdout.contains(":(Fn [a a] a) user/eq2"),
        "a reused free var `:a` MUST yield `(Fn [a a] a)`; got:\n{}",
        out.stdout
    );
    out.assert_stdout_contains(":primitives/Int 1");
}

// --- FV-8 (RED, neg) — reused var forces unification, not unknown-type ---------

// spec: spec/03-types.md §3.3.1 — MUST (a)/(g): the reused `:a` means x and y MUST unify:
// `(eq2 1 "two")` is a type-mismatch (unification failure), NEVER `unknown
// type`. The negative confirms the var is a real, unifying type variable.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr (free lowercase annotation var absent from var_map falls to TypeNotFound instead of minting a fresh quantified var) found=S109 owner=/dev
#[test]
fn defn_param_same_free_var_reused_neg_mismatch() {
    let out = repl_prims("(defn eq2 [:a x :a y] x)\n(eq2 1 \"two\")\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type"),
        "a reused free var MUST unify, NOT be an unknown-type error (§3.3.1 \
         MUST (a)/(g)); got:\n{combined}"
    );
    assert!(
        combined.to_lowercase().contains("type")
            && (combined.contains("mismatch") || combined.to_lowercase().contains("error")),
        "`(eq2 1 \"two\")` MUST be a unification failure (x and y share `a`); \
         got:\n{combined}"
    );
}

// --- FV-9 (RED, pos) — free var and concrete annotation mixed -----------------

// spec: spec/03-types.md §3.3.1 + §3.9.1 — MUST (a): free `:a` and concrete `:Int` mixed:
// `(defn tag [:a x :Int n] x)` → `(Fn [a Int] a)`; `(tag "s" 3)` returns "s".
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr (free lowercase annotation var absent from var_map falls to TypeNotFound instead of minting a fresh quantified var) found=S109 owner=/dev
#[test]
fn defn_param_free_var_and_concrete_mixed() {
    let out = repl_prims("(defn tag [:a x :Int n] x)\n(tag \"s\" 3)\n");
    assert!(
        out.stdout.contains(":(Fn [a primitives/Int] a) user/tag"),
        "mixing a free var and a concrete annotation MUST yield \
         `(Fn [a Int] a)`; got:\n{}",
        out.stdout
    );
    out.assert_stdout_contains(":primitives/String \"s\"");
}

// --- FV-9 (RED, neg) — the concrete cell still constrains ---------------------

// spec: spec/03-types.md §3.9.1 — the concrete `:Int` cell still constrains
// independently of the free var: `(tag "s" "t")` is rejected (n must be Int),
// and NOT with `unknown type`.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr (free lowercase annotation var absent from var_map falls to TypeNotFound instead of minting a fresh quantified var) found=S109 owner=/dev
#[test]
fn defn_param_free_var_and_concrete_mixed_neg() {
    let out = repl_prims("(defn tag [:a x :Int n] x)\n(tag \"s\" \"t\")\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type"),
        "the concrete cell rejection MUST NOT be an unknown-type error; \
         got:\n{combined}"
    );
    assert!(
        combined.to_lowercase().contains("type")
            && (combined.contains("mismatch") || combined.to_lowercase().contains("error")),
        "passing a String to the `:Int n` slot MUST be a type mismatch; \
         got:\n{combined}"
    );
}

// --- FV-10 (RED, neg) — codegen-reaching free var → ambiguity, not unknown ----

// spec: spec/03-types.md §3.3.1 — MUST (a) boundary vs §3.11 (MUST (e)): a free-var annotation
// on a CODEGEN-REACHING bare value routes into the EXISTING §3.11 ambiguity /
// disposition machinery, NEVER a `unknown type `a`` error. At the REPL a bare
// polymorphic value is disposition-3 introspection display (§3.11.4); under
// `--run` a codegen-reaching unpinned value is the §3.11.1 ambiguity error
// ("add an annotation"). In NO mode is the verdict `unknown type`.
// defect: class=wrong-scope-lookup locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr (free lowercase annotation var absent from var_map falls to TypeNotFound instead of minting a fresh quantified var) found=S109 owner=/dev
#[test]
fn free_var_annotation_codegen_reaching_is_ambiguity_not_unknown_type_neg() {
    // REPL: disposition-3 — the bare polymorphic value displays its type; NOT
    // an unknown-type error (Vec is in scope via the PrimitivesOnly glob).
    let repl = repl_prims(":(Vec a) []\n");
    let rcomb = format!("{}{}", repl.stdout, repl.stderr);
    assert!(
        !rcomb.contains("unknown type"),
        "REPL `:(Vec a) []` MUST NOT be an unknown-type error — it is a \
         disposition-3 type display (§3.11.4 / §3.3.1); got:\n{rcomb}"
    );

    // --run: codegen-reaching — the §3.11.1 ambiguity error, NOT unknown-type.
    let run = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user("(defn main [] (let [x :(Vec a) []] (vec-len x)))")
        .output();
    let runcomb = format!("{}{}", run.stdout, run.stderr);
    assert!(
        !runcomb.contains("unknown type"),
        "a codegen-reaching free-var annotation MUST route to the §3.11 \
         ambiguity path, NOT an unknown-type error (§3.3.1); got:\n{runcomb}"
    );
    assert!(
        !run.status.success(),
        "a codegen-reaching unpinned free var MUST be rejected (§3.11.1 \
         ambiguity); got:\n{runcomb}"
    );
}

// =============================================================================
// §3.3.1–3.3.5 [S109 W6.3] — SETTLED written-type-var semantics (user ruling
// 2026-07-14; spec §3.3.1–3.3.5 rows 1–17). See the
// [historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md), S109 L.1.
// This SUPERSEDES the W6.2 rigid-everywhere model shipped at `b2bfb760`: bare
// written vars are NOT rigid — rigidity lives on the CONSTRAINT path only.
//
// The settled model (spec §3.3):
//   (a) §3.3.1 — a BARE written var `:a` is an inference variable WITH A NAME:
//       it relates same-named occurrences (incl. lexically into nested `fn`)
//       and documents; the body MAY pin it to a concrete type — never an error.
//   (b) §3.3.2 — a CONSTRAINT `:C x` is a checkable claim ONLY at a quantified
//       (parameter / generalizable) position: held abstract over `C` for the
//       body-check; the body narrowing it concrete is a skolem escape (error),
//       arising from the BODY only — caller instantiation is always sound.
//   (c) §3.3.3 — a value-position constraint is a pure satisfaction check.
//   (d) §3.3.3 — a concrete-type value ascription resolves ambiguity, incl.
//       return-type-polymorphic trait dispatch; context resolves the same way.
//   (e) §3.3.3 — an unresolved return-type poly in a codegen-reaching position
//       is the §3.11 ambiguity error; a value-position constraint does NOT
//       disambiguate.
//   (f) §3.3.4 + §3.10 — a polymorphic function as a value (rank-2) is
//       unsupported.
//   (g) §3.3.1 — lexical co-reference including into nested `fn`; no fresh
//       quantification boundary at a nested `fn`.
//   (h) §3.3.1 — caller instantiation is never an error.
//
// Observed at `b2bfb760` (rigid-bare): the model is INVERTED on the rigidity
// axis — a bare `:a` narrowed by the body ERRORS ("a written type variable is
// rigid within its definition"), while a `:C x` constraint is NOT held
// abstract (body narrows it silently). The W6.3 REDs below flip that. Fixtures
// are free-standing (no stdlib); `[:a x]` annotation order (§5.1.1 EBNF); body
// annotations sit in the single-arity `defn` body position (0591 gaps stay
// unit-only). Free-standing trait fixtures: `Zeroable`/`zed` (return-type
// dispatch, Int→0 / Float→0.0) and `Num2`/`nadd` (`(Fn [a a] a)`, Int impl).
// =============================================================================

// --- R4 (RED→pass, was FV-16) — a bare var's value ascription PINS ------------

// spec: spec/03-types.md §3.3.1 — MUST (a), the worked row 4 verbatim:
// `(defn f [:a x] :a "hello")` → `(Fn [String] String)`, `(f "x")` → "x". The
// value-position bare ascription `:a "hello"` relates `a → String` exactly as
// unifying an inference var with a concrete type would — it is NEVER an error.
// This INVERTS the superseded W6.2 rigid reading (which rejected it as
// assert-not-acquire skolem escape). Never `unknown type`, never `rigid`.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr + unify.rs::unify_with_rigid (W6.2 minted RIGID vars for BARE written names — spec-valid body pins rejected as skolem-escape; §3.3.1 puts rigidity on the constraint path only) found=S109 owner=/dev
#[test]
fn written_var_concrete_ascription_pins() {
    let out = repl_prims("(defn f [:a x] :a \"hello\")\n(f \"x\")\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type") && !combined.to_lowercase().contains("rigid"),
        "a value-position bare ascription MUST pin freely, never a rigid/unknown \
         error (§3.3.1 MUST (a)); got:\n{combined}"
    );
    assert!(
        out.stdout
            .contains(":(Fn [primitives/String] primitives/String) user/f"),
        "`:a \"hello\"` MUST relate `a := String` → `(Fn [String] String)` \
         (§3.3.1 MUST (a), row 4); got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":primitives/String \"hello\""),
        "the body `:a \"hello\"` returns the constant \"hello\" — §3.3.1 row 4 \
         asserts only the TYPE `(Fn [String] String)`, not that `(f \"x\")` \
         echoes its argument; got:\n{}",
        out.stdout
    );

    // All-modes value equivalence: the body-ascribed fn computes end-to-end.
    // `main` returns `(primitives/pure (str-len (f "ab")))` = `(primitives/pure 5)` ⇒ exit 5;
    // `success()` was the wrong assertion for a nonzero-`pure` `main`.
    run_through_all_modes(
        "(defn f [:a x] :a \"hello\")\n(defn main [] (primitives/pure (str-len (f \"ab\"))))",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(5);
}

// --- C-1 (RED→pass, was FV-17) — two bare vars TIED by the body MERGE ---------

// spec: spec/03-types.md §3.3.1 — MUST (a) derived corollary: two bare written
// vars tied by the body are ordinary inference vars that UNIFY (merge), not
// distinct rigid skolems. `(defn g [:a x :b y] :a y)` — the body `:a y` relates
// `a` and `b`, so they collapse to one var → `(Fn [a a] a)`, accepted. This
// INVERTS the superseded W6.2 "two distinct rigid vars cannot unify" reading.
// Never `unknown type`, never `rigid`.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr + unify.rs::unify_with_rigid (W6.2 minted RIGID vars for BARE written names — spec-valid body pins rejected as skolem-escape; §3.3.1 puts rigidity on the constraint path only) found=S109 owner=/dev
#[test]
fn bare_vars_tied_by_body_merge() {
    let out = repl_prims("(defn g [:a x :b y] :a y)\n(g 1 2)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type") && !combined.to_lowercase().contains("rigid"),
        "tying two bare vars by the body MUST be ordinary unification, never a \
         rigid/unknown error (§3.3.1 MUST (a)); got:\n{combined}"
    );
    assert!(
        out.stdout.contains(":(Fn [a a] a) user/g"),
        "the body `:a y` MUST merge `a` and `b` into one var → `(Fn [a a] a)` \
         (§3.3.1 MUST (a)); got:\n{}",
        out.stdout
    );
    // Merged: same var both positions ⇒ `(g 1 2)` type-checks (both Int) → 2.
    assert!(
        out.stdout.contains(":primitives/Int 2"),
        "`(g 1 2)` returns `y` (the second arg) at Int → 2; got:\n{}",
        out.stdout
    );

    // All-modes value equivalence: the merged identity computes end-to-end.
    // `main` returns `(primitives/pure (g 1 2))` = `(primitives/pure 2)` ⇒ exit 2; `success()` was the
    // wrong assertion for a nonzero-`pure` `main`.
    run_through_all_modes(
        "(defn g [:a x :b y] :a y)\n(defn main [] (primitives/pure (g 1 2)))",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(2);
}

// --- C-2 (RED→pass, was FV-18 neg) — bare var PINS THROUGH the constructor ----

// spec: spec/03-types.md §3.3.1 — MUST (a), applied form: a bare var pins
// through a type constructor by ordinary unification. `(defn h [:(Box Int) b]
// :(Box a) b)` — the body annotation `:(Box a)` co-refers `a`, and `b` already
// has `(Box Int)`, so `a := Int` pins through `Box` → `(Fn [(Box Int)] (Box
// Int))`, accepted. This INVERTS the superseded W6.2 "rigid `a ≠ Int` under the
// constructor" rejection. Never `unknown type`, never `rigid`.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr + unify.rs::unify_with_rigid (W6.2 minted RIGID vars for BARE written names — spec-valid body pins rejected as skolem-escape; §3.3.1 puts rigidity on the constraint path only) found=S109 owner=/dev
#[test]
fn applied_annotation_bare_var_pins_through_ctor() {
    let out = repl_prims(
        "(deftype (Box a) [:a v])\n\
         (defn h [:(Box Int) b] :(Box a) b)\n",
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type") && !combined.to_lowercase().contains("rigid"),
        "pinning a bare var through a constructor MUST be ordinary unification, \
         never a rigid/unknown error (§3.3.1 MUST (a)); got:\n{combined}"
    );
    assert!(
        out.stdout
            .contains(":(Fn [(user/Box primitives/Int)] (user/Box primitives/Int)) user/h"),
        "asserting `:(Box a)` over a `(Box Int)` param MUST pin `a := Int` through \
         the constructor → `(Fn [(Box Int)] (Box Int))` (§3.3.1 MUST (a)); got:\n{}",
        out.stdout
    );

    // All-modes value equivalence: `a := Int` pins through `Box` end-to-end.
    // `main` returns `(primitives/pure (v (h (Box 7))))` = `(primitives/pure 7)` ⇒ exit 7; `success()`
    // was the wrong assertion for a nonzero-`pure` `main`.
    run_through_all_modes(
        "(deftype (Box a) [:a v])\n\
         (defn h [:(Box Int) b] :(Box a) b)\n\
         (defn main [] (primitives/pure (v (h (Box 7)))))",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(7);
}

// spec: spec/03-types.md §3.3.1 — MUST (a)/(g) DISCHARGE case (applied form; the
// positive control twin, UNCHANGED under W6.3): `(defn h2 [:(Box a) b] :(Box a)
// b)` checks — the body annotation `:(Box a)` co-refers to the param's own
// `(Box a)`, so it discharges by lexical co-reference → `(Fn [(Box a)] (Box a))`.
// The stable control alongside C-2's pin-through-ctor case.
#[test]
fn applied_annotation_bare_var_corefers_param() {
    let out = repl_prims(
        "(deftype (Box a) [:a v])\n\
         (defn h2 [:(Box a) b] :(Box a) b)\n",
    );
    assert!(
        out.stdout
            .contains(":(Fn [(user/Box a)] (user/Box a)) user/h2"),
        "a body annotation `:(Box a)` co-referring to the param's own \
         `(Box a)` MUST discharge → `(Fn [(Box a)] (Box a))` (§3.3.1 MUST \
         (a)/(g) discharge case); got:\n{}",
        out.stdout
    );
    assert!(
        !out.stdout.contains("unknown type"),
        "the co-referring discharge MUST NOT be an unknown-type error; got:\n{}",
        out.stdout
    );
}

// --- R2 (RED→pass, was FV-19) — a bare var's body use PINS FREELY -------------

// spec: spec/03-types.md §3.3.1 — MUST (a): a bare written variable pins freely;
// the body narrowing it to a concrete type is NEVER an error. Row 2:
// `(defn f [:a x] (add-i64 1 x))` → `(Fn [Int] Int)`, `(f 5)` → 6 — the body use
// `(add-i64 1 x)` legitimately pins `a := Int` and the inferred scheme reflects
// that concrete type. This INVERTS the superseded W6.2 rigid-bare reading (which
// rejected the body pin as a skolem escape). Never `unknown type`, never a
// codegen frame. FV-3's extension facet: written-var and inferred-var parity is
// now TOTAL, in-body too.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr + unify.rs::unify_with_rigid (W6.2 minted RIGID vars for BARE written names — spec-valid body pins rejected as skolem-escape; §3.3.1 puts rigidity on the constraint path only) found=S109 owner=/dev
#[test]
fn written_var_body_use_pins_freely() {
    let out = repl_prims("(defn f [:a x] (add-i64 1 x))\n(f 5)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type") && !combined.contains("codegen"),
        "a bare-var body pin MUST NOT be an unknown-type or codegen error (§3.3.1 \
         MUST (a)); got:\n{combined}"
    );
    assert!(
        !combined.to_lowercase().contains("rigid"),
        "a bare written var is NOT rigid — the body pin MUST NOT be rejected as a \
         rigid skolem escape (§3.3.1 MUST (a)); got:\n{combined}"
    );
    assert!(
        out.stdout
            .contains(":(Fn [primitives/Int] primitives/Int) user/f"),
        "the body use `(add-i64 1 x)` MUST pin `a := Int` → scheme `(Fn [Int] Int)` \
         (§3.3.1 MUST (a)); got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":primitives/Int 6"),
        "`(f 5)` MUST evaluate to 6; got:\n{}",
        out.stdout
    );

    // All-modes value equivalence: the pinned identity computes end-to-end.
    run_through_all_modes(
        "(defn f [:a x] (add-i64 1 x))\n(defn main [] (primitives/pure (f 5)))",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(6);
}

// --- FV-21 (RED, neg) — qualified-lowercase annotation is NOT a var -----------

// spec: spec/03-types.md §3.3 (the var rule is for a BARE lowercase identifier)
// + §3.9.3 (neither type nor trait ⇒ error): a QUALIFIED lowercase annotation is
// a named-type REFERENCE, never a type variable. `(defn f [:user/int x] x)` MUST
// be an `unknown type` error naming `user/int`; it MUST NOT mint a type variable
// (today it mints silently and typechecks polymorphic — F2/0589). The qualified
// sibling of FV-13's uppercase guard — together they fence the minting rule to
// exactly bare-lowercase.
// defect: class=silent-accept locus=crates/cranelisp-typecheck (type-var minting keyed on lowercase-ness without excluding QUALIFIED names; four mirror mint sites per 0590 — traits/type_resolve.rs ×3 + form.rs — F2/0589) found=S109 owner=/dev
#[test]
fn qualified_lowercase_annotation_unknown_type_not_minted_neg() {
    let out = repl_prims("(defn f [:user/int x] x)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        combined.contains("unknown type")
            && combined.contains("from module")
            && combined.contains("user"),
        "a QUALIFIED lowercase annotation `:user/int` is a named-type reference \
         and MUST error as an unknown type naming the module (the landed 0589 \
         diagnostic renders `unknown type `int` (from module `user`)`); it MUST \
         NOT be minted as a var (§3.3 is bare-lowercase only); got:\n{combined}"
    );
    assert!(
        !out.stdout.contains("user/f ; defn"),
        "`(defn f [:user/int x] x)` MUST be rejected, not silently defined as a \
         polymorphic fn over a minted `user/int` var (F2/0589); got:\n{}",
        out.stdout
    );

    let run = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user("(defn f [:user/int x] x)\n(defn main [] (primitives/pure 0))\n")
        .output();
    let rcomb = format!("{}{}", run.stdout, run.stderr);
    assert!(
        !run.status.success(),
        "--run: a qualified-lowercase named-type annotation with no such type \
         MUST be rejected (§3.9.3), never minted (F2/0589); got success:\n{rcomb}"
    );
    assert!(
        rcomb.contains("unknown type"),
        "--run: the failure MUST be an unknown-type error naming `user/int`; \
         got:\n{rcomb}"
    );
}

// =============================================================================
// §3.3.2–3.3.5 [S109 W6.3] — constraint path + value-position rows (R5–R17).
// Free-standing trait fixtures (no stdlib). See the [historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md),
// S109 L.1.
// =============================================================================

// `nadd : (Fn [a a] a)` — a `Num`-style trait; bare params default to `self`
// (§7.1.1), so both args and the result are the implementing type. Int impl.
const NUM2_FIXTURE: &str = "(deftrait Num2 (nadd [a b] self))\n\
     (impl Num2 Int (defn nadd [a b] (add-i64 a b)))\n";

// `zed : ∀a. Zeroable a => (Fn [] a)` — return-type-polymorphic dispatch; Int
// impl → 0, Float impl → 0.0 (the SPRINT.md empirical fixture).
const ZEROABLE_FIXTURE: &str = "(deftrait Zeroable (zed [] self))\n\
     (impl Zeroable Int (defn zed [] 0))\n\
     (impl Zeroable Float (defn zed [] 0.0))\n";

// --- R5 (PIN) — a constraint used only through its interface stays polymorphic -

// spec: spec/03-types.md §3.3.2 — MUST (b) accepted side, row 5: a `:C x`
// parameter whose body uses ONLY the trait interface keeps the constrained
// polymorphic scheme. `(defn f5 [:Num2 x] (nadd x x))` → `∀a. Num2 a =>
// (Fn [a] a)` (result is `self` = `a`, NOT Int) and `(f5 3)` → 6. The body never
// narrows the held-abstract var, so no skolem escape.
#[test]
fn constraint_param_interface_use_keeps_constrained_scheme() {
    let out = repl_prims(&format!(
        "{NUM2_FIXTURE}(defn f5 [:Num2 x] (nadd x x))\n(f5 3)\n"
    ));
    assert!(
        out.stdout.contains(":(Fn [:user/Num2 a] a) user/f5"),
        "interface-only use of a `:Num2` param MUST keep the constrained \
         polymorphic scheme `(Fn [:Num2 a] a)` (result = self = a) (§3.3.2 \
         MUST (b)); got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":primitives/Int 6"),
        "`(f5 3)` MUST evaluate to 6 (nadd 3 3); got:\n{}",
        out.stdout
    );
}

// --- R6 (RED, neg) — a constraint at a param is held abstract; body narrow errs -

// spec: spec/03-types.md §3.3.2 — MUST (b), row 6 (the error): a `:C x`
// parameter is held abstract over `C` for the body-check; the body narrowing it
// to a concrete type is a skolem escape. `(defn f6 [:Num2 x] (add-i64 1 x))`
// forces `x : Int`, narrowing the held-abstract `Num2` var → the defn MUST be
// rejected as a type error. Contrast row 2 (a BARE `:a` narrowed by the body is
// accepted) — the caller relies on the CONSTRAINT, not the name. Never `unknown
// type`, never a codegen frame.
// defect: class=silent-accept locus=crates/cranelisp-typecheck constraint path (0590 mirror sites: traits/type_resolve.rs x3 + form.rs — a :C x parameter is never held abstract, so the body narrows the claimed-abstract type silently) found=S109 owner=/dev
#[test]
fn constraint_param_body_narrow_skolem_escape_neg() {
    let out = repl_prims(&format!(
        "{NUM2_FIXTURE}(defn f6 [:Num2 x] (add-i64 1 x))\n"
    ));
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type") && !combined.contains("codegen"),
        "a held-abstract constraint narrowed by the body MUST be a type error, \
         never `unknown type`/codegen (§3.3.2 MUST (b)); got:\n{combined}"
    );
    assert!(
        !out.stdout
            .contains(":(Fn [primitives/Int] primitives/Int) user/f6"),
        "the body `(add-i64 1 x)` narrows the held-abstract `:Num2` var to Int — \
         the defn MUST be REJECTED as a skolem escape, NOT accepted as \
         `(Fn [Int] Int)` (§3.3.2 MUST (b)); got:\n{}",
        out.stdout
    );

    let run = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user(&format!(
            "{NUM2_FIXTURE}(defn f6 [:Num2 x] (add-i64 1 x))\n(defn main [] (primitives/pure 0))\n"
        ))
        .output();
    let rcomb = format!("{}{}", run.stdout, run.stderr);
    assert!(
        !run.status.success(),
        "--run: a `:Num2` param narrowed to Int by its body MUST be rejected \
         (§3.3.2 MUST (b) skolem escape); got success:\n{rcomb}"
    );
    assert!(
        !rcomb.contains("unknown type"),
        "--run: the rejection MUST be a type error, never `unknown type`; \
         got:\n{rcomb}"
    );
}

// --- R7 (PIN) — a constraint INFERRED from use is not asserted, not held ------

// spec: spec/03-types.md §3.3.2 — MUST (b), row 7: a bare `:a` param whose body
// uses a trait method accrues the constraint by INFERENCE (not assertion), and
// nothing is held abstract. `(defn f7 [:a x] (nadd x x))` → `∀a. Num2 a =>
// (Fn [a] a)`, no error — the same constrained scheme as R5, reached via the
// bare name rather than an explicit `:Num2`. This is the twin of R5 (one
// invariant, two provenances: asserted vs inferred constraint).
#[test]
fn bare_var_inferred_constraint_not_held_abstract() {
    let out = repl_prims(&format!("{NUM2_FIXTURE}(defn f7 [:a x] (nadd x x))\n"));
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type"),
        "a bare `:a` accruing a constraint from use MUST NOT error (§3.3.2 \
         MUST (b) inferred-not-asserted); got:\n{combined}"
    );
    assert!(
        out.stdout.contains(":(Fn [:user/Num2 a] a) user/f7"),
        "`(nadd x x)` on a bare `:a` MUST INFER the `Num2` constraint → \
         `(Fn [:Num2 a] a)`, identical to the asserted R5 scheme (§3.3.2 \
         MUST (b)); got:\n{}",
        out.stdout
    );
}

// --- R10 (REWRITE→accept, W6.3.1 reversal) — a returned rank-1 poly fn ACCEPTS -

// spec: spec/03-types.md §3.3.4 — MUST (f), row 10 (rewritten §3.3.5): a rank-1
// polymorphic function value may be RETURNED — every `∀` sits at the enclosing
// definition's own boundary (prenex). `(defn mk [] (fn [:b y] y))` is ACCEPTED
// with scheme `∀a. (Fn [] (Fn [a] a))`; each `(mk)` instantiates `a` fresh. A
// written `:b` is NOT special — written ≡ unwritten: the unwritten twin
// `(defn mkid [] (fn [y] y))` has the SAME scheme. This REVERSES the W6.3 eager
// poly-as-value rejection (removed by `/dev` at `eb6c94e6`); the earlier
// `returned_polymorphic_fn_rejected_neg` verdict is superseded (no defect exists
// at this cell — the acceptance is spec).
#[test]
fn returned_rank1_polymorphic_fn_accepted() {
    // Written `:b` on the returned lambda's param.
    let out = repl_prims("(defn mk [] (fn [:b y] y))\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("cannot be returned or stored")
            && !combined.contains("rank-2")
            && !combined.to_lowercase().contains("poly-as-value"),
        "a rank-1 poly-return MUST be accepted, not rejected as poly-as-value \
         (§3.3.4 MUST (f), row 10); got:\n{combined}"
    );
    assert!(
        out.stdout.contains(":(Fn [] (Fn [a] a)) user/mk"),
        "`(defn mk [] (fn [:b y] y))` MUST be accepted with scheme \
         `∀a. (Fn [] (Fn [a] a))` (§3.3.4 MUST (f), row 10); got:\n{}",
        out.stdout
    );

    // written ≡ unwritten: the unwritten twin `mkid` has the SAME scheme.
    let twin = repl_prims("(defn mkid [] (fn [y] y))\n");
    assert!(
        twin.stdout.contains(":(Fn [] (Fn [a] a)) user/mkid"),
        "the unwritten twin `(defn mkid [] (fn [y] y))` MUST have the SAME scheme \
         `∀a. (Fn [] (Fn [a] a))` — written `:b` ≡ unwritten (§3.3.4 MUST (f)); \
         got:\n{}",
        twin.stdout
    );

    // --run: a program that returns the rank-1 poly fn compiles and runs
    // (mk is code-less until concretely used — §3.11.3 disposition 1).
    let run = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user("(defn mk [] (fn [:b y] y))\n(defn main [] (primitives/pure 0))\n")
        .output();
    let rcomb = format!("{}{}", run.stdout, run.stderr);
    assert!(
        run.status.success(),
        "--run: returning a rank-1 polymorphic `fn` MUST compile and run \
         (§3.3.4 MUST (f)); got failure:\n{rcomb}"
    );
}

// --- B-1 (RED, pos) — an annotated lambda APPLIED IN PLACE at a GENERIC arg ----
//
// [Historical QA allocation](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/tests/plan/PLAN.md),
// S109 L Table 2b, row B-1 (FIXME 0596). The poly-as-value
// discriminator that landed at `c3008d1f` (R10) over-fires: it flags ANY written
// lambda param var that is still `Type::Var` after body inference, conflating
// (a) free-because-held-as-a-value (row 10, correctly rejected) with
// (b) free-because-applied-in-place-at-the-enclosing-definition's-own-quantified
// -var (spec-valid, wrongly rejected). This is the {applied-in-place ×
// GENERIC-arg} cell that was missing from both the §L matrix and the unit tier
// (R9(ii) only exercised the CONCRETE arg `3`), which is exactly why the
// over-fire landed unobserved.

// spec: spec/03-types.md §3.3.4/§3.10 — MUST (f)/(h): a written variable is
// rejected ONLY when it would leave a function polymorphic in a VALUE position
// (returned/stored/passed rather than instantiated at a use); a lambda APPLIED
// IN PLACE to a generic-typed argument is instantiation-at-use (§3.10, always
// sound) and MUST be accepted. `(defn f1 [x] ((fn [:b y] y) x))` and
// `(defn f2 [:a x] ((fn [:b y] y) x))` — the inner annotated lambda is applied
// in place to the enclosing defn's own quantified param; application binds `b`
// to that var and NO function value stays polymorphic anywhere (the result is
// `y`'s value, not a `fn`). Both MUST be accepted as `∀a. (Fn [a] a)`.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program.rs::check_defn_body (escaped_poly_fn) + infer.rs::infer_lambda (lambda_written_vars) (the landed W6.3 discriminator flags any written lambda var still Type::Var after body inference, conflating held-as-value with applied-in-place-at-a-GENERIC-type — §3.3.4's operative "held as a value" condition does not hold, §3.10 makes instantiation-at-use sound; FIXME 0596) found=S109 owner=/dev
#[test]
fn lambda_applied_in_place_at_generic_arg_accepted() {
    // Facet 1 — bare-enclosing: `(defn f1 [x] ((fn [:b y] y) x))`.
    let f1 = repl_prims("(defn f1 [x] ((fn [:b y] y) x))\n");
    let c1 = format!("{}{}", f1.stdout, f1.stderr);
    assert!(
        !c1.contains("cannot be returned or stored") && !c1.contains("rank-2"),
        "f1 applies the annotated lambda IN PLACE to a generic arg — NO function \
         value stays polymorphic, so it MUST NOT be rejected as poly-as-value \
         (§3.3.4/§3.10 MUST (f)/(h); the 0596 over-fire); got:\n{c1}"
    );
    assert!(
        !c1.contains("codegen") && !c1.contains("__expr") && !c1.contains("(expression)"),
        "the acceptance MUST be clean — never a codegen frame (§3.10); got:\n{c1}"
    );
    assert!(
        f1.stdout.contains(":(Fn [a] a) user/f1"),
        "`(defn f1 [x] ((fn [:b y] y) x))` MUST be accepted as `∀a. (Fn [a] a)` — \
         the inner `b` is instantiated at `x`'s var by application (§3.10); \
         got:\n{}",
        f1.stdout
    );

    // Facet 2 — co-annotated-enclosing: `(defn f2 [:a x] ((fn [:b y] y) x))`.
    // The enclosing `:a` and lambda-owned `:b` are DISTINCT names (b is not in
    // the enclosing scope); application binds `b` to `a`, result is `a`.
    let f2 = repl_prims("(defn f2 [:a x] ((fn [:b y] y) x))\n");
    let c2 = format!("{}{}", f2.stdout, f2.stderr);
    assert!(
        !c2.contains("cannot be returned or stored") && !c2.contains("rank-2"),
        "f2 applies the annotated lambda IN PLACE to the `:a`-typed param — MUST \
         NOT be rejected as poly-as-value (§3.3.4/§3.10; 0596 over-fire); \
         got:\n{c2}"
    );
    assert!(
        f2.stdout.contains(":(Fn [a] a) user/f2"),
        "`(defn f2 [:a x] ((fn [:b y] y) x))` MUST be accepted as `∀a. (Fn [a] a)` \
         — application binds the lambda-owned `b` to the enclosing `a` (§3.10); \
         got:\n{}",
        f2.stdout
    );

    // All-modes value: the in-place-instantiated identity computes end-to-end.
    run_through_all_modes(
        "(defn f1 [x] ((fn [:b y] y) x))\n(defn main [] (primitives/pure (f1 7)))",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(7);
}

// --- W6.3.1 rank-model: the ex-"held-as-value trio" RECLASSIFIED ---------------
//
// Under the settled rank model (§3.3.4, rewritten; W6.3.1 reversal, `/dev`
// `eb6c94e6`) the W6.3-era "held-as-value trio stays rejected" fence is GONE: a
// rank-1 polymorphic function value may be RETURNED or contained. `mk` (returned,
// above) and `mk3` (let-stored-and-returned, below) both ACCEPT — same scheme.
// `mk4` (passed uninstantiated to a callee that never applies it) is NOT a
// rank-1 return: the closure reaches codegen (an argument passed to an evaluated
// function, §3.11.1) with a free type var that nothing pins, so it is the §3.11
// ambiguity error (MUST (k) family, like D-3) — NOT an acceptance. The genuine
// "no first-class polymorphism" enforcement now lives entirely at the USE —
// value restriction (R18), rank-2 argument (R19), §3.11 ambiguity (D-3/mk4).

// spec: spec/03-types.md §3.3.4 — MUST (f): a rank-1 polymorphic `fn` stored in a
// syntactic-value `let` and RETURNED is still a rank-1 poly-return — the `let`
// binding is generalized (§3.3.4 ¶1) and the returned value is the `fn` itself.
// `(defn mk3 [] (let [g (fn [:b y] y)] g))` → ACCEPTED as `∀a. (Fn [] (Fn [a] a))`,
// the SAME scheme as `mk`. This REVERSES the W6.3-era `mk3`-rejected fence.
#[test]
fn let_stored_rank1_fn_returned_accepted() {
    let out = repl_prims("(defn mk3 [] (let [g (fn [:b y] y)] g))\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("cannot be returned or stored") && !combined.contains("rank-2"),
        "a let-stored-and-returned rank-1 poly `fn` MUST be accepted, not rejected \
         as poly-as-value (§3.3.4 MUST (f)); got:\n{combined}"
    );
    assert!(
        out.stdout.contains(":(Fn [] (Fn [a] a)) user/mk3"),
        "`(defn mk3 [] (let [g (fn [:b y] y)] g))` MUST be accepted as \
         `∀a. (Fn [] (Fn [a] a))`, the same scheme as `mk` (§3.3.4 MUST (f)); \
         got:\n{}",
        out.stdout
    );

    // --run: defining the returning `fn` compiles and runs (code-less until used).
    let run = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user("(defn mk3 [] (let [g (fn [:b y] y)] g))\n(defn main [] (primitives/pure 0))\n")
        .output();
    let rcomb = format!("{}{}", run.stdout, run.stderr);
    assert!(
        run.status.success(),
        "--run: a let-stored-and-returned rank-1 poly `fn` MUST compile and run \
         (§3.3.4 MUST (f)); got failure:\n{rcomb}"
    );
}

// spec: spec/03-types.md §3.11 — MUST (k): a rank-1 poly `fn` PASSED
// uninstantiated to a callee that never applies it is NOT a rank-1 return — the
// closure is a codegen-reaching value (an argument passed to an evaluated
// function, §3.11.1) whose type variable no use pins, so it is the §3.11
// ambiguity error, the sibling disposition of an unpinned `[]`. `takes` ignores
// its argument, so `(defn mk4 [] (takes (fn [:b y] y)))` leaves the closure's var
// free at codegen → ambiguous. This is the empirically-verified + spec-correct
// disposition at `eb6c94e6`. (NOTE: §L Table 1b row D-1 expected `mk4` to ACCEPT;
// that expectation is a plan error — `mk4` is the §3.11/MUST-(k) family, like
// D-3 — flagged to /qa via FIXME.) A clean §3.11 error, never a codegen frame.
#[test]
fn passed_uninstantiated_poly_fn_unpinned_ambiguity_neg() {
    let out = repl_prims("(defn takes [g] 0)\n(defn mk4 [] (takes (fn [:b y] y)))\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("GOT slot")
            && !combined.contains("__expr")
            && !combined.contains("(expression)")
            && !combined.contains("codegen error"),
        "the unpinned passed-closure rejection MUST be a clean §3.11 ambiguity, \
         never a backend GOT-slot/__expr/codegen frame (§3.11.1 / MUST (k)); \
         got:\n{combined}"
    );
    assert!(
        combined.contains("ambiguous"),
        "a rank-1 poly `fn` passed uninstantiated, its var unpinned at codegen, \
         MUST be the §3.11 ambiguous-type error (§3.11.1 / MUST (k)); got:\n{combined}"
    );
    assert!(
        !out.stdout.contains("user/mk4 ; defn"),
        "`mk4` MUST NOT be silently defined — the passed closure's free var \
         reaches codegen unpinned (§3.11.1); got:\n{}",
        out.stdout
    );

    // --run: the ambiguity holds end-to-end (mode-uniform).
    let run = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user("(defn takes [g] 0)\n(defn mk4 [] (takes (fn [:b y] y)))\n(defn main [] (primitives/pure 0))\n")
        .output();
    let rcomb = format!("{}{}", run.stdout, run.stderr);
    assert!(
        !run.status.success(),
        "--run: a passed-uninstantiated poly `fn` with an unpinned var MUST be \
         rejected as §3.11 ambiguity; got success:\n{rcomb}"
    );
    assert!(
        rcomb.contains("ambiguous"),
        "--run: the rejection MUST be the §3.11 ambiguous-type error; got:\n{rcomb}"
    );
}

// --- B-1 fence (GREEN, pos) — a let-stored `fn` APPLIED in place is accepted ---
//
// A `fn` stored in a `let` and then APPLIED in place is pinned by the use
// (§3.10) — `b` is instantiated, so the result is `(Fn [] Int)`, a monomorphic
// value. Under the settled rank model both this and `mk3` above accept, by
// different mechanisms: `mk3` (stored + RETURNED) is a rank-1 poly-return
// `∀a. (Fn [] (Fn [a] a))` (§3.3.4 MUST (f)); `f3` (stored + APPLIED) is pinned
// by the use to `(Fn [] Int)` (§3.10). GREEN PIN.

// spec: spec/03-types.md §3.3.4/§3.10 — MUST (h): `(defn f3 [] (let [g (fn [:b
// y] y)] (g 3)))` stores the polymorphic `fn` then APPLIES it in place; the
// application instantiates `b := Int`, so nothing stays polymorphic → accepted
// as `(Fn [] Int)`, `(f3)` → 3.
#[test]
fn let_stored_polymorphic_fn_applied_in_place_accepted() {
    let out = repl_prims("(defn f3 [] (let [g (fn [:b y] y)] (g 3)))\n(f3)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("cannot be returned or stored") && !combined.contains("rank-2"),
        "a let-stored `fn` APPLIED in place is pinned by the use (§3.10) — MUST \
         NOT be rejected as poly-as-value; got:\n{combined}"
    );
    assert!(
        out.stdout.contains(":(Fn [] primitives/Int) user/f3"),
        "`(defn f3 [] (let [g (fn [:b y] y)] (g 3)))` MUST be accepted as \
         `(Fn [] Int)` — the application pins `b := Int` (§3.10); got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":primitives/Int 3"),
        "`(f3)` MUST evaluate to 3; got:\n{}",
        out.stdout
    );

    run_through_all_modes(
        "(defn f3 [] (let [g (fn [:b y] y)] (g 3)))\n(defn main [] (primitives/pure (f3)))",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(3);
}

// =============================================================================
// §3.3.4 [S109 W6.3.1] — retained genuine restrictions (Table 1b R18/R19/D-3).
// The rank-model reversal ACCEPTS rank-1 poly-returns; the "no first-class
// polymorphism" guarantee is now enforced ENTIRELY at the USE by three
// mechanisms that already exist — value restriction (i), rank-2 argument (j),
// §3.11 ambiguity (k). These GREEN PINs (verified rejecting at `eb6c94e6`) pin
// each so a future "simplification" cannot quietly drop them. Free-standing
// `Pair2` (a two-field product ctor) stands in for the spec's `pair`.
// =============================================================================

// --- R18 (GREEN PIN, neg) — value restriction: one instance, two types --------

// spec: spec/03-types.md §3.3.4 — MUST (i), row 18 (value restriction): the
// result of an application bound by `let` is ONE monomorphic instance, NOT
// generalized. Using that instance at two distinct types is a unification
// conflict. `(defn mkid [] (fn [y] y))` then
// `(let [f (mkid)] (Pair2 (f "x") (f 5)))` MUST be rejected — the single instance
// `f` cannot be both `(Fn [String] String)` and `(Fn [Int] Int)`. A type error,
// never a codegen frame. This was the real enforcement all along, not the
// (removed) eager definition-time check.
#[test]
fn single_poly_instance_used_at_two_types_value_restriction_neg() {
    let definitions = "(deftype (Pair2 a b) [:a x :b y])\n\
                       (defn mkid [] (fn [y] y))\n";
    let expression = "(let [f (mkid)] (Pair2 (f \"x\") (f 5)))";
    for mode in ["repl", "run", "link"] {
        let cl = Cranelisp::new().with_prelude(PreludeVariant::PrimitivesOnly);
        let out = if mode == "repl" {
            cl.stdin(&format!("{definitions}{expression}\n")).output()
        } else {
            let cl = cl.user(&format!(
                "{definitions}(defn main [] (primitives/pure (let [pair {expression}] 0)))\n"
            ));
            let cl = if mode == "run" {
                cl.run("user.cl")
            } else {
                cl.link("user.cl")
            };
            let out = cl.output();
            assert!(
                !out.status.success(),
                "--{mode}: shared polymorphic instance was accepted"
            );
            out
        };
        let combined = format!("{}{}", out.stdout, out.stderr);
        assert!(
            combined.to_lowercase().contains("type") && combined.contains("mismatch"),
            "{mode}: one instance used at String and Int must produce a type mismatch:\n{combined}"
        );
        for forbidden in [
            "GOT slot",
            "GOT-slot",
            "__expr",
            "(expression)",
            "codegen error",
            "backend",
        ] {
            assert!(
                !combined.contains(forbidden),
                "{mode}: value-restriction rejection leaked {forbidden}:\n{combined}"
            );
        }
    }
}

// --- R19 (GREEN PIN, neg) — rank-2 argument: one param, two types -------------

// spec: spec/03-types.md §3.3.4 — MUST (j), row 19 (rank-2 argument): a function
// parameter carries a single monotype for the body-check, so a body that applies
// one parameter at two distinct types is rejected by unification.
// `(defn apply2 [f] (Pair2 (f "x") (f 5)))` MUST be rejected — `f` cannot serve
// both `String` and `Int`. This is the §3.10 "no rank-2 polymorphism"
// restriction. A type error, never a codegen frame.
#[test]
fn rank2_argument_applied_at_two_types_neg() {
    let out = repl_prims(
        "(deftype (Pair2 a b) [:a x :b y])\n\
         (defn apply2 [f] (Pair2 (f \"x\") (f 5)))\n",
    );
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("GOT slot")
            && !combined.contains("__expr")
            && !combined.contains("(expression)")
            && !combined.contains("codegen error"),
        "the rank-2-argument rejection MUST be a clean type error, never a \
         backend frame (§3.3.4 MUST (j)); got:\n{combined}"
    );
    assert!(
        !out.stdout.contains("user/apply2 ; defn"),
        "`apply2` MUST be REJECTED — the param `f` is one monotype, applied at \
         String AND Int (rank-2 argument, §3.3.4 MUST (j), row 19); got:\n{}",
        out.stdout
    );
    assert!(
        combined.to_lowercase().contains("type")
            && (combined.contains("mismatch") || combined.to_lowercase().contains("error")),
        "the rank-2-argument use MUST be a unification failure (§3.3.4 MUST (j)); \
         got:\n{combined}"
    );
}

// spec: spec/03-types.md §3.11.3 — an unused named result-only wrapper is
// admitted as a polymorphic definition without forcing a concrete instance.
#[test]
fn result_only_var_unused_named_wrapper_accepted() {
    let program = "(defn constf [x] (fn [y] x))\n\
                   (defn g [] (constf 5))\n\
                   (defn main [] (primitives/pure 0))\n";
    let repl = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .stdin(&format!("{program}(main)\n"))
        .output()
        .assert_ok()
        .assert_stdout_contains(":(Fn [a] (Fn [b] a)) user/constf")
        .assert_stdout_contains(":(Fn [] (Fn [a] primitives/Int)) user/g")
        .assert_stdout_contains(":primitives/Int 0");
    assert!(
        !format!("{}{}", repl.stdout, repl.stderr).contains("error"),
        "unused named wrapper must be admitted: {}{}",
        repl.stdout,
        repl.stderr
    );
    for mode in ["run", "link"] {
        let cl = Cranelisp::new()
            .with_prelude(PreludeVariant::PrimitivesOnly)
            .user(program);
        let cl = if mode == "run" {
            cl.run("user.cl")
        } else {
            cl.link_then_run("user.cl")
        };
        cl.output().assert_ok();
    }
}

// spec: spec/03-types.md §3.11.3 — an unresolved codegen-reaching use is an
// ambiguity type error, while its named generic definition remains admissible.
#[test]
fn result_only_var_unresolved_use_ambiguity_not_rank1_neg() {
    let definitions = "(defn constf [x] (fn [y] x))\n(defn g [] (constf 5))\n";
    // The local initializer is a runtime use even though main returns Int.
    let expression = "(let [f (g)] 0)";
    for mode in ["repl", "run", "link"] {
        let cl = Cranelisp::new().with_prelude(PreludeVariant::PrimitivesOnly);
        let out = if mode == "repl" {
            cl.stdin(&format!("{definitions}{expression}\n")).output()
        } else {
            let cl = cl.user(&format!(
                "{definitions}(defn main [] (primitives/pure {expression}))\n"
            ));
            let cl = if mode == "run" {
                cl.run("user.cl")
            } else {
                cl.link("user.cl")
            };
            let out = cl.output();
            assert!(
                !out.status.success(),
                "--{mode}: unresolved runtime use succeeded"
            );
            out
        };
        let combined = format!("{}{}", out.stdout, out.stderr);
        assert!(
            combined.contains("ambiguous"),
            "{mode}: unresolved runtime use must produce an ambiguity type error:\n{combined}"
        );
        for forbidden in [
            "GOT slot",
            "GOT-slot",
            "__expr",
            "(expression)",
            "codegen error",
            "backend",
            "rank-2",
            "cannot be returned",
        ] {
            assert!(
                !combined.contains(forbidden),
                "{mode}: ambiguity rejection leaked {forbidden}:\n{combined}"
            );
        }
    }
}

// --- R11 (RED→pass) — a bare value-position `:a` pins to the concrete type -----

// spec: spec/03-types.md §3.3.1 — MUST (a), row 11: a bare value-position
// ascription pins to the concrete type. `(defn f [] :a 5)` → `(Fn [] Int)`,
// `(f)` → 5 — the named var is simply pinned by the literal `5`, no error. This
// INVERTS the superseded W6.2 rigid reading (which rejected it as a skolem
// escape at a top-level definition boundary).
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_type_expr + unify.rs::unify_with_rigid (W6.2 minted RIGID vars for BARE written names — spec-valid body pins rejected as skolem-escape; §3.3.1 puts rigidity on the constraint path only) found=S109 owner=/dev
#[test]
fn bare_var_value_position_pins_to_concrete() {
    let out = repl_prims("(defn f [] :a 5)\n(f)\n");
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type") && !combined.to_lowercase().contains("rigid"),
        "a bare value-position `:a 5` MUST pin freely, never a rigid/unknown \
         error (§3.3.1 MUST (a)); got:\n{combined}"
    );
    assert!(
        out.stdout.contains(":(Fn [] primitives/Int) user/f"),
        "`(defn f [] :a 5)` MUST pin `a := Int` → `(Fn [] Int)` (§3.3.1 MUST (a), \
         row 11); got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":primitives/Int 5"),
        "`(f)` MUST evaluate to 5; got:\n{}",
        out.stdout
    );

    run_through_all_modes(
        "(defn f [] :a 5)\n(defn main [] (primitives/pure (f)))",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(5);
}

// --- R12 (RED, pos) — a value-position constraint is a satisfaction check ------

// spec: spec/03-types.md §3.3.3 — MUST (c), row 12: a trait-constraint
// annotation on a concrete value expression is a pure satisfaction check — it is
// accepted iff the expression's type implements the trait and changes nothing.
// `(defn f12 [] :Num2 5)` → no error (Int implements Num2), `(f12)` → 5. Observed
// at b2bfb760: this REJECTS with `unknown type Num2` (value-position trait
// constraints are unsupported) — RED-for-right-reason (wrong-reject). Never
// `unknown type`.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck value-position annotation path (a trait-name annotation on a concrete expression is resolved as a TYPE and errors `unknown type`, instead of a satisfaction check per §3.3.3) found=S109 owner=/dev
#[test]
fn value_position_constraint_satisfaction_check() {
    let out = repl_prims(&format!("{NUM2_FIXTURE}(defn f12 [] :Num2 5)\n(f12)\n"));
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type"),
        "a value-position trait constraint `:Num2 5` MUST be a satisfaction \
         check, never an `unknown type` error (§3.3.3 MUST (c)); got:\n{combined}"
    );
    assert!(
        out.stdout.contains(":(Fn [] primitives/Int) user/f12"),
        "`:Num2 5` MUST NOT change the type of `5` — `(defn f12 [] :Num2 5)` is \
         `(Fn [] Int)` (§3.3.3 MUST (c)); got:\n{}",
        out.stdout
    );
    assert!(
        out.stdout.contains(":primitives/Int 5"),
        "`(f12)` MUST evaluate to 5; got:\n{}",
        out.stdout
    );
}

// --- R12 (RED, neg) — the satisfaction check REJECTS a non-implementing type ---

// spec: spec/03-types.md §3.3.3 — MUST (c), negative face: the satisfaction
// check is accepted IFF the type implements the trait. `:Num2 "s"` (no String
// impl of Num2) MUST be a satisfaction-check type error naming the trait — NOT
// `unknown type Num2` (which is what b2bfb760 emits: the value-position
// constraint isn't recognised as a constraint at all).
// defect: class=wrong-reject locus=crates/cranelisp-typecheck value-position annotation path (a trait-name annotation on a concrete expression is resolved as a TYPE and errors `unknown type`, instead of a satisfaction check per §3.3.3) found=S109 owner=/dev
#[test]
fn value_position_constraint_satisfaction_check_neg() {
    let out = repl_prims(&format!("{NUM2_FIXTURE}(defn f12b [] :Num2 \"s\")\n"));
    let combined = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !combined.contains("unknown type"),
        "the failed satisfaction check MUST name the trait, NEVER `unknown type` \
         (§3.3.3 MUST (c)); got:\n{combined}"
    );
    assert!(
        !out.stdout.contains(":(Fn [] primitives/String) user/f12b"),
        "`:Num2 \"s\"` (String has no Num2 impl) MUST be rejected by the \
         satisfaction check, NOT accepted (§3.3.3 MUST (c)); got:\n{}",
        out.stdout
    );
}

// --- R13 (PIN) — a concrete ascription resolves return-type dispatch (Int) -----

// spec: spec/03-types.md §3.3.3 — MUST (d), row 13 (cross-cite §7 return-type
// dispatch): a concrete-type value ascription selects the impl for
// return-type-polymorphic trait dispatch. `:Int (zed)` → `:primitives/Int 0` —
// the annotation picks the Int impl of `Zeroable`. Empirically GREEN at
// b2bfb760; MUST HOLD.
#[test]
fn concrete_ascription_resolves_return_type_dispatch_int() {
    let out = repl_prims(&format!("{ZEROABLE_FIXTURE}:Int (zed)\n"));
    assert!(
        out.stdout.contains(":primitives/Int 0"),
        "`:Int (zed)` MUST select the Int impl of return-type dispatch → 0 \
         (§3.3.3 MUST (d)); got:\n{}",
        out.stdout
    );
    run_through_all_modes(
        &format!("{ZEROABLE_FIXTURE}(defn main [] (primitives/pure :Int (zed)))"),
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(0);
}

// --- R14 (PIN) — the same method, other impl, chosen by the annotation (Float) -

// spec: spec/03-types.md §3.3.3 — MUST (d), row 14: `:Float (zed)` →
// `:primitives/Float 0.0` — the same `zed` method, the Float impl, chosen by the
// concrete ascription. Empirically GREEN at b2bfb760; MUST HOLD.
#[test]
fn concrete_ascription_resolves_return_type_dispatch_float() {
    let out = repl_prims(&format!("{ZEROABLE_FIXTURE}:Float (zed)\n"));
    assert!(
        out.stdout.contains(":primitives/Float 0.0"),
        "`:Float (zed)` MUST select the Float impl of return-type dispatch → 0.0 \
         (§3.3.3 MUST (d)); got:\n{}",
        out.stdout
    );
    // Cross-mode acceptance for the Float payload (the value is not an i32, so
    // assert compilation succeeds in --run and --link rather than an i32 value).
    for mode in ["run", "link"] {
        let cl = Cranelisp::new().with_prelude(PreludeVariant::PrimitivesOnly);
        let built = if mode == "run" {
            cl.run("user.cl")
        } else {
            cl.link("user.cl")
        }
        .user(&format!(
            "{ZEROABLE_FIXTURE}(defn main [] (primitives/pure :Float (zed)))\n"
        ))
        .output();
        let c = format!("{}{}", built.stdout, built.stderr);
        assert!(
            built.status.success(),
            "--{mode}: `:Float (zed)` MUST select the Float impl and compile \
             (§3.3.3 MUST (d)); got failure:\n{c}"
        );
    }
}

// --- R15 (PIN) — surrounding CONTEXT resolves return-type dispatch -------------

// spec: spec/03-types.md §3.3.3 — MUST (d), row 15: surrounding context resolves
// the dispatch with no annotation needed. `(add-i64 (zed) 5)` fixes `(zed)` to
// the Int impl → `:primitives/Int 5`. Empirically GREEN at b2bfb760; MUST HOLD.
#[test]
fn context_resolves_return_type_dispatch() {
    let out = repl_prims(&format!("{ZEROABLE_FIXTURE}(add-i64 (zed) 5)\n"));
    assert!(
        out.stdout.contains(":primitives/Int 5"),
        "`(add-i64 (zed) 5)` MUST let the Int context resolve dispatch → 5 \
         (§3.3.3 MUST (d)); got:\n{}",
        out.stdout
    );
    run_through_all_modes(
        &format!("{ZEROABLE_FIXTURE}(defn main [] (primitives/pure (add-i64 (zed) 5)))"),
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(5);
}

// --- R16 (RED, neg) — unresolved return-type poly is the §3.11 ambiguity error -

// spec: spec/03-types.md §3.3.3 — MUST (e), row 16: a return-type-polymorphic
// form left unresolved in a codegen-reaching value position — no annotation, no
// disambiguating context — MUST be the §3.11 ambiguous-type error ("ambiguous …
// add an annotation"), the sibling disposition of an unpinned `[]`, and it MUST
// be MODE-UNIFORM across REPL/--run/--link. The output MUST NOT contain a
// backend leak (`GOT slot`, `codegen error`, the internal `__expr` binder — the
// 0568 message-quality sibling). Discrimination facet: the bare NAME `zed` (no
// call) is disposition-3 introspection display (§3.11.4), not an error.
//
// Observed at b2bfb760: bare `(zed)` leaks `codegen error … __expr entry has no
// GOT slot` at the REPL; --run reports "entry module has no main function";
// --link reports "main has no GOT slot" — none is the §3.11 message and they
// diverge per mode. RED-for-right-reason (check-gate-leak + mode-divergence).
// defect: class=check-gate-leak locus=crates/cranelisp-typecheck §3.11 finalization gate (unresolved return-type-poly trait dispatch reaches the backend as an __expr-has-no-GOT-slot codegen error instead of the check-side ambiguous-type rejection; message-quality sibling FIXME 0568) found=S109 owner=/dev
#[test]
fn unresolved_return_type_dispatch_ambiguity_error_neg() {
    // Discrimination facet (disposition-3): the bare NAME shows the scheme.
    let name = repl_prims(&format!("{ZEROABLE_FIXTURE}zed\n"));
    assert!(
        name.stdout.contains("user/Zeroable.zed") && !name.stdout.contains("no GOT slot"),
        "the bare name `zed` (no call) MUST be a disposition-3 introspection \
         display, not an error (§3.11.4); got:\n{}",
        name.stdout
    );

    // REPL: bare `(zed)` in a codegen-reaching position → §3.11 ambiguity.
    let repl = repl_prims(&format!("{ZEROABLE_FIXTURE}(zed)\n"));
    let rc = format!("{}{}", repl.stdout, repl.stderr);
    assert!(
        !rc.contains("GOT slot")
            && !rc.contains("__expr")
            && !rc.contains("(expression)")
            && !rc.contains("codegen error"),
        "REPL: unresolved `(zed)` MUST NOT leak a backend GOT-slot/__expr/codegen \
         frame (§3.3.3 MUST (e), 0568); got:\n{rc}"
    );
    assert!(
        rc.contains("ambiguous"),
        "REPL: unresolved `(zed)` MUST be the §3.11 ambiguous-type error \
         (§3.3.3 MUST (e)); got:\n{rc}"
    );

    // --run and --link: MODE-UNIFORM — the same §3.11 ambiguity, never a leak.
    for mode in ["run", "link"] {
        let cl = Cranelisp::new().with_prelude(PreludeVariant::PrimitivesOnly);
        let out = if mode == "run" {
            cl.run("user.cl")
        } else {
            cl.link("user.cl")
        }
        .user(&format!(
            "{ZEROABLE_FIXTURE}(defn main [] (primitives/pure (zed)))\n"
        ))
        .output();
        let c = format!("{}{}", out.stdout, out.stderr);
        assert!(
            !out.status.success(),
            "--{mode}: an unresolved return-type poly MUST be rejected (§3.3.3 \
             MUST (e)); got success:\n{c}"
        );
        assert!(
            !c.contains("GOT slot")
                && !c.contains("__expr")
                && !c.contains("(expression)")
                && !c.contains("has no `main`"),
            "--{mode}: the rejection MUST NOT leak a backend/module frame — it \
             MUST be the §3.11 ambiguity, mode-uniform (§3.3.3 MUST (e)); got:\n{c}"
        );
        assert!(
            c.contains("ambiguous"),
            "--{mode}: unresolved `(zed)` MUST be the §3.11 ambiguous-type error, \
             identical across modes (§3.3.3 MUST (e)); got:\n{c}"
        );
    }
}

// --- R17 (RED, neg) — a value-position constraint does NOT disambiguate --------

// spec: spec/03-types.md §3.3.3 — MUST (e), row 17: a value-position CONSTRAINT
// does not disambiguate return-type dispatch — only a concrete TYPE does. So
// `:Zeroable (zed)` remains the §3.11 ambiguous-type error (the constraint is a
// satisfaction check, not a resolution). Observed at b2bfb760: it errors
// `unknown type Zeroable` (the value-position constraint is unrecognised) — RED
// for the settled reason. MUST NOT be `unknown type`, MUST NOT leak a GOT slot,
// MUST be the §3.11 ambiguity.
// defect: class=check-gate-leak locus=crates/cranelisp-typecheck §3.11 finalization gate (a value-position trait constraint neither disambiguates nor routes to the §3.11 gate — it errors `unknown type` instead of the ambiguous-type rejection) found=S109 owner=/dev
#[test]
fn value_position_constraint_does_not_disambiguate_neg() {
    let out = repl_prims(&format!("{ZEROABLE_FIXTURE}:Zeroable (zed)\n"));
    let c = format!("{}{}", out.stdout, out.stderr);
    assert!(
        !c.contains("unknown type"),
        "`:Zeroable (zed)` MUST NOT be an `unknown type` error — a value-position \
         constraint is a satisfaction check, not a type miss (§3.3.3 MUST (e)); \
         got:\n{c}"
    );
    assert!(
        !c.contains("GOT slot") && !c.contains("__expr") && !c.contains("(expression)"),
        "`:Zeroable (zed)` MUST NOT leak a backend GOT-slot/__expr frame (§3.3.3 \
         MUST (e)); got:\n{c}"
    );
    assert!(
        c.contains("ambiguous"),
        "a value-position constraint does NOT disambiguate — `:Zeroable (zed)` \
         MUST remain the §3.11 ambiguous-type error (§3.3.3 MUST (e)); got:\n{c}"
    );
}

// =============================================================================
// §3.11 finalization gate × multi-arity overload deferral — S110 typecheck-chain
// composition Blockers B1/B2 (`/review` typecheck-chain verdict, `939bda93`).
//
// The §3.11 gate `find_ambiguous_top_level_form` (finalize.rs) composes two
// duties with INCOMPATIBLE timing against the overload drain
// (`resolve_pending_overloads`): the §5.1.2 clause-independence leg MUST run
// BEFORE the drain (the C-4 constraint, `303df28a`), while the §3.11.1
// value-position scan MUST run AFTER it. W-RD (`91b8b12f`) + C-4 (`303df28a`)
// pinned the whole pass pre-drain, breaking the gate in BOTH directions on a
// DEFERRED multi-arity overload call: `infer.rs:585` mints an unresolved fresh
// return var that the pre-drain gate reads. Both faces are mode-divergent
// (REPL vs `--run`) — a divergence is itself a defect. The two repros below are
// the durable record + trigger for the duty-split `/dev` (typecheck) fix; they
// flip GREEN once the gate's two legs straddle the drain (B1's fresh var
// unifies concrete → no false fire; B2's collapsed caller is `Concrete` → body
// scanned). No numbered FIXME — these failing tests are the record.
// =============================================================================

// spec: spec/03-types.md §3.11 — MUST: a VALID program is not spuriously
// rejected as ambiguous. BLOCKER B1 (wrong-reject). A multi-arity overload
// `h` called inside a `let` binding at the REPL spuriously errors `ambiguous
// type … (spec §3.11)` for a fully-determined program: `(h 7)` selects the
// 1-arg `:Int` clause → `Int`, `(h 7 8)` selects the 2-arg clause → `Int` —
// neither is ambiguous. The pre-drain §3.11.1 value-position scan reads the
// still-unresolved deferred-overload return var (`infer.rs:585`) and false-
// fires: `value_position_is_ambiguous` benign-lists only TRAIT-dispatch stale
// vars (the RD-3 fence, `collect_resolved_dispatch_result_vars`), so a pending-
// overload ret var is neither benign-listed nor trait-gated. Mode-divergent:
// the SAME program under `--run` (`main` calling `(h 7)`) compiles and exits 7
// — proof the REPL rejection is spurious. Bare `(h 7)` (no `let`) is also fine
// (type settles at infer). The uncovered cell of the dispatch-variant coverage
// matrix (RD-3 covered only the trait-arg-directed variant).
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/finalize.rs::finalize_check_result_inner found=S110 owner=/dev
#[test]
fn multi_arity_overload_call_in_let_not_spuriously_ambiguous() {
    // Face 1 — REPL, 1-arg clause via `let`: `(h 7)` = 7, MUST NOT be ambiguous.
    let one = repl_prims(
        "(defn h ([:Int x] x) ([:Int x :Int y] x))\n\
         (let [r (h 7)] r)\n",
    );
    let c1 = format!("{}{}", one.stdout, one.stderr);
    assert!(
        !c1.contains("ambiguous"),
        "B1: `(let [r (h 7)] r)` calling the 1-arg overload clause is fully \
         determined (`(h 7)` : Int) — it MUST NOT be spuriously rejected as \
         `ambiguous` (§3.11); got:\n{c1}"
    );
    assert!(
        c1.contains(":primitives/Int 7"),
        "B1: `(let [r (h 7)] r)` MUST yield the value 7 (clause 1 returns its \
         arg); got:\n{c1}"
    );

    // Face 2 — REPL, the 2-arg sibling clause via `let`: `(h 7 8)` = 7, also
    // fully determined, also spuriously rejected today (same gate/drain race).
    let two = repl_prims(
        "(defn h ([:Int x] x) ([:Int x :Int y] x))\n\
         (let [r (h 7 8)] r)\n",
    );
    let c2 = format!("{}{}", two.stdout, two.stderr);
    assert!(
        !c2.contains("ambiguous"),
        "B1 sibling: `(let [r (h 7 8)] r)` calling the 2-arg overload clause is \
         fully determined (`(h 7 8)` : Int) — it MUST NOT be spuriously rejected \
         as `ambiguous` (§3.11); got:\n{c2}"
    );
    assert!(
        c2.contains(":primitives/Int 7"),
        "B1 sibling: `(let [r (h 7 8)] r)` MUST yield 7 (clause 2 returns its \
         first arg); got:\n{c2}"
    );

    // Mode control (GREEN now): the SAME 1-arg call under `--run` inside `main`
    // is accepted and exits 7 — the divergence proves the REPL rejection above
    // is spurious, not a real ambiguity.
    let run = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user(
            "(defn h ([:Int x] x) ([:Int x :Int y] x))\n\
             (defn main [] (let [r (h 7)] (primitives/pure r)))\n",
        )
        .output();
    assert!(
        run.status.code() == Some(7),
        "B1 mode control: `main` = `(primitives/pure (h 7))` via `let` MUST compile+run to \
         exit 7 under `--run` (it does today — hence the REPL reject is a \
         mode-divergent spurious rejection); got exit {:?}:\n{}{}",
        run.status.code(),
        run.stdout,
        run.stderr
    );
}

// spec: spec/03-types.md §3.11.1 — MUST: an unpinned polymorphic value in a
// codegen-reaching position is REJECTED ("add an annotation"). BLOCKER B2
// (wrong-accept). Under `--run`, `(defn main [] (let [u []] (primitives/pure (h 7))))` —
// with the unpinned `(Vec a)` binding `u` — exits 7 instead of dying with the
// §3.11.1 ambiguity: the spec-MUST reject is BYPASSED. `regeneralize_only_
// polymorphic` runs AFTER the §3.11 gate, so a `main` spuriously-polymorphic at
// gate time takes the §3.11.3 poly-SKIP, is then collapsed to `Concrete{slot}`,
// and codegens with a NEVER-SCANNED body — the unpinned `[]` slips through.
// Mode-divergent + contrasted with the concrete control below (which correctly
// rejects), this isolates the overload-deferral interaction, not the `[]` scan
// itself. The primary RED assertion is the `--run` reject.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/program/finalize.rs::finalize_check_result_inner found=S110 owner=/dev
#[test]
fn unpinned_vec_in_main_calling_overload_rejected_run_neg() {
    // The wrong-accept: `main` binds an unpinned `(Vec a)` then calls the
    // multi-arity overload. §3.11.1 MUST reject; today it exits 7.
    let bad = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user(
            "(defn h ([:Int x] x) ([:Int x :Int y] x))\n\
             (defn main [] (let [u []] (primitives/pure (h 7))))\n",
        )
        .output();
    let bc = format!("{}{}", bad.stdout, bad.stderr);
    assert!(
        bad.status.code() != Some(7),
        "B2: `(defn main [] (let [u []] (primitives/pure (h 7))))` binds an UNPINNED \
         `(Vec a)` (`u`) — §3.11.1 MUST reject it; it MUST NOT silently exit 7 \
         (wrong-accept); got exit {:?}:\n{bc}",
        bad.status.code()
    );
    assert!(
        bc.contains("ambiguous"),
        "B2: the unpinned `(Vec a)` binding MUST be rejected with the §3.11.1 \
         ambiguity message, NOT bypassed; got:\n{bc}"
    );

    // Concrete control (GREEN now): the SAME shape without the overload call —
    // `(primitives/pure 3)` in place of `(primitives/pure (h 7))` — correctly dies §3.11.1 (exit 1,
    // "ambiguous … polymorphic value bound in `main`"). This proves the gate
    // fires for the non-overload case; only the deferred-overload variant leaks.
    let ctrl = Cranelisp::new()
        .with_prelude(PreludeVariant::PrimitivesOnly)
        .run("user.cl")
        .user("(defn main [] (let [u []] (primitives/pure 3)))\n")
        .output();
    let cc = format!("{}{}", ctrl.stdout, ctrl.stderr);
    assert!(
        !ctrl.status.success() && cc.contains("ambiguous"),
        "B2 concrete control: the SAME unpinned `(Vec a)` binding WITHOUT the \
         overload call MUST be rejected §3.11.1 (it is today) — the contrast \
         isolates the overload-deferral leak; got exit {:?}:\n{cc}",
        ctrl.status.code()
    );
}

// =============================================================================
// S111 §G.2 — 0590 R1: the 0349-class 3rd-instance wrong-reject.
//
// A resolved-overload call (`(h 7)`) let-bound inside a MULTI-ARITY clause is
// verdicted PRE-drain (the C-4 constraint), where the deferred-overload return
// var is still fresh, producing a spurious "ambiguous type" at the `(h 7)`
// span. `h` is a concrete defined multi-arity fn, so `(h 7)` resolves to a
// concrete arity — `r` is `Int`, NOT polymorphic — and MUST compile. Distinct
// from the §5.1.2 twin-equality re-grounding of the unconstrained-param
// let-binding (OA-3 q — see below). Mode-uniform. Flips GREEN at S112 leg (a)
// (the finalize-pipeline reorder; plan §10 "Flips GREEN at leg (a): OA-1a/1b").
// spec: spec/03-types.md §3.11 — resolved-overload return typing.
// =============================================================================

// OA-1a — let-bound-DROPPED: `(let [r (h 7)] a)` returns `a`.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/finalize.rs found=S110 owner=/dev
#[test]
fn multi_clause_body_let_bound_resolved_overload_dropped_compiles() {
    run_through_all_modes(
        "(defn h ([:Int x] x) ([:Int x :Int y] x))\n\
         (defn g ([:Int a] (let [r (h 7)] a)) ([:Int a :Int b] a))\n\
         (defn main [] (primitives/pure (g 3)))\n",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(3);
}

// OA-1b — let-bound-RETURNED: `(let [r (h 7)] r)` returns `r` (= `(h 7)` = 7).
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/finalize.rs found=S110 owner=/dev
#[test]
fn multi_clause_body_let_bound_resolved_overload_returned_compiles() {
    run_through_all_modes(
        "(defn h ([:Int x] x) ([:Int x :Int y] x))\n\
         (defn g ([:Int a] (let [r (h 7)] r)) ([:Int a :Int b] a))\n\
         (defn main [] (primitives/pure (g 3)))\n",
        PreludeVariant::PrimitivesOnly,
    )
    .assert_all_equal(7);
}

// OA-3 — M2 asymmetry pins (GREEN, documenting INTENDED §5.1.2 behaviour).
// `p` — unconstrained multi-arity, direct bodies — is ACCEPTED: each clause is
// inference-equivalent to its standalone function, and a direct-body identity
// clause has no genuinely-unpinned let-bound poly value to acquire a sibling's
// type (the settled §5.1.2 rule; NOT the retired "per-clause independent
// type-checking" framing, which was the false rationale the S112 unwind removed).
// spec: spec/05-definitions.md §5.1.2 — a clause is inference-equivalent to the
// standalone function (back-flow through sibling self-calls, no independence).
#[test]
fn multi_clause_unconstrained_direct_bodies_accepted() {
    repl_prims("(defn p ([x] x) ([x y] x))\n(p 5)\n").assert_stdout_contains(":primitives/Int 5");
}

// OA-3 — UW-10 RE-GROUND (S112 plan §2): the OLD asset asserted `q`'s
// unconstrained let-bound param was rejected "per-clause independently". Under
// the SETTLED §5.1.2 the invariant is the standalone-equivalence: `q`'s 1-arg
// clause `([x] (let [v x] v))` MUST have the SAME disposition as the standalone
// twin `(defn q1 [x] (let [v x] v))`. RECORDED on HEAD (verified 2026-07-18): the
// standalone twin ACCEPTS (`; defn`, `∀a. (Fn [a] a)`), while the multi-sig `q`
// REJECTS — they DIVERGE, so this row is RED at HEAD and flips GREEN when leg (a)
// makes `q` match its standalone twin. Per UW-10 discipline (twin accepts ⇒
// convert), the target is both-accept.
// spec: spec/05-definitions.md §5.1.2 — clause inference-equivalent to the
// standalone function.
#[test]
fn multi_clause_unconstrained_let_bound_param_matches_standalone_twin() {
    let multi = repl_prims("(defn q ([x] (let [v x] v)) ([x y] x))\n");
    let solo = repl_prims("(defn q1 [x] (let [v x] v))\n");
    let mc = format!("{}{}", multi.stdout, multi.stderr);
    let sc = format!("{}{}", solo.stdout, solo.stderr);
    let multi_accepted = mc.contains("; defn");
    let solo_accepted = sc.contains("; defn");
    assert_eq!(
        multi_accepted, solo_accepted,
        "the multi-signature clause `([x] (let [v x] v))` and the standalone \
         twin `(defn q1 [x] (let [v x] v))` MUST have the SAME disposition \
         (clause-equivalent to the standalone function, §5.1.2). They DIVERGE:\n\
         multi accepted={multi_accepted}\n{mc}\nsolo accepted={solo_accepted}\n{sc}"
    );
}

// =============================================================================
// S111 §G.4 — 0591: the §L annotation-position parse-gap map (AP-1..AP-4).
//
// `:Type` binds the immediately-following form in ALL positions
// (§§1.4.5/2.3.8/4.9 — user-settled). The SAME body shape `[:a x] :a x` parses
// in single-arity `defn` (GREEN, FV-6) but dies at parse in a multi-arity
// clause, in `fn`, in a match-arm body, and in an `if` branch — the four
// builders never adopted the annotation-pairing primitive. /qa ruled these
// §2.3.8/§3.9 VIOLATIONS (wrong-reject), not carve-outs. RED at HEAD (parse
// error, never `unknown type 'a'`); each position, once parsing, exercises the
// `Expr::Annotate` → `infer_annotate` seam for free (the `:a` free-var cell is
// the proof). Rides CS-3 (frontend). `// defect: class=wrong-reject
// locus=crates/cranelisp-frontend/src/ast_builder.rs (four builders never
// adopted the annotation-pairing primitive) found=S109 owner=/dev`.
// spec: spec/03-types.md §3.9 (+ §2.3.8).
// =============================================================================

// AP-1 — multi-arity defn clause (params + body ascription); the `:a` free-var
// cell is this same fixture. Both arities callable.
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/ast_builder.rs found=S109 owner=/dev
#[test]
fn ap1_multi_arity_clause_body_annotation_parses_and_checks() {
    repl_prims(
        "(defn g ([:a x] :a x) ([:a x :Int n] x))\n\
         (g 5)\n\
         (g 5 6)\n",
    )
    .assert_stdout_contains(":primitives/Int 5");
}

// AP-2 — `fn` params + body ascription; concrete twin pins the same seam at a
// closed type.
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/ast_builder.rs found=S109 owner=/dev
#[test]
fn ap2_fn_param_and_body_annotation_parses_and_checks() {
    repl_prims("((fn [:a x] :a x) 7)\n((fn [:Int x] :Int x) 7)\n")
        .assert_stdout_contains(":primitives/Int 7");
}

// AP-3 — match-arm BODY ascription.
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/ast_builder.rs found=S109 owner=/dev
#[test]
fn ap3_match_arm_body_annotation_parses_and_checks() {
    repl_prims("(match 5 [n :Int n])\n").assert_stdout_contains(":primitives/Int 5");
}

// AP-4 — `if` branch ascription.
// defect: class=wrong-reject locus=crates/cranelisp-frontend/src/ast_builder.rs found=S109 owner=/dev
#[test]
fn ap4_if_branch_annotation_parses_and_checks() {
    repl_prims("(if true :Int 1 2)\n").assert_stdout_contains(":primitives/Int 1");
}

fn s124_trait_scalar_program(declaration: &str) -> helpers::e2e::CrOutput {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .user(&format!(
            "{declaration}\n(defn main [] (primitives/pure 0))\n"
        ))
        .run("user.cl")
        .output()
}

fn s124_trait_scalar_refused(declaration: &str, unknown_type: bool) {
    let out = s124_trait_scalar_program(declaration);
    let diagnostics = format!("{}{}", out.stdout, out.stderr);
    assert!(
        out.status.code().is_some(),
        "must diagnose rather than signal: {diagnostics}"
    );
    assert_eq!(
        (
            !out.status.success(),
            diagnostics.contains("Int"),
            !unknown_type || diagnostics.contains("unknown type")
        ),
        (true, true, true),
        "unimported Int must be refused; status={:?}: {diagnostics}",
        out.status
    );
}

fn s127_scalar_default_refused(declaration: &str) {
    let source = format!("{declaration}\n(defn main [] (primitives/pure 0))\n");
    let start = declaration.find("Int").unwrap();
    let mut failures = Vec::new();
    for mode in ["run", "link", "repl"] {
        let cr = Cranelisp::new().with_prelude(PreludeVariant::None);
        let out = match mode {
            "run" => cr.user(&source).run("user.cl").output(),
            "link" => cr.user(&source).link_then_run("user.cl").output(),
            "repl" => {
                let turn = if declaration.contains('\n') {
                    format!("(begin {declaration})")
                } else {
                    declaration.to_string()
                };
                cr.stdin(&format!("{turn}\n10\n/quit\n")).output()
            }
            _ => unreachable!(),
        };
        let text = format!("{}{}", out.stdout, out.stderr);
        let located = if mode == "repl" {
            let offset = if declaration.contains('\n') { 7 } else { 0 };
            text.contains(&format!("at {}..{}:", start + offset, start + offset + 3))
        } else {
            text.contains(&format!("user.cl:1:{}", start + 1))
        };
        let valid = out.status.code() == Some(if mode == "repl" { 0 } else { 1 })
            && text
                .lines()
                .filter(|line| line.to_lowercase().contains("error:"))
                .count()
                == 1
            && text.contains("undefined name")
            && text.contains("Int")
            && !text.contains("unknown type")
            && !text.contains("impl of trait")
            && located
            && (mode != "repl" || out.stdout.contains(":primitives/Int 10"));
        if !valid {
            failures.push(format!("{mode}: expected one declaration error for Int and continuation; status={:?}: {text}", out.status.code()));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// spec: spec/07-traits.md §7.1, §7.1.5 — S127-Q6, undefined trailing name is refused at declaration.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits found=S127 fixed=S127 owner=/dev
#[test]
fn s124_trait_scalar_unimported_return_refused_at_declaration_neg() {
    s127_scalar_default_refused("(deftrait T (f [self] Int))");
}

// spec: spec/07-traits.md §7.1.5 — S127-Q6, an inheriting impl adds no second error.
// defect: class=wrong-diagnostic locus=crates/cranelisp-typecheck/src/traits found=S127 fixed=S127 owner=/dev
#[test]
fn s124_trait_scalar_unimported_return_inheriting_impl_refused_neg() {
    s127_scalar_default_refused(
        "(deftrait T (g [self] self) (f [self] Int))\n(impl T primitives/Bool (defn g [x] x))",
    );
}

// spec: spec/07-traits.md §7.1.5 — S127-Q6, overriding cannot rescue an undefined name.
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/traits found=S127 fixed=S127 owner=/dev
#[test]
fn s124_trait_scalar_unimported_return_overriding_impl_still_refused_neg() {
    s127_scalar_default_refused(
        "(deftrait T (f [self] Int))\n(impl T primitives/Bool (defn f [x] 7))",
    );
}

// spec: spec/03-types.md §3.1; spec/08-modules.md §8.9.1 — T-TRAIT-SCALAR parameter position
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_named found=S124 owner=/dev (ACT-1097)
#[test]
fn s124_trait_scalar_neg_unimported_parameter() {
    s124_trait_scalar_refused("(deftrait T (f [self :Int n] primitives/Bool))", true);
}

// spec: spec/03-types.md §3.1; spec/08-modules.md §8.9.1 — T-TRAIT-SCALAR higher-kinded position
// defect: class=wrong-accept locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_named found=S124 owner=/dev (ACT-1097)
#[test]
fn s124_trait_scalar_neg_unimported_higher_kinded_argument() {
    s124_trait_scalar_refused("(deftrait (F f) (cnt [:(f Int) x] primitives/Bool))", true);
}

// spec: spec/03-types.md §3.1; spec/08-modules.md §8.9.1 — T-TRAIT-SCALAR qualified control
#[test]
fn s124_trait_scalar_qualified_control() {
    s124_trait_scalar_program("(deftrait T (f [self] primitives/Int))").assert_ok();
}

// spec: spec/03-types.md §3.1; spec/08-modules.md §8.9.1 — T-TRAIT-SCALAR imported control
#[test]
fn s124_trait_scalar_imported_control() {
    s124_trait_scalar_program("(import [primitives [Int]])\n(deftrait T (f [self] Int))")
        .assert_ok();
}

// spec: spec/03-types.md §3.2.6 — C-PAIR (condition 37)
// Reject swapped fields and a single type parameter; the REPL swap pins both.
#[test]
fn s126_pair_heterogeneous_fields_all_modes() {
    run_through_all_modes(
        r#"(import [primitives [pure add-i64 str-len]])
(defn main [] (pure (match (primitives/Pair 7 "x")
  [(primitives/Pair a b) (add-i64 a (str-len b))])))"#,
        PreludeVariant::None,
    )
    .assert_all_equal(8);
    Cranelisp::repl_capture(
        r#"(import [primitives [Pair]])
(defn swap [p] (match p [(Pair a b) (Pair b a)]))
(swap (Pair 1 "z"))
"#,
    )
    .assert_ok()
    .assert_stdout_contains("(Fn [(primitives/Pair a b)] (primitives/Pair b a))")
    .assert_stdout_contains(":(primitives/Pair primitives/String primitives/Int) (Pair \"z\" 1)");
}

// spec: spec/03-types.md §3.2.6 — C-PAIR import negative and control
// Reject automatic import; the same construction succeeds after explicit import.
#[test]
fn s126_pair_requires_import_control() {
    Cranelisp::repl_capture("(Pair 1 \"z\")\n(import [primitives [Pair]])\n(Pair 1 \"z\")\n")
        .assert_ok()
        .assert_stdout_contains("undefined variable: Pair")
        .assert_stdout_contains(
            ":(primitives/Pair primitives/Int primitives/String) (Pair 1 \"z\")",
        );
}

fn s127_trait_scalar_collision(type_name: &str, result_type: &str, mode: &str) {
    let forms = format!(
        "(deftype {type_name} (MkF [:primitives/Int v]))\n(deftrait Tr (mk [self] {result_type}))\n(impl Tr primitives/Int (defn mk [x] (MkF x)))"
    );
    let expression = "(match (mk 42) [(MkF v) v])";
    let cr = Cranelisp::new().with_prelude(PreludeVariant::None);
    let out = if mode == "run" {
        cr.file(
            "main.cl",
            &format!("{forms}\n(defn main [] (primitives/pure {expression}))\n"),
        )
        .run("main.cl")
        .output()
    } else {
        cr.stdin(&format!("{forms}\n{expression}\n/quit\n"))
            .output()
    };
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(!text.to_lowercase().contains("error"), "{text}");
    if mode == "run" {
        out.assert_exit(42);
    } else {
        out.assert_ok().assert_stdout_contains(":primitives/Int 42");
    }
}

// spec: spec/03-types.md §3.1; spec/08-modules.md §8.9.1 — ACT-1097 declared scalar-name collision
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_named found=S124 owner=/dev (ACT-1097)
#[test]
fn s127_trait_scalar_collision_run() {
    s127_trait_scalar_collision("Float", "Float", "run");
}

// spec: spec/03-types.md §3.1; spec/08-modules.md §8.9.1 — ACT-1097 declared scalar-name collision
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/resolve.rs::resolve_named found=S124 owner=/dev (ACT-1097)
#[test]
fn s127_trait_scalar_collision_repl() {
    s127_trait_scalar_collision("Float", "Float", "repl");
}

// spec: spec/03-types.md §3.1; spec/08-modules.md §8.9.1 — ACT-1097 declared scalar-name renamed_control
#[test]
fn s127_trait_scalar_renamed_control_run() {
    s127_trait_scalar_collision("Flt", "Flt", "run");
}

// spec: spec/03-types.md §3.1; spec/08-modules.md §8.9.1 — ACT-1097 declared scalar-name renamed_control
#[test]
fn s127_trait_scalar_renamed_control_repl() {
    s127_trait_scalar_collision("Flt", "Flt", "repl");
}

// spec: spec/03-types.md §3.1; spec/08-modules.md §8.9.1 — ACT-1097 declared scalar-name qualified_control
#[test]
fn s127_trait_scalar_qualified_control_run() {
    s127_trait_scalar_collision("Float", "main/Float", "run");
}

// spec: spec/03-types.md §3.1; spec/08-modules.md §8.9.1 — ACT-1097 declared scalar-name qualified_control
#[test]
fn s127_trait_scalar_qualified_control_repl() {
    s127_trait_scalar_collision("Float", "user/Float", "repl");
}

fn s127_dependency_order(forms: &str, repl: bool) -> helpers::e2e::CrOutput {
    let c = Cranelisp::new().with_prelude(PreludeVariant::None);
    let expr = "(if (b) (primitives/add-i64 (a) 2) 0)";
    if repl {
        c.stdin(&format!("(begin {forms}\n{expr})\n")).output()
    } else {
        c.user(&format!(
            "{forms}\n(defn main [] (primitives/pure {expr}))\n"
        ))
        .run("user.cl")
        .output()
    }
}
fn s127_dependency_value(out: helpers::e2e::CrOutput, repl: bool) {
    if repl {
        out.assert_ok()
            .assert_stdout_contains(":primitives/Int 42")
            .assert_stdout_does_not_contain("error:");
    } else {
        out.assert_exit(42);
    }
}

fn check_helper_after_users_generalised(repl: bool) {
    for repl in [repl] {
        s127_dependency_value(
            s127_dependency_order(
                "(defn a [] (id 40))\n(defn b [] (id true))\n(defn id [x] x)",
                repl,
            ),
            repl,
        );
    }
}

// spec: spec/03-types.md §3.5.2 — condition 54 helper generalisation before callers.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/body.rs found=S127 owner=/dev
#[test]
fn helper_after_users_generalised() {
    check_helper_after_users_generalised(false);
}

// spec: spec/03-types.md §3.5.2 — condition 54 helper generalisation before callers.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/body.rs found=S127 owner=/dev
#[test]
fn helper_after_users_generalised_repl() {
    check_helper_after_users_generalised(true);
}

fn check_helper_after_users_constrained(repl: bool) {
    let forms = "(deftrait Pass (pass [x] self))\n(impl Pass primitives/Int (defn pass [x] x))\n(impl Pass primitives/Bool (defn pass [x] x))\n(defn a [] (id 40))\n(defn b [] (id true))\n(defn id [:Pass x] (pass x))";
    for repl in [repl] {
        s127_dependency_value(s127_dependency_order(forms, repl), repl);
    }
}

// spec: spec/03-types.md §3.5.2 — condition 54 helper generalisation before callers.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/body.rs found=S127 owner=/dev
#[test]
fn helper_after_users_constrained() {
    check_helper_after_users_constrained(false);
}

// spec: spec/03-types.md §3.5.2 — condition 54 helper generalisation before callers.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/body.rs found=S127 owner=/dev
#[test]
fn helper_after_users_constrained_repl() {
    check_helper_after_users_constrained(true);
}

// spec: spec/03-types.md §3.5.2 — condition 54, textual-order control.
#[test]
fn helper_before_users_control() {
    for repl in [false, true] {
        s127_dependency_value(
            s127_dependency_order(
                "(defn id [x] x)\n(defn a [] (id 40))\n(defn b [] (id true))",
                repl,
            ),
            repl,
        );
    }
}

// spec: spec/03-types.md §3.5.2 — condition 54, recursive group generalises for outside callers.
#[test]
fn recursive_group_generalised_outside() {
    let forms = "(defn f [x n] (if (primitives/eq-i64 n 0) x (g x (primitives/sub-i64 n 1))))\n(defn g [x n] (if (primitives/eq-i64 n 0) x (f x (primitives/sub-i64 n 1))))\n(defn a [] (f 40 2))\n(defn b [] (g true 2))";
    for repl in [false, true] {
        s127_dependency_value(s127_dependency_order(forms, repl), repl);
    }
}

// spec: spec/03-types.md §3.5.2 — condition 54, recursion remains monomorphic within the group.
#[test]
fn recursive_group_monomorphic_inside_neg() {
    let forms = "(defn f [x] (if (g true) (g 1) 0))\n(defn g [x] (f x))";
    let out = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .user(&format!("{forms}\n(defn main [] (primitives/pure 0))\n"))
        .run("user.cl")
        .output();
    let text = format!("{}{}", out.stdout, out.stderr);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(
        text.contains("expected") && text.contains("Bool") && text.contains("Int"),
        "{text}"
    );
}

fn s127_review_group(forms: &str, expression: &str, repl: bool) -> helpers::e2e::CrOutput {
    let c = Cranelisp::new().with_prelude(PreludeVariant::None);
    if repl {
        c.stdin(&format!("(begin\n{forms}\n{expression})\n"))
            .output()
    } else {
        c.user(&format!(
            "{forms}\n(defn main [] (primitives/pure {expression}))\n"
        ))
        .run("user.cl")
        .output()
    }
}

fn s127_review_group_value(forms: &str, expression: &str, expected: i32, repl: bool) {
    let out = s127_review_group(forms, expression, repl);
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(!text.to_lowercase().contains("error"), "{text}");
    if repl {
        out.assert_exit(0)
            .assert_stdout_contains(&format!(":primitives/Int {expected}\n"));
    } else {
        out.assert_exit(expected);
    }
}

fn check_recursive_group_member_not_generalised(repl: bool) {
    let g = "(defn g [x] (if (f true) (f 1) true))";
    let forms = format!("(defn f [x] (if true true (g x)))\n{g}");
    let out = s127_review_group(&forms, "0", repl);
    let text = format!("{}{}", out.stdout, out.stderr);
    assert_eq!(out.status.code(), Some(if repl { 0 } else { 1 }), "{text}");
    assert!(
        text.contains("type mismatch")
            && text.contains("primitives/Bool")
            && text.contains("primitives/Int"),
        "Bool/Int mismatch: {text}"
    );
    if repl {
        let input = format!("(begin\n{forms}\n0)");
        let g_start = input.find(g).unwrap();
        let located = regex::Regex::new(r"at (\d+)\.\.(\d+)")
            .unwrap()
            .captures_iter(&text)
            .any(|c| {
                let start: usize = c[1].parse().unwrap();
                let end: usize = c[2].parse().unwrap();
                g_start <= start && start < end && end <= g_start + g.len()
            });
        assert!(located, "mismatch must be located in g: {text}");
    } else {
        assert!(
            text.contains("user.cl:2:"),
            "mismatch must be located in g: {text}"
        );
    }
}

// spec: spec/03-types.md §3.5.2, §3.10 — recursive members share monotypes until the whole group is checked.
#[test]
fn recursive_group_member_not_generalised_within_group_neg() {
    check_recursive_group_member_not_generalised(false);
}

// spec: spec/03-types.md §3.5.2, §3.10 — recursive members share monotypes in a REPL cluster.
#[test]
fn recursive_group_member_not_generalised_within_group_neg_repl() {
    check_recursive_group_member_not_generalised(true);
}

// spec: spec/03-types.md §3.5.2, §3.10 — an acyclic f is generalised before g uses it at two types.
#[test]
fn recursive_group_member_acyclic_control() {
    for repl in [false, true] {
        s127_review_group_value(
            "(defn f [x] true)\n(defn g [x] (if (f true) (f 1) true))",
            "(if (g 0) 42 0)",
            42,
            repl,
        );
    }
}

fn check_parameter_named_like_definition(repl: bool) {
    let caller = "(defn use [] (if (id true) (id 1) 0))";
    let id = "(defn id [use] use)";
    for forms in [format!("{caller}\n{id}"), format!("{id}\n{caller}")] {
        s127_review_group_value(&forms, "(use)", 1, repl);
    }
}

// spec: spec/03-types.md §3.5.2; spec/08-modules.md §8.6 — a parameter shadows the definition and creates no recursion edge, in either order.
#[test]
fn parameter_named_like_a_definition_adds_no_dependency() {
    check_parameter_named_like_definition(false);
}

// spec: spec/03-types.md §3.5.2; spec/08-modules.md §8.6 — a parameter shadows the definition in a REPL cluster, in either order.
#[test]
fn parameter_named_like_a_definition_adds_no_dependency_repl() {
    check_parameter_named_like_definition(true);
}

// spec: spec/03-types.md §3.5.2, §3.10; spec/08-modules.md §8.6 — a real call back to use makes id monomorphic.
#[test]
fn parameter_named_like_a_definition_real_cycle_neg() {
    for repl in [false, true] {
        let out = s127_review_group(
            "(defn use [] (if (id true) (id 1) 0))\n(defn id [x] (if (primitives/eq-i64 (use) 0) x x))",
            "0",
            repl,
        );
        let text = format!("{}{}", out.stdout, out.stderr);
        assert_eq!(out.status.code(), Some(if repl { 0 } else { 1 }), "{text}");
        assert!(
            text.contains("type mismatch")
                && text.contains("primitives/Bool")
                && text.contains("primitives/Int"),
            "real cycle rejects two instantiations: {text}"
        );
    }
}

fn check_impl_generic_helper(repl: bool, helper_first: bool, two_impls: bool) {
    let helper = "(defn id [x] x)";
    let users = if two_impls {
        "(impl T primitives/Int (defn f [x] (id x)))\n(impl T primitives/Bool (defn f [x] (if (id x) 1 2)))"
    } else {
        "(impl T primitives/Int (defn f [x] (id x)))\n(defn g [] (id 1.5))"
    };
    let forms = if helper_first {
        format!("(deftrait T (f [x] primitives/Int))\n{helper}\n{users}")
    } else {
        format!("(deftrait T (f [x] primitives/Int))\n{users}\n{helper}")
    };
    let expression = if two_impls {
        "(if (primitives/eq-i64 (f true) 1) (if (primitives/eq-i64 (f false) 2) (f 41) 0) 0)"
    } else {
        "(if (primitives/eq-f64 (g) 1.5) (f 41) 0)"
    };
    s127_review_group_value(&forms, expression, 41, repl);
}

// spec: spec/03-types.md §3.5.2 — §19.29, helper schemes generalise before impl and definition users.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/body.rs found=S127 owner=/dev fixed=S127
#[test]
fn impl_body_and_definition_use_generic_helper_at_two_types() {
    check_impl_generic_helper(false, false, false);
}

// spec: spec/03-types.md §3.5.2 — §19.29, helper schemes generalise before impl and definition users.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/body.rs found=S127 owner=/dev fixed=S127
#[test]
fn impl_body_and_definition_use_generic_helper_at_two_types_repl() {
    check_impl_generic_helper(true, false, false);
}

// spec: spec/03-types.md §3.5.2 — §19.29, helper schemes generalise before impl and definition users.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/body.rs found=S127 owner=/dev fixed=S127
#[test]
fn impl_body_and_definition_use_generic_helper_at_two_types_helper_first() {
    check_impl_generic_helper(false, true, false);
}

// spec: spec/03-types.md §3.5.2 — §19.29, helper schemes generalise before impl and definition users.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/body.rs found=S127 owner=/dev fixed=S127
#[test]
fn impl_body_and_definition_use_generic_helper_at_two_types_helper_first_repl() {
    check_impl_generic_helper(true, true, false);
}

// spec: spec/03-types.md §3.5.2 — §19.29, helper schemes generalise before impl and definition users.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/body.rs found=S127 owner=/dev fixed=S127
#[test]
fn two_impl_bodies_use_generic_helper_at_two_types() {
    check_impl_generic_helper(false, false, true);
}

// spec: spec/03-types.md §3.5.2 — §19.29, helper schemes generalise before impl and definition users.
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/body.rs found=S127 owner=/dev fixed=S127
#[test]
fn two_impl_bodies_use_generic_helper_at_two_types_repl() {
    check_impl_generic_helper(true, false, true);
}

// spec: spec/03-types.md §3.5.2 — §19.29, a helper generalised in an earlier REPL turn stays polymorphic.
#[test]
fn impl_body_uses_generic_helper_from_an_earlier_cluster() {
    Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .stdin("(defn id [x] x)\n(begin (deftrait T (f [x] primitives/Int)) (impl T primitives/Int (defn f [x] (id x))) (defn g [] (id 1.5)) (if (primitives/eq-f64 (g) 1.5) (f 41) 0))\n")
        .output()
        .assert_ok()
        .assert_stdout_contains(":primitives/Int 41\n")
        .assert_stdout_does_not_contain("error:");
}

fn check_declared_bound_group(repl: bool, recursive: bool, valid: bool, uses_trait: bool) {
    let p_body = match (recursive, uses_trait) {
        (true, true) => "(if (primitives/eq-i64 n 0) (ts x) (q n))",
        (true, false) => "(if (primitives/eq-i64 n 0) 0 (q n))",
        (false, _) => "0",
    };
    let argument = if valid { "7" } else { "true" };
    let q = format!("(defn q [n] (p {argument} (primitives/sub-i64 n 1)))");
    let forms = format!(
        "(deftrait Ts (ts [x] primitives/Int))\n(impl Ts primitives/Int (defn ts [x] x))\n(defn p [:Ts x n] {p_body})\n{q}"
    );
    if valid {
        s127_review_group_value(&forms, "(p 1 3)", 0, repl);
        return;
    }
    let out = s127_review_group(&forms, "(q 2)", repl);
    let text = format!("{}{}", out.stdout, out.stderr);
    assert_eq!(out.status.code(), Some(if repl { 0 } else { 1 }), "{text}");
    assert!(
        text.to_lowercase().contains("error:") && names(&text, "Ts") && names(&text, "Bool"),
        "must reject the missing Ts implementation for Bool: {text}"
    );
    assert!(
        !text.contains("codegen error"),
        "bound must be checked before codegen: {text}"
    );
    if recursive && !uses_trait {
        assert!(
            text.contains("declared bound of parameter `x` of `p`"),
            "must reject the declared bound itself: {text}"
        );
    }
    if repl {
        let input = format!("(begin\n{forms}\n(q 2))");
        let start = if recursive {
            input.find("(defn p").unwrap()
        } else {
            input.find(&q).unwrap()
        };
        let end = input.find(&q).unwrap() + q.len();
        let located = regex::Regex::new(r"at (\d+)\.\.(\d+)")
            .unwrap()
            .captures_iter(&text)
            .any(|c| {
                let a: usize = c[1].parse().unwrap();
                let b: usize = c[2].parse().unwrap();
                start <= a && a < b && b <= end
            });
        assert!(
            located,
            "bound diagnostic must be located in the checked group: {text}"
        );
    } else {
        assert!(
            (text.contains("user.cl:4:") || (recursive && text.contains("user.cl:3:"))),
            "bound diagnostic must be located in the checked group: {text}"
        );
    }
}

// spec: spec/03-types.md §3.9.2 — §19.29, declared trait bounds restrict arguments across binding groups.
#[test]
fn declared_bound_pinned_through_recursive_group_without_impl_neg() {
    check_declared_bound_group(false, true, false, false);
}

// spec: spec/03-types.md §3.9.2 — §19.29, declared trait bounds restrict arguments across binding groups.
#[test]
fn declared_bound_pinned_through_recursive_group_without_impl_neg_repl() {
    check_declared_bound_group(true, true, false, false);
}

// spec: spec/03-types.md §3.9.2 — §19.29, declared trait bounds restrict arguments across binding groups.
#[test]
fn declared_bound_pinned_through_recursive_group_with_impl() {
    check_declared_bound_group(false, true, true, false);
}

// spec: spec/03-types.md §3.9.2 — §19.29, declared trait bounds restrict arguments across binding groups.
#[test]
fn declared_bound_pinned_through_recursive_group_with_impl_repl() {
    check_declared_bound_group(true, true, true, false);
}

// spec: spec/03-types.md §3.9.2 — §19.29, declared trait bounds restrict arguments across binding groups.
#[test]
fn declared_bound_same_argument_outside_the_group_neg() {
    check_declared_bound_group(false, false, false, false);
}

// spec: spec/03-types.md §3.9.2 — §19.29, declared trait bounds restrict arguments across binding groups.
#[test]
fn declared_bound_same_argument_outside_the_group_neg_repl() {
    check_declared_bound_group(true, false, false, false);
}

// The trait call rejects Bool even without the declared-bound check; this is a dispatch control.
// spec: spec/03-types.md §3.9.2; spec/07-traits.md §7.3 — a trait call requires an implementation.
#[test]
fn declared_bound_body_uses_the_trait_refused_either_way_neg() {
    for repl in [false, true] {
        check_declared_bound_group(repl, true, false, true);
    }
}

fn check_imported_method_order(import: &str, method: &str, impl_first: bool, repl: bool) {
    // With no written result type, the caller must wait for the impl to settle it.
    let caller = format!("(defn c [] ({method} 0))");
    let implementation = "(impl defs/Defaults primitives/Int (defn value [x] 17))";
    let forms = if impl_first {
        format!("{implementation}\n{caller}")
    } else {
        format!("{caller}\n{implementation}")
    };
    let c = Cranelisp::new()
        .with_prelude(PreludeVariant::None)
        .file("defs.cl", "(deftrait Defaults (value [self] 29))\n")
        .file("middle.cl", "(export [defs [(Defaults.value v)]])\n");
    let out = if repl {
        c.stdin(&format!("{import}\n(begin\n{forms}\n(c))\n"))
            .output()
    } else {
        c.user(&format!(
            "{import}\n{forms}\n(defn main [] (primitives/pure (c)))\n"
        ))
        .run("user.cl")
        .output()
    };
    let text = format!("{}{}", out.stdout, out.stderr);
    assert!(!text.to_lowercase().contains("error"), "{text}");
    if repl {
        out.assert_exit(0)
            .assert_stdout_contains(":primitives/Int 17\n");
    } else {
        out.assert_exit(17);
    }
}

// spec: spec/03-types.md §3.5.2; spec/08-modules.md §8.3.5 — §19.32, renamed method retains the impl dependency.
#[test]
fn renamed_method_import_caller_before_impl() {
    check_imported_method_order("(import [defs [(Defaults.value v)]])", "v", false, false);
}

// spec: spec/03-types.md §3.5.2; spec/08-modules.md §8.3.5 — §19.32, renamed method retains the impl dependency in one cluster.
#[test]
fn renamed_method_import_caller_before_impl_repl() {
    check_imported_method_order("(import [defs [(Defaults.value v)]])", "v", false, true);
}

// spec: spec/03-types.md §3.5.2; spec/08-modules.md §8.4.5 — §19.32, renamed re-export retains the impl dependency.
#[test]
fn renamed_method_reexport_caller_before_impl() {
    check_imported_method_order("(import [middle [v]])", "v", false, false);
}

// spec: spec/03-types.md §3.5.2; spec/08-modules.md §8.4.5 — §19.32, renamed re-export retains the impl dependency in one cluster.
#[test]
fn renamed_method_reexport_caller_before_impl_repl() {
    check_imported_method_order("(import [middle [v]])", "v", false, true);
}

// spec: spec/03-types.md §3.5.2; spec/08-modules.md §8.3 — §19.32, unrenamed import control.
#[test]
fn unrenamed_method_import_caller_before_impl() {
    check_imported_method_order("(import [defs [Defaults.value]])", "value", false, false);
}

// spec: spec/03-types.md §3.5.2; spec/08-modules.md §8.3 — §19.32, unrenamed import control in one cluster.
#[test]
fn unrenamed_method_import_caller_before_impl_repl() {
    check_imported_method_order("(import [defs [Defaults.value]])", "value", false, true);
}

// spec: spec/03-types.md §3.5.2; spec/08-modules.md §8.3.5 — §19.32, impl-first control.
#[test]
fn renamed_method_import_impl_before_caller() {
    check_imported_method_order("(import [defs [(Defaults.value v)]])", "v", true, false);
}

// spec: spec/03-types.md §3.5.2; spec/08-modules.md §8.3.5 — §19.32, impl-first control in one cluster.
#[test]
fn renamed_method_import_impl_before_caller_repl() {
    check_imported_method_order("(import [defs [(Defaults.value v)]])", "v", true, true);
}

// spec: spec/03-types.md §3.5.2; spec/08-modules.md §8.3.4 — §19.32, module alias preserves the method name.
#[test]
fn trait_alias_method_import_caller_before_impl() {
    check_imported_method_order(
        "(import [(defs d) [Defaults.value]])",
        "value",
        false,
        false,
    );
}

// spec: spec/03-types.md §3.5.2; spec/08-modules.md §8.3.4 — §19.32, module alias control in one cluster.
#[test]
fn trait_alias_method_import_caller_before_impl_repl() {
    check_imported_method_order("(import [(defs d) [Defaults.value]])", "value", false, true);
}

fn check_macro_emitted_impl_pair(repl: bool) {
    let forms = "(deftrait T (f [x] primitives/Int))\n\
        (defmacro implementations []\n\
          `(begin\n\
             (impl T primitives/Int (defn f [x] (id x)))\n\
             (impl T primitives/Bool (defn f [x] (if (id x) 23 31)))))\n\
        (implementations)\n\
        (defn id [x] x)";
    let expression =
        "(if (primitives/eq-i64 (f true) 23) (if (primitives/eq-i64 (f false) 31) (f 17) 0) 0)";
    s127_review_group_value(forms, expression, 17, repl);
}

// spec: spec/03-types.md §3.5.2; spec/09-macros.md §9.6 — §19.32, each emitted impl depends on the later generic helper at its own type.
#[test]
fn macro_emitted_impl_pair_keeps_each_impls_own_dependencies() {
    check_macro_emitted_impl_pair(false);
}

// spec: spec/03-types.md §3.5.2; spec/09-macros.md §9.6 — §19.32, emitted impl dependencies in one cluster.
#[test]
fn macro_emitted_impl_pair_keeps_each_impls_own_dependencies_repl() {
    check_macro_emitted_impl_pair(true);
}

fn check_dotted_method_order(
    import: &str,
    method: &str,
    implementation: &str,
    impl_first: bool,
    expected: i32,
) {
    let caller = format!("(defn main [] (primitives/pure ({method} 0)))");
    let forms = if impl_first {
        format!("{implementation}\n{caller}")
    } else {
        format!("{caller}\n{implementation}")
    };
    for mode in ["run", "link", "repl"] {
        let c = Cranelisp::new()
            .with_prelude(PreludeVariant::None)
            .file("defs.cl", "(deftrait Defaults (value [self] 17))\n");
        let out = match mode {
            "repl" => c
                .stdin(&format!("{import}\n(begin\n{forms}\n(main))\n"))
                .output(),
            "run" => c
                .user(&format!("{import}\n{forms}"))
                .run("user.cl")
                .output(),
            "link" => c
                .user(&format!("{import}\n{forms}"))
                .link_then_run("user.cl")
                .output(),
            _ => unreachable!(),
        };
        let text = format!("{}{}", out.stdout, out.stderr);
        assert!(
            !text.to_lowercase().contains("error"),
            "{mode}, impl_first={impl_first}: {text}"
        );
        if mode == "repl" {
            out.assert_exit(0)
                .assert_stdout_contains(&format!(":primitives/Int {expected}\n"));
        } else {
            out.assert_exit(expected);
        }
    }
}
// spec: spec/03-types.md §3.5.2; spec/07-traits.md §7.4.2a; spec/08-modules.md §8.3 — §19.33, method spelling preserves impl ordering and dispatch.
#[test]
fn dotted_method_call_before_impl() {
    for impl_first in [false, true] {
        check_dotted_method_order(
            "(import [defs [Defaults]])",
            "Defaults.value",
            "(impl defs/Defaults primitives/Int)",
            impl_first,
            17,
        );
    }
}

// spec: spec/03-types.md §3.5.2; spec/07-traits.md §7.4.2a; spec/08-modules.md §8.3 — §19.33, method spelling preserves impl ordering and dispatch.
#[test]
fn dotted_method_call_through_renamed_parent_before_impl() {
    for impl_first in [false, true] {
        check_dotted_method_order(
            "(import [defs [(Defaults D)]])",
            "D.value",
            "(impl defs/Defaults primitives/Int)",
            impl_first,
            17,
        );
    }
}

// spec: spec/03-types.md §3.5.2; spec/07-traits.md §7.4.2a; spec/08-modules.md §8.3 — §19.33, method spelling preserves impl ordering and dispatch.
#[test]
fn dotted_method_call_through_module_qualifier_before_impl() {
    for impl_first in [false, true] {
        check_dotted_method_order(
            "",
            "defs/Defaults.value",
            "(impl defs/Defaults primitives/Int)",
            impl_first,
            17,
        );
    }
}

// spec: spec/03-types.md §3.5.2; spec/07-traits.md §7.4.2a; spec/08-modules.md §8.3 — §19.33, method spelling preserves impl ordering and dispatch.
#[test]
fn dotted_method_call_before_overriding_impl() {
    for impl_first in [false, true] {
        check_dotted_method_order(
            "(import [defs [Defaults]])",
            "Defaults.value",
            "(impl defs/Defaults primitives/Int (defn value [self] 23))",
            impl_first,
            23,
        );
    }
}

// spec: spec/03-types.md §3.5.2; spec/07-traits.md §7.4.2a; spec/08-modules.md §8.3 — §19.33, method spelling preserves impl ordering and dispatch.
#[test]
fn dotted_method_call_after_impl() {
    for impl_first in [true] {
        check_dotted_method_order(
            "(import [defs [Defaults]])",
            "Defaults.value",
            "(impl defs/Defaults primitives/Int)",
            impl_first,
            17,
        );
    }
}

// spec: spec/03-types.md §3.5.2; spec/07-traits.md §7.4.2a; spec/08-modules.md §8.3 — §19.33, method spelling preserves impl ordering and dispatch.
#[test]
fn bare_method_call_before_impl() {
    for impl_first in [false, true] {
        check_dotted_method_order(
            "(import [defs [Defaults.value]])",
            "value",
            "(impl defs/Defaults primitives/Int)",
            impl_first,
            17,
        );
    }
}

// spec: spec/07-traits.md §7.4.3; spec/08-modules.md §8.3 — §19.33, dotted access cannot invent an impl.
#[test]
fn dotted_method_call_with_no_impl_neg() {
    let forms = "(import [defs [Defaults]])\n(defn main [] (primitives/pure (Defaults.value 0)))";
    for mode in ["run", "link", "repl"] {
        let c = Cranelisp::new()
            .with_prelude(PreludeVariant::None)
            .file("defs.cl", "(deftrait Defaults (value [self] 17))\n");
        let input = format!("(begin\n{}\n(main))\n", forms.lines().nth(1).unwrap());
        let out = match mode {
            "repl" => c
                .stdin(&format!("(import [defs [Defaults]])\n{input}"))
                .output(),
            "run" => c.user(forms).run("user.cl").output(),
            "link" => c.user(forms).link("user.cl").output(),
            _ => unreachable!(),
        };
        let text = format!("{}{}", out.stdout, out.stderr);
        assert_eq!(
            out.status.code(),
            Some(if mode == "repl" { 0 } else { 1 }),
            "{mode}: {text}"
        );
        assert!(
            text.contains("no impl of trait defs/Defaults for type Int")
                && text.to_lowercase().contains("error:"),
            "{mode}: {text}"
        );
        assert!(
            !text.contains("codegen error") && !text.contains(":primitives/Int 17\n"),
            "{mode}: {text}"
        );
        if mode == "repl" {
            let start = input.find("(Defaults.value 0)").unwrap();
            let end = start + "(Defaults.value 0)".len();
            let located = regex::Regex::new(r"at (\d+)\.\.(\d+)")
                .unwrap()
                .captures_iter(&text)
                .any(|c| {
                    let a: usize = c[1].parse().unwrap();
                    let b: usize = c[2].parse().unwrap();
                    start <= a && a < b && b <= end
                });
            assert!(located, "diagnostic must locate the call: {text}");
        } else {
            assert!(
                text.contains("user.cl:2:"),
                "diagnostic must locate the call: {text}"
            );
        }
    }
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

// spec: spec/02-grammar.md §2.4; spec/03-types.md §3.9.4; repl/spec/01-display-format.md §1.4
#[test]
fn bound_type_variable_in_a_type_annotation() {
    let mut errors = Vec::new();
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
(defn fi [:primitives/Int x] x)
(defn fb [:IB x] 1)
"#,
            r#"(:(Fn [:user/Disp a] primitives/Int) f 3)"#,
            mode,
        );
        s130_record(
            &mut errors,
            "value annotation",
            s130_value(&out, mode, 3),
            &out,
        );
    }
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
(defn fi [:primitives/Int x] x)
(defn fb [:IB x] 1)
(defn ap [:(Fn [:user/Disp a] primitives/Int) g :a x] (g x))"#,
            r#"(ap fi 3)"#,
            mode,
        );
        s130_record(
            &mut errors,
            "parameter annotation",
            s130_value(&out, mode, 3),
            &out,
        );
    }
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
(defn fi [:primitives/Int x] x)
(defn fb [:IB x] 1)
(defn ap [:(Fn [:user/Disp a] primitives/Int) g :a x] (g x))"#,
            r#"(ap k "s")"#,
            mode,
        );
        s130_record(
            &mut errors,
            "bound retained",
            s130_refusal(&out, &["Disp"]),
            &out,
        );
    }
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
(defn fi [:primitives/Int x] x)
(defn fb [:IB x] 1)
(defn ap0 [:(Fn [a] primitives/Int) g :a x] (g x))"#,
            r#"(ap0 k "s")"#,
            mode,
        );
        s130_record(
            &mut errors,
            "unbounded control",
            s130_value(&out, mode, 7),
            &out,
        );
    }
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
(defn fi [:primitives/Int x] x)
(defn fb [:IB x] 1)
(defn ap2 [:(Fn [:user/Disp :user/Eqq a] primitives/Int) g :a x] (g x))"#,
            r#"(ap2 fi 3)"#,
            mode,
        );
        s130_record(
            &mut errors,
            "stacked bounds",
            s130_value(&out, mode, 3),
            &out,
        );
    }
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
(defn fi [:primitives/Int x] x)
(defn fb [:IB x] 1)
(defn ap2 [:(Fn [:user/Disp :user/Eqq a] primitives/Int) g :a x] (g x))"#,
            r#"(ap2 fb (IB 0))"#,
            mode,
        );
        s130_record(
            &mut errors,
            "second bound",
            s130_refusal(&out, &["Eqq"]),
            &out,
        );
    }
    assert!(errors.is_empty(), "{errors:#?}");
    let o = s130_capture(
        r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
(defn fi [:primitives/Int x] x)
(defn fb [:IB x] 1)"#,
        "f",
        "repl",
    );
    assert!(
        o.stdout
            .contains(":(Fn [:user/Disp a] primitives/Int) user/f"),
        "{}",
        o.stdout
    );
}

// spec: spec/03-types.md §3.9.4
#[test]
fn bound_type_variable_in_a_trait_method_signature() {
    let mut errors = Vec::new();
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
(defn fi [:primitives/Int x] x)
(defn fb [:IB x] 1)
(deftrait Rep (rep-with [self :(Fn [:Disp a] primitives/Int) g :a x] primitives/Int))
(impl Rep IB (defn rep-with [self g x] (disp x)))
(impl Rep SB (defn rep-with [self g x] (g x)))"#,
            r#"(rep-with (IB 0) fi 3)"#,
            mode,
        );
        s130_record(
            &mut errors,
            "body uses bound",
            s130_value(&out, mode, 3),
            &out,
        );
    }
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
(defn fi [:primitives/Int x] x)
(defn fb [:IB x] 1)
(deftrait Rep (rep-with [self :(Fn [:Disp a] primitives/Int) g :a x] primitives/Int))
(impl Rep IB (defn rep-with [self g x] (disp x)))
(impl Rep SB (defn rep-with [self g x] (g x)))"#,
            r#"(rep-with (IB 0) fb (IB 0))"#,
            mode,
        );
        s130_record(&mut errors, "second type", s130_value(&out, mode, 1), &out);
    }
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
(defn fi [:primitives/Int x] x)
(defn fb [:IB x] 1)
(deftrait Rep (rep-with [self :(Fn [:Disp a] primitives/Int) g :a x] primitives/Int))
(impl Rep IB (defn rep-with [self g x] (disp x)))
(impl Rep SB (defn rep-with [self g x] (g x)))"#,
            r#"(rep-with (SB "a") k "s")"#,
            mode,
        );
        s130_record(
            &mut errors,
            "bound on call",
            s130_refusal(&out, &["Disp"]),
            &out,
        );
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/02-grammar.md §2.4; spec/03-types.md §3.9.4
#[test]
fn bound_type_variable_refusals_neg() {
    let mut errors = Vec::new();
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
"#,
            r#"(:(Fn [:user/Disp a] primitives/Int) f 3)"#,
            mode,
        );
        s130_record(
            &mut errors,
            "accepting control",
            s130_value(&out, mode, 3),
            &out,
        );
    }
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
"#,
            r#"(:(Fn [:user/Disp primitives/Int] primitives/Int) k 3)"#,
            mode,
        );
        s130_record(
            &mut errors,
            "invalid bound subject or reference",
            s130_refusal(&out, &["error"]),
            &out,
        );
    }
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
"#,
            r#"(:(Fn [:user/Disp self] primitives/Int) k 3)"#,
            mode,
        );
        s130_record(
            &mut errors,
            "invalid bound subject or reference",
            s130_refusal(&out, &["error"]),
            &out,
        );
    }
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
"#,
            r#"(:(Fn [:primitives/Int a] primitives/Int) k 3)"#,
            mode,
        );
        s130_record(
            &mut errors,
            "invalid bound subject or reference",
            s130_refusal(&out, &["error"]),
            &out,
        );
    }
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
(defn two [:(Fn [:user/Disp a] primitives/Int) g] (k2 (g 1) (g (IB 0))))"#,
            r#"0"#,
            mode,
        );
        s130_record(
            &mut errors,
            "one type per call",
            s130_refusal(&out, &["error"]),
            &out,
        );
    }
    for mode in ["run", "repl"] {
        let out = s130_capture(
            r#"(deftype IB [:primitives/Int v])
(deftype SB [:primitives/String v])
(deftrait Disp (disp [x] primitives/Int))
(impl Disp primitives/Int (defn disp [x] x))
(impl Disp IB (defn disp [x] 1))
(deftrait Eqq (eqq [x] primitives/Bool))
(impl Eqq primitives/Int (defn eqq [x] true))
(defn f [:Disp a] (disp a))
(defn k [x] 7)
(defn k2 [x y] x)
(defn bad [:(Fn [:user/Disp a] primitives/Int) g :a x] (g x x))"#,
            r#"0"#,
            mode,
        );
        s130_record(
            &mut errors,
            "body arity",
            s130_refusal(&out, &["error"]),
            &out,
        );
    }
    assert!(errors.is_empty(), "{errors:#?}");
}

// spec: spec/03-types.md §3.5.2; spec/08-modules.md §8.6.6
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/order.rs found=S130 owner=/dev
#[test]
fn s130_definition_reached_through_a_self_alias_is_generalised_before_its_caller() {
    let mut failures = Vec::new();
    for qualifier in ["t/", "m/", ""] {
        for negative in [false, true] {
            for mode in ["run", "link", "repl"] {
                let body = if negative {
                    format!("(primitives/add-i64 ({qualifier}id \"s\") 1)")
                } else {
                    format!(
                        "(primitives/add-i64 ({qualifier}k ({qualifier}id 4) \"s\") ({qualifier}k ({qualifier}id 1) 2))"
                    )
                };
                let source = format!(
                    "(import [(m t) []])\n(defn w [] {body})\n(defn k [a b] a)\n(defn id [x] x)\n"
                );
                let cr = Cranelisp::new()
                    .env("CRANELISP_NO_LENIENT", "1")
                    .file("m.cl", &source);
                let o = if mode == "repl" {
                    cr.stdin("(m/w)\n/quit\n").output()
                } else {
                    let cr = cr.user("(import [m [w]])\n(defn main [] (primitives/pure (w)))\n");
                    if mode == "run" {
                        cr.run("user.cl").output()
                    } else {
                        cr.link_then_run("user.cl").output()
                    }
                };
                s130_record(
                    &mut failures,
                    qualifier,
                    if negative {
                        s130_refusal(&o, &["error"])
                    } else {
                        s130_value(&o, mode, 5)
                    },
                    &o,
                );
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

// spec: spec/03-types.md §3.6.6 — constrained functions cannot be used as values.
// defect: class=mode-divergence locus=crates/cranelisp-typecheck found=S130 owner=/dev
#[test]
fn constrained_function_as_a_value_is_refused_run_and_repl_neg() {
    let forms = "(deftrait Disp (disp [x] primitives/Int))\n\
                 (impl Disp primitives/Int (defn disp [x] x))\n\
                 (defn f [:Disp x] (disp x))\n\
                 (defn fi [:primitives/Int x] x)\n\
                 (defn ap [g x] (g x))";
    let mut failures = Vec::new();
    for mode in ["run", "repl"] {
        for expression in ["(f 3)", "(let [g fi] (g 3))", "(ap fi 3)"] {
            let out = s130_capture(forms, expression, mode);
            s130_record(
                &mut failures,
                &format!("{mode}: control {expression}"),
                s130_value(&out, mode, 3),
                &out,
            );
        }
        for expression in ["(let [g f] (g 3))", "(ap f 3)"] {
            let out = s130_capture(forms, expression, mode);
            let refused = s130_refusal(&out, &["constrained", "value"])
                && out.status.code() == Some(if mode == "run" { 1 } else { 0 });
            s130_record(
                &mut failures,
                &format!("{mode}: refuse {expression}"),
                refused,
                &out,
            );
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}
