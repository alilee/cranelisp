//! Per-submodule tests for `program/support.rs` — the `self`-less toolbox:
//! child enumeration, subst walkers, AST-annotation writers, name manglers and
//! the macro-clause predicates. Split from the pooled `program/tests.rs`
//! (FIXME 0722).

use super::*;
use cranelisp_types::macro_clause_name;

#[test]
fn undefined_var_in_macro_clause_gets_dependency_diagnostic() {
    // §6: a same-module non-macro reference inside a macro clause body
    // must surface a clear diagnostic naming the symbol AND the
    // dependency-module rule — not the bare "undefined variable".
    let err = CranelispError::TypeError {
        message: "undefined variable: helper".to_string(),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    };
    let enriched = enrich_macro_clause_resolution_error(macro_clause_name("m", 0).as_ref(), err);
    let CranelispError::TypeError { message, .. } = enriched else {
        panic!("expected TypeError");
    };
    // Offending symbol name is preserved (callers substring-match on it).
    assert!(message.contains("helper"), "message: {message}");
    // The §6 dependency-module direction is present.
    assert!(
        message.contains("same-module") || message.contains("dependency"),
        "message: {message}"
    );
}

#[test]
fn undefined_var_outside_macro_clause_is_unchanged() {
    // A plain user defn keeps the generic message — no false enrichment.
    let original = "undefined variable: helper".to_string();
    let err = CranelispError::TypeError {
        message: original.clone(),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    };
    let passed = enrich_macro_clause_resolution_error("f", err);
    let CranelispError::TypeError { message, .. } = passed else {
        panic!("expected TypeError");
    };
    assert_eq!(message, original);
}

#[test]
fn non_undefined_var_error_in_macro_clause_is_unchanged() {
    // Only "undefined variable" errors are rewritten; other type errors
    // (e.g. unification mismatch) pass through untouched even inside a
    // macro-clause defn.
    let original = "type mismatch: Int vs String".to_string();
    let err = CranelispError::TypeError {
        message: original.clone(),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    };
    let passed = enrich_macro_clause_resolution_error(macro_clause_name("m", 0).as_ref(), err);
    let CranelispError::TypeError { message, .. } = passed else {
        panic!("expected TypeError");
    };
    assert_eq!(message, original);
}

// =========================================================================
// ModuleEntry::Def AST-annotation shape + CheckResult slim shape
// (harvested from tests/legacy/wave2_g6.rs per FIXME 0117, typecheck half).
//
// wave2_g6 was a Layer-3 integration file observing the Sprint 57 Wave 2
// (G6) write paths via the Rust API. Two of its observations are
// typecheck-internal contracts and are harvested here; the backend half
// (the `Code { ptr }` write onto `ModuleEntry::Def.code` via the
// `CodeFinalizer` trait, and the `/clif`/`/source` introspection +
// cross-module-call read-path guards) stays for the W-C backend sweep.
//
// 1. Phase-1 AST annotation: after `check`, a user `(defn ...)` is
//    registered as `ModuleEntry::Def` carrying `ast: Some(_)` (the
//    annotated `Defn`). This is the typecheck-owned half of the legacy
//    `g6_code_on_entry_after_compile` assertion — the `code.is_some()`
//    half is the backend write path (W-C).
// 2. `CheckResult` slim shape: the boundary type carries exactly
//    `{ warnings, display }` after Wave 2's slim-down — the legacy
//    `g6_check_result_slim_shape` structural guard.
// =========================================================================

// spec: spec/05-definitions.md §5.1.2 — monomorphisation §11.4: selection
// unifies the whole parameter tuple with the call's arguments, so a variable
// written twice in a clause keeps its co-reference.
#[test]
fn selection_unifies_the_whole_parameter_tuple() {
    let generic = 9_000;
    let variants = vec![
        (
            vec![Type::Var(generic), Type::Var(generic)],
            Type::Int,
            Symbol::from("p$1"),
        ),
        (
            vec![Type::Int, Type::String],
            Type::Int,
            Symbol::from("p$2"),
        ),
    ];
    let selected = |args: &[Type]| match select_unique_overload_variant(&variants, args) {
        OverloadSelection::Unique((_, _, name)) => name.to_string(),
        OverloadSelection::NoMatch => "none".to_string(),
        OverloadSelection::Ambiguous(n) => format!("{n} match"),
    };
    assert_eq!(selected(&[Type::Int, Type::String]), "p$2");
    assert_eq!(selected(&[Type::Int, Type::Int]), "p$1");
    assert_eq!(selected(&[Type::String, Type::String]), "p$1");
    assert_eq!(selected(&[Type::Int, Type::Bool]), "none");
    assert_eq!(selected(&[Type::Var(1), Type::Var(2)]), "2 match");
}
