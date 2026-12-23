//! CS-1 Principle-23 matrices for `classify.rs`
//! (`design/typecheck/ownership-inference.md` §13.7 `classify.rs` block).
//!
//! - *Complexity matrix* — the eight §2.1 Apply-shape × `resolved_call` rows.
//! - *Edge* — `PrimitiveBody::Inline` vs `Extern` reach `DeclaredLeaf` the
//!   same way; a pinned boundary is Decision-24.
//! - *Negative* — never moded for closure-valued / `AutoCurry` sites; the
//!   `Copy` classifier admits exactly `{Int, Bool, Float}`; memo determinism.

use cranelisp_types::{
    CallableTarget, ConcreteType, FQSymbol, FQTypeName, JitSymbol, ModuleFullPath, MonoExpr,
    ResolvedCall, Span, Symbol, TypeName,
};

use super::*;

fn var(name: &str) -> MonoExpr {
    MonoExpr::Var {
        resolution: cranelisp_types::VarRef::Local {
            binder: Symbol::from(name),
            binding_span: Span::SYNTHETIC,
        },
        span: Span::SYNTHETIC,
        resolved_call: None,
        ty: ConcreteType::Int,
    }
}

/// A reference to the global `m/{name}`.
fn global(module: &str, name: &str) -> MonoExpr {
    MonoExpr::Var {
        resolution: cranelisp_types::VarRef::Global(fq(module, name)),
        span: Span::SYNTHETIC,
        resolved_call: None,
        ty: ConcreteType::Int,
    }
}

fn fq(module: &str, name: &str) -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from(module),
        symbol: Symbol::from(name),
    }
}

fn nonvar_callee() -> MonoExpr {
    // A computed callee — an `if` producing a closure value, say.
    MonoExpr::If {
        cond: Box::new(MonoExpr::BoolLit {
            value: true,
            span: Span::SYNTHETIC,
            ty: ConcreteType::Bool,
        }),
        then_branch: Box::new(var("f")),
        else_branch: Box::new(var("g")),
        span: Span::SYNTHETIC,
        ty: ConcreteType::Int,
    }
}

fn adt(name: &str) -> ConcreteType {
    ConcreteType::ADT(
        FQTypeName::new(ModuleFullPath::from("user"), TypeName::from(name)),
        vec![],
    )
}

// --- Complexity matrix: the eight §2.1 rows ---

#[test]
fn row_sigdispatch_is_summarised_by_authored_owner() {
    // spec: design/typecheck/ownership-inference.md §2.1 — Var+SigDispatch ⇒ static moded
    let rc = ResolvedCall::SigDispatch {
        target: CallableTarget::Binding(FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: Symbol::from("id$Int"),
        }),
    };
    let got = classify_call(Some(&rc), &var("id"), |_| None);
    assert_eq!(
        got,
        CallClass::Summarised(CalleeKey::Resolved(Symbol::from("id$Int")))
    );
}

#[test]
fn row_traitmethod_is_summarised_by_mangled_name() {
    // spec: §2.1 — Var+TraitMethod ⇒ static moded (post-mono named impl)
    let rc = ResolvedCall::TraitMethod {
        trait_name: cranelisp_types::FQTraitName::new(
            ModuleFullPath::from("user"),
            cranelisp_types::TraitName::from("Eq"),
        ),
        method_name: Symbol::from("eq"),
        impl_type: FQTypeName::new(ModuleFullPath::from("user"), TypeName::from("Int")),
        mangled_name: JitSymbol::from("Eq.eq$Int"),
        impl_module: ModuleFullPath::from("user"),
    };
    let got = classify_call(Some(&rc), &var("eq"), |_| None);
    assert_eq!(
        got,
        CallClass::Summarised(CalleeKey::Resolved(Symbol::from("Eq.eq$Int")))
    );
}

#[test]
fn row_builtin_is_summarised_declared_leaf() {
    // spec: §2.1 — Var+BuiltinFn ⇒ declared leaf (facts from §9 table)
    let rc = ResolvedCall::BuiltinFn {
        name: Symbol::from("vec-get"),
    };
    let got = classify_call(Some(&rc), &var("vec-get"), |_| None);
    assert_eq!(
        got,
        CallClass::Summarised(CalleeKey::Resolved(Symbol::from("vec-get")))
    );
}

#[test]
fn row_none_var_chain_resolves_userfn_is_summarised() {
    // spec: §2.1 — Var+None→UserFn ⇒ static moded
    let got = classify_call(None, &global("user", "helper"), |n| {
        (*n == fq("user", "helper")).then_some(TerminalKind::UserFnConcrete)
    });
    assert_eq!(
        got,
        CallClass::Summarised(CalleeKey::Global(fq("user", "helper")))
    );
}

#[test]
fn row_none_var_chain_resolves_leaf_is_summarised() {
    // spec: §2.1/§9.3 — Var+None→Primitive (declared leaf) ⇒ summarised
    let got = classify_call(None, &global("primitives", "vec-len"), |_| {
        Some(TerminalKind::DeclaredLeaf)
    });
    assert_eq!(
        got,
        CallClass::Summarised(CalleeKey::Global(fq("primitives", "vec-len")))
    );
}

#[test]
fn row_none_var_pinned_boundary_is_decision24() {
    // spec: §2.1 — Var+None→Constructor/PlatformEffect ⇒ pinned Decision-24
    let got = classify_call(None, &global("user", "Some"), |_| {
        Some(TerminalKind::PinnedBoundary)
    });
    assert_eq!(got, CallClass::Decision24);
}

#[test]
fn row_none_var_closure_binding_is_decision24() {
    // spec: §2.1 — Var resolving to a let/param binding (closure value) ⇒ Decision-24
    let got = classify_call(None, &var("f"), |_| None);
    assert_eq!(got, CallClass::Decision24);
}

// spec: design/typecheck/typecheck.md §3.10 row W1 — a callee's identity is its
// verdict: a global `m/f` is summarised by `m/f`, and a local binder `f` of the
// same spelling is a closure value (Decision 24) whatever a global `f` is.
#[test]
fn w1_global_callee_is_summarised_by_identity_and_local_is_decision24() {
    let kinds = |n: &FQSymbol| (*n == fq("m", "f")).then_some(TerminalKind::UserFnConcrete);
    assert_eq!(
        classify_call(None, &global("m", "f"), kinds),
        CallClass::Summarised(CalleeKey::Global(fq("m", "f")))
    );
    assert_eq!(classify_call(None, &var("f"), kinds), CallClass::Decision24);
}

#[test]
fn row_nonvar_callee_is_decision24() {
    // spec: §2.1 — non-Var (computed) callee ⇒ Decision-24
    let got = classify_call(None, &nonvar_callee(), |_| {
        Some(TerminalKind::UserFnConcrete)
    });
    assert_eq!(got, CallClass::Decision24);
}

#[test]
fn row_autocurry_is_decision24() {
    // spec: §2.1 — AutoCurry ⇒ Decision-24 (partial application is a closure value)
    let rc = ResolvedCall::AutoCurry {
        target_name: Symbol::from("add"),
        applied_count: 1,
        total_count: 2,
        trait_resolution: None,
    };
    let got = classify_call(Some(&rc), &var("add"), |_| {
        Some(TerminalKind::UserFnConcrete)
    });
    assert_eq!(got, CallClass::Decision24);
}

// --- Negative: resolved_call dominates the callee-shape fallback ---

#[test]
fn resolved_call_dominates_and_resolver_not_consulted() {
    // spec: §2.1 — a resolved SigDispatch never consults the None-row resolver
    let rc = ResolvedCall::SigDispatch {
        target: CallableTarget::Binding(FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: Symbol::from("f$Int"),
        }),
    };
    // Resolver would say Decision-24 (PinnedBoundary) but must be ignored.
    let got = classify_call(Some(&rc), &var("f"), |_| Some(TerminalKind::PinnedBoundary));
    assert_eq!(
        got,
        CallClass::Summarised(CalleeKey::Resolved(Symbol::from("f$Int")))
    );
}

// --- Copy classifier matrix (CS-II-3: R5 delegation to value_layout) ---

#[test]
fn copy_scalars_only_admits_exactly_scalars() {
    // spec: §2.2/§14.5 — the no-tables (scalars-only) classifier delegates to
    // value_layout(_, None), which admits exactly {Int, Bool, Float}.
    let c = CopyClassifier::scalars_only();
    assert!(c.is_copy(&ConcreteType::Int));
    assert!(c.is_copy(&ConcreteType::Bool));
    assert!(c.is_copy(&ConcreteType::Float));
}

#[test]
fn copy_scalars_only_rejects_heap_and_fn_types() {
    // spec: §2.2/§14.5 (negative) — String / Vec / ADT / Fn are NOT Copy with no
    // type tables (value_layout returns None for every heap type).
    let c = CopyClassifier::scalars_only();
    assert!(!c.is_copy(&ConcreteType::String));
    assert!(!c.is_copy(&adt("Point")));
    assert!(!c.is_copy(&ConcreteType::Fn(
        vec![ConcreteType::Int],
        Box::new(ConcreteType::Int)
    )));
    // A Vec is an ADT in this representation; value_layout excludes Vec by name.
    assert!(!c.is_copy(&ConcreteType::ADT(
        FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("Vec")),
        vec![ConcreteType::Int],
    )));
}

#[test]
fn copy_delegates_to_value_layout_predicate() {
    // spec: §14.5 (CS-II-3) — the classifier DELEGATES to whatever value-layout
    // predicate it is given; it does not re-implement the {Int,Bool,Float} test.
    // A stub predicate admitting Int + a Copy-flattenable single-scalar product
    // (`Cell`, the value_layout `Some` verdict the real predicate returns for
    // `(Cell Int)`) makes the ADT classify Copy — the R5 precision growth.
    let cell = adt("Cell");
    let cell2 = cell.clone();
    let c = CopyClassifier::new(move |ty| matches!(ty, ConcreteType::Int) || *ty == cell2);
    assert!(c.is_copy(&ConcreteType::Int));
    assert!(
        c.is_copy(&cell),
        "delegation admits the value-flattenable ADT"
    );
    // A type the predicate rejects stays non-Copy.
    assert!(!c.is_copy(&ConcreteType::String));
    assert!(!c.is_copy(&adt("Point")));
}

#[test]
fn copy_is_deterministic_under_memo() {
    // spec: §2.2 — memoized classifier returns identical verdicts across repeats
    let c = CopyClassifier::scalars_only();
    for _ in 0..3 {
        assert!(c.is_copy(&ConcreteType::Int));
        assert!(!c.is_copy(&ConcreteType::String));
        assert!(!c.is_copy(&adt("T")));
    }
}
