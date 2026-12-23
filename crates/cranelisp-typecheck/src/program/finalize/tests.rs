//! Per-submodule tests for `program/finalize.rs` — merge + finalize: accumulate
//! per-form results, run the cross-defn post-passes (regeneralize, resettle,
//! deferred re-resolve, the settlement-harvest windows), and drain the
//! accumulator into `CheckResult`. Split from the pooled `program/tests.rs`
//! (FIXME 0722).

use super::*;
use cranelisp_types::ReferenceScope;

use crate::program::test_support::*;
use cranelisp_types::Realization;

fn concrete_ast(entry: &Binding) -> Option<&DefnVariant> {
    match entry.callable().map(|callable| &callable.arm.life) {
        Some(Life::Concrete { ast, .. }) => ast.as_ref(),
        _ => None,
    }
}

// spec: design/typecheck/checked-body-publication.md §7.4;
//   tests/plan/s121-test-plan.md §3.8 MR-1.
#[test]
fn sweep_moves_the_complete_method_resolution_record_once() {
    let mut tc = tc_with_prims();
    let mut accumulator = ModuleCheckAccumulator::new();
    let resolved_span = span(10, 11);
    let pattern_span = span(20, 21);
    let var_span = span(30, 31);
    let apply_span = span(40, 41);
    let fq = FQSymbol {
        module: ModuleFullPath::from("sentinel"),
        symbol: Symbol::from("target"),
    };
    tc.state.method_resolutions.resolved_calls.insert(
        resolved_span,
        ResolvedCall::SigDispatch {
            target: binding_target("sentinel", "target$Int"),
        },
    );
    tc.state
        .method_resolutions
        .pattern_ctors
        .insert(pattern_span, fq.clone());
    tc.state
        .method_resolutions
        .var_refs
        .insert(var_span, cranelisp_types::VarRef::Global(fq.clone()));
    tc.state
        .method_resolutions
        .apply_refs
        .insert(apply_span, cranelisp_types::ApplyRef::Dispatch(fq.clone()));

    TypeCheckEnv::new(
        &tc.modules,
        &tc.next_id,
        &tc.module_aliases,
        &tc.prelude_fallback,
    )
    .sweep_post_pass_outputs(&mut tc.state, &mut accumulator);

    assert!(
        accumulator
            .resolutions
            .resolved_calls
            .contains_key(&resolved_span)
    );
    assert_eq!(
        accumulator.resolutions.pattern_ctors.get(&pattern_span),
        Some(&fq)
    );
    assert!(matches!(
        accumulator.resolutions.var_refs.get(&var_span),
        Some(cranelisp_types::VarRef::Global(found)) if found == &fq
    ));
    assert!(matches!(
        accumulator.resolutions.apply_refs.get(&apply_span),
        Some(cranelisp_types::ApplyRef::Dispatch(found)) if found == &fq
    ));
    assert!(tc.state.method_resolutions.resolved_calls.is_empty());
    assert!(tc.state.method_resolutions.pattern_ctors.is_empty());
    assert!(tc.state.method_resolutions.var_refs.is_empty());
    assert!(tc.state.method_resolutions.apply_refs.is_empty());
}

// spec: 07-traits §7.3 — finalization refreshes the exact settled method name
// minted by qualified impl registration, never a source-derived remangle.
#[test]
fn qualified_impl_finalize_refreshes_canonical_settled_entry() {
    let mut tc = tc_with_prims();
    let fmt = ModuleFullPath::from("fmt");
    let user = ModuleFullPath::from("test");
    let body_span = span(310, 311);

    tc.set_current_module(fmt.clone());
    tc.register_trait_decl_self(&crate::traits::test_helpers::parse_trait_decl(
        "(deftrait Display (shw [self] Int))",
    ))
    .unwrap();
    tc.set_current_module(user.clone());

    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            Some(fmt),
            TraitName::from("Display"),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("shw"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("self"), None)],
                body: Expr::IntLit {
                    value: 7,
                    span: body_span,
                    inferred_type: None,
                },
                span: span(300, 320),
            }],
            visibility: Visibility::Public,
            span: span(300, 320),
        }],
        span: span(290, 330),
    };
    let program = vec![TopLevel::TraitImpl(impl_)];
    let mut accumulator = ModuleCheckAccumulator::new();
    let registered = tc.register_form(&program[0], &mut accumulator).unwrap();
    tc.merge_form_result(&user, &mut accumulator, registered);

    let canonical = Symbol::from("Display.shw$primitives/Int$fmt");
    assert!(
        accumulator
            .default_method_defns
            .iter()
            .any(|defn| defn.name == canonical),
        "registration must carry the settled canonical method name"
    );

    // Make the final refresh observable: erase the body annotation on the
    // canonical entry, then provide the settled span fact finalization owns.
    {
        let (scheme, mut ast, view, callees) = {
            let table = tc.symbol_table();
            let callable = table
                .get(canonical.as_ref())
                .and_then(Binding::callable)
                .expect("qualified impl must publish its canonical method entry");
            let Life::Concrete {
                ast: Some(ast),
                realization: Realization::Body { view, .. },
                callees,
                ..
            } = &callable.arm.life
            else {
                panic!("qualified impl method must be an AST-backed concrete callable");
            };
            (
                callable.arm.scheme.clone(),
                (*ast).clone(),
                view.clone(),
                callees.clone(),
            )
        };
        let Expr::IntLit { inferred_type, .. } = &mut ast.body else {
            panic!("expected literal impl body");
        };
        *inferred_type = None;
        tc.symbol_table_mut()
            .settle_checked_concrete(&canonical, scheme, ast, view, callees)
            .expect("test body replacement must preserve lifecycle invariants");
    }
    accumulator.expr_types.insert(body_span, Type::Int);

    tc.finalize_check_result(&user, &mut accumulator, &program, ModuleStrategy::Additive)
        .unwrap();

    let table = tc.symbol_table();
    let Some(ast) = table.get(&canonical).and_then(concrete_ast) else {
        panic!("canonical method entry must survive finalization");
    };
    let Expr::IntLit { inferred_type, .. } = &ast.body else {
        panic!("expected literal impl body");
    };
    assert_eq!(
        inferred_type.as_deref(),
        Some(&Type::Int),
        "production finalization must refresh the canonical settled entry"
    );
    assert!(
        table.get("fmt/Display.shw$Int").is_none(),
        "syntax-derived qualified/bare-target decoy must not be minted"
    );
}

// spec: spec/05-definitions.md §5.1.2 (0576, MS-8 re-grounding) — the
// multi-arity ambiguity diagnostic NAMES the offending arity clause + unpinned
// param (not just the fn name), and NEVER leaks a synthetic `__` binder (0568).
// S112 re-grounding: it cites §3.11 / the standalone-equivalence rationale (a
// multi-sig defn is inference-equivalent to separate mutually-recursive
// functions, so a genuinely-unpinned clause is the §3.11 ambiguity the
// equivalent standalone function would also raise) — NOT the retired "each
// arity clause is type-checked independently (§5.1.2)" framing. Message-
// construction seam test.
#[test]
fn ambiguous_form_message_names_clause_and_param() {
    let sp = cranelisp_types::Span::new(0, 0);
    // Multi-arity clause + a named param → names both + cites §3.11.
    let m = AmbiguousForm {
        body: ambiguity::AmbiguousBody::Definition {
            name: Symbol::from("rp"),
            clause_arity: Some(2),
        },
        span: sp,
        param: Some(Symbol::from("rot")),
    }
    .message();
    assert!(
        m.contains("2-arg"),
        "names the offending clause by arity: {m}"
    );
    assert!(m.contains("clause"), "says 'clause': {m}");
    assert!(m.contains("rot"), "names the unpinned param: {m}");
    assert!(
        m.contains("§3.11"),
        "cites the §3.11 standalone-equivalence rule: {m}"
    );
    assert!(
        !m.contains("independently"),
        "MS-8: drops the retired 'each arity clause is type-checked \
         independently' framing: {m}"
    );
    assert!(
        !m.contains("__"),
        "never leaks a synthetic binder (0568): {m}"
    );

    // Single-sig (no clause arity) + no bound param → the plain fn-level
    // message, still `__`-free.
    let plain = AmbiguousForm {
        body: ambiguity::AmbiguousBody::Definition {
            name: Symbol::from("main"),
            clause_arity: None,
        },
        span: sp,
        param: None,
    }
    .message();
    assert!(
        plain.contains("main") && plain.contains("ambiguous type"),
        "{plain}"
    );
    assert!(
        !plain.contains("clause"),
        "single-sig keeps the plain message: {plain}"
    );
    assert!(!plain.contains("__"), "no synthetic binder leak: {plain}");
}

// spec: design/typecheck/typecheck.md §5 — check() via check_form produces identical CheckResult
#[test]
fn test_check_form_identity_simple_defn() {
    // Run a simple defn program through check() and verify the result matches expectations.
    // Since check() now internally uses check_form(), this tests behavioral identity.
    let mut tc = tc_with_prims();
    let ctx = cf_test_ctx();
    let program = vec![TopLevel::Defn(make_inc_defn())];

    let _result = tc.check(&program, &ctx, ModuleStrategy::Additive).unwrap();

    // Verify the function was registered with correct type
    if let Some(scheme) = tc
        .symbol_table()
        .get("inc")
        .and_then(Binding::callable)
        .map(|c| &c.arm.scheme)
    {
        assert_eq!(
            scheme.ty,
            Type::Fn(vec![Type::Int], Box::new(Type::Int)),
            "inc should be (Fn [Int] Int)"
        );
    } else {
        panic!("inc not found in symbol table after check()");
    }

    // Verify annotated ASTs carry inferred types on body expressions.
    // Post-slim (Wave 2 step 4): `expr_types` is no longer on CheckResult.
    let mut any_typed = false;
    let mut all_resolved = true;
    if let Some(defn) = tc.symbol_table().get("inc").and_then(concrete_ast) {
        walk_inferred_types(&defn.body, &mut any_typed, &mut all_resolved);
    }
    assert!(any_typed, "expr_types should be populated on annotated AST");
    assert!(
        all_resolved,
        "all expr_types should be resolved (no Var types)"
    );

    // Verify method_resolutions populated (add-i64 call site resolved)
    assert!(
        !tc.annotated_resolutions().is_empty(),
        "method_resolutions should have add-i64 call site"
    );
}

// spec: design/typecheck/typecheck.md §5 — typedef + defn identity
#[test]
fn test_check_form_identity_typedef_plus_defn() {
    let mut tc = tc_with_prims();
    let ctx = cf_test_ctx();
    let program = vec![make_color_typedef(), TopLevel::Defn(make_is_red_defn())];

    let _result = tc.check(&program, &ctx, ModuleStrategy::Additive).unwrap();

    // type_defs and constructor_to_type should be populated
    assert!(tc.lookup_type_def(&TypeName::from("Color")).is_some());
    assert!(tc.lookup_constructor_type("Red").is_some());
    assert!(tc.lookup_constructor_type("Green").is_some());

    // is-red should have correct type
    if let Some(scheme) = tc
        .symbol_table()
        .get("is-red")
        .and_then(Binding::callable)
        .map(|c| &c.arm.scheme)
    {
        assert_eq!(
            scheme.ty,
            Type::Fn(
                vec![Type::ADT(test_fqtn("Color"), vec![])],
                Box::new(Type::Bool)
            )
        );
    } else {
        panic!("is-red not found in symbol table");
    }

    // expr_types should be populated on annotated AST (post-slim).
    let mut any_typed = false;
    let mut _all_resolved = true;
    if let Some(defn) = tc.symbol_table().get("is-red").and_then(concrete_ast) {
        walk_inferred_types(&defn.body, &mut any_typed, &mut _all_resolved);
    }
    assert!(any_typed);
}

// spec: design/typecheck/typecheck.md §5 — forward reference identity
#[test]
fn test_check_form_identity_forward_reference() {
    let mut tc = tc_with_prims();
    let ctx = cf_test_ctx();
    let program = make_forward_ref_program();

    let _result = tc.check(&program, &ctx, ModuleStrategy::Additive).unwrap();

    // Both should be monomorphic Int -> Int
    if let Some(scheme) = tc
        .symbol_table()
        .get("double")
        .and_then(Binding::callable)
        .map(|c| &c.arm.scheme)
    {
        assert_eq!(scheme.ty, Type::Fn(vec![Type::Int], Box::new(Type::Int)),);
    } else {
        panic!("double not found");
    }

    if let Some(scheme) = tc
        .symbol_table()
        .get("add-self")
        .and_then(Binding::callable)
        .map(|c| &c.arm.scheme)
    {
        assert_eq!(scheme.ty, Type::Fn(vec![Type::Int], Box::new(Type::Int)),);
    } else {
        panic!("add-self not found");
    }

    // expr_types should be populated on annotated AST (post-slim).
    let mut any_typed = false;
    let mut _all_resolved = true;
    if let Some(defn) = tc.symbol_table().get("add-self").and_then(concrete_ast) {
        walk_inferred_types(&defn.body, &mut any_typed, &mut _all_resolved);
    }
    assert!(any_typed);
}

// spec: design/typecheck/typecheck.md §5 — constrained fn identity
#[test]
fn test_check_form_identity_constrained_fn() {
    let mut tc = tc_with_prims();
    register_num_trait_inline(&mut tc);
    let ctx = cf_test_ctx();

    // (defn add [x y] (+ x y)) — constrained by Num trait
    let program = vec![TopLevel::Defn(make_defn(
        "add",
        vec![Symbol::from("x"), Symbol::from("y")],
        vec![None, None],
        Expr::Apply {
            callee: Box::new(Expr::var(Symbol::from("+"), span(400, 401))),
            args: vec![
                Expr::var(Symbol::from("x"), span(402, 403)),
                Expr::var(Symbol::from("y"), span(404, 405)),
            ],
            span: span(399, 406),
            resolved_call: None,
            inferred_type: None,
        },
        Visibility::Public,
        span(390, 407),
    ))];

    let _result = tc.check(&program, &ctx, ModuleStrategy::Additive).unwrap();

    // Should be detected as constrained polymorphic (entry on SymbolTable
    // post-slim; derived from `DefKind::UserFn { constrained_fn: Some(_) }`).
    assert!(
        tc.constrained_fn_names_set().contains(&Symbol::from("add")),
        "add should be detected as constrained polymorphic"
    );
}

// spec: design/typecheck/typecheck.md §5 — expression-only identity
#[test]
fn test_check_form_identity_expr() {
    let mut tc = tc_with_prims();
    let ctx = cf_test_ctx();
    let program = vec![TopLevel::Expr(Expr::IntLit {
        value: 42,
        span: span(500, 502),
        inferred_type: None,
    })];

    let result = tc.check(&program, &ctx, ModuleStrategy::Additive).unwrap();

    // Display info should show Int type
    assert!(result.display.is_some());
    assert_eq!(result.display.as_ref().unwrap().ty, Type::Int);

    // expr_types should contain the literal's type. Post-slim (Wave 2
    // step 4), the wrapper carries its annotated AST on the symbol table.
    let mut any_typed = false;
    let mut _all_resolved = true;
    if let Some(defn) = tc
        .symbol_table()
        .get(cranelisp_types::EXPRESSION_WRAPPER)
        .and_then(concrete_ast)
    {
        walk_inferred_types(&defn.body, &mut any_typed, &mut _all_resolved);
    }
    assert!(any_typed, "expr_types should contain the literal's type");
}

// spec: design/typecheck/typecheck.md §5 — multi-sig defn identity
#[test]
fn test_check_form_identity_multi_sig() {
    let mut tc = tc_with_prims();
    let ctx = cf_test_ctx();

    // Multi-sig: (defn add ([x] (add-i64 x 1)) ([x y] (add-i64 x y)))
    let program = vec![TopLevel::Defn(Defn {
        name: Symbol::from("add"),
        docstring: None,
        variants: vec![
            DefnVariant {
                params: vec![(Symbol::from("x"), None)],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-i64"), span(610, 617))),
                    args: vec![
                        Expr::var(Symbol::from("x"), span(618, 619)),
                        Expr::IntLit {
                            value: 1,
                            span: span(620, 621),
                            inferred_type: None,
                        },
                    ],
                    span: span(609, 622),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: span(600, 623),
            },
            DefnVariant {
                params: vec![(Symbol::from("x"), None), (Symbol::from("y"), None)],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-i64"), span(640, 647))),
                    args: vec![
                        Expr::var(Symbol::from("x"), span(648, 649)),
                        Expr::var(Symbol::from("y"), span(650, 651)),
                    ],
                    span: span(639, 652),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: span(630, 653),
            },
        ],
        visibility: Visibility::Public,
        span: span(590, 654),
    })];

    let _result = tc.check(&program, &ctx, ModuleStrategy::Additive).unwrap();

    // The base name should be Overloaded in symbol table
    if let Some(Binding {
        declaration: Decl::Overloaded(declaration),
        ..
    }) = tc.symbol_table().get("add")
    {
        assert_eq!(declaration.arms.len(), 2, "should have 2 overload variants");
    } else {
        panic!("add not found in symbol table");
    }

    // expr_types should be populated from both variant bodies (post-slim).
    let mut any_typed = false;
    let mut _all_resolved = true;
    if let Some(Binding {
        declaration: Decl::Overloaded(declaration),
        ..
    }) = tc.symbol_table().get("add")
        && let Some(Life::Concrete { ast: Some(ast), .. }) =
            declaration.arms.first().map(|arm| &arm.callable.life)
    {
        walk_inferred_types(&ast.body, &mut any_typed, &mut _all_resolved);
    }
    assert!(any_typed);
}

// ---- Category 2: Per-Form Basics ----

// spec: design/typecheck/typecheck.md §5 — accumulator merge grows with each form
#[test]
fn test_check_form_accumulator_merge() {
    let mut tc = tc_with_prims();
    let module = ModuleFullPath::from("test");
    let mut accumulator = ModuleCheckAccumulator::new();

    let program = make_forward_ref_program();

    // Pass 1: Register all
    for form in &program {
        let result = tc.register_form(form, &mut accumulator).unwrap();
        tc.merge_form_result(&module, &mut accumulator, result);
    }

    // Pass 2, callee first as a cluster does: body facts remain in the active map until the one final sweep.
    let et_before_first = tc.state.expr_types.len();
    let form0_result = tc.check_form_body(&program[1], &mut accumulator).unwrap();
    let form0_et = tc.state.expr_types.len() - et_before_first;
    tc.merge_form_result(&module, &mut accumulator, form0_result);
    let et_after_first = tc.state.expr_types.len();

    assert!(
        et_after_first > et_before_first,
        "accumulator should grow after first form's CheckBody"
    );

    let form1_result = tc.check_form_body(&program[0], &mut accumulator).unwrap();
    let form1_et = tc.state.expr_types.len() - et_after_first;
    tc.merge_form_result(&module, &mut accumulator, form1_result);
    let et_after_second = tc.state.expr_types.len();

    assert!(
        et_after_second > et_after_first,
        "accumulator should grow after second form's CheckBody"
    );
    assert_eq!(
        et_after_second,
        et_before_first + form0_et + form1_et,
        "total expr_types should be sum of per-form contributions"
    );
}

// spec: design/typecheck/typecheck.md §5 — finalize resolves pending and produces complete result
#[test]
fn test_check_form_finalize_produces_complete_result() {
    let mut tc = tc_with_prims();
    let module = ModuleFullPath::from("test");
    let mut accumulator = ModuleCheckAccumulator::new();

    let program = vec![TopLevel::Defn(make_inc_defn())];

    // Full two-pass processing
    for form in &program {
        let result = tc.register_form(form, &mut accumulator).unwrap();
        tc.merge_form_result(&module, &mut accumulator, result);
    }
    for form in &program {
        let result = tc.check_form_body(form, &mut accumulator).unwrap();
        tc.merge_form_result(&module, &mut accumulator, result);
    }

    let _result = tc
        .finalize_check_result(&module, &mut accumulator, &program, ModuleStrategy::Replace)
        .unwrap();

    // finalize should produce complete annotated ASTs + method resolutions.
    // Post-slim (Wave 2 step 4): resolutions live on annotated AST nodes;
    // expr_types live on `Expr::inferred_type`.
    let mut any_typed = false;
    let mut all_resolved = true;
    if let Some(defn) = tc.symbol_table().get("inc").and_then(concrete_ast) {
        walk_inferred_types(&defn.body, &mut any_typed, &mut all_resolved);
    }
    assert!(any_typed, "finalized result should have expr_types");
    assert!(all_resolved, "all expr_types should be fully resolved");
    assert!(
        !tc.annotated_resolutions().is_empty(),
        "finalized result should have method_resolutions"
    );
}

// ---- Category 5: Edge Cases ----

// spec: design/typecheck/traits.md §6 "Detection" — detection
#[test]
fn test_check_form_constrained_fn_detection() {
    let mut tc = tc_with_prims();
    register_num_trait_inline(&mut tc);
    let module = ModuleFullPath::from("test");
    let mut accumulator = ModuleCheckAccumulator::new();

    // (defn add [x y] (+ x y)) — constrained by Num
    let defn_form = TopLevel::Defn(make_defn(
        "add",
        vec![Symbol::from("x"), Symbol::from("y")],
        vec![None, None],
        Expr::Apply {
            callee: Box::new(Expr::var(Symbol::from("+"), span(1100, 1101))),
            args: vec![
                Expr::var(Symbol::from("x"), span(1102, 1103)),
                Expr::var(Symbol::from("y"), span(1104, 1105)),
            ],
            span: span(1099, 1106),
            resolved_call: None,
            inferred_type: None,
        },
        Visibility::Public,
        span(1090, 1107),
    ));

    // Register
    let reg = tc.register_form(&defn_form, &mut accumulator).unwrap();
    tc.merge_form_result(&module, &mut accumulator, reg);

    // Check body
    let body = tc.check_form_body(&defn_form, &mut accumulator).unwrap();

    // Should detect constrained fn
    assert!(
        body.constrained_fn.is_some(),
        "add should be detected as constrained"
    );
    assert_eq!(body.constrained_fn.as_ref().unwrap().as_ref(), "add",);
}

// spec: spec/07-traits.md §7.8 + design/arch/principles/20-model-invariants-by-representation.md
//   — callable lifecycle owns redefinition slot conservation.
//
// Pass 1 declares the new callable with `Life::Declared { prior }`; the checked
// settlement funnel is the sole authority that reuses or allocates its slot.
// On REPL redefinition of a concrete fn over a prior concrete entry, the prior
// lifecycle payload conserves slot N so settlement cannot orphan the live GOT
// pointer. This pins all three transitions:
//   - concrete → concrete redef: REUSE slot N (the UAF guard).
//   - concrete → constrained redef: new entry is slot-less `Constrained`
//     (old slot dropped; a constrained template is never call-resolved, so
//     no live pointer is orphaned).
//   - constrained → concrete redef: allocate FRESH (nothing to reuse).
#[test]
fn redefine_concrete_fn_reuses_existing_got_slot() {
    let mut tc = tc_with_prims();
    register_num_trait_inline(&mut tc);
    let ctx = cf_test_ctx();

    // Helper: read a name's concrete callable slot via the single
    // read-through accessor (None for NotDetermined / Constrained).
    let slot_of = |tc: &TestFixture, name: &str| -> Option<usize> {
        tc.symbol_table()
            .get(name)
            .and_then(|e| e.callable_got_slot())
    };
    // Helper: is the entry a slot-less constrained template?
    let is_constrained = |tc: &TestFixture, name: &str| -> bool {
        matches!(
            tc.symbol_table()
                .get(name)
                .and_then(Binding::callable)
                .map(|c| &c.arm.life),
            Some(Life::Template {
                kind: TemplateKind::Constrained,
                ..
            })
        )
    };

    // (defn idf [:Int x] x) — unconstrained AND fully concrete → Concrete,
    // slot allocated by checked settlement. The `:Int` annotation is
    // load-bearing: an UNANNOTATED `(defn idf [x] x)` is `∀a. a→a` —
    // unconstrained but NON-concrete (a residual `Type::Var`), which the
    // S84 slot gate (FIXME 0374, slot ⟺ concrete) routes to the slot-less
    // `Polymorphic` arm, NOT `Concrete`. This test pins the concrete→concrete
    // redef slot-reuse, so the example must be genuinely concrete.
    let idf = |s: u32| {
        TopLevel::Defn(make_defn(
            "idf",
            vec![Symbol::from("x")],
            vec![Some(cranelisp_types::TypeExpr::Named(
                cranelisp_types::TypeRef::new(
                    None,
                    TypeName::from("Int"),
                    ReferenceScope::Enclosing,
                ),
            ))],
            Expr::var(Symbol::from("x"), span(s, s + 1)),
            Visibility::Public,
            span(s, s + 2),
        ))
    };
    tc.check(&[idf(10)], &ctx, ModuleStrategy::Additive)
        .unwrap();
    let slot_n = slot_of(&tc, "idf").expect("concrete idf must carry a slot");

    // Redefine idf with the same concrete shape: `Declared.prior` and checked
    // settlement must preserve slot N rather than allocate N+1.
    tc.check(&[idf(20)], &ctx, ModuleStrategy::Additive)
        .unwrap();
    let slot_after = slot_of(&tc, "idf").expect("redefined concrete idf must carry a slot");
    assert_eq!(
        slot_after, slot_n,
        "concrete→concrete redefinition MUST reuse the existing GOT slot \
         (use-after-free guard); got {slot_after} expected {slot_n}",
    );

    // (defn cadd [x y] (+ x y)) — `+` is the Num trait method, so the
    // inferred scheme carries a Num constraint → Constrained template,
    // slot-less by construction.
    let cadd = || {
        TopLevel::Defn(make_defn(
            "cadd",
            vec![Symbol::from("x"), Symbol::from("y")],
            vec![None, None],
            Expr::Apply {
                callee: Box::new(Expr::var(Symbol::from("+"), span(31, 32))),
                args: vec![
                    Expr::var(Symbol::from("x"), span(33, 34)),
                    Expr::var(Symbol::from("y"), span(35, 36)),
                ],
                span: span(30, 37),
                resolved_call: None,
                inferred_type: None,
            },
            Visibility::Public,
            span(29, 38),
        ))
    };
    tc.check(&[cadd()], &ctx, ModuleStrategy::Additive).unwrap();
    assert!(
        is_constrained(&tc, "cadd"),
        "cadd '(+ x y)' must be a constrained template",
    );
    assert_eq!(
        slot_of(&tc, "cadd"),
        None,
        "a constrained template carries NO slot (slot-less by construction)",
    );

    // constrained → concrete redef: redefine cadd as
    // `(defn cadd [:Int x :Int y] x)` (no constraint, fully concrete).
    // Nothing to reuse (the template was slot-less), so a FRESH slot is
    // allocated and the entry becomes Concrete. The `:Int` annotations are
    // load-bearing under the S84 slot gate (slot ⟺ concrete, FIXME 0374):
    // an unannotated `(defn cadd [x y] x)` is `∀a b. (Fn [a b] a)` —
    // unconstrained but NON-concrete → slot-less `Polymorphic`, not
    // `Concrete`.
    let int_ann = || {
        Some(cranelisp_types::TypeExpr::Named(
            cranelisp_types::TypeRef::new(None, TypeName::from("Int"), ReferenceScope::Enclosing),
        ))
    };
    let cadd_concrete = TopLevel::Defn(make_defn(
        "cadd",
        vec![Symbol::from("x"), Symbol::from("y")],
        vec![int_ann(), int_ann()],
        Expr::var(Symbol::from("x"), span(40, 41)),
        Visibility::Public,
        span(39, 42),
    ));
    tc.check(&[cadd_concrete], &ctx, ModuleStrategy::Additive)
        .unwrap();
    assert!(
        !is_constrained(&tc, "cadd"),
        "constrained→concrete redef must yield a concrete (callable) entry",
    );
    let cadd_concrete_slot =
        slot_of(&tc, "cadd").expect("constrained→concrete redef must allocate a fresh slot");

    // concrete → constrained redef: redefine cadd back to the constrained
    // shape. The old slot is dropped; the new entry is slot-less Constrained
    // (no phantom slot survives — the constrained template is never
    // call-resolved, so dropping the slot orphans no live pointer).
    tc.check(&[cadd()], &ctx, ModuleStrategy::Additive).unwrap();
    assert!(
        is_constrained(&tc, "cadd"),
        "concrete→constrained redef must yield a constrained template",
    );
    assert_eq!(
        slot_of(&tc, "cadd"),
        None,
        "concrete→constrained redef must be slot-less (no phantom slot survives)",
    );
    // Sanity: the dropped concrete slot was a real allocated index.
    let _ = cadd_concrete_slot;
}

// spec: spec/03-types.md §3.10 — Rank-1 HM: a GOT slot is the value-
//   capability of a CONCRETE callable (slot ⟺ `is_concrete()`). A generic-
//   unconstrained def (`id : ∀a. a→a`) is NON-concrete → slot-less
//   `Life::Template`, NOT `Life::Concrete` with a slot.
//
// FIXME(/typecheck 0374): the structural slot gate — test seam (a). Pins
//   that the unannotated identity def lands in the slot-less template
//   arm (`callable_got_slot()` → `None`) so a residual `Type::Var` can never
//   reach `classify(Type::Var)` as a callable address. Only its concrete
//   mono instances are slotted (test seam (b) below).
#[test]
fn generic_unconstrained_def_is_slotless() {
    let mut tc = tc_with_prims();
    // (defn id [x] x) — unconstrained but NON-concrete (∀a. a→a).
    let sexps = cranelisp_frontend::parse("(defn id [x] x)").expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program).unwrap();

    match tc.symbol_table().get("id").and_then(Binding::callable) {
        Some(callable) => {
            assert!(
                matches!(
                    callable.arm.life,
                    Life::Template {
                        kind: TemplateKind::Parametric,
                        ..
                    }
                ),
                "a generic-unconstrained def must be slot-less Polymorphic, \
                 got {:?}",
                callable.arm.life,
            );
            assert!(
                !callable.arm.scheme.ty.is_concrete(),
                "id's scheme must be non-concrete (carries a Type::Var)",
            );
        }
        other => panic!("id not a Def: {other:?}"),
    }
    assert_eq!(
        tc.symbol_table()
            .get("id")
            .and_then(|e| e.callable_got_slot()),
        None,
        "a Polymorphic def carries NO callable slot (slot ⟺ concrete)",
    );
}

// spec: spec/03-types.md §3.10 — the concrete monomorphised instance of a
//   generic def DOES carry a slot and IS concrete (the slot ⟺ concrete
//   invariant's positive half).
//
// FIXME(/typecheck 0374): test seam (a)/(b) — a generic def used at a
//   concrete type mints a `Concrete { got_slot: Some(_) }` mono instance
//   whose stored scheme `is_concrete()`. The generic template stays
//   slot-less `Polymorphic`; only the instance is callable.
#[test]
fn concrete_instance_of_generic_def_is_slotted() {
    let mut tc = tc_with_prims();
    // `id` used at Int through `neg` (an annotated concrete helper). The
    // call `(id (neg 5))` instantiates `id` at Int → `id$Int` mono.
    let src = "\
        (defn id [x] x)\n\
        (defn neg [:primitives/Int x] :primitives/Int (sub-i64 0 x))\n\
        (defn use-id [] :primitives/Int (id (neg 5)))";
    let sexps = cranelisp_frontend::parse(src).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program).unwrap();

    // The generic template stays slot-less Polymorphic.
    assert!(
        matches!(
            tc.symbol_table()
                .get("id")
                .and_then(Binding::callable)
                .map(|c| &c.arm.life),
            Some(Life::Template {
                kind: TemplateKind::Parametric,
                ..
            })
        ),
        "the generic `id` template must stay slot-less Polymorphic",
    );

    // The full-signature `id` mono instance is Concrete, slotted, and typed.
    let id_int = "(test/id [primitives/Int] primitives/Int)";
    match tc.symbol_table().get(id_int).and_then(Binding::callable) {
        Some(callable) => {
            let slot = tc
                .symbol_table()
                .get(id_int)
                .and_then(Binding::callable_got_slot);
            assert!(slot.is_some(), "{id_int} must carry a GOT slot");
            assert!(
                callable.arm.scheme.ty.is_concrete(),
                "id$Int's stored type must be fully concrete, got {:?}",
                callable.arm.scheme.ty,
            );
        }
        other => panic!("{id_int} mono instance not registered: {other:?}"),
    }
}

// spec: design/arch/concrete-boundary-type.md §3.0 — Phase-3 (FIXME 0392)
// codegen_view population. EVERY codegen-bound entry — an ordinary concrete
// defn AND a monomorphised instance — ends with `Some(codegen_view)` whose
// `MonoExpr` body is fully `ConcreteType`-annotated; a `Polymorphic`
// template (a mono SOURCE, never a codegen target) ends with `None`.
#[test]
fn codegen_view_populated_for_concrete_and_mono_none_for_template() {
    use cranelisp_types::ConcreteType;

    let mut tc = tc_with_prims();
    // `id` is a pure-parametric generic (slot-less `Polymorphic` template).
    // `f` is an ordinary concrete defn. `main` calls `(id 5)`, minting the
    // concrete `id$Int` instance.
    let src = "\
        (defn id [x] x)\n\
        (defn f [x] (add-i64 x 1))\n\
        (defn main [] (id 5))";
    let sexps = cranelisp_frontend::parse(src).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program).expect("check");

    // 1. The ordinary concrete defn `f` carries a concrete-boundary view
    //    whose body root type is concrete (`Int` — the `(add-i64 x 1)`
    //    result).
    let table = tc.symbol_table();
    let f_view = table
        .get("f")
        .and_then(|e| e.codegen_view().cloned())
        .expect("concrete defn `f` must carry Some(codegen_view)");
    assert_eq!(
        f_view.body.ty(),
        &ConcreteType::Int,
        "concrete defn body root must be a ConcreteType (Int)"
    );

    // 2. The minted full-signature `id` instance carries a view whose body root is
    //    `Int` (the identity body `x` at `Int`).
    let id_int = "(test/id [primitives/Int] primitives/Int)";
    let id_int_view = table
        .get(id_int)
        .and_then(|e| e.codegen_view().cloned())
        .unwrap_or_else(|| panic!("mono instance `{id_int}` must carry Some(codegen_view)"));
    assert_eq!(
        id_int_view.body.ty(),
        &ConcreteType::Int,
        "mono instance body root must be a ConcreteType (Int)"
    );

    // 3. The `Polymorphic` template `id` is a mono SOURCE, not a codegen
    //    target — it carries NO view.
    let id_entry = table.get("id").expect("`id` template must be registered");
    assert!(
        matches!(
            id_entry.callable().map(|c| &c.arm.life),
            Some(Life::Template {
                kind: TemplateKind::Parametric,
                ..
            })
        ),
        "`id` must be a slot-less Polymorphic template"
    );
    assert!(
        id_entry.codegen_view().is_none(),
        "a Polymorphic template must carry NO codegen_view (it is a mono \
         source, never a compile_to_module target)"
    );
}

// spec: design/typecheck/ast-annotation.md §10.2.3 — CheckResult has only
// { warnings, display }. Structural guard: if a retired field
// (method_resolutions / mono_defns / default_method_defns /
// constrained_fn_names / expr_types) is reintroduced, this won't compile.
#[test]
fn check_result_slim_shape() {
    use crate::result::CheckResult;
    // Only the nameable fields are constructed; constructing with exactly
    // them (and reading them back) pins the slim shape.
    let r = CheckResult {
        warnings: Vec::new(),
        display: None,
        unresolved_dispatch: Vec::new(),
        undecided_value: None,
    };
    let _ = &r.warnings;
    let _ = &r.display;
    assert_eq!(r.warnings.len(), 0);
    assert!(r.display.is_none());
    assert!(r.unresolved_dispatch.is_empty());
}

// spec: spec/07-traits.md §7.8 — a constrained-fn template is NOT directly
// callable (only its monomorphised variants are).
//
// **Re-pointed for the S83 reshape (FIXME 0356/0357, Principle 20).** The
// S82 `mark_constrained_template` flip-and-clear sole-writer and the
// `assert_well_formed` phantom-slot guard are RETIRED — callability is now a
// structural property of `Life`, so the once-illegal pairing (a constrained
// template holding a callable slot) is unconstructable rather than
// asserted-against. This is now a structural guard: `Life::Concrete` is
// callable through its slot; `Life::Template` carries no slot, so
// `callable_got_slot()` answers `None` by construction — a
// cross-module constrained call can never lower to a null `call_indirect`
// (the SIGSEGV) because there is no slot to read.
#[test]
fn constrained_template_carries_no_callable_slot() {
    let mut table = cranelisp_types::SymbolTable::<()>::new(ModuleFullPath::from("test"));
    // A concrete user fn IS callable through its slot.
    table
        .install_concrete(
            Symbol::from("concrete"),
            crate::scheme::mono(Type::Fn(vec![Type::Int], Box::new(Type::Int))),
            vec![Symbol::from("a")],
            None,
            0,
            CallableOrigin::RustPrimitive,
            Realization::ExternShim,
            None,
            vec![],
            Visibility::Public,
        )
        .unwrap();
    let concrete = table.get("concrete").unwrap();
    assert!(concrete.callable_got_slot().is_some());
    assert!(!matches!(
        concrete.callable().map(|c| &c.arm.life),
        Some(Life::Template {
            kind: TemplateKind::Constrained,
            ..
        })
    ));

    // A constrained template carries NO slot — structurally unconstructable
    // to hold one (the `Constrained` variant has no `got_slot` field).
    let variant = DefnVariant {
        params: vec![(Symbol::from("a"), None)],
        body: Expr::var(Symbol::from("a"), span(0, 1)),
        span: span(0, 1),
    };
    table
        .install_template(
            Symbol::from("template"),
            crate::scheme::mono(Type::Fn(vec![Type::Var(0)], Box::new(Type::Var(0)))),
            vec![Symbol::from("a")],
            None,
            1,
            CallableOrigin::Plain,
            TemplateBody::Ast(variant),
            TemplateKind::Constrained,
            vec![],
            Visibility::Public,
        )
        .unwrap();
    let template = table.get("template").unwrap();
    assert!(matches!(
        template.callable().map(|c| &c.arm.life),
        Some(Life::Template {
            kind: TemplateKind::Constrained,
            ..
        })
    ));
    assert_eq!(template.callable_got_slot(), None);
}

// spec: spec/03-types.md §3.11 / FIXME 0374/0378 — the slot gate is TOTAL
//       (slot ⟺ is_concrete()). A RESULT-ONLY-var def (`(defn empty [] [])`
//       → `(Fn [] (Vec a))`) is now slot-less `Polymorphic`, NOT
//       `Concrete`-with-a-slot. This pins the carve-out retirement: the
//       former `fn_type_is_monomorphisable_from_params` kept such defs
//       `Concrete`; the TOTAL gate routes them to `Polymorphic`.
#[test]
fn result_only_var_def_is_polymorphic_not_concrete() {
    let mut tc = tc_with_prims();
    let ctx = cf_test_ctx();
    // (defn empty [] []) — `[]` is `(Vec a)`, `a` is result-only and free.
    // Under the TOTAL slot gate this is slot-less `Polymorphic`.
    let empty = TopLevel::Defn(make_defn(
        "empty",
        vec![],
        vec![],
        Expr::VecLit {
            elements: vec![],
            span: span(10, 12),
            inferred_type: None,
        },
        Visibility::Public,
        span(8, 13),
    ));
    tc.check(&[empty], &ctx, ModuleStrategy::Additive).unwrap();
    let table = tc.symbol_table();
    let entry = table.get("empty").expect("empty registered");
    assert!(
        matches!(
            entry.callable().map(|c| &c.arm.life),
            Some(Life::Template {
                kind: TemplateKind::Parametric,
                ..
            })
        ),
        "a result-only-var def `(defn empty [] [])` must be slot-less \
         `Polymorphic` under the TOTAL slot gate (carve-out retired), got {entry:?}",
    );
    assert_eq!(
        entry.callable_got_slot(),
        None,
        "a `Polymorphic` (non-concrete) def carries NO slot (slot ⟺ concrete)",
    );
}

// spec: spec/05-definitions.md §5.1.2 — a caller whose body calls an
//       overloaded/multi-arity fn must generalize over the SETTLED return
//       type of that call, NOT a still-deferred fresh var. `(h 7)` targets an
//       overloaded base, so `infer.rs` DEFERS resolution (a fresh return var
//       pushed onto `pending_overload_resolutions`); it is
//       `resolve_pending_overloads` that unifies that var with the selected
//       variant's concrete `Int` return — but that drain runs AFTER the
//       FIXME-0349 `regeneralize_defn_schemes` that fixes caller schemes, so
//       the caller is generalized while its return var is still free. This
//       test pins the finalize SCOPED-RESLOT fix (S110 C-4): the
//       `regeneralize_only_polymorphic` pass, run after the overload drain,
//       re-settles a still-`Polymorphic` caller whose scheme is now concrete
//       to `(Fn [] Int)` `Concrete{slot}`. If that scoped pass is removed,
//       `caller` stays slot-less `Polymorphic` (the e2e "entry module has no
//       `main` function" misdirect,
//       `spec_05_definitions::multi_arity_call_from_main_batch_no_main_neg`).
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/finalize.rs::finalize_check_result_inner found=S110 owner=/dev
#[test]
fn overloaded_call_caller_generalizes_over_resolved_return_not_deferred_var() {
    let mut tc = tc_with_prims();
    let int_ann = || {
        Some(TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )))
    };
    // (defn h ([:Int x] x) ([:Int x :Int y] x)) — an overloaded multi-arity fn.
    let h = TopLevel::Defn(make_multi_defn(
        "h",
        vec![
            DefnVariant {
                params: vec![(Symbol::from("x"), int_ann())],
                body: Expr::var(Symbol::from("x"), span(10, 11)),
                span: span(5, 12),
            },
            DefnVariant {
                params: vec![
                    (Symbol::from("x"), int_ann()),
                    (Symbol::from("y"), int_ann()),
                ],
                body: Expr::var(Symbol::from("x"), span(20, 21)),
                span: span(15, 22),
            },
        ],
        span(0, 23),
    ));
    // (defn caller [] (h 7)) — a nullary caller whose ONLY body form is the
    // deferred overloaded call. Its return type is knowable only after
    // `resolve_pending_overloads` pins `(h 7)`'s fresh var to `Int`.
    let caller = TopLevel::Defn(make_defn(
        "caller",
        vec![],
        vec![],
        Expr::Apply {
            callee: Box::new(Expr::var(Symbol::from("h"), span(31, 32))),
            args: vec![Expr::IntLit {
                value: 7,
                span: span(33, 34),
                inferred_type: None,
            }],
            span: span(30, 35),
            resolved_call: None,
            inferred_type: None,
        },
        Visibility::Public,
        span(25, 36),
    ));
    tc.check(
        &[h, caller],
        &test_ctx(),
        cranelisp_types::ModuleStrategy::Additive,
    )
    .unwrap();
    let table = tc.symbol_table();
    let entry = table.get("caller").expect("caller registered");
    // The caller must be `Concrete{slot}` — NOT a spuriously-`Polymorphic`
    // scheme with the deferred return var quantified.
    match entry.callable() {
        Some(callable) => {
            assert!(
                matches!(callable.arm.life, Life::Concrete { .. }),
                "caller of an overloaded fn must be `Concrete{{slot}}` (its \
                 deferred return var is pinned by `resolve_pending_overloads`, \
                 then the scoped `regeneralize_only_polymorphic` reslots it \
                 concrete) — got {:?}",
                callable.arm.life,
            );
            match &callable.arm.scheme.ty {
                Type::Fn(params, ret) => {
                    assert!(params.is_empty(), "caller is nullary");
                    assert!(
                        matches!(ret.as_ref(), Type::Int),
                        "caller returns the variant's concrete `Int`, not a \
                         quantified var — got {:?}",
                        ret,
                    );
                }
                other => panic!("caller scheme not a Fn: {other:?}"),
            }
            assert!(
                callable.arm.scheme.type_vars.is_empty(),
                "caller's concrete scheme quantifies NO vars — the deferred \
                 overload return var must be settled, not generalized; got \
                 type_vars {:?}",
                callable.arm.scheme.type_vars,
            );
        }
        other => panic!("caller entry not a Def: {other:?}"),
    }
    entry
        .callable_got_slot()
        .expect("a Concrete caller carries a callable slot");
}

// spec: spec/05-definitions.md §5.1.2 — the S110 finalize DUTY-SPLIT seam.
//   A deferred-overload return var read in a VALUE position
//   (`(let [r (h 7)] r)`) is unified to the selected variant's concrete
//   return ONLY by `resolve_pending_overloads` (the single drain), so the
//   §3.11.1 value-position scan MUST run POST-drain. Pinned here at unit
//   tier: a single-clause caller whose body binds the deferred overload call
//   in a `let` and returns it MUST check CLEAN (no spurious `ambiguous`) and
//   settle `Concrete` `Int`. On a revert that runs the value scan PRE-drain
//   (the pre-split composition), `r` carries the still-unresolved fresh
//   return var minted at `infer.rs:585` and the scan false-rejects — this
//   test flips RED, guarding the split against re-collapse (B1 wrong-reject
//   at the seam; the e2e face is
//   `spec_03_types::multi_arity_overload_call_in_let_not_spuriously_ambiguous`).
// defect: class=wrong-reject locus=crates/cranelisp-typecheck/src/program/finalize.rs::finalize_check_result_inner found=S110 owner=/dev
#[test]
fn deferred_overload_return_var_in_let_value_resolves_post_drain() {
    let mut tc = tc_with_prims();
    let int_ann = || {
        Some(TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )))
    };
    // (defn h ([:Int x] x) ([:Int x :Int y] x)) — the overloaded base.
    let h = TopLevel::Defn(make_multi_defn(
        "h",
        vec![
            DefnVariant {
                params: vec![(Symbol::from("x"), int_ann())],
                body: Expr::var(Symbol::from("x"), span(10, 11)),
                span: span(5, 12),
            },
            DefnVariant {
                params: vec![
                    (Symbol::from("x"), int_ann()),
                    (Symbol::from("y"), int_ann()),
                ],
                body: Expr::var(Symbol::from("x"), span(20, 21)),
                span: span(15, 22),
            },
        ],
        span(0, 23),
    ));
    // (defn caller [] (let [r (h 7)] r)) — the deferred overload call bound in
    // a `let` VALUE position, then returned. This is the exact B1 shape.
    let call = Expr::Apply {
        callee: Box::new(Expr::var(Symbol::from("h"), span(41, 42))),
        args: vec![Expr::IntLit {
            value: 7,
            span: span(43, 44),
            inferred_type: None,
        }],
        span: span(40, 45),
        resolved_call: None,
        inferred_type: None,
    };
    let body = Expr::Let {
        bindings: vec![(Symbol::from("r"), call)],
        body: Box::new(Expr::var(Symbol::from("r"), span(47, 48))),
        span: span(35, 49),
        inferred_type: None,
    };
    let caller = TopLevel::Defn(make_defn(
        "caller",
        vec![],
        vec![],
        body,
        Visibility::Public,
        span(25, 50),
    ));
    tc.check(&[h, caller], &test_ctx(), ModuleStrategy::Additive)
        .expect(
            "a deferred-overload call bound in a `let` VALUE position must NOT be \
         spuriously rejected — the §3.11.1 value scan runs POST-drain so `r` \
         is settled `Int` before the verdict (B1)",
        );
    let table = tc.symbol_table();
    let entry = table.get("caller").expect("caller registered");
    match entry.callable() {
        Some(callable) => {
            assert!(
                matches!(callable.arm.life, Life::Concrete { .. }),
                "caller settles `Concrete` (its `let`-bound overload return is \
                 pinned to `Int` by the drain, then reslotted by \
                 `regeneralize_only_polymorphic`) — got {:?}",
                callable.arm.life,
            );
            match &callable.arm.scheme.ty {
                Type::Fn(params, ret) => {
                    assert!(params.is_empty(), "caller is nullary");
                    assert!(
                        matches!(ret.as_ref(), Type::Int),
                        "caller returns the variant's concrete `Int` — got {ret:?}",
                    );
                }
                other => panic!("caller scheme not a Fn: {other:?}"),
            }
        }
        other => panic!("caller entry not a Def: {other:?}"),
    }
}

// ---- Declared bounds discharged at settlement (design/typecheck/typecheck.md
// §9.2.1; DB-1) ----

/// `Ts` and `Tr` implemented for `Int`, and the product type `U`.
const DECLARED_BOUND_WORLD: &str = "(deftrait Ts (ts [self] Int)) \
     (impl Ts Int (defn ts [x] x)) \
     (deftrait Tr (tr [self] Int)) \
     (impl Tr Int (defn tr [x] x)) \
     (deftype U [:Int n])";

fn check_cluster(tc: &mut TestFixture, src: &str) -> Result<(), CranelispError> {
    let sexps = cranelisp_frontend::parse(src).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program).map(|_| ())
}

/// A no-impl error naming `trait_fq` and `type_fq`, located at the first
/// occurrence of `at` in `src`.
fn assert_no_impl_at(
    result: Result<(), CranelispError>,
    src: &str,
    at: &str,
    trait_fq: &str,
    type_fq: &str,
) {
    let Err(CranelispError::TypeError { message, location }) = result else {
        panic!("expected a no-impl error for {trait_fq} at {type_fq}, got {result:?}");
    };
    assert!(
        message.contains(&format!("no impl of trait {trait_fq} for type {type_fq}")),
        "{message}"
    );
    let expected = src.find(at).expect("locator occurs in the source") as u32;
    assert_eq!(
        location.span.start, expected,
        "located at `{at}`: {message}"
    );
}

// spec: spec/03-types.md §3.9.2, §3.3.2, §3.5.2 — a same-cluster caller
// instantiates a declared-bound definition at a type without an impl; the
// bound is checked at the call, as for a caller in a later cluster. The
// caller no longer pins the definition (S127 T-NARROW,
// `monomorphisation.md` §5.1), so the instance's mint refuses it.
#[test]
fn declared_bound_same_cluster_caller_without_impl_rejected_at_the_call() {
    let mut tc = tc_with_prims();
    let src = format!("{DECLARED_BOUND_WORLD} (defn f [:Ts x] 7) (defn main [] (f (U 1)))");
    let result = check_cluster(&mut tc, &src);
    assert_no_impl_at(result, &src, "(f (U 1))", "test/Ts", "test/U");
}

// spec: spec/03-types.md §3.9.2 — a stacked bound is a conjunction: the member
// the instantiated type does not satisfy is the one reported, at the call.
#[test]
fn declared_stacked_bound_second_member_unsatisfied_rejected() {
    let mut tc = tc_with_prims();
    let src = format!(
        "{DECLARED_BOUND_WORLD} (impl Ts U (defn ts [u] 1)) \
         (defn f [:Ts :Tr x] 7) (defn main [] (f (U 1)))"
    );
    let result = check_cluster(&mut tc, &src);
    assert_no_impl_at(result, &src, "(f (U 1))", "test/Tr", "test/U");
}

// spec: spec/03-types.md §3.9.2 — negative leg: a pinned type satisfying every
// member is accepted.
#[test]
fn declared_bound_pinned_in_cluster_with_impls_accepted() {
    let mut tc = tc_with_prims();
    let src = format!("{DECLARED_BOUND_WORLD} (defn f [:Ts :Tr x] 7) (defn main [] (f 3))");
    check_cluster(&mut tc, &src).expect("`Int` implements `Ts` and `Tr`");
}

// spec: spec/03-types.md §3.9.2; spec/05-definitions.md §5.1.2 — negative
// leg: each multi-signature clause's declared bound is judged against its own
// clause's settled parameter. Sibling self-calls pin the bounded clauses
// (monomorphisation §11.3.1; an external call instantiates instead), at types
// that satisfy only their own clause's bound: `U` has `Tr`, not `Ts`.
#[test]
fn declared_bound_on_multi_signature_clause_satisfied_in_cluster_accepted() {
    let mut tc = tc_with_prims();
    let src = format!(
        "{DECLARED_BOUND_WORLD} (impl Tr U (defn tr [u] 1)) \
         (defn f ([:Ts x] 7) ([:Tr x y] (f 3)) ([a b c] (f (U 1) 2)))"
    );
    check_cluster(&mut tc, &src).expect("each clause's bound is satisfied");
    let table = tc.symbol_table();
    let Some(Binding {
        declaration: Decl::Overloaded(declaration),
        ..
    }) = table.get("f")
    else {
        panic!("f is a multi-signature definition");
    };
    for arm in &declaration.arms[..2] {
        assert!(
            matches!(arm.callable.life, Life::Concrete { .. }),
            "a bounded clause is pinned concrete, so its bound was judged: {:?}",
            arm.callable.life
        );
    }
}

// spec: spec/03-types.md §3.9.2; spec/05-definitions.md §5.1.2 — a
// multi-signature clause whose declared bound its sibling-pinned type does not
// satisfy is rejected. The failure names the authored family `f`, never an
// internal clause name, and is located within `f`'s definition.
#[test]
fn declared_bound_on_multi_signature_clause_unsatisfied_in_cluster_rejected() {
    let mut tc = tc_with_prims();
    let src = format!(
        "{DECLARED_BOUND_WORLD} (impl Tr U (defn tr [u] 1)) \
         (defn f ([:Ts x] 7) ([:Ts x y] (f 3)) ([a b c] (f (U 1) 2)))"
    );
    let Err(CranelispError::TypeError { message, location }) = check_cluster(&mut tc, &src) else {
        panic!("`U` does not implement the second clause's `Ts` bound");
    };
    assert!(
        message.contains("no impl of trait test/Ts for type test/U")
            && message.contains("`x`")
            && message.contains("of `f`)"),
        "{message}"
    );
    assert!(!message.contains("__v"), "{message}");
    let definition = src.find("(defn f").expect("f is defined") as u32;
    assert!(
        (definition..src.len() as u32).contains(&location.span.start),
        "located within `f`'s definition: {message}"
    );
}

// spec: spec/03-types.md §3.9.2, §3.5.2 — negative leg: with no caller the
// parameter stays a variable, so `f` settles as a constrained template and
// nothing is rejected.
#[test]
fn declared_bound_without_caller_stays_constrained_template() {
    let mut tc = tc_with_prims();
    let src = format!("{DECLARED_BOUND_WORLD} (defn f [:Ts x] 7)");
    check_cluster(&mut tc, &src).expect("an unpinned bound is undetermined");
    let table = tc.symbol_table();
    let life = &table
        .get("f")
        .and_then(Binding::callable)
        .expect("f registered")
        .arm
        .life;
    assert!(
        matches!(
            life,
            Life::Template {
                kind: TemplateKind::Constrained,
                ..
            }
        ),
        "{life:?}"
    );
}

// spec: spec/03-types.md §3.9.2 — the check is by the instantiated type's
// head: a parametric ADT with no impl of the trait is rejected whatever its
// arguments, and the report renders them.
#[test]
fn declared_bound_pinned_to_parametric_adt_without_impl_rejected() {
    let mut tc = tc_with_prims();
    let src = format!(
        "{DECLARED_BOUND_WORLD} (deftype (Option a) None (Some [:a value])) \
         (defn f [:Ts x] 7) (defn main [] (f (Some 1)))"
    );
    let result = check_cluster(&mut tc, &src);
    assert_no_impl_at(
        result,
        &src,
        "(f (Some 1))",
        "test/Ts",
        "(test/Option primitives/Int)",
    );
}

// spec: spec/03-types.md §3.9.2, §3.3.3 — a function type implements no trait.
#[test]
fn declared_bound_pinned_to_function_type_rejected() {
    let mut tc = tc_with_prims();
    let src =
        format!("{DECLARED_BOUND_WORLD} (defn f [:Ts x] 7) (defn main [] (f (fn [:Int y] y)))");
    let result = check_cluster(&mut tc, &src);
    assert_no_impl_at(
        result,
        &src,
        "(f (fn [:Int y] y))",
        "test/Ts",
        "(Fn [primitives/Int] primitives/Int)",
    );
}

// spec: spec/03-types.md §3.9.2 — discriminating control: a caller in a later
// cluster instantiates the committed template, and the mint rejects the
// instance at the call site. The same-cluster defect is the pinning, not the
// body use.
#[test]
fn declared_bound_cross_cluster_caller_rejected_at_call_site() {
    let mut tc = tc_with_prims();
    check_cluster(
        &mut tc,
        &format!("{DECLARED_BOUND_WORLD} (defn f [:Ts x] 7)"),
    )
    .expect("the template cluster checks");
    let caller = "(defn main [] (f (U 1)))";
    let result = check_cluster(&mut tc, caller);
    assert_no_impl_at(result, caller, "(f (U 1))", "test/Ts", "test/U");
}

// spec: spec/03-types.md §3.9.2, §3.3.3 — the cross-cluster route rejects a
// function-typed instantiation through the shared satisfaction step.
#[test]
fn declared_bound_cross_cluster_function_type_rejected_at_call_site() {
    let mut tc = tc_with_prims();
    check_cluster(
        &mut tc,
        &format!("{DECLARED_BOUND_WORLD} (defn f [:Ts x] 7)"),
    )
    .expect("the template cluster checks");
    let caller = "(defn main [] (f (fn [:Int y] y)))";
    let result = check_cluster(&mut tc, caller);
    assert_no_impl_at(
        result,
        caller,
        "(f (fn",
        "test/Ts",
        "(Fn [primitives/Int] primitives/Int)",
    );
}

// spec: spec/03-types.md §3.9.2, §3.5.2 (§19.29 detection) — a call inside a
// recursive group pins the bounded parameter before generalisation. When the
// body never passes that parameter to a trait method, only the declared-bound
// check sees the missing implementation: `x` is pinned to `Bool` through `q`,
// and the refusal names the declaration.
#[test]
fn declared_bound_pinned_through_recursive_group_checked_without_a_trait_call() {
    let mut tc = tc_with_prims();
    let src = format!(
        "{DECLARED_BOUND_WORLD} (defn p [:Ts x n] (if (eq-i64 n 0) 0 (q n))) \
         (defn q [n] (p true (sub-i64 n 1)))"
    );
    let Err(CranelispError::TypeError { message, .. }) = check_cluster(&mut tc, &src) else {
        panic!("the declared bound refuses `Bool`");
    };
    assert!(
        message.contains("no impl of trait test/Ts for type primitives/Bool")
            && message.contains("declared bound of parameter `x` of `p`"),
        "{message}"
    );
}

// spec: design/typecheck/typecheck.md §R18-1 codegen comparison — an instance
// passed as a value in its demanding module is marked `value-use`: the walker
// records the reference by its verdict's identity, the instance's storage key,
// never by the spelling written.
#[test]
fn an_instance_passed_as_a_value_in_its_demanding_module_is_marked_value_use() {
    let mut tc = crate::program::test_support::tc_with_prims();
    // `flat`'s `Int` instance passes `idf`'s `Int` instance as a value, as
    // `vec-flatten`'s instance passes `vec-concat`'s.
    let source = "(defn idf [x] x)\n\
                  (defn ap [g x] (g x))\n\
                  (defn flat [v] (ap idf v))\n\
                  (defn use-it [] (primitives/add-i64 (flat 3) 0))";
    let forms =
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).unwrap()).unwrap();
    tc.check_program_self(&forms).expect("checks");
    let marked: Vec<String> = tc
        .symbol_table()
        .all_symbols()
        .filter(|(_, entry)| entry.value_use())
        .map(|(name, _)| name.to_string())
        .collect();
    assert!(
        marked
            .iter()
            .any(|name| name == "(test/idf [primitives/Int] primitives/Int)"),
        "the instance is marked: {marked:?}"
    );
}
