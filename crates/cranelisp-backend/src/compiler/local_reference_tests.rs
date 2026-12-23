//! Which references are local: rows L1–L5 of `design/backend/binding-scope.md`
//! §"Which references are local (rows MH-1, MH-1b)".
//!
//! A variable is local or global by typecheck's recorded `VarRef`, never by its
//! spelling against the binders in scope. Each row builds its body from an
//! `Expr` through the test harness, which records `VarRef::Global` for a `Var`
//! whose span has a target and `VarRef::Local` otherwise. The positive leg gives
//! a global reference the spelling of a live binder; its control is the same
//! reference as a local, whose answer the change does not move.

use std::collections::{HashMap, HashSet};

use cranelisp_types::{
    Defn, DefnVariant, Expr, FQSymbol, ModuleFullPath, MonoExpr, Span, Symbol, TopLevel, Type,
    Visibility,
};

use crate::compiler::ownership_plan::{Intro, Occurrence, OwnershipPlan, Use, node_key};
use crate::test_support::{empty_check, empty_tables, test_compile_program_and_run};

fn fq(module: &str, symbol: &str) -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from(module),
        symbol: Symbol::from(symbol),
    }
}

fn var(name: &str, span: Span, ty: Type) -> Expr {
    let mut var = Expr::var(Symbol::from(name), span);
    if let Expr::Var { inferred_type, .. } = &mut var {
        *inferred_type = Some(Box::new(ty));
    }
    var
}

fn string(value: &str, span: Span) -> Expr {
    Expr::StringLit {
        value: value.into(),
        span,
        inferred_type: Some(Box::new(Type::String)),
    }
}

fn int(value: i64, span: Span) -> Expr {
    Expr::IntLit {
        value,
        span,
        inferred_type: Some(Box::new(Type::Int)),
    }
}

fn let_one(name: &str, init: Expr, body: Expr, span: Span, ty: Type) -> Expr {
    Expr::Let {
        bindings: vec![(Symbol::from(name), init)],
        body: Box::new(body),
        span,
        inferred_type: Some(Box::new(ty)),
    }
}

fn apply(callee: Expr, args: Vec<Expr>, span: Span, ty: Type) -> Expr {
    Expr::Apply {
        callee: Box::new(callee),
        args,
        span,
        resolved_call: None,
        inferred_type: Some(Box::new(ty)),
    }
}

/// The typed view the backend compiles, with `targets` as typecheck's
/// table hits.
fn view(expr: &Expr, targets: &HashMap<Span, FQSymbol>) -> MonoExpr {
    let (var_refs, apply_refs) = crate::test_support::resolved_targets_to_typed_maps(expr, targets);
    cranelisp_types::test_support::lenient_from_expr(expr, &HashMap::new(), &var_refs, &apply_refs)
}

fn let_parts(node: &MonoExpr) -> &MonoExpr {
    match node {
        MonoExpr::Let { body, .. } => body,
        other => panic!("expected a let, got {other:?}"),
    }
}

// --- L1: the ownership plan ------------------------------------------------

const S_BODY: Span = Span { start: 20, end: 21 };

/// `(let [s "hi"] s)`; the body's `s` is a global when `targets` names it.
fn l1_body() -> Expr {
    let_one(
        "s",
        string("hi", Span::new(10, 14)),
        var("s", S_BODY, Type::String),
        Span::new(0, 22),
        Type::String,
    )
}

// spec: design/backend/binding-scope.md §"Which references are local" row L1 —
// a global reference spelled like a live binder is no use of that binder.
#[test]
fn l1_a_global_spelled_like_a_binder_is_not_its_use() {
    let targets = HashMap::from([(S_BODY, fq("user", "s"))]);
    let body = view(&l1_body(), &targets);
    let plan = OwnershipPlan::build(&body, &[], &[], false);
    let binder = plan
        .binder_at(Intro::Let {
            node: node_key(&body),
            index: 0,
        })
        .expect("the let binder is planned");
    assert_eq!(
        plan.occurrence(let_parts(&body)),
        None,
        "the global `s` must not be planned as a use of the let binder"
    );
    assert!(
        plan.dead_at_intro(binder),
        "with no use, the binder is released once, at its introduction"
    );
}

// spec: design/backend/binding-scope.md §"Which references are local" row L1
// control — the same reference as a local is the binder's last use.
#[test]
fn l1_control_a_local_reference_is_the_binders_use() {
    let body = view(&l1_body(), &HashMap::new());
    let plan = OwnershipPlan::build(&body, &[], &[], false);
    let binder = plan
        .binder_at(Intro::Let {
            node: node_key(&body),
            index: 0,
        })
        .expect("the let binder is planned");
    assert_eq!(
        plan.occurrence(let_parts(&body)),
        Some(Occurrence::Owned {
            binder,
            use_: Use::Move
        })
    );
    assert!(!plan.dead_at_intro(binder));
}

// --- L2: callee dispatch ---------------------------------------------------

const SEVEN_CALLEE: Span = Span { start: 40, end: 45 };

fn defn(name: &str, body: Expr) -> TopLevel {
    TopLevel::Defn(Defn {
        name: Symbol::from(name),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body,
            span: Span::SYNTHETIC,
        }],
        visibility: Visibility::Public,
        span: Span::SYNTHETIC,
    })
}

fn thunk_type() -> Type {
    Type::Fn(vec![], Box::new(Type::Int))
}

// spec: design/backend/binding-scope.md §"Which references are local" row L2 —
// `(let [seven 3] (seven))` where the callee is the global `user/seven`
// calls the function, not the caller's `Int` binder.
#[test]
fn l2_a_global_callee_spelled_like_a_binder_is_a_keyed_call() {
    let main = let_one(
        "seven",
        int(3, Span::new(32, 33)),
        apply(
            var("seven", SEVEN_CALLEE, thunk_type()),
            vec![],
            Span::new(39, 46),
            Type::Int,
        ),
        Span::new(25, 47),
        Type::Int,
    );
    let program = vec![defn("seven", int(7, Span::new(1, 2))), defn("main", main)];
    let mut check = empty_check();
    check
        .resolved_targets
        .insert(SEVEN_CALLEE, fq("user", "seven"));
    let value = test_compile_program_and_run(&program, &check, &empty_tables())
        .expect("the program compiles");
    assert_eq!(value, 7);
}

// spec: design/backend/binding-scope.md §"Which references are local" row L2
// control — a local callee is a closure call.
#[test]
fn l2_control_a_local_callee_is_a_closure_call() {
    let lambda = Expr::Lambda {
        params: vec![],
        body: Box::new(int(7, Span::new(36, 37))),
        span: Span::new(32, 38),
        inferred_type: Some(Box::new(thunk_type())),
    };
    let main = let_one(
        "seven",
        lambda,
        apply(
            var("seven", SEVEN_CALLEE, thunk_type()),
            vec![],
            Span::new(39, 46),
            Type::Int,
        ),
        Span::new(25, 47),
        Type::Int,
    );
    let program = vec![defn("main", main)];
    let value = test_compile_program_and_run(&program, &empty_check(), &empty_tables())
        .expect("the program compiles");
    assert_eq!(value, 7);
}

// --- L3: closure captures --------------------------------------------------

/// `(let [s "hi"] (fn [_] s))`.
fn l3_body() -> Expr {
    let lambda = Expr::Lambda {
        params: vec![(Symbol::from("_"), None)],
        body: Box::new(var("s", S_BODY, Type::String)),
        span: Span::new(15, 22),
        inferred_type: Some(Box::new(Type::Fn(vec![Type::Int], Box::new(Type::String)))),
    };
    let_one(
        "s",
        string("hi", Span::new(10, 14)),
        lambda,
        Span::new(0, 23),
        Type::Fn(vec![Type::Int], Box::new(Type::String)),
    )
}

fn capture_names(body: &MonoExpr) -> Vec<Symbol> {
    let plan = OwnershipPlan::build(body, &[], &[], false);
    plan.captures(let_parts(body))
        .expect("the lambda's captures are planned")
        .iter()
        .map(|entry| entry.name.clone())
        .collect()
}

// spec: design/backend/binding-scope.md §"Which references are local" row L3 —
// a closure captures no binder for a global reference spelled like it.
#[test]
fn l3_a_closure_does_not_capture_a_binder_for_a_global() {
    let targets = HashMap::from([(S_BODY, fq("user", "s"))]);
    assert_eq!(
        capture_names(&view(&l3_body(), &targets)),
        Vec::<Symbol>::new()
    );
}

// spec: design/backend/binding-scope.md §"Which references are local" row L3
// control — a local reference is captured.
#[test]
fn l3_control_a_closure_captures_a_local_reference() {
    assert_eq!(
        capture_names(&view(&l3_body(), &HashMap::new())),
        vec![Symbol::from("s")]
    );
}

// --- L4: free-variable analysis --------------------------------------------

const G_SPAN: Span = Span { start: 1, end: 2 };

/// `(g x)`.
fn l4_body() -> Expr {
    apply(
        var("g", G_SPAN, Type::Fn(vec![Type::Int], Box::new(Type::Int))),
        vec![var("x", Span::new(3, 4), Type::Int)],
        Span::new(0, 5),
        Type::Int,
    )
}

// spec: design/backend/binding-scope.md §"Which references are local" row L4 —
// a global reference is never free.
#[test]
fn l4_free_variables_hold_only_local_references() {
    let targets = HashMap::from([(G_SPAN, fq("user", "g"))]);
    let body = view(&l4_body(), &targets);
    assert_eq!(
        crate::compiler::control_flow::find_free_vars(&body, &[]),
        vec![Symbol::from("x")]
    );
}

// spec: design/backend/binding-scope.md §"Which references are local" row L4
// control — two local references are both free.
#[test]
fn l4_control_every_local_reference_is_free() {
    let body = view(&l4_body(), &HashMap::new());
    assert_eq!(
        crate::compiler::control_flow::find_free_vars(&body, &[]),
        vec![Symbol::from("g"), Symbol::from("x")]
    );
}

// --- L5: spark utilisation -------------------------------------------------

const H_SPAN: Span = Span { start: 1, end: 2 };

/// Whether M-static admission takes `(h)`, compiled in `user/loop`, with
/// `recursive` as the recursive-SCC set.
fn l5_admits(targets: &HashMap<Span, FQSymbol>, recursive: &HashSet<FQSymbol>) -> bool {
    use cranelift::codegen::ir::{Function, UserFuncName};
    use cranelift::prelude::{AbiParam, FunctionBuilder, FunctionBuilderContext, types};
    use cranelift_module::Module;
    use cranelisp_types::SymbolTable;
    use dashmap::DashMap;

    let candidate = view(
        &apply(
            var("h", H_SPAN, Type::Fn(vec![], Box::new(Type::Int))),
            vec![],
            Span::new(0, 3),
            Type::Int,
        ),
        targets,
    );

    let module_path = ModuleFullPath::from("user");
    let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
    tables.insert(
        module_path.clone(),
        SymbolTable::<(), ()>::new(module_path.clone()),
    );
    let mut jit = crate::jit::Jit::new_with_symbols(&[]).unwrap();
    let intrinsic_ids = crate::jit::declare_intrinsics_generic(jit.jit_module()).unwrap();
    let ctx = crate::compiler::CompileContext {
        unit_slots: &HashMap::new(),
        symbol_tables: &tables,
        trace_modules: &std::collections::BTreeSet::new(),
        current_module: module_path.clone(),
        alloc_func_id: intrinsic_ids.alloc,
        dealloc_func_id: intrinsic_ids.dealloc.unwrap(),
        alloc_string_func_id: intrinsic_ids.alloc_string,
        vec_new_func_id: intrinsic_ids.vec_new,
        poll_leaf: intrinsic_ids.poll_leaf,
    };
    let mut sig = jit.jit_module().make_signature();
    sig.returns.push(AbiParam::new(types::I64));
    let mut func = Function::with_name_signature(UserFuncName::user(0, 0), sig);
    let mut fctx = FunctionBuilderContext::new();
    let builder = FunctionBuilder::new(&mut func, &mut fctx);
    let mut glue = crate::test_support::probe_glue_registry(module_path.clone(), &intrinsic_ids);
    let mut compiler = crate::compiler::FnCompiler::inner(
        builder,
        jit.jit_module(),
        ctx,
        crate::compiler::census::Frame::for_test(),
        Span::SYNTHETIC,
        &mut glue,
        0,
        OwnershipPlan::default(),
    );
    compiler.current_fn_name = Some(Symbol::from("loop"));
    compiler.mstatic_admits_candidate(&candidate, recursive)
}

// spec: design/backend/binding-scope.md §"Which references are local" row L5 —
// SCC membership is read from the callee's storage key, not from the current
// module and the spelling.
#[test]
fn l5_spark_membership_is_read_from_the_callee_target() {
    let recursive = HashSet::from([fq("other", "g")]);
    let targets = HashMap::from([(H_SPAN, fq("other", "g"))]);
    assert!(l5_admits(&targets, &recursive));
}

// spec: design/backend/binding-scope.md §"Which references are local" row L5
// control — a local closure callee is not an SCC member.
#[test]
fn l5_control_a_local_callee_is_not_admitted() {
    let recursive = HashSet::from([fq("other", "g")]);
    assert!(!l5_admits(&HashMap::new(), &recursive));
}
