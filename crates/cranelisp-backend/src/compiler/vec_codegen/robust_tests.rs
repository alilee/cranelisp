//! The robust `vec-get` at a static site (`design/backend/backend.md` §7.2,
//! §7.8): its result constructors are read from the primitive's declaration,
//! in range it yields a success node that owns its element, and out of range
//! it yields the failure tag. Either way the vector is released.

use crate::test_support::*;
use cranelisp_types::{FQTypeName, ResolvedCall, TypeDefInfo, TypeName};

fn vec_of(elem: Type) -> Type {
    Type::adt(
        ModuleFullPath::from("primitives"),
        TypeName::from("Vec"),
        vec![elem],
    )
}

/// The span of the `(vec-get <vec> idx)` call.
fn get_span() -> Span {
    Span::new(100, 120)
}

fn vec_get_of(vec: Expr, elem: Type, idx: i64) -> (Expr, TestCheckResult) {
    let expr = Expr::Apply {
        callee: Box::new(Expr::Var {
            scope: cranelisp_types::ReferenceScope::Enclosing,
            name: Symbol::from("vec-get"),
            span: Span::new(101, 108),
            resolved_call: None,
            inferred_type: None,
        }),
        args: vec![
            vec,
            Expr::IntLit {
                value: idx,
                span: Span::new(118, 119),
                inferred_type: Some(Box::new(Type::Int)),
            },
        ],
        span: get_span(),
        resolved_call: None,
        inferred_type: Some(Box::new(primitives_option(elem))),
    };
    let check = TestCheckResult {
        method_resolutions: HashMap::from([(
            get_span(),
            ResolvedCall::BuiltinFn {
                name: Symbol::from("vec-get"),
            },
        )]),
        ..empty_check()
    };
    (expr, check)
}

fn string_vec_lit(elements: &[&str]) -> Expr {
    Expr::VecLit {
        elements: elements
            .iter()
            .enumerate()
            .map(|(i, text)| Expr::StringLit {
                value: (*text).into(),
                span: Span::new(10 + i as u32 * 4, 13 + i as u32 * 4),
                inferred_type: Some(Box::new(Type::String)),
            })
            .collect(),
        span: Span::new(9, 40),
        inferred_type: Some(Box::new(vec_of(Type::String))),
    }
}

/// Tables whose `primitives` holds `Option` and the robust Vec forms over
/// `(Vec elem)`.
fn tables_for(elem: Type) -> DashMap<ModuleFullPath, SymbolTable> {
    let prims = ModuleFullPath::from("primitives");
    let mut st = SymbolTable::new(prims.clone());
    install_primitives_option(&mut st);
    install_robust_vec_primitives(&mut st, elem);
    let tables = DashMap::new();
    tables.insert(prims, st);
    tables
}

/// Allocations minus deallocations made by `run`.
fn net_allocations(run: impl FnOnce()) -> isize {
    let allocs = cranelisp_intrinsics::alloc_count();
    let deallocs = cranelisp_intrinsics::dealloc_count();
    run();
    (cranelisp_intrinsics::alloc_count() - allocs) as isize
        - (cranelisp_intrinsics::dealloc_count() - deallocs) as isize
}

// spec: spec/12-runtime.md §12.7.2.1 — `vec-get` out of range is `None`, at a
// negative index, at index = length and far past it, and the vector it
// consumed is released: the run balances.
#[test]
fn vec_get_out_of_range_is_none_and_balances() {
    for idx in [-1, 3, 100_000_000] {
        let (expr, check) = vec_get_of(vec_int_lit(&[10, 20, 30], 1), Type::Int, idx);
        let net = net_allocations(|| {
            let result = test_compile_and_run(&expr, &check, &tables_for(Type::Int))
                .expect("vec-get compiles");
            assert_eq!(take_option(result), None, "index {idx}");
        });
        assert_eq!(net, 0, "index {idx}: the vector is released");
    }
}

// spec: spec/12-runtime.md §12.7.2.1; design/backend/backend.md §7.2 — in
// range, the `Some` node owns its own reference to the element, so the
// element survives the release of the vector it came from; releasing that
// one reference balances the run.
#[test]
fn vec_get_success_node_outlives_the_vector() {
    let (expr, check) = vec_get_of(string_vec_lit(&["a", "bee"]), Type::String, 1);
    let net = net_allocations(|| {
        let result = test_compile_and_run(&expr, &check, &tables_for(Type::String))
            .expect("vec-get compiles");
        let element = take_option(result).expect("in range is Some");
        // SAFETY: the element is a live String on the reference the node held.
        let text = unsafe {
            cranelisp_intrinsics::heap_string::read_string_as_str(
                cranelisp_intrinsics::handle::Borrowed::from_abi(&element),
            )
            .to_owned()
        };
        assert_eq!(text, "bee");
        // SAFETY: `element` is a live heap String carrying a `HeapHeader`.
        let rc = unsafe {
            *((element as *const u8).add(cranelisp_types::HeapHeader::RC_OFFSET as usize)
                as *const i64)
        };
        assert_eq!(rc, 1, "the vector's teardown left the node's reference");
        // SAFETY: this is the element's last reference.
        cranelisp_intrinsics::rc::consume_shallow(unsafe {
            cranelisp_intrinsics::handle::Owned::from_abi(element)
        });
    });
    assert_eq!(
        net, 0,
        "the vector, the other element and the node are released"
    );
}

/// `primitives` tables whose `vec-get` is declared to return `result`, with
/// `Option` and the two-bare-constructor sum `Flag` available.
fn tables_returning(result: Type) -> DashMap<ModuleFullPath, SymbolTable> {
    let prims = ModuleFullPath::from("primitives");
    let mut st = SymbolTable::new(prims.clone());
    install_primitives_option(&mut st);
    let flag = FQTypeName::new(prims.clone(), TypeName::from("Flag"));
    install_type_fixture(
        &mut st,
        Symbol::from("Flag"),
        TypeDefInfo {
            name: flag.clone(),
            type_params: vec![],
            constructors: vec![Symbol::from("Off"), Symbol::from("On")],
        },
    );
    for (tag, ctor) in ["Off", "On"].into_iter().enumerate() {
        install_ctor_fixture(
            &mut st,
            cranelisp_types::member_key("Flag", ctor),
            cranelisp_types::Scheme {
                type_vars: vec![],
                constraints: HashMap::new(),
                ty: Type::ADT(flag.clone(), vec![]),
            },
            vec![],
            flag.clone(),
            tag,
            0,
            None,
            None,
            None,
        );
    }
    insert_inline_vec_query_entry(
        &mut st,
        "vec-get",
        &["v", "idx"],
        Type::Fn(vec![vec_of(Type::Int), Type::Int], Box::new(result)),
    );
    let tables = DashMap::new();
    tables.insert(prims, st);
    tables
}

// spec: design/backend/backend.md §7.2 — a declaration whose result is not one
// bare failure constructor and one single-field success constructor is a
// keying error located at the call: a bare `Int` (the pre-S126 scheme) and a
// sum of two bare constructors.
#[test]
fn a_declaration_without_a_robust_sum_is_a_keying_error_at_the_call() {
    let flag = Type::ADT(
        FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("Flag")),
        vec![],
    );
    for (result, shape) in [(Type::Int, "not a sum"), (flag, "not one bare failure")] {
        let (expr, check) = vec_get_of(vec_int_lit(&[10], 1), Type::Int, 0);
        let err = test_compile_and_run(&expr, &check, &tables_returning(result))
            .expect_err("a non-robust result is refused");
        let CranelispError::CodegenError { message, location } = &err else {
            panic!("a codegen refusal, got {err:?}");
        };
        assert!(
            message.contains("keying drift")
                && message.contains("primitives/vec-get")
                && message.contains(shape),
            "{message}"
        );
        assert_eq!(location.span, get_span(), "located at the call");
    }
}

// spec: design/backend/backend.md §7.2 (NEGATIVE) — the robust sum is read
// from the declaration: `Option` declared as the result compiles.
#[test]
fn a_declaration_returning_option_compiles_neg() {
    let (expr, check) = vec_get_of(vec_int_lit(&[10], 1), Type::Int, 0);
    let result = test_compile_and_run(
        &expr,
        &check,
        &tables_returning(primitives_option(Type::Int)),
    )
    .expect("an Option result compiles");
    assert_eq!(take_option(result), Some(10));
}

// spec: design/backend/sum-representation.md §4 — the failure value of a
// robust form whose sum is held as blocks is a block with no fields storing
// the failure tag; freeing it balances the run.
#[test]
fn a_blocks_sum_failure_is_a_block_storing_its_tag() {
    let (expr, check) = vec_get_of(vec_int_lit(&[10, 20, 30], 1), Type::Int, 3);
    let net = net_allocations(|| {
        let failure = test_compile_and_run(&expr, &check, &robust_vec_tables_tagged(1024, 0))
            .expect("vec-get compiles");
        assert!((failure as u64) >= 1024, "a block, got {failure}");
        // SAFETY: the failure block is held by the test alone.
        let tag = unsafe {
            *((failure as *const u8).add(cranelisp_intrinsics::alloc::HeapAdt::TAG_OFFSET as usize)
                as *const i64)
        };
        assert_eq!(tag, 1024, "the stored tag is the failure constructor's");
        cranelisp_intrinsics::alloc::heap_dealloc(failure);
    });
    assert_eq!(net, 0);
}

// spec: design/backend/sum-representation.md §4 (NEGATIVE) — `Option`'s
// failure stays the bare tag and allocates nothing beyond the vector.
#[test]
fn an_option_failure_stays_the_tag_neg() {
    let (expr, check) = vec_get_of(vec_int_lit(&[10, 20, 30], 1), Type::Int, 3);
    let net = net_allocations(|| {
        let failure = test_compile_and_run(&expr, &check, &robust_vec_tables_tagged(0, 1))
            .expect("vec-get compiles");
        assert_eq!(failure, 0);
    });
    assert_eq!(net, 0);
}
