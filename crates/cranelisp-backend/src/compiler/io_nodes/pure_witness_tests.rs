//! The `Pure` node emitter stamps the witness for the value
//! (`design/backend/sum-representation.md` §7; S129 SR-6 condition 4).

use crate::test_support::*;
use cranelisp_intrinsics::alloc::HeapAdt;
use cranelisp_types::{FQSymbol, FQTypeName, ResolvedCall, TypeName};

fn option_type() -> Type {
    Type::ADT(
        FQTypeName::new(ModuleFullPath::from("main"), TypeName::from("Option")),
        vec![],
    )
}

fn io_of(payload: Type) -> Type {
    Type::ADT(
        FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("IO")),
        vec![payload],
    )
}

/// `(pure <payload>)` over `main/Option` (`None` tag 0, `Some` tag 1, a
/// `TagOrBlock` type), where the payload is `None` or `(Some 5)`. Returns the
/// node's payload word and its witness word.
fn pure_node(payload_is_block: bool) -> (i64, i64) {
    let ctor_span = Span::new(21, 25);
    let ctor = Expr::Var {
        scope: cranelisp_types::ReferenceScope::Enclosing,
        name: Symbol::from(if payload_is_block { "Some" } else { "None" }),
        span: ctor_span,
        resolved_call: None,
        inferred_type: Some(Box::new(option_type())),
    };
    let payload = if payload_is_block {
        Expr::Apply {
            callee: Box::new(ctor),
            args: vec![Expr::IntLit {
                value: 5,
                span: Span::new(26, 27),
                inferred_type: Some(Box::new(Type::Int)),
            }],
            span: Span::new(20, 28),
            resolved_call: None,
            inferred_type: Some(Box::new(option_type())),
        }
    } else {
        ctor
    };
    let pure_span = Span::new(0, 30);
    let expr = Expr::Apply {
        callee: Box::new(Expr::Var {
            scope: cranelisp_types::ReferenceScope::Enclosing,
            name: Symbol::from("pure"),
            span: Span::new(1, 5),
            resolved_call: None,
            inferred_type: None,
        }),
        args: vec![payload],
        span: pure_span,
        resolved_call: None,
        inferred_type: Some(Box::new(io_of(option_type()))),
    };
    let mut check = empty_check();
    check.method_resolutions.insert(
        pure_span,
        ResolvedCall::BuiltinFn {
            name: Symbol::from("pure"),
        },
    );
    check.resolved_targets.insert(
        ctor_span,
        FQSymbol {
            module: ModuleFullPath::from("main"),
            symbol: Symbol::from(if payload_is_block { "Some" } else { "None" }),
        },
    );
    let tables = sum_type_tables(&[("None", 0, 0), ("Some", 1, 1)]);
    let node = test_compile_and_run(&expr, &check, &tables).expect("pure compiles and runs");
    let read = |offset: i32| {
        // SAFETY: `node` is the live `Pure` node the run returned; the test
        // holds it alone.
        unsafe { *((node as *const u8).add(offset as usize) as *const i64) }
    };
    (
        read(HeapAdt::field_offset(0)),
        read(HeapAdt::field_offset(1)),
    )
}

// spec: design/backend/sum-representation.md §7 — a `TagOrBlock` payload that
// is a tag is stamped `Scalar` (0): no glue owns it, so a force retains
// nothing.
#[test]
fn pure_over_a_tag_is_stamped_scalar() {
    let (payload, witness) = pure_node(false);
    assert_eq!(payload, 0, "the payload is the None tag");
    assert_eq!(witness, 0, "a tag payload owes nothing");
}

// spec: design/backend/sum-representation.md §7 (NEGATIVE) — a `TagOrBlock`
// payload that is a block is stamped with its type's glue, so a force retains
// it.
#[test]
fn pure_over_a_block_is_stamped_with_glue_neg() {
    let (payload, witness) = pure_node(true);
    assert!((payload as u64) >= 1024, "the payload is a Some block");
    assert_ne!(witness, 0, "a block payload is owned by its glue");
}
