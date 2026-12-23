//! A field-less constructor is built as its type's case says
//! (`design/backend/sum-representation.md` §4).

use crate::test_support::*;
use cranelisp_intrinsics::alloc::HeapAdt;
use cranelisp_types::{FQSymbol, FQTypeName, TypeName};

fn ctor_span() -> Span {
    Span::new(1, 5)
}

fn option_type() -> Type {
    Type::ADT(
        FQTypeName::new(ModuleFullPath::from("main"), TypeName::from("Option")),
        vec![],
    )
}

fn none_target() -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from("main"),
        symbol: Symbol::from("None"),
    }
}

/// `None` as a value (`literals`), or as a call with no arguments (`apply`),
/// over `main/Option` with `None` at `none_tag` and `Some` at `some_tag`.
fn build_none(none_tag: usize, some_tag: usize, as_call: bool) -> i64 {
    let var = Expr::Var {
        scope: cranelisp_types::ReferenceScope::Enclosing,
        name: Symbol::from("None"),
        span: ctor_span(),
        resolved_call: None,
        inferred_type: Some(Box::new(option_type())),
    };
    let expr = if as_call {
        Expr::Apply {
            callee: Box::new(var),
            args: vec![],
            span: Span::new(0, 6),
            resolved_call: None,
            inferred_type: Some(Box::new(option_type())),
        }
    } else {
        var
    };
    let mut check = empty_check();
    check.resolved_targets.insert(ctor_span(), none_target());
    let tables = sum_type_tables(&[("None", none_tag, 0), ("Some", some_tag, 1)]);
    test_compile_and_run(&expr, &check, &tables).expect("None compiles and runs")
}

/// The tag stored in the block `word`, which is then freed.
fn take_stored_tag(word: i64) -> i64 {
    // SAFETY: the caller passes a block the test holds alone.
    let tag = unsafe { *((word as *const u8).add(HeapAdt::TAG_OFFSET as usize) as *const i64) };
    cranelisp_intrinsics::alloc::heap_dealloc(word);
    tag
}

// spec: design/backend/sum-representation.md §4 — a field-less constructor of
// a `Blocks` type is a block with no fields whose stored tag is the
// constructor's, in value position and as a call.
#[test]
fn blocks_fieldless_constructor_is_a_block_storing_its_tag() {
    for as_call in [false, true] {
        let word = build_none(1024, 0, as_call);
        assert!(
            (word as u64) >= 1024,
            "a Blocks value is a block (as_call {as_call}), got {word}"
        );
        assert_eq!(take_stored_tag(word), 1024, "as_call {as_call}");
    }
}

// spec: design/backend/sum-representation.md §4 (NEGATIVE) — a field-less
// constructor of a `TagOrBlock` type stays its tag and allocates nothing.
#[test]
fn tag_or_block_fieldless_constructor_is_its_tag_neg() {
    for as_call in [false, true] {
        let allocs = cranelisp_intrinsics::alloc_count();
        assert_eq!(build_none(0, 1, as_call), 0, "as_call {as_call}");
        assert_eq!(
            cranelisp_intrinsics::alloc_count(),
            allocs,
            "a tag allocates nothing (as_call {as_call})"
        );
    }
}
