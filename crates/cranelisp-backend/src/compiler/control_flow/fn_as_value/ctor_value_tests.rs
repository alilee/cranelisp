//! S97 — a data constructor used as a first-class fn-value must INLINE-construct
//! in its generated wrapper body, never call a (possibly missing) function.
//!
//! Pins the seam of the constructor-as-fn-value SIGSEGV
//! (`tests/regression.rs::constructor_as_fn_value_applied_indirectly_does_not_segfault`,
//! spec §5.2.7 "data constructors are functions"). A PRIMITIVE constructor
//! (`Some` / `None`) has no callable JIT body — its GOT slot is not a
//! constructor function — so the old fn-as-value wrapper's GOT-indirect call
//! jumped to a non-function and crashed. `emit_adt_construct_into` is the
//! builder-parameterized construction the wrapper now emits instead: `alloc` +
//! tag store + field stores for an N-field constructor, and for a field-less
//! one what its type's case says: a bare tag `iconst` (NO allocation, NO call)
//! or a block with no fields.

use super::{Construct, emit_adt_construct_into};
use crate::jit::Jit;
use cranelift::prelude::*;
use cranelift_module::Module;
use cranelisp_types::Span;
use cranelisp_types::SumRepr;

/// Build a throwaway function whose body is `emit_adt_construct_into(tag, params)`
/// over `n_fields` i64 params, a field-less constructor of a type held as
/// `repr` when there are none, and return its CLIF text.
fn clif_of_construct(tag: usize, n_fields: usize, repr: SumRepr) -> String {
    let mut jit = Jit::new_with_symbols(&[]).expect("JIT construction");
    let ids = jit.declare_intrinsics().expect("intrinsics declare");
    let alloc_id = Some(ids.alloc);

    let module = jit.jit_module();
    let mut ctx = module.make_context();
    let mut fctx = FunctionBuilderContext::new();
    for _ in 0..n_fields {
        ctx.func.signature.params.push(AbiParam::new(types::I64));
    }
    ctx.func.signature.returns.push(AbiParam::new(types::I64));

    let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let params: Vec<Value> = builder.block_params(entry).to_vec();

    let construct = Construct::of(&params, || Ok::<_, ()>(repr)).expect("the case");
    let result = emit_adt_construct_into(
        &mut builder,
        module,
        alloc_id,
        tag,
        construct,
        Span::SYNTHETIC,
    )
    .expect("emit_adt_construct_into");
    builder.ins().return_(&[result]);
    builder.seal_all_blocks();
    builder.finalize();

    format!("{}", ctx.func.display())
}

// spec: spec/05-definitions.md §5.2.7 — an N-field constructor as a value
// inline-constructs (alloc + tag + field stores), so the wrapper never depends
// on a callable constructor function (which a primitive constructor lacks).
#[test]
fn one_field_constructor_wrapper_inline_constructs_with_alloc_and_stores() {
    let clif = clif_of_construct(1, 1, SumRepr::TagOrBlock); // tag=1 (e.g. Option's Some), 1 field

    assert!(
        clif.contains("call ") && clif.contains("store"),
        "an N-field constructor-as-value wrapper MUST inline-construct (an alloc \
         `call` + field `store`s), not dispatch through a GOT-indirect call to a \
         missing constructor function (the S97 SIGSEGV seam). CLIF:\n{clif}"
    );
    // The crash path was a `call_indirect` through a non-function GOT slot — the
    // inline-construct path must NOT emit one.
    assert!(
        !clif.contains("call_indirect"),
        "the inline construct must not emit a GOT-indirect call (the crash path). \
         CLIF:\n{clif}"
    );
}

// spec: spec/05-definitions.md §5.2.7 — a field-less constructor of a type
// that holds it as a tag folds to a bare tag (no allocation, no call).
#[test]
fn nullary_constructor_wrapper_is_a_bare_tag_no_alloc() {
    let clif = clif_of_construct(0, 0, SumRepr::TagOrBlock); // tag=0, nullary

    assert!(
        clif.contains("iconst.i64 0"),
        "a nullary constructor-as-value must fold to a bare tag iconst. CLIF:\n{clif}"
    );
    assert!(
        !clif.contains("call"),
        "a nullary constructor-as-value must NOT allocate or call. CLIF:\n{clif}"
    );
}

// spec: design/backend/sum-representation.md §4 — a field-less constructor of a
// `Blocks` type is a block with no fields: an allocation and the tag's store.
#[test]
fn blocks_fieldless_constructor_wrapper_allocates_a_block() {
    let clif = clif_of_construct(1024, 0, SumRepr::Blocks);
    assert!(
        clif.contains("call ") && clif.contains("iconst.i64 1024") && clif.contains("store"),
        "a Blocks field-less constructor allocates and stores its tag. CLIF:\n{clif}"
    );
}

// spec: design/backend/sum-representation.md §4 (NEGATIVE) — an empty field
// list is a field-less constructor and is built as its case says: a `Tags`
// type's is its tag, never an allocated block. A non-empty list never reads
// the case.
#[test]
fn an_empty_field_list_is_built_by_its_case_neg() {
    let clif = clif_of_construct(5, 0, SumRepr::Tags);
    assert!(
        clif.contains("iconst.i64 5") && !clif.contains("call"),
        "a Tags field-less constructor is its tag, no allocation. CLIF:\n{clif}"
    );

    let field = [Value::from_u32(0)];
    let construct = Construct::of(&field, || -> Result<SumRepr, ()> {
        panic!("a constructor with fields has no case to read")
    })
    .expect("fields");
    assert!(matches!(construct.0, super::Stored::Fields(values) if values.len() == 1));
}
