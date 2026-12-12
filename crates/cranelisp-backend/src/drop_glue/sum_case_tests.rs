//! Glue guards a word by its type's case
//! (`design/backend/sum-representation.md` §6).
//!
//! A guard skips a small word, so its absence is observed by handing the glue
//! one: without a guard the decrement faults below address 1,040, which a
//! child process reports as a signal.

use dashmap::DashMap;

use cranelisp_types::{ConcreteType, FQTypeName, ModuleFullPath, Span, SymbolTable, TypeName};

use super::{DropGlueRegistry, GlueShape};
use crate::test_child;
use crate::test_support::install_adt_fixture;

/// A word no block's base can be.
const SMALL_WORD: i64 = 8;

/// `user/Wide`: `Held` (tag 0, one `Int` field) and the field-less `Far` at
/// `far_tag`. `Far` at 1,024 makes the type `Blocks`; at 1,023, `TagOrBlock`.
fn wide_tables(far_tag: usize) -> DashMap<ModuleFullPath, SymbolTable> {
    let module = ModuleFullPath::from("user");
    let mut table = SymbolTable::new(module.clone());
    install_adt_fixture(
        &mut table,
        &module,
        "Wide",
        &[],
        vec![
            ("Held", 0, vec![cranelisp_types::Type::Int], vec![]),
            ("Far", far_tag, vec![], vec![]),
        ],
    );
    let tables = DashMap::new();
    tables.insert(module, table);
    tables
}

fn wide() -> ConcreteType {
    ConcreteType::ADT(
        FQTypeName::new(ModuleFullPath::from("user"), TypeName::from("Wide")),
        vec![],
    )
}

fn io_int() -> ConcreteType {
    ConcreteType::ADT(
        FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("IO")),
        vec![ConcreteType::Int],
    )
}

/// The outer guard bound of `ty`'s ADT shape.
fn adt_bound(tables: &DashMap<ModuleFullPath, SymbolTable>, ty: &ConcreteType) -> Option<u64> {
    let registry = DropGlueRegistry::new(
        ModuleFullPath::from("user"),
        cranelift_module::FuncId::from_u32(0),
    );
    match registry.shape(tables, ty, Span::SYNTHETIC) {
        Ok(GlueShape::Adt { tag_bound, .. }) => tag_bound,
        other => panic!("an ADT shape, got {other:?}"),
    }
}

// spec: design/backend/sum-representation.md §6 — the outer guard's bound is
// the case's: none for `Blocks`, the bound for `TagOrBlock`.
#[test]
fn the_outer_guard_bound_is_the_cases() {
    assert_eq!(adt_bound(&wide_tables(1024), &wide()), None, "Blocks");
    assert_eq!(
        adt_bound(&wide_tables(1023), &wide()),
        cranelisp_types::SumRepr::TagOrBlock.tag_bound(),
        "TagOrBlock"
    );
}

/// The finalized glue for `ty`, and the JIT owning it.
fn jit_glue(
    tables: &DashMap<ModuleFullPath, SymbolTable>,
    ty: &ConcreteType,
) -> (crate::jit::Jit, usize) {
    let mut jit = crate::jit::Jit::new_with_symbols(&[]).expect("JIT construction");
    let address = {
        let module = jit.jit_module();
        let ids = crate::jit::declare_intrinsics_generic(module).expect("declare intrinsics");
        let mut registry = DropGlueRegistry::new(
            ModuleFullPath::from("user"),
            ids.dealloc.expect("runtime/dealloc declared"),
        );
        registry
            .request_if_owning(module, tables, ty.clone(), Span::SYNTHETIC)
            .expect("glue request")
            .expect("the type owns heap");
        let glue_ids = registry.finish().expect("every entry reached Defined");
        use crate::CodeFinalizer;
        module.finalize_for_code_read().expect("finalize");
        crate::project_drop_glues(&*module, glue_ids)
            .get(ty)
            .expect("the requested key is projected")
            .jit_address
            .expect("a JIT-finalized glue body has an address")
    };
    (jit, address)
}

/// Call glue (`(i64) -> ()`) on `value`.
///
/// SAFETY: `address` is a finalized glue body owned by a live `Jit`.
unsafe fn call_glue(address: usize, value: i64) {
    let f: extern "C" fn(i64) = unsafe { std::mem::transmute(address) };
    f(value)
}

// spec: design/backend/sum-representation.md §6 — `Blocks` glue frees a
// field-less block: its stored tag matches no constructor with fields, so the
// walk reads no field, and the block is deallocated.
#[test]
fn blocks_glue_frees_a_fieldless_block() {
    let tables = wide_tables(1024);
    let (_jit, glue) = jit_glue(&tables, &wide());
    let block = cranelisp_intrinsics::alloc::cranelisp_alloc_with_tag(1024, 0, std::ptr::null());
    let deallocs = cranelisp_intrinsics::dealloc_count();
    // SAFETY: `_jit` owns the glue for the whole body; `block` is a live
    // `Wide` block of count 1.
    unsafe { call_glue(glue, block) };
    assert_eq!(cranelisp_intrinsics::dealloc_count() - deallocs, 1);
}

/// How the child `name` ended after handing its glue a small word.
fn small_word_ending(name: &str, far_tag: Option<usize>) -> Option<i32> {
    let path = test_child::child_path(module_path!(), name);
    let env = far_tag
        .map(|tag| vec![("FAR_TAG", tag.to_string())])
        .unwrap_or_default();
    let env: Vec<(&str, String)> = env.into_iter().collect();
    test_child::run(&path, &env).code
}

#[test]
fn child_wide_glue_meets_a_small_word() {
    if !test_child::selected("child_wide_glue_meets_a_small_word") {
        return;
    }
    let tables = wide_tables(test_child::arg("FAR_TAG"));
    let (_jit, glue) = jit_glue(&tables, &wide());
    // SAFETY: the glue is live; the word is the fault under observation.
    unsafe { call_glue(glue, SMALL_WORD) };
}

#[test]
fn child_io_glue_meets_a_small_word() {
    if !test_child::selected("child_io_glue_meets_a_small_word") {
        return;
    }
    let (_jit, glue) = jit_glue(&DashMap::new(), &io_int());
    // SAFETY: the glue is live; the word is the fault under observation.
    unsafe { call_glue(glue, SMALL_WORD) };
}

// spec: design/backend/sum-representation.md §6 — `Blocks` glue has no guard:
// a small word reaches the decrement and faults. Control: `TagOrBlock` glue
// keeps the guard and returns.
#[test]
fn blocks_glue_has_no_guard_and_tag_or_block_glue_keeps_it() {
    assert_eq!(
        small_word_ending("child_wide_glue_meets_a_small_word", Some(1023)),
        Some(0),
        "TagOrBlock glue skips a tag"
    );
    assert_eq!(
        small_word_ending("child_wide_glue_meets_a_small_word", Some(1024)),
        None,
        "Blocks glue decrements any word it is given, so a small one faults"
    );
}

// spec: design/backend/sum-representation.md §6 — `IO` glue has no guard: a
// small word reaches the decrement and faults.
#[test]
fn io_glue_has_no_guard() {
    assert_eq!(
        small_word_ending("child_io_glue_meets_a_small_word", None),
        None
    );
}
