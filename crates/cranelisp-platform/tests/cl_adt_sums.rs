//! Crate-integration tests for `CLAdt` sum types under the embedded
//! generated-schema model (FIXME 0286 / platform-interface.md §5.5).
//!
//! Name-based field access against synthetic heap fixtures; the schema is the
//! generated-artifact grammar installed once via `set_global_schema`; marker
//! types are author-defined and FQ-keyed. Sum-type fields are dot-qualified by
//! constructor name (`"Some.val"`, `"Cons.head"`). A field-less variant is its
//! tag, so only variants with fields are allocated.

use cranelisp_platform::{
    CLAdt, CLAdtBlock, CLAdtType, CLAdtView, CLInt, CLOwned, Schema, set_global_schema,
};
use std::sync::Once;

mod common;
use common::{alloc_full_heap_adt, release_last, wire_mock_host};

struct OptionInt;
impl CLAdtType for OptionInt {
    const TYPE_NAME: &'static str = "data/OptionInt";
}

struct ListInt;
impl CLAdtType for ListInt {
    const TYPE_NAME: &'static str = "data/ListInt";
}

static INSTALL: Once = Once::new();

fn install_schema() {
    wire_mock_host();
    INSTALL.call_once(|| {
        let artifact = "\
;; layout-hash: sums
(schema
  (data/OptionInt 2
    (None 0 ())
    (Some 1 ((val primitives/Int))))
  (data/ListInt 2
    (Nil 0 ())
    (Cons 1 ((head primitives/Int) (tail data/ListInt)))))";
        set_global_schema(Schema::parse(artifact).expect("artifact parses"));
    });
}

/// The block a word must be for a field read; a tag here is a fixture error.
fn block<T: CLAdtType>(adt: CLAdt<T>) -> CLAdtBlock<T> {
    match adt.view() {
        CLAdtView::Block(block) => block,
        CLAdtView::Tag(tag) => panic!("expected a block, found tag {tag}"),
    }
}

// spec: design/arch/platform-interface.md §5.6 — a field-less variant is its
// tag, not a block.
#[test]
fn option_none_is_a_tag() {
    install_schema();
    let opt: CLAdt<OptionInt> = CLAdt::from_raw(0);
    assert!(matches!(opt.view(), CLAdtView::Tag(0)));
    assert_eq!(opt.read_tag(), 0);
}

// spec: design/arch/platform-interface.md §5.5 — Some with dot-qualified field.
#[test]
fn option_some_dot_qualified() {
    install_schema();
    let base = alloc_full_heap_adt(1, &[7]);
    let opt: CLAdt<OptionInt> = CLAdt::from_raw(base);
    assert_eq!(opt.read_tag(), 1);
    assert_eq!(i64::from(block(opt).read_field::<CLInt>("Some.val")), 7);
    release_last::<OptionInt>(base);
}

// spec: design/arch/platform-interface.md §5.5.2, §5.6 — recursive walk over a
// self-referential ADT: the `tail` field is typed `data/ListInt`, looked up in
// the same schema map, and the walk ends at `Nil`'s tag.
#[test]
fn list_recursive_walk() {
    install_schema();
    let nil: i64 = 0;
    let cons3 = alloc_full_heap_adt(1, &[3, nil]);
    let cons2 = alloc_full_heap_adt(1, &[2, cons3]);
    let cons1 = alloc_full_heap_adt(1, &[1, cons2]);

    let mut node: CLAdt<ListInt> = CLAdt::from_raw(cons1);
    let mut sum: i64 = 0;
    let mut owned_tails: Vec<CLOwned<CLAdt<ListInt>>> = Vec::new();

    while let CLAdtView::Block(cons) = node.view() {
        sum += i64::from(cons.read_field::<CLInt>("Cons.head"));
        let tail: CLOwned<CLAdt<ListInt>> = cons.own_field("Cons.tail");
        node = *tail;
        owned_tails.push(tail);
    }

    assert_eq!(node.read_tag(), 0, "the walk ends at Nil");
    assert_eq!(sum, 6);
    drop(owned_tails);

    release_last::<ListInt>(cons1);
    release_last::<ListInt>(cons2);
    release_last::<ListInt>(cons3);
}
