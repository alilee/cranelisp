use cranelisp_intrinsics::alloc::{HeapAdt, alloc_count, dealloc_count};
use cranelisp_intrinsics::heap_string::{alloc_string, read_string_as_str};
use cranelisp_intrinsics::rc;
use cranelisp_types::HeapHeader;

use super::*;
use crate::abi_facts::{test_borrowed, test_owned};

/// Word `offset` of a live heap allocation.
///
/// # Safety
///
/// `raw` must be a live allocation whose extent covers `offset`.
unsafe fn word_at(raw: i64, offset: i32) -> i64 {
    unsafe { *((raw as *const u8).add(offset as usize) as *const i64) }
}

// spec: design/primitives/primitives.md §2.4 — the node constructor allocates
// at `HeapAdt::payload_size` for its field count and writes the tag and each
// field at `HeapAdt`'s offsets, as one fresh RC=1 node.
#[test]
fn node_reads_back_at_heap_adt_offsets_for_each_field_count() {
    let one = adt_node(5, [AdtField::Scalar(-7)]);
    let two = adt_node(9, [AdtField::Scalar(11), AdtField::Scalar(i64::MIN)]);
    for (node, tag, fields) in [(&one, 5, &[-7][..]), (&two, 9, &[11, i64::MIN][..])] {
        let raw = node.raw_for_read();
        // SAFETY: each node is live and owned until the releases below.
        unsafe {
            assert_eq!(
                word_at(raw, HeapHeader::ALLOC_SIZE_OFFSET) as usize,
                HeapHeader::SIZE + HeapAdt::payload_size(fields.len())
            );
            assert_eq!(word_at(raw, HeapHeader::RC_OFFSET), 1);
            assert_eq!(word_at(raw, HeapAdt::TAG_OFFSET), tag);
            for (i, &field) in fields.iter().enumerate() {
                assert_eq!(word_at(raw, HeapAdt::field_offset(i)), field);
            }
            let borrowed = node.as_borrowed();
            assert_eq!(tag_of(borrowed), tag);
            for (i, &field) in fields.iter().enumerate() {
                assert_eq!(scalar_field(borrowed, i), field);
            }
        }
    }
    rc::consume_shallow(one);
    rc::consume_shallow(two);
}

// spec: design/primitives/primitives.md §2.4 — an owned field moves into the
// node: the node holds the field's one reference and takes no increment, so
// releasing the node through its drop glue frees both allocations.
#[test]
fn owned_field_moves_its_reference_into_the_node() {
    let a0 = alloc_count();
    let d0 = dealloc_count();
    let text = test_owned(alloc_string(b"field") as i64);
    let text_raw = text.raw_for_read();
    let node = adt_node(cranelisp_types::TAG_SEXP_STR, [AdtField::Owned(text)]);
    // SAFETY: `node` is live and owned here; its field 0 is the moved String.
    unsafe {
        assert_eq!(
            word_at(text_raw, HeapHeader::RC_OFFSET),
            1,
            "moved, not counted"
        );
        let child = child_field(node.as_borrowed(), 0);
        assert_eq!(child.raw_for_read(), text_raw);
        assert_eq!(read_string_as_str(child), "field");
    }
    cranelisp_intrinsics::drop::consume_sexp(node);
    assert_eq!(alloc_count() - a0, 2);
    assert_eq!(
        dealloc_count() - d0,
        2,
        "a counted field would leak its String"
    );
}

// spec: design/primitives/primitives.md §2.4 — a borrowed view of a live node
// reads the tag at the same `HeapAdt` offset as its owner.
#[test]
fn borrowed_view_reads_the_same_tag() {
    let node = adt_node(1, [AdtField::Scalar(42)]);
    let raw = node.raw_for_read();
    // SAFETY: `raw` stays live and owned by `node` across the read.
    let tag = unsafe { tag_of(test_borrowed(&raw)) };
    assert_eq!(tag, 1);
    rc::consume_shallow(node);
}

// spec: design/primitives/primitives.md §2.7 — under a case that holds a
// field-less constructor as a tag, the producer returns the tag and
// allocates nothing.
#[test]
fn fieldless_value_under_a_tag_case_is_the_tag() {
    use cranelisp_types::{OPTION_REPR, SLIST_REPR, SumWord, TAG_NONE, TAG_SNIL};
    let a0 = alloc_count();
    for (repr, tag) in [(SLIST_REPR, TAG_SNIL), (OPTION_REPR, TAG_NONE)] {
        // SAFETY: `tag` is the field-less constructor of the type `repr` is
        // derived for.
        let value = unsafe { fieldless_value(repr, tag) };
        assert_eq!(value.as_borrowed().classify(repr), SumWord::Tag(tag as u64));
        // The tag arm of a release that asked the case: a tag holds no
        // reference.
        let _ = value.into_raw();
    }
    assert_eq!(alloc_count() - a0, 0, "a tag allocates nothing");
}

// spec: design/primitives/primitives.md §2.7 and `arch`'s condition 3 — under
// `SumRepr::Blocks` the producer builds a fresh RC=1 block with no fields,
// whose stored tag is the constructor's.
#[test]
fn fieldless_value_under_blocks_is_a_block_storing_the_tag() {
    use cranelisp_types::{SumRepr, SumWord, TAG_SNIL};
    let a0 = alloc_count();
    let d0 = dealloc_count();
    // SAFETY: `TAG_SNIL` is a field-less constructor's tag; `Blocks` holds it
    // as a block.
    let value = unsafe { fieldless_value(SumRepr::Blocks, TAG_SNIL) };
    assert_eq!(
        value.as_borrowed().classify(SumRepr::Blocks),
        SumWord::Block
    );
    let raw = value.raw_for_read();
    // SAFETY: `value` owns this live block until the release below.
    unsafe {
        assert_eq!(
            word_at(raw, HeapHeader::ALLOC_SIZE_OFFSET) as usize,
            HeapHeader::SIZE + HeapAdt::payload_size(0)
        );
        assert_eq!(word_at(raw, HeapHeader::RC_OFFSET), 1);
        assert_eq!(tag_of(value.as_borrowed()), TAG_SNIL);
    }
    rc::consume_shallow(value);
    assert_eq!((alloc_count() - a0, dealloc_count() - d0), (1, 1));
}
