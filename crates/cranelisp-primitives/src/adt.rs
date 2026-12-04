//! The one constructor for heap ADT nodes primitives builds, and the reads of
//! their tag and fields.
//!
//! Every node — the Sexp and SList nodes of marshalling and the `Some` of
//! `Option Int` — is laid out by intrinsics' [`HeapAdt`]; this crate defines no
//! ADT offset, stride or payload size of its own (design §2.4).

use cranelisp_intrinsics::alloc::{HeapAdt, alloc_with_rc};
use cranelisp_intrinsics::handle::{Borrowed, Owned};

use crate::abi_facts::adopt_produced_value;

/// One field of a node: a scalar word, or an owned reference moved into the
/// node, which then holds that reference.
pub(crate) enum AdtField {
    Scalar(i64),
    Owned(Owned),
}

/// Build a fresh RC=1 node with constructor `tag` and `N` fields.
///
/// Nullary constructors are bare tag words and never reach this function.
pub(crate) fn adt_node<const N: usize>(tag: i64, fields: [AdtField; N]) -> Owned {
    const { assert!(N > 0, "a nullary constructor is a bare tag, not a node") };
    let base = alloc_with_rc(HeapAdt::payload_size(N));
    // SAFETY: `base` is a fresh allocation whose payload holds the tag word
    // and `N` field words at `HeapAdt`'s offsets.
    unsafe {
        write_word(base, HeapAdt::TAG_OFFSET, tag);
        for (i, field) in fields.into_iter().enumerate() {
            let word = match field {
                AdtField::Scalar(value) => value,
                AdtField::Owned(owner) => owner.into_raw(),
            };
            write_word(base, HeapAdt::field_offset(i), word);
        }
    }
    // SAFETY: the tag and every field are initialized and `base` is a fresh
    // RC=1 node.
    unsafe { adopt_produced_value(base as i64) }
}

/// The constructor tag of a heap node.
///
/// # Safety
///
/// `node` must be a live heap ADT node, not a nullary tag.
pub(crate) unsafe fn tag_of(node: Borrowed<'_>) -> i64 {
    // SAFETY: the caller guarantees a live node, whose tag word is in bounds.
    unsafe { read_word(node.raw_for_read(), HeapAdt::TAG_OFFSET) }
}

/// Scalar field `i` of a heap node.
///
/// # Safety
///
/// `node` must be a live heap ADT node whose constructor has a scalar field
/// `i`.
pub(crate) unsafe fn scalar_field(node: Borrowed<'_>, i: usize) -> i64 {
    // SAFETY: the caller guarantees field `i` exists in this live node.
    unsafe { read_word(node.raw_for_read(), HeapAdt::field_offset(i)) }
}

/// A view of reference-bearing field `i`, tied to the parent's borrow.
///
/// # Safety
///
/// `node` must be a live heap ADT node whose constructor's field `i` holds a
/// retained reference or nullary tag.
pub(crate) unsafe fn child_field<'a>(node: Borrowed<'a>, i: usize) -> Borrowed<'a> {
    // SAFETY: upheld by the caller as above.
    unsafe { node.field(HeapAdt::field_offset(i) as usize) }
}

unsafe fn read_word(base: i64, offset: i32) -> i64 {
    // SAFETY: the callers' contracts put `offset` inside the live node.
    unsafe { *((base as *const u8).add(offset as usize) as *const i64) }
}

unsafe fn write_word(base: *mut u8, offset: i32, value: i64) {
    // SAFETY: the caller's allocation covers `offset`.
    unsafe { *(base.add(offset as usize) as *mut i64) = value }
}

#[cfg(test)]
mod tests;
