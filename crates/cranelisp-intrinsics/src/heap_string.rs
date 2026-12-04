//! Heap string layout and runtime helpers.
//!
//! `HeapString` layout is owned by this crate. The backend treats strings as
//! opaque heap pointers — all heap-layout knowledge lives here. This module
//! holds the **backend-emitted-call target** `runtime/alloc_string`, the
//! Rust-path reader `read_string_as_str`, and the private `HeapString` layout
//! type. The user-callable string operations (`str-concat`, `str-len`,
//! `substring`, …) physically live in `cranelisp-primitives::string`.
//!
//! Layout: `[alloc_size(0) | rc(8) | len(16) | bytes(24)...]`
//! All offsets are from the base pointer (positive-only, base-pointer convention).
//!
//! ## Module name rationale
//!
//! The module is named `heap_string` (not `string`) so that
//! `cargo-public-api` baselines distinguish the backend-emitted-call domain
//! here from the user-callable surface in `cranelisp-primitives::string`.

use std::mem::{self, offset_of};

use cranelisp_types::HeapHeader;

use crate::alloc;
use crate::handle::{Borrowed, Owned};

/// Heap string: `[header | len | bytes...]`.
/// Read and written only in this module; every other reader, in this crate or
/// outside it, goes through its functions, never its offsets.
#[repr(C)]
pub(crate) struct HeapString {
    pub(crate) header: HeapHeader,
    /// Number of bytes (not characters) in the string.
    pub(crate) len: i64,
    // Bytes follow immediately at offset 24. Not a struct field because the
    // length is dynamic. Access via: base_ptr.byte_add(DATA_OFFSET)
}

impl HeapString {
    /// Offset of the `len` field from the base pointer. `heap_string` is its
    /// one reader.
    pub(crate) const LEN_OFFSET: i32 = offset_of!(Self, len) as i32; // 16
    /// Offset of the byte payload from the base pointer. `heap_string` is its
    /// one reader.
    pub(crate) const DATA_OFFSET: usize = mem::size_of::<Self>(); // 24

    /// Total payload size after the header: len field + byte data.
    pub(crate) const fn payload_size(byte_len: usize) -> usize {
        mem::size_of::<i64>() + byte_len
    }
}

const _: () = assert!(HeapString::LEN_OFFSET == 16);
const _: () = assert!(HeapString::DATA_OFFSET == 24);

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

/// Allocate a heap string from a byte slice. Returns the base pointer.
///
/// Layout: `[alloc_size | rc=1 | len | bytes...]`
pub fn alloc_string(bytes: &[u8]) -> *mut u8 {
    let payload_size = HeapString::payload_size(bytes.len());
    let base = alloc::alloc_with_rc(payload_size);

    // SAFETY: `base` is valid and has space for HeapHeader + payload_size bytes.
    unsafe {
        // len at offset 16
        *(base.add(HeapString::LEN_OFFSET as usize) as *mut i64) = bytes.len() as i64;
        // bytes at offset 24
        if !bytes.is_empty() {
            std::ptr::copy_nonoverlapping(
                bytes.as_ptr(),
                base.add(HeapString::DATA_OFFSET),
                bytes.len(),
            );
        }
    }

    base
}

/// Allocate a heap string from a byte slice as the one owned reference to it.
pub(crate) fn alloc_owned_string(bytes: &[u8]) -> Owned {
    // SAFETY: `alloc_string` returns a fresh allocation with rc 1, whose one
    // reference this handle adopts.
    unsafe { Owned::from_abi(alloc_string(bytes) as i64) }
}

// ---------------------------------------------------------------------------
// Extern C interface (called from JIT code)
// ---------------------------------------------------------------------------

/// Allocate a new string by copying `len` bytes from `bytes`. Returns the
/// fresh HeapString (rc=1), owned by the caller.
#[unsafe(export_name = "runtime/alloc_string")]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn heap_alloc_string(bytes: *const u8, len: usize) -> Owned {
    let bytes = if bytes.is_null() || len == 0 {
        &[]
    } else {
        // SAFETY: the caller guarantees `bytes` points to `len` readable bytes.
        unsafe { std::slice::from_raw_parts(bytes, len) }
    };
    alloc_owned_string(bytes)
}

// ---------------------------------------------------------------------------
// Public Rust API
// ---------------------------------------------------------------------------

/// Read a String's text. The bytes live as long as the borrow that reached
/// the string.
///
/// # Safety
///
/// `s` must borrow a live HeapString, whose bytes are valid UTF-8.
pub unsafe fn read_string_as_str<'a>(s: Borrowed<'a>) -> &'a str {
    let base = s.raw_for_read() as *const u8;
    // SAFETY: the caller asserts `s` borrows a live HeapString; its length
    // field and its `len` bytes lie within the allocation the borrow keeps
    // alive for `'a`.
    unsafe {
        let len = *(base.add(HeapString::LEN_OFFSET as usize) as *const i64) as usize;
        if len == 0 {
            return "";
        }
        let bytes = std::slice::from_raw_parts(base.add(HeapString::DATA_OFFSET), len);
        // SAFETY: every HeapString is built from valid UTF-8.
        std::str::from_utf8_unchecked(bytes)
    }
}

#[cfg(test)]
mod tests;
