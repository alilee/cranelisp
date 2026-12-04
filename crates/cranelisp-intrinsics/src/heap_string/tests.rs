use super::*;
use crate::alloc::{alloc_count, dealloc_count};

/// Read a String through the public reader, by its word.
///
/// # Safety
/// `s` must be a live HeapString.
unsafe fn read_str(s: *const u8) -> String {
    let word = s as i64;
    // SAFETY: the caller keeps the String live for this read.
    unsafe { read_string_as_str(Borrowed::from_abi(&word)) }.to_string()
}

// spec: 12-runtime §12.1.2 — empty string heap allocation
#[test]
fn test_alloc_string_empty() {
    let allocs_before = alloc_count();
    let deallocs_before = dealloc_count();
    let base = alloc_string(b"");
    unsafe {
        let len = *(base.add(HeapString::LEN_OFFSET as usize) as *const i64);
        assert_eq!(len, 0);
        alloc::dealloc(base);
    }
    assert!(alloc_count() - allocs_before >= 1);
    assert!(dealloc_count() - deallocs_before >= 1);
}

// spec: 12-runtime §12.1.2 — string heap layout [length | bytes]
#[test]
fn test_alloc_string_hello() {
    let allocs_before = alloc_count();
    let deallocs_before = dealloc_count();
    let base = alloc_string(b"hello");
    unsafe {
        let len = *(base.add(HeapString::LEN_OFFSET as usize) as *const i64);
        assert_eq!(len, 5);
        let s = read_str(base);
        assert_eq!(s, "hello");
        alloc::dealloc(base);
    }
    assert!(alloc_count() - allocs_before >= 1);
    assert!(dealloc_count() - deallocs_before >= 1);
}

// spec: 12-runtime §12.1.2 — extern string allocation from raw pointer
#[test]
fn test_alloc_string_extern() {
    let allocs_before = alloc_count();
    let deallocs_before = dealloc_count();
    let data = b"extern test";
    let s = heap_alloc_string(data.as_ptr(), data.len()).into_raw();
    assert_ne!(s, 0);
    unsafe {
        assert_eq!(read_str(s as *const u8), "extern test");
        alloc::dealloc(s as *mut u8);
    }
    assert!(alloc_count() - allocs_before >= 1);
    assert!(dealloc_count() - deallocs_before >= 1);
}

// spec: 12-runtime §12.1.2 — null pointer string allocation produces empty string
#[test]
fn test_alloc_string_null_ptr() {
    let s = heap_alloc_string(std::ptr::null(), 0).into_raw();
    // spec §12.1.2: (null, 0) must produce a valid empty heap string, not crash.
    assert_ne!(s, 0);
    unsafe {
        // Read the i64 length field at LEN_OFFSET. The parenthesisation matters:
        // cast the (base + offset) address to `*const i64` THEN deref. Without the
        // inner parens the leading `*` would bind to `s as *const u8` (a one-byte
        // read) and the trailing `as *const i64` would reinterpret that byte as a
        // pointer — a null-deref. See sibling tests for the same idiom.
        let len = *(s as *const u8)
            .add(HeapString::LEN_OFFSET as usize)
            .cast::<i64>();
        assert_eq!(len, 0);
        alloc::dealloc(s as *mut u8);
    }
}

// spec: 12-runtime §12.1.2 — string stores UTF-8 bytes (multi-byte characters)
#[test]
fn test_unicode_string() {
    let s = alloc_string("héllo 世界".as_bytes()) as i64;
    unsafe {
        assert_eq!(read_str(s as *const u8), "héllo 世界");
        alloc::dealloc(s as *mut u8);
    }
}

// spec: 12-runtime §12.1.2 — the reader returns the String's text, bounded by
// the borrow that reached it.
#[test]
fn read_string_as_str_reads_the_text_of_the_borrowed_string() {
    let owner = alloc_owned_string(b"test read");
    // SAFETY: `owner` keeps the String live while the text is read.
    let text = unsafe { read_string_as_str(owner.as_borrowed()) };
    assert_eq!(text, "test read");
    let empty = alloc_owned_string(b"");
    // SAFETY: as above.
    assert_eq!(unsafe { read_string_as_str(empty.as_borrowed()) }, "");
    crate::rc::consume_shallow(owner);
    crate::rc::consume_shallow(empty);
}
