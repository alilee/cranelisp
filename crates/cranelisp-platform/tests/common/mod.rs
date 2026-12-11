//! Private heap-ADT fixtures shared by the crate's integration-test binaries.
//!
//! The allocation exactly models the host contract:
//! `[total_size@0][rc@8][tag@16(u32)][pad@20][field_i@24+8i]`.
//! The header comes from [`cranelisp_types::HeapHeader`]; the payload shape
//! follows [`cranelisp_platform::HostCallbacks::alloc_with_tag`]'s five-step
//! contract. These helpers return and accept the allocation base, as `CLAdt`
//! does, and intentionally expose no production API.
//!
//! A test gives a block up as a platform does, by dropping its last reference
//! through the wrapper ([`release_last`]); the mock host's `release` frees it.

use cranelisp_platform::{
    CLAdt, CLAdtType, CLHeap, HEAP_HEADER_SIZE, HostCallbacks, HostContext, null_alloc_with_tag,
};
use cranelisp_types::HeapHeader;

pub(crate) fn alloc_full_heap_adt(tag: u32, fields: &[i64]) -> i64 {
    let payload_size = 8 + fields.len() * 8;
    let total_size = HeapHeader::SIZE + payload_size;
    unsafe {
        let layout = std::alloc::Layout::from_size_align_unchecked(total_size, 8);
        let alloc_base = std::alloc::alloc_zeroed(layout);
        *(alloc_base as *mut i64) = total_size as i64;
        *((alloc_base as *mut i64).add(1)) = 1;
        let payload = alloc_base.add(HEAP_HEADER_SIZE as usize);
        *(payload as *mut u32) = tag;
        *(payload.add(4) as *mut u32) = 0;
        for (i, value) in fields.iter().enumerate() {
            *(payload.add(8 + i * 8) as *mut i64) = *value;
        }
        alloc_base as i64
    }
}

fn dealloc_heap_adt(base: i64) {
    unsafe {
        let total_size = *(base as *const i64) as usize;
        let layout = std::alloc::Layout::from_size_align_unchecked(total_size, 8);
        std::alloc::dealloc(base as *mut u8, layout);
    }
}

#[allow(dead_code)] // Shared module is compiled once per integration-test binary.
pub(crate) fn read_rc(base: i64) -> i64 {
    unsafe { *((base + 8) as *const i64) }
}

extern "C" fn unused_alloc(_size: i64) -> i64 {
    unreachable!("these tests build no string or IO node")
}

extern "C" fn unused_free(_base: i64) {
    unreachable!("these tests release no string")
}

// The mock blocks hold no counted words, so releasing one is its own free.
extern "C" fn mock_release(base: i64, _type_key: *const u8, _type_key_len: usize) {
    dealloc_heap_adt(base);
}

/// Install the mock host whose `release` frees the block it is handed.
pub(crate) fn wire_mock_host() {
    static HOST: HostContext = HostContext::new();
    let callbacks = HostCallbacks {
        alloc: unused_alloc,
        alloc_with_tag: null_alloc_with_tag,
        free: unused_free,
        release: mock_release,
    };
    // SAFETY: `&callbacks` is a valid HostCallbacks for the duration of init.
    unsafe { HOST.init(&callbacks) };
}

/// Drop the last reference to a block through its wrapper.
pub(crate) fn release_last<T: CLAdtType>(base: i64) {
    drop(CLAdt::<T>::from_raw(base).into_owned_consuming());
}
