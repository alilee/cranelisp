//! Vec runtime primitives for JIT-compiled Cranelisp code.
//!
//! A Vec value consists of two allocations:
//! - **Vec struct**: `[HeapHeader(16) | len(8) | cap(8) | data_ptr(8)]` = 40 bytes total
//!   Allocated via `alloc_with_rc` (has RC header).
//! - **Data buffer**: `cap * 8` bytes, plain allocation (no RC header).
//!
//! Layout offsets from base pointer:
//! - `+0`:  alloc_size (i64, from HeapHeader)
//! - `+8`:  rc (i64, from HeapHeader)
//! - `+16`: len (i64)
//! - `+24`: cap (i64)
//! - `+32`: data_ptr (i64, pointer to data buffer)
//!
//! All elements are i64 (uniform representation). Only indices `0..len` are live.
//!
//! ## Module name rationale
//!
//! The user-callable `vec-len` accessor physically lives in
//! `cranelisp-primitives::vec`; everything else here is backend-emitted-call
//! infrastructure: `runtime/vec_new`, the scalar and counted drop tails and
//! copy paths, and `vec-push-grow`.

use std::alloc::{self, Layout};

use crate::alloc as heap_alloc_mod;
use crate::handle::{Borrowed, Owned};

// ---------------------------------------------------------------------------
// Layout constants
// ---------------------------------------------------------------------------

/// Offset of `len` field from base pointer.
///
/// Blessed public-ABI contract (`design/intrinsics/heap-layout.md` §1): read by the backend's
/// Vec codegen and the binary's display and test runner.
pub const LEN_OFFSET: usize = 16;
/// Offset of `cap` field from base pointer.
///
/// Blessed public-ABI contract (`design/intrinsics/heap-layout.md` §1): read by the backend's
/// Vec codegen.
pub const CAP_OFFSET: usize = 24;
/// Offset of `data_ptr` field from base pointer.
///
/// Blessed public-ABI contract (`design/intrinsics/heap-layout.md` §1): read by the backend's
/// Vec codegen and the binary's display and test runner.
pub const DATA_PTR_OFFSET: usize = 32;
/// Payload bytes after the header of a Vec struct: `len`, `cap` and
/// `data_ptr`. The element buffer is a separate allocation. The backend reads
/// it to size the Vec structs it allocates.
pub const PAYLOAD_SIZE: usize = 24;

// Single-source guard: lock the blessed layout-ABI offsets (`design/intrinsics/heap-layout.md` §1).
// Future drift in these values fails the build.
const _: () = assert!(LEN_OFFSET == 16);
const _: () = assert!(CAP_OFFSET == 24);
const _: () = assert!(DATA_PTR_OFFSET == 32);
const _: () = assert!(PAYLOAD_SIZE == DATA_PTR_OFFSET + 8 - cranelisp_types::HeapHeader::SIZE);

// ---------------------------------------------------------------------------
// Internal helpers
// ---------------------------------------------------------------------------

/// Read the `len` field from a Vec base pointer.
///
/// # Safety
/// `base` must point to a valid Vec struct.
#[inline]
unsafe fn read_len(base: *const u8) -> i64 {
    unsafe { *base.add(LEN_OFFSET).cast::<i64>() }
}

/// Read the `cap` field from a Vec base pointer.
///
/// # Safety
/// `base` must point to a valid Vec struct.
#[inline]
unsafe fn read_cap(base: *const u8) -> i64 {
    unsafe { *base.add(CAP_OFFSET).cast::<i64>() }
}

/// Read the `data_ptr` field from a Vec base pointer.
///
/// # Safety
/// `base` must point to a valid Vec struct.
#[inline]
unsafe fn read_data_ptr(base: *const u8) -> *mut i64 {
    unsafe { *base.add(DATA_PTR_OFFSET).cast::<i64>() as *mut i64 }
}

/// Write the `len` field.
#[inline]
unsafe fn write_len(base: *mut u8, len: i64) {
    unsafe {
        *base.add(LEN_OFFSET).cast::<i64>() = len;
    }
}

/// Write the `cap` field.
#[inline]
unsafe fn write_cap(base: *mut u8, cap: i64) {
    unsafe {
        *base.add(CAP_OFFSET).cast::<i64>() = cap;
    }
}

/// Write the `data_ptr` field.
#[inline]
unsafe fn write_data_ptr(base: *mut u8, data_ptr: *mut i64) {
    unsafe {
        *base.add(DATA_PTR_OFFSET).cast::<i64>() = data_ptr as i64;
    }
}

/// Allocate a data buffer of `cap` elements (each i64 = 8 bytes).
/// Returns null if cap == 0.
///
/// This is the **single** vec-data-buffer alloc path (Principle 7), paired with
/// [`free_data_buffer`]. `pub(crate)` so test fixtures that hand-build Vec structs
/// (e.g. `drop::tests::make_vec_struct`) allocate through it and register with the
/// debug data-buffer guard ([`databuf_guard::on_alloc`]) — a raw `alloc_zeroed`
/// bypass leaves the buffer untracked and trips the guard's "NOT live" tripwire
/// the moment the buffer crosses [`debug_assert_live_buffer`].
pub(crate) fn alloc_data_buffer(cap: i64) -> *mut i64 {
    if cap <= 0 {
        return std::ptr::null_mut();
    }
    let byte_size = cap as usize * 8;
    let layout = Layout::from_size_align(byte_size, 8)
        .unwrap_or_else(|_| unreachable!("invariant: valid layout for size {byte_size}"));
    // SAFETY: layout is non-zero (cap > 0).
    let ptr = unsafe { alloc::alloc_zeroed(layout) };
    if ptr.is_null() {
        alloc::handle_alloc_error(layout);
    }
    #[cfg(debug_assertions)]
    databuf_guard::on_alloc(ptr as usize, cap);
    ptr as *mut i64
}

/// Debug-only: validate that a vec's `data_ptr`/`cap` names a currently-live data
/// buffer (see [`databuf_guard::assert_live`]). No-op in release. Exposed so
/// `drop.rs`'s `consume_vec_with` can check a Vec before walking + freeing it.
#[inline]
pub(crate) fn debug_assert_live_buffer(data_ptr: *const i64, cap: i64, site: &'static str) {
    #[cfg(debug_assertions)]
    databuf_guard::assert_live(data_ptr as usize, cap, site);
    #[cfg(not(debug_assertions))]
    let _ = (data_ptr, cap, site);
}

/// Free a data buffer of `cap` elements.
///
/// `site` names the calling free path — used ONLY by the debug data-buffer guard
/// ([`databuf_guard`]) to report both sites on a double-free; it is a no-op string
/// in release (the guard is `#[cfg(debug_assertions)]`, so it does not affect the
/// release code path or heap layout — Principle 14 / `tests/AGENTS.md`
/// §"Heap-header integrity…").
///
/// This is the **single** vec-data-buffer free path (Principle 7). `drop.rs`'s
/// `consume_vec_with` routes here rather than inlining its own `dealloc`, so every
/// untracked-buffer free crosses the guard.
///
/// # Safety
/// `data_ptr` must have been allocated by `alloc_data_buffer` with the given `cap`.
pub(crate) unsafe fn free_data_buffer(data_ptr: *mut i64, cap: i64, site: &'static str) {
    if data_ptr.is_null() || cap <= 0 {
        return;
    }
    #[cfg(debug_assertions)]
    databuf_guard::on_free(data_ptr as usize, cap, site);
    #[cfg(not(debug_assertions))]
    let _ = site;
    let byte_size = cap as usize * 8;
    let layout = Layout::from_size_align(byte_size, 8)
        .unwrap_or_else(|_| unreachable!("invariant: valid layout for size {byte_size}"));
    unsafe { alloc::dealloc(data_ptr as *mut u8, layout) };
}

// ---------------------------------------------------------------------------
// Debug-only untracked-buffer double-free guard (layout-NEUTRAL)
// ---------------------------------------------------------------------------
//
// Vec **data buffers** are plain `alloc`/`dealloc` allocations with NO RC header,
// so `crate::alloc`'s `LIVE_ALLOCS` double-free debug-assert (which keys on the
// `alloc_with_rc` base) never sees them. This side table extends the same
// double-free / free-of-non-live detection to the untracked data buffers, WITHOUT
// perturbing the allocation itself (no redzone, no padding, no size change) — the
// one class of instrumentation that does not close the layout/timing race window
// that hides the free-ownership defect on launched-strand teardown (ASAN and
// `MALLOC_CHECK_` both hid it by perturbing allocator layout). Debug-only; compiled out entirely in release.
#[cfg(debug_assertions)]
mod databuf_guard {
    use std::collections::HashMap;
    use std::sync::{LazyLock, Mutex};

    /// Live data-buffer pointers → their allocated `cap`.
    static LIVE: LazyLock<Mutex<HashMap<usize, i64>>> =
        LazyLock::new(|| Mutex::new(HashMap::new()));
    /// Recently-freed data-buffer pointers → the site that freed them. Cleared on
    /// re-alloc at the same address (so alloc→free→alloc→free reuse is NOT flagged;
    /// only a genuine second free of a still-freed pointer fires — this is why the
    /// side table is immune to the address-reuse false positives that confused the
    /// earlier whole-trace analysis).
    static FREED: LazyLock<Mutex<HashMap<usize, &'static str>>> =
        LazyLock::new(|| Mutex::new(HashMap::new()));

    pub(super) fn on_alloc(ptr: usize, cap: i64) {
        LIVE.lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(ptr, cap);
        FREED.lock().unwrap_or_else(|e| e.into_inner()).remove(&ptr);
    }

    #[cfg(test)]
    pub(super) fn is_live(ptr: usize) -> bool {
        LIVE.lock()
            .unwrap_or_else(|e| e.into_inner())
            .contains_key(&ptr)
    }

    /// Validate that `ptr` (a vec's `data_ptr`) is a currently-live data buffer of
    /// the given `cap`. Fires if the buffer was already freed (a use-after-free of a
    /// stale vec whose buffer was reclaimed) or if the recorded cap disagrees (a
    /// corrupted `cap` field). `null`/`cap<=0` (the empty-vec sentinel) is skipped.
    pub(super) fn assert_live(ptr: usize, cap: i64, site: &'static str) {
        if ptr == 0 || cap <= 0 {
            return;
        }
        let live = LIVE.lock().unwrap_or_else(|e| e.into_inner());
        match live.get(&ptr) {
            Some(&live_cap) => {
                debug_assert!(
                    live_cap == cap,
                    "vec op {site} touched data buffer {ptr:#x} with cap {cap} but the \
                     live buffer there has cap {live_cap} — a corrupted cap field or a \
                     stale (reused-address) buffer. (FIXME 0494 bug #2.)"
                );
            }
            None => {
                let prev = FREED
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .get(&ptr)
                    .copied();
                panic!(
                    "USE-AFTER-FREE: vec op {site} touched data buffer {ptr:#x} (cap {cap}) \
                     that is NOT live — it was freed (previous free site = {prev:?}) and not \
                     re-allocated. A stale vec is being operated on after its buffer was \
                     reclaimed. (FIXME 0494 bug #2 — free-ownership defect on the \
                     launched-strand teardown.)"
                );
            }
        }
    }

    pub(super) fn on_free(ptr: usize, cap: i64, site: &'static str) {
        let removed = LIVE.lock().unwrap_or_else(|e| e.into_inner()).remove(&ptr);
        match removed {
            Some(live_cap) => {
                debug_assert!(
                    live_cap == cap,
                    "vec data buffer {ptr:#x} freed with cap {cap} but was allocated \
                     with cap {live_cap} (free site: {site})"
                );
                FREED
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .insert(ptr, site);
            }
            None => {
                let prev = FREED
                    .lock()
                    .unwrap_or_else(|e| e.into_inner())
                    .get(&ptr)
                    .copied();
                panic!(
                    "DOUBLE/INVALID FREE of untracked vec data buffer at {ptr:#x}: \
                     this free site = {site}; previous free site = {prev:?}. \
                     (FIXME 0494 bug #2 — free-ownership defect on the launched-strand \
                     teardown.)"
                );
            }
        }
    }
}

/// Backend-generated element glue: the retain or release of one counted
/// element.
pub type ElemFn = extern "C" fn(i64) -> i64;

/// What a Vec operation does to the elements it copies or drops. The backend
/// knows the element's category when it emits the call and chooses the entry;
/// each entry fixes its policy here.
#[derive(Clone, Copy)]
enum Elements {
    /// Words the Vec stores and never reads.
    Scalar,
    /// Counted references, retained on copy or released on drop through the
    /// glue function.
    Counted(ElemFn),
}

impl Elements {
    fn apply(self, elem: i64) {
        if let Elements::Counted(glue) = self {
            glue(elem);
        }
    }
}

/// Allocate a Vec struct with the given fields: the one fresh Vec reference.
///
/// # Safety
/// `data` must be null at `cap == 0`, or a buffer from [`alloc_data_buffer`]
/// with `cap` slots whose first `len` are initialized; the new Vec takes it.
unsafe fn new_vec(len: i64, cap: i64, data: *mut i64) -> Owned {
    let base = heap_alloc_mod::alloc_with_rc(PAYLOAD_SIZE);
    // SAFETY: `base` is a fresh Vec allocation with room for its three fields.
    unsafe {
        write_len(base, len);
        write_cap(base, cap);
        write_data_ptr(base, data);
    }
    // SAFETY: `alloc_with_rc` returned the allocation with rc 1, whose one
    // reference this handle adopts.
    unsafe { Owned::from_abi(base as i64) }
}

/// Unpublished storage for [`vec_strings_from_owned`].
///
/// The Rust `Vec` retains the complete transferred-owner list until
/// publication. That makes cleanup independent of how many destination slots
/// have been initialized: an unwind releases every transferred HeapString
/// exactly once, then frees whichever Vec allocations exist.
struct UnpublishedVecStrings {
    elements: Vec<Owned>,
    base: *mut u8,
    data: *mut i64,
    initialized: usize,
}

impl UnpublishedVecStrings {
    fn new(elements: Vec<Owned>) -> Self {
        Self {
            elements,
            base: std::ptr::null_mut(),
            data: std::ptr::null_mut(),
            initialized: 0,
        }
    }

    /// Allocate and initialize the unpublished Vec metadata with `len = 0`.
    ///
    /// # Safety
    ///
    /// Must be called at most once on this guard.
    unsafe fn allocate(&mut self) {
        assert!(self.base.is_null(), "unpublished Vec allocated twice");
        let cap = i64::try_from(self.elements.len())
            .expect("owned Vec String element count must fit in i64");

        self.base = heap_alloc_mod::alloc_with_rc(PAYLOAD_SIZE);
        // SAFETY: `base` is the fresh live allocation returned above with the
        // exact 24-byte Vec payload required by these three field writes.
        unsafe {
            write_len(self.base, 0);
            write_cap(self.base, cap);
            write_data_ptr(self.base, std::ptr::null_mut());
        }

        self.data = alloc_data_buffer(cap);
        // SAFETY: `base` remains live and owns its Vec metadata; `data` is
        // either null for cap zero or the fresh `cap`-slot allocation.
        unsafe {
            write_data_ptr(self.base, self.data);
        }
    }

    /// Copy the next slots into the unpublished data allocation.
    ///
    /// # Safety
    ///
    /// [`Self::allocate`] must have completed and `end` must not exceed the
    /// transferred element count.
    unsafe fn initialize_prefix(&mut self, end: usize) {
        assert!(end <= self.elements.len(), "initialized prefix exceeds cap");
        assert!(
            end >= self.initialized,
            "initialized prefix cannot move backwards"
        );
        for index in self.initialized..end {
            // SAFETY: `allocate` established `data` as `elements.len()` slots;
            // `index < end <= elements.len()` keeps this write in-bounds.
            unsafe {
                *self.data.add(index) = self.elements[index].raw_for_read();
            }
        }
        self.initialized = end;
    }

    /// Publish `len` last; the Vec takes every element reference.
    ///
    /// # Safety
    ///
    /// All element slots must have been initialized.
    unsafe fn publish(mut self) -> Owned {
        assert_eq!(
            self.initialized,
            self.elements.len(),
            "cannot publish a partially initialized Vec String"
        );
        let len = i64::try_from(self.initialized)
            .expect("owned Vec String element count must fit in i64");
        // SAFETY: the guard still owns the live Vec allocation and the
        // equality above proves all `0..len` slots are initialized.
        unsafe {
            write_len(self.base, len);
        }
        for element in self.elements.drain(..) {
            // The published Vec's slot now holds this reference.
            let _ = element.into_raw();
        }
        let base = std::mem::replace(&mut self.base, std::ptr::null_mut());
        // SAFETY: `base` is the published Vec allocation with rc 1, whose one
        // reference this handle adopts; the guard no longer frees it.
        unsafe { Owned::from_abi(base as i64) }
    }
}

impl Drop for UnpublishedVecStrings {
    fn drop(&mut self) {
        let cap = i64::try_from(self.elements.len())
            .expect("owned Vec String element count must fit in i64");
        for element in self.elements.drain(..) {
            crate::rc::consume_shallow(element);
        }

        if !self.base.is_null() {
            // SAFETY: while unpublished, the guard uniquely owns `data` (null
            // only at cap zero) and `base`; neither allocation has been
            // published or freed, and both were allocated with these exact
            // layouts.
            unsafe {
                free_data_buffer(self.data, cap, "vec_strings_from_owned(unpublished)");
                heap_alloc_mod::dealloc(self.base);
            }
        }
    }
}

/// Construct a runtime Vec that takes ownership of HeapString references.
///
/// This is a Rust-path helper only. It has no emitted-call symbol and is absent
/// from [`crate::intrinsics_table`].
///
/// # Safety
///
/// Every element must be one owned reference to a live HeapString.
///
/// From entry this function owns every element, any allocated Vec object and
/// data buffer. It initializes every element slot before publishing `len`
/// last, and the returned Vec owns exactly the element references. If it
/// unwinds, its guard shallow-consumes every element exactly once and frees
/// every unpublished allocation exactly once. Only `0..len` is live.
pub unsafe fn vec_strings_from_owned(elements: Vec<Owned>) -> Owned {
    let mut unpublished = UnpublishedVecStrings::new(elements);
    // SAFETY: the caller contract transfers every live HeapString owner into
    // this guard; each method's precondition is established by the preceding
    // method, ending with every slot initialized before publish.
    unsafe {
        unpublished.allocate();
        unpublished.initialize_prefix(unpublished.elements.len());
        unpublished.publish()
    }
}

/// Borrow the HeapString elements of a runtime Vec for one callback.
///
/// This is a Rust-path helper only. It has no emitted-call symbol and is absent
/// from [`crate::intrinsics_table`].
///
/// # Safety
///
/// `vec` must borrow a live Vec whose live elements are HeapString
/// references, and the Vec must not be mutated during the callback. The
/// caller remains responsible for allocation provenance and liveness, which
/// runtime field checks cannot establish.
///
/// Before forming the slice this function checks `0 <= len <= cap`, checked
/// `cap * size_of::<i64>()` representability, and that `data_ptr` is non-null
/// and correctly aligned when `cap > 0`. The element borrows cannot outlive
/// the callback; retaining one requires `Borrowed::to_owned`. The function
/// performs no increment, decrement, transfer or consumption of the Vec or
/// its elements, on return or unwind.
pub unsafe fn with_vec_strings<R>(
    vec: Borrowed<'_>,
    read: impl for<'e> FnOnce(&'e [Borrowed<'e>]) -> R,
) -> R {
    let base = vec.raw_for_read();
    let base_addr = usize::try_from(base).expect("Vec String base pointer must be positive");
    assert_ne!(base_addr, 0, "Vec String base pointer must be non-null");
    assert_eq!(
        base_addr % std::mem::align_of::<i64>(),
        0,
        "Vec String base pointer must be aligned"
    );
    let base_ptr = base_addr as *const u8;

    // SAFETY: the caller contract guarantees `base_ptr` is the aligned base of
    // a live Vec allocation, so the fixed-offset len read is valid.
    let len = unsafe { read_len(base_ptr) };
    // SAFETY: the same live canonical Vec allocation contains the cap field at
    // its fixed offset.
    let cap = unsafe { read_cap(base_ptr) };
    assert!(
        0 <= len && len <= cap,
        "Vec String metadata requires 0 <= len <= cap (len={len}, cap={cap})"
    );

    let cap = usize::try_from(cap).expect("non-negative Vec String cap must fit usize");
    let byte_len = cap
        .checked_mul(std::mem::size_of::<i64>())
        .expect("Vec String capacity byte size overflow");
    assert!(
        byte_len <= isize::MAX as usize,
        "Vec String capacity exceeds slice representability"
    );

    // SAFETY: the caller contract guarantees the live Vec allocation contains
    // the data-pointer field at the canonical fixed offset.
    let data = unsafe { read_data_ptr(base_ptr) };
    if cap > 0 {
        assert!(!data.is_null(), "positive-capacity Vec String needs data");
        assert_eq!(
            data.align_offset(std::mem::align_of::<i64>()),
            0,
            "Vec String data pointer must be aligned"
        );
    }

    let len = usize::try_from(len).expect("non-negative Vec String len must fit usize");
    let data = if len == 0 {
        std::ptr::NonNull::<i64>::dangling().as_ptr()
    } else {
        data
    };
    // SAFETY: `Borrowed` is a transparent word. For zero length `data` is the
    // aligned non-null dangling sentinel. Otherwise the checked metadata gives
    // `len <= cap`, and the caller contract keeps the initialized buffer live
    // and unmutated for the callback, which the element lifetime bounds.
    let elements = unsafe { std::slice::from_raw_parts(data.cast::<Borrowed<'_>>(), len) };
    read(elements)
}

// ---------------------------------------------------------------------------
// Extern C interface (called from JIT code)
// ---------------------------------------------------------------------------

/// Allocate a new Vec with capacity `cap` and length 0, owned by the caller.
#[unsafe(export_name = "runtime/vec_new")]
pub extern "C" fn vec_new(cap: usize) -> Owned {
    let cap = cap as i64;
    // SAFETY: the buffer is fresh with `cap` slots and none live.
    unsafe { new_vec(0, cap, alloc_data_buffer(cap)) }
}

// `vec-len` (user-callable Vec length accessor) physically lives in
// `cranelisp-primitives::vec`. It is referenced from this crate only via that
// path; no shim here.

/// The copy path of `vec-set`: a new Vec holding `vec`'s elements with `elem`
/// at `idx`.
///
/// Retained elements follow `elements`; the element at `idx` in `vec` is not
/// released, which is the caller's. `elem` is stored without a retain: the
/// emitting site supplies its reference (`design/backend/ownership-codegen.md`
/// §12.7).
///
/// # Safety
/// `vec` must borrow a live Vec and `idx` must be below its length.
unsafe fn set_copy(vec: Borrowed<'_>, idx: usize, elem: i64, elements: Elements) -> Owned {
    let src = vec.raw_for_read() as *const u8;
    unsafe {
        let len = read_len(src);
        let cap = read_cap(src);
        let src_data = read_data_ptr(src);
        #[cfg(debug_assertions)]
        databuf_guard::assert_live(src_data as usize, cap, "vec_set_copy(src)");
        debug_assert!(
            (idx as i64) < len,
            "vec-set copy index {idx} out of range for length {len}"
        );

        let new_data = alloc_data_buffer(cap);
        for i in 0..len as usize {
            if i == idx {
                *new_data.add(i) = elem;
            } else {
                let retained = *src_data.add(i);
                *new_data.add(i) = retained;
                elements.apply(retained);
            }
        }
        new_vec(len, cap, new_data)
    }
}

/// The copy path of `vec-push`: a new Vec of capacity `len + 1` holding
/// `vec`'s elements, retained per `elements`, then `elem`.
///
/// # Safety
/// `vec` must borrow a live Vec.
unsafe fn push_copy(vec: Borrowed<'_>, elem: i64, elements: Elements) -> Owned {
    let src = vec.raw_for_read() as *const u8;
    unsafe {
        let len = read_len(src);
        #[cfg(debug_assertions)]
        databuf_guard::assert_live(
            read_data_ptr(src) as usize,
            read_cap(src),
            "vec_push_copy(src)",
        );
        let src_data = read_data_ptr(src);

        let new_cap = len + 1;
        let new_data = alloc_data_buffer(new_cap);
        for i in 0..len as usize {
            let retained = *src_data.add(i);
            *new_data.add(i) = retained;
            elements.apply(retained);
        }
        *new_data.add(len as usize) = elem;
        new_vec(len + 1, new_cap, new_data)
    }
}

/// The Vec drop tail: release each live element per `elements`, then free the
/// data buffer and the Vec struct.
///
/// # Safety
/// `vec` must be a Vec allocation whose count has reached zero.
unsafe fn drop_vec(vec: i64, elements: Elements) {
    let base = vec as *mut u8;
    unsafe {
        let len = read_len(base);
        let cap = read_cap(base);
        let data = read_data_ptr(base);
        #[cfg(debug_assertions)]
        databuf_guard::assert_live(data as usize, cap, "vec_drop(in)");
        if let Elements::Counted(release) = elements {
            for i in 0..len as usize {
                release(*data.add(i));
            }
        }
        free_data_buffer(data, cap, "vec_drop");
        heap_alloc_mod::dealloc(base);
    }
}

/// `vec-set`'s copy path for scalar elements. `idx` is below `vec`'s length:
/// the emitting site has already checked it.
#[unsafe(export_name = "vec-set-copy-scalar")]
pub extern "C" fn vec_set_copy_scalar(vec: Borrowed<'_>, idx: usize, elem: i64) -> Owned {
    // SAFETY: the emitted call passes a live Vec and an in-range index.
    unsafe { set_copy(vec, idx, elem, Elements::Scalar) }
}

/// `vec-set`'s copy path for counted elements: each retained element is
/// retained through `retain`, and the new Vec takes `elem`. `idx` is below
/// `vec`'s length: the emitting site has already checked it.
#[unsafe(export_name = "vec-set-copy-counted")]
pub extern "C" fn vec_set_copy_counted(
    vec: Borrowed<'_>,
    idx: usize,
    elem: Owned,
    retain: ElemFn,
) -> Owned {
    // SAFETY: the emitted call passes a live Vec and an in-range index.
    unsafe { set_copy(vec, idx, elem.into_raw(), Elements::Counted(retain)) }
}

/// `vec-push`'s copy path for scalar elements.
#[unsafe(export_name = "vec-push-copy-scalar")]
pub extern "C" fn vec_push_copy_scalar(vec: Borrowed<'_>, elem: i64) -> Owned {
    // SAFETY: the emitted call passes a live Vec.
    unsafe { push_copy(vec, elem, Elements::Scalar) }
}

/// `vec-push`'s copy path for counted elements: each copied element is
/// retained through `retain`, and the new Vec takes `elem`.
#[unsafe(export_name = "vec-push-copy-counted")]
pub extern "C" fn vec_push_copy_counted(vec: Borrowed<'_>, elem: Owned, retain: ElemFn) -> Owned {
    // SAFETY: the emitted call passes a live Vec.
    unsafe { push_copy(vec, elem.into_raw(), Elements::Counted(retain)) }
}

/// `vec-push`'s growth path, for a uniquely owned Vec whose buffer is full:
/// doubles the capacity (minimum 4), appends `elem` and returns the same Vec.
#[unsafe(export_name = "vec-push-grow")]
pub extern "C" fn vec_push_grow(vec: Owned, elem: i64) -> Owned {
    let base = vec.raw_for_read() as *mut u8;
    unsafe {
        let len = read_len(base);
        let old_cap = read_cap(base);
        let old_data = read_data_ptr(base);
        #[cfg(debug_assertions)]
        databuf_guard::assert_live(old_data as usize, old_cap, "vec_push_grow(in)");

        let new_cap = if old_cap == 0 { 4 } else { old_cap * 2 };
        let new_data = alloc_data_buffer(new_cap);
        if len > 0 && !old_data.is_null() {
            std::ptr::copy_nonoverlapping(old_data, new_data, len as usize);
        }
        free_data_buffer(old_data, old_cap, "vec_push_grow(old)");
        *new_data.add(len as usize) = elem;

        write_len(base, len + 1);
        write_cap(base, new_cap);
        write_data_ptr(base, new_data);
    }
    vec
}

/// The drop tail of a Vec of scalar elements whose count has reached zero:
/// frees the data buffer and the Vec struct.
#[unsafe(export_name = "runtime/vec_drop_scalar")]
pub extern "C" fn vec_drop_scalar(vec: i64) {
    // SAFETY: the emitted drop glue calls this once, at count zero.
    unsafe { drop_vec(vec, Elements::Scalar) }
}

/// The drop tail of a Vec of counted elements whose count has reached zero:
/// releases each live element through `release`, then frees the data buffer
/// and the Vec struct.
#[unsafe(export_name = "runtime/vec_drop_counted")]
pub extern "C" fn vec_drop_counted(vec: i64, release: ElemFn) {
    // SAFETY: the emitted drop glue calls this once, at count zero.
    unsafe { drop_vec(vec, Elements::Counted(release)) }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests;
