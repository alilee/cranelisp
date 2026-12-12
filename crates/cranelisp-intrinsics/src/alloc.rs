//! Heap allocator for JIT-compiled Cranelisp code.
//!
//! Base-pointer convention: `heap_alloc` returns the start of the allocation
//! (offset 0 = alloc_size, offset 8 = rc). All field accesses use positive offsets.
//! This departs from the sketch's interior-pointer convention.

use std::alloc::{self, Layout};
use std::sync::atomic::{AtomicUsize, Ordering};
// Debug-only: the `LIVE_ALLOCS` / `FREED_TRACKED` databuf-liveness guards and the
// `CRANELISP_HEAP_SCAN` gate below are all `#[cfg(debug_assertions)]`, so these
// imports are unused in release. Gate the import to match (a plain `use` warns
// unused in release; deleting it breaks the debug build — the two-profile trap).
#[cfg(debug_assertions)]
use std::sync::{LazyLock, Mutex};

use std::mem::{self, offset_of};

use cranelisp_types::HeapHeader;

use crate::rc;

// ---------------------------------------------------------------------------
// ADT and closure layouts (BC §4b invariant 2: one defining module per layout)
// ---------------------------------------------------------------------------

/// A constructor's block: `[header | tag | field_0 | … | field_n-1]`, one word
/// per field and none for a field-less constructor of a type held as blocks. A
/// field-less constructor held as a tag is the bare tag word and has no block. Readers in every crate take these offsets from here; changing one is
/// an ABI version change, not a local edit.
#[repr(C)]
pub struct HeapAdt {
    /// The common allocation header.
    pub header: HeapHeader,
    /// The constructor's tag.
    pub tag: i64,
}

impl HeapAdt {
    /// Byte offset of the tag from the base pointer.
    pub const TAG_OFFSET: i32 = offset_of!(Self, tag) as i32;
    /// Byte offset of field 0 from the base pointer.
    pub const FIELDS_START: usize = mem::size_of::<Self>();

    /// Byte offset of field `i` from the base pointer.
    pub const fn field_offset(i: usize) -> i32 {
        (Self::FIELDS_START + i * mem::size_of::<i64>()) as i32
    }

    /// Payload bytes after the header for `field_count` fields: the tag word
    /// plus one word per field.
    pub const fn payload_size(field_count: usize) -> usize {
        mem::size_of::<i64>() + field_count * mem::size_of::<i64>()
    }
}

const _: () = assert!(HeapAdt::TAG_OFFSET == 16);
const _: () = assert!(HeapAdt::FIELDS_START == 24);

/// A closure: `[header | code_ptr | drop_glue_ptr | capture_0 | …]`, one word
/// per capture. `drop_glue_ptr` is 0 when no capture needs releasing, and
/// otherwise a `(closure: i64)` function that releases the captures before the
/// closure is freed (BC §4b invariant 5).
#[repr(C)]
pub struct HeapClosure {
    /// The common allocation header.
    pub header: HeapHeader,
    /// The compiled body, called as `(env: i64, params…) -> i64`.
    pub code_ptr: i64,
    /// The captures' release function, or 0.
    pub drop_glue_ptr: i64,
}

impl HeapClosure {
    /// Byte offset of the code pointer from the base pointer.
    pub const CODE_PTR_OFFSET: i32 = offset_of!(Self, code_ptr) as i32;
    /// Byte offset of the drop-glue pointer from the base pointer.
    pub const DROP_GLUE_PTR_OFFSET: i32 = offset_of!(Self, drop_glue_ptr) as i32;
    /// Byte offset of capture 0 from the base pointer.
    pub const CAPTURES_START: usize = mem::size_of::<Self>();

    /// Byte offset of capture `i` from the base pointer.
    pub const fn capture_offset(i: usize) -> i32 {
        (Self::CAPTURES_START + i * mem::size_of::<i64>()) as i32
    }

    /// Payload bytes after the header for `capture_count` captures: the two
    /// pointer words plus one word per capture.
    pub const fn payload_size(capture_count: usize) -> usize {
        2 * mem::size_of::<i64>() + capture_count * mem::size_of::<i64>()
    }
}

const _: () = assert!(HeapClosure::CODE_PTR_OFFSET == 16);
const _: () = assert!(HeapClosure::DROP_GLUE_PTR_OFFSET == 24);
const _: () = assert!(HeapClosure::CAPTURES_START == 32);

// ---------------------------------------------------------------------------
// Allocation tracking counters (atomic, thread-safe)
// ---------------------------------------------------------------------------

static ALLOC_COUNT: AtomicUsize = AtomicUsize::new(0);
static DEALLOC_COUNT: AtomicUsize = AtomicUsize::new(0);
static BYTES_ALLOCATED: AtomicUsize = AtomicUsize::new(0);
static BYTES_CURRENT: AtomicUsize = AtomicUsize::new(0);

/// Live allocation map for double-free + header-integrity detection. Debug builds
/// only. Maps base pointer → the `total_size` written into its header at alloc, so
/// `dealloc` can verify the header was not clobbered by an adjacent overrun (a
/// wrong-size free is what glibc reports as `chunks in smallbin corrupted`).
#[cfg(debug_assertions)]
static LIVE_ALLOCS: LazyLock<Mutex<std::collections::HashMap<usize, usize>>> =
    LazyLock::new(|| Mutex::new(std::collections::HashMap::new()));

/// Freed tracked allocations (`design/intrinsics/diagnostic-modes.md` §2) → (total_size, payload word @+16) captured
/// at free. Lets `rc::rc_dec_check` report the TYPE/identity of a stale-dec'd value
/// (size discriminates closure / String / ADT / Vec-struct; the payload word is the
/// tag / len / code-ptr). Cleared on re-alloc at the same address.
#[cfg(debug_assertions)]
static FREED_TRACKED: LazyLock<Mutex<std::collections::HashMap<usize, (usize, i64)>>> =
    LazyLock::new(|| Mutex::new(std::collections::HashMap::new()));

/// Report `(total_size, payload_word@16)` recorded at the last free of `ptr`, if it
/// is a freed-and-not-reallocated tracked allocation. The payload word (the ADT
/// tag / String len / closure code-ptr) helps identify the TYPE of a stale-dec'd
/// value. Debug-only diagnostic used by [`crate::rc::rc_dec_check`].
#[cfg(debug_assertions)]
pub(crate) fn freed_info(ptr: usize) -> Option<(usize, i64)> {
    FREED_TRACKED
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .get(&ptr)
        .copied()
}

// ---------------------------------------------------------------------------
// Public Rust API for tracking (used by /qa integration tests)
// ---------------------------------------------------------------------------

// The four counter accessors are **process-lifetime evidence, with no reset
// seam** (S118 ruling 7 / S116 ruling 5; `bounded-contexts.md` §4b invariant 8).
// The absence of a public reset is load-bearing, not an omission: the M3
// alloc/free-parity check's ONLY evidence is these counters, so an API that can
// zero them is an API that can break the instrument (Principle 18 — the ledger
// is trustworthy because no way exists to falsify it). A consumer needing a
// per-window delta snapshots and subtracts.

/// Total allocations this process (monotonic, process-global; read by int's
/// `/mem` slash command).
pub fn alloc_count() -> usize {
    ALLOC_COUNT.load(Ordering::Relaxed)
}

/// Total deallocations this process (monotonic, process-global).
pub fn dealloc_count() -> usize {
    DEALLOC_COUNT.load(Ordering::Relaxed)
}

/// Cumulative bytes ever allocated this process (monotonic).
pub fn bytes_allocated() -> usize {
    BYTES_ALLOCATED.load(Ordering::Relaxed)
}

/// Bytes currently live this process — allocated minus freed. The one
/// non-monotonic member of the family (it falls as blocks are released).
pub fn bytes_current() -> usize {
    BYTES_CURRENT.load(Ordering::Relaxed)
}

/// Check if a pointer is currently live (debug builds only).
#[cfg(debug_assertions)]
pub fn is_live(ptr: usize) -> bool {
    LIVE_ALLOCS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .contains_key(&ptr)
}

/// Snapshot of the currently-live tracked allocations `(base, size, payload@16)`
/// (debug builds only). Consumed by the M3 alloc/free parity exit check to
/// report a non-empty live set (a leak face). The blocks are live, so reading
/// `payload@16` is sound.
#[cfg(debug_assertions)]
pub(crate) fn live_alloc_snapshot() -> Vec<(usize, usize, i64)> {
    let live = LIVE_ALLOCS.lock().unwrap_or_else(|e| e.into_inner());
    live.iter()
        .map(|(&addr, &size)| {
            // SAFETY: `addr` is a currently-live tracked allocation base of
            // `size` bytes; `payload@16` is within it when `size >= 24`.
            let payload = if size >= 24 {
                unsafe { *((addr as *const u8).add(HeapHeader::SIZE) as *const i64) }
            } else {
                0
            };
            (addr, size, payload)
        })
        .collect()
}

/// Debug + env-gated full-heap header scan (A5, `design/intrinsics/diagnostic-modes.md` §5). When
/// `CRANELISP_HEAP_SCAN` is set, validates that EVERY currently-live tracked
/// allocation's header `alloc_size` still equals what was recorded at alloc. Fires
/// at the first corrupted chunk — catching an overrun into a live chunk's header at
/// the earliest subsequent alloc/free, together with the `site` label of where in
/// the lifecycle it was noticed. Layout-neutral (reads a side table + existing
/// headers; allocates nothing new in the heap). O(live) per call — acceptable for a
/// repro, off by default.
#[cfg(debug_assertions)]
fn scan_live_headers(site: &'static str) {
    use std::sync::atomic::AtomicBool;
    static ENABLED: LazyLock<bool> = LazyLock::new(|| {
        crate::runtime_switches::is_set(crate::runtime_switches::Switch::HeapScan)
    });
    if !*ENABLED {
        return;
    }
    static TRIPPED: AtomicBool = AtomicBool::new(false);
    if TRIPPED.load(Ordering::Relaxed) {
        return;
    }
    let live = LIVE_ALLOCS.lock().unwrap_or_else(|e| e.into_inner());
    for (&addr, &recorded) in live.iter() {
        // SAFETY: `addr` is a currently-live tracked allocation base.
        let header = unsafe { *(addr as *const i64) } as usize;
        if header != recorded {
            TRIPPED.store(true, Ordering::Relaxed);
            panic!(
                "HEAP HEADER CORRUPTED (scan @ {site}) at {addr:#x}: header alloc_size \
                 reads {header} but chunk was allocated with {recorded}. An overrun \
                 clobbered a LIVE chunk's header. (FIXME 0494 bug #2.)"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// Core allocator
// ---------------------------------------------------------------------------

/// Allocate a heap object with RC header. Returns the **base pointer**.
///
/// Layout: `[alloc_size: i64 | rc: i64 | ... payload_size bytes ...]`
///
/// The returned pointer points to offset 0 (alloc_size field).
/// RC is initialised to 1.
pub fn alloc_with_rc(payload_size: usize) -> *mut u8 {
    #[cfg(debug_assertions)]
    scan_live_headers("alloc-entry");
    let total_size = HeapHeader::SIZE + payload_size;
    let layout = Layout::from_size_align(total_size, 8)
        .unwrap_or_else(|_| unreachable!("invariant: valid layout for size {total_size}"));

    // SAFETY: layout has non-zero size (HeapHeader::SIZE >= 16).
    let base = unsafe { alloc::alloc_zeroed(layout) };
    if base.is_null() {
        alloc::handle_alloc_error(layout);
    }

    // Write header fields.
    // SAFETY: base is valid, aligned, and points to total_size bytes.
    unsafe {
        // alloc_size at offset 0
        *(base as *mut i64) = total_size as i64;
        // rc at offset 8
        *(base.add(HeapHeader::RC_OFFSET as usize) as *mut i64) = 1;
    }

    // Update tracking counters. (The live-bytes high-water counter went with its
    // accessor in S118 ruling 7: with no consumer left it was a per-allocation
    // CAS loop no API could observe — cost, not evidence.)
    ALLOC_COUNT.fetch_add(1, Ordering::Relaxed);
    BYTES_ALLOCATED.fetch_add(total_size, Ordering::Relaxed);
    BYTES_CURRENT.fetch_add(total_size, Ordering::Relaxed);

    #[cfg(debug_assertions)]
    {
        LIVE_ALLOCS
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(base as usize, total_size);
        FREED_TRACKED
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .remove(&(base as usize));
    }

    // M3 (design §3): register the alloc/free parity atexit check the first time
    // a parity gate is observed on. Byte-identical-off — one cached bool load,
    // no registration when both gates are unset.
    crate::diagnostics::ensure_parity_registered();

    // §7.2 `PostAlloc` — the ONE alloc-side fault-plant event, after header init
    // + counters + tracking and before `rc_trace`/return. Unarmed ⇒ one cached
    // `Option` read and `NoAction`; the only armed action is `CapturePlant`,
    // which records `(base, total_size)` and touches no memory.
    let _ = crate::diagnostics::test_fault_event(crate::diagnostics::FaultEvent::PostAlloc {
        base: base as i64,
        total_size,
    });

    rc::rc_trace("alloc", base as i64, 1);

    base
}

/// Deallocate a heap object. Reads alloc_size from the base pointer.
///
/// # Safety
///
/// `base` must be a pointer returned by `alloc_with_rc` that has not been freed.
pub unsafe fn dealloc(base: *mut u8) {
    debug_assert!(!base.is_null(), "dealloc called with null pointer");

    // SAFETY: caller guarantees base is valid and was returned by alloc_with_rc.
    let total_size = unsafe { *(base as *const i64) } as usize;

    #[cfg(debug_assertions)]
    scan_live_headers("dealloc-entry");

    // A4 release-gated PREcheck (design §7.5): hoisted ABOVE the debug tracking
    // block (whose always-on twins would otherwise pre-empt it in the debug
    // profile) and above `Layout` construction, so a malformed or poisoned
    // header produces a located seam message instead of a `Layout` panic or a
    // free with the wrong layout. Reads no side table, so it fires in the
    // release/`--link` lane too. The double-free + header-integrity halves stay
    // debug-only (they need `LIVE_ALLOCS`); M3's exit parity is their release
    // face (a double-free shows as DEALLOC_COUNT > ALLOC_COUNT).
    if crate::diagnostics::rc_check_release_enabled()
        && !crate::diagnostics::header_size_plausible(total_size as i64)
    {
        crate::diagnostics::seam_hard_fail(&format!(
            "dealloc: PRECHECK rejected base {:#x} BEFORE disposal — header alloc_size \
             {total_size} is not a plausible allocation size (below HeapHeader::SIZE, \
             or no valid Layout)",
            base as usize
        ));
    }

    // §7.2 `PreFree` — the ONE free-side pre-disposal fault-plant event, before
    // the debug tracking block. `SuppressFree` returns immediately: no
    // `LIVE_ALLOCS` removal, no scrub/quarantine, no `DEALLOC_COUNT` bump, so the
    // block is GENUINELY leaked and M3's ledger stays truthful (the count delta
    // AND the surviving live address are both real). Fires at most once.
    if crate::diagnostics::test_fault_event(crate::diagnostics::FaultEvent::PreFree {
        base: base as i64,
        total_size,
    }) == crate::diagnostics::FaultAction::SuppressFree
    {
        return;
    }

    #[cfg(debug_assertions)]
    {
        let addr = base as usize;
        let mut live = LIVE_ALLOCS.lock().unwrap_or_else(|e| e.into_inner());
        let recorded = live.remove(&addr);
        debug_assert!(
            recorded.is_some(),
            "double free or invalid free at {addr:#x}"
        );
        // Header-integrity check (A4, `design/intrinsics/diagnostic-modes.md` §5): the `total_size` we read from the
        // header MUST equal what we wrote at alloc. A mismatch means an adjacent
        // overrun clobbered this chunk's header — freeing with the wrong Layout is
        // exactly the `free(): chunks in smallbin corrupted` glibc reports. This
        // is layout-neutral (a side table), so it does not close the timing window
        // ASAN / MALLOC_CHECK_ close.
        if let Some(expected) = recorded {
            debug_assert!(
                expected == total_size,
                "HEAP HEADER CORRUPTED at {addr:#x}: header alloc_size reads \
                 {total_size} but this chunk was allocated with {expected} — an \
                 adjacent-chunk overrun clobbered the header. (FIXME 0494 bug #2.)"
            );
        }
    }

    debug_assert!(
        total_size >= HeapHeader::SIZE,
        "invalid alloc_size {total_size} at {:#x}",
        base as usize
    );

    let layout = Layout::from_size_align(total_size, 8)
        .unwrap_or_else(|_| unreachable!("invariant: valid layout for size {total_size}"));

    rc::rc_trace("free", base as i64, 0);

    // Fixed order (design §4): capture FREED_TRACKED identity → (M2) scrub →
    // (M1) quarantine-or-release → bump DEALLOC_COUNT.
    #[cfg(debug_assertions)]
    {
        // Capture size + payload word @+16 BEFORE scrubbing, for stale-dec reports.
        let payload_word = unsafe { *((base as *const u8).add(HeapHeader::SIZE) as *const i64) };
        FREED_TRACKED
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .insert(base as usize, (total_size, payload_word));
    }

    // M2 scrub + M1 quarantine-or-release. When both modes are off this is one
    // cached bool load and `withheld == false` (byte-identical to the old
    // physical free below).
    // SAFETY: base is a live allocation of total_size == layout.size() bytes.
    let withheld = unsafe { crate::diagnostics::scrub_and_dispose(base, layout, total_size) };
    if !withheld {
        // SAFETY: base was allocated with this layout by alloc_with_rc and has
        // not been quarantined.
        unsafe { alloc::dealloc(base, layout) };
    }

    DEALLOC_COUNT.fetch_add(1, Ordering::Relaxed);
    BYTES_CURRENT.fetch_sub(total_size, Ordering::Relaxed);

    // §7.2 `PostFree` — the ONE post-discharge fault-plant event.
    // `ExtraDischarge` bumps the ledger once more WITHOUT touching memory: the
    // only UB-free route to the `deallocs > allocs` polarity. It proves the
    // report polarity + atexit wiring, not a real double-free (whose face stays
    // the debug `LIVE_ALLOCS.remove` assert above). The counter stays private to
    // this module — the hook never gets a setter.
    if crate::diagnostics::test_fault_event(crate::diagnostics::FaultEvent::PostFree {
        base: base as i64,
        total_size,
        withheld,
    }) == crate::diagnostics::FaultAction::ExtraDischarge
    {
        DEALLOC_COUNT.fetch_add(1, Ordering::Relaxed);
    }
}

// ---------------------------------------------------------------------------
// Extern C interface (called from JIT code)
// ---------------------------------------------------------------------------

/// Allocate a heap object. Writes HeapHeader (alloc_size, rc=1). Returns base pointer.
///
/// `payload_size`: bytes needed after the header.
///
/// Linker symbol is `runtime/alloc` (per src/AGENTS.md "Runtime infrastructure
/// uses `runtime/name`" convention) so codegen's `declare_function("runtime/alloc",
/// Linkage::Import, ...)` in object/link mode resolves cleanly against the bundle.
/// JIT mode is unaffected — it registers the function pointer by Rust path
/// (`cranelisp_intrinsics::heap_alloc`), not by linker name.
#[unsafe(export_name = "runtime/alloc")]
pub extern "C" fn heap_alloc(payload_size: i64) -> i64 {
    alloc_with_rc(payload_size as usize) as i64
}

/// Allocate a heap object. Returns **payload pointer** (base + HeapHeader::SIZE).
///
/// Used as `HostCallbacks.alloc` for platform DLLs, which write fields
/// starting at payload offset 0. The DLL code then subtracts HEAP_HEADER_SIZE
/// to get the base pointer for return values.
#[unsafe(no_mangle)]
pub extern "C" fn heap_alloc_payload(payload_size: i64) -> i64 {
    let base = alloc_with_rc(payload_size as usize);
    base as i64 + cranelisp_types::HeapHeader::SIZE as i64
}

/// Allocate a tagged heap ADT and write its variant tag + fields. Returns the
/// **alloc base pointer** as i64.
///
/// This is the wired implementation of `cranelisp_platform::HostCallbacks::
/// alloc_with_tag` (`design/platform/platform.md` §4.5).
/// `int`'s host wiring writes this fn pointer into both `HostCallbacks`
/// construction sites (the JIT path and the `--link` path), replacing
/// `cranelisp_platform::null_alloc_with_tag` and removing the R1 gate. It is a
/// **Rust-path host-callback provider** — reached by the `cranelisp_intrinsics::
/// cranelisp_alloc_with_tag` path, NOT a backend-emitted call. It is therefore
/// deliberately **absent from [`crate::catalog::intrinsics_table`]** (which
/// catalogs only the string-named, `Linkage::Import`-resolved targets the
/// backend emits); a plain `extern "C" fn` is the minimum mechanism (Principle
/// 6). It is a sibling of [`heap_alloc_payload`], the provider for the
/// `HostCallbacks::alloc` field.
///
/// # Layout produced (the platform↔intrinsics↔int three-way ABI)
///
/// [`HeapAdt`], the layout the backend's data-constructor emission also reads,
/// so a host-constructed ADT value is indistinguishable from a JIT-constructed
/// one:
///
/// ```text
/// total_size = 16 (HeapHeader) + 8 (tag) + 8 * field_count
/// [total_size: i64][rc: i64 = 1]   ; HeapHeader, written by alloc_with_rc
/// [tag: u32][pad: u32]             ; payload + 0  (alloc_base + 16)
/// [field_0: i64][field_1: i64]…    ; payload + 8, +16, …
/// return: alloc BASE pointer       ; matches CLString / CLAdt::from_raw
/// ```
///
/// The `tag` is the variant discriminant; `field_count` `i64` values are copied
/// verbatim from `fields_ptr`. The tag is written as a full zeroed 8-byte slot
/// (u32 tag + 4 bytes pad), which reads back identically to the backend's i64
/// tag store for the in-range tag values ADT discrimination uses
/// (little-endian). `alloc_with_rc` zero-initialises the allocation, so the pad
/// bytes are zero. A `field_count` of zero builds a field-less constructor's
/// block — a header and a tag — for a type whose case holds it as a block; a
/// platform asks its schema's case which it builds (row SR-3).
///
/// # Safety
///
/// `fields_ptr` must point to at least `field_count` contiguous `i64` values.
/// `extern "C"` so it can be stored as a `HostCallbacks` callback fn pointer and
/// invoked across the platform FFI boundary.
// The fn must match `cranelisp_platform::HostCallbacks::alloc_with_tag`, which
// is a *safe* `extern "C" fn(u32, u32, *const i64) -> i64` callback-pointer
// type. It cannot be `unsafe` without diverging from that ABI signature, so the
// raw-pointer-deref lint is suppressed with the safety contract stated in the
// `# Safety` doc section above (caller guarantees `fields_ptr` validity).
#[allow(clippy::not_unsafe_ptr_arg_deref)]
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_alloc_with_tag(
    tag: u32,
    field_count: u32,
    fields_ptr: *const i64,
) -> i64 {
    let field_count = field_count as usize;
    let base = alloc_with_rc(HeapAdt::payload_size(field_count));

    // SAFETY: `base` was just allocated with room for the tag and
    // `field_count` fields (alloc_with_rc never returns null — it calls
    // handle_alloc_error). The caller guarantees `fields_ptr` addresses
    // `field_count` i64s.
    unsafe {
        // Write the 4-byte tag into the tag word; alloc_with_rc zeroed the
        // word, so the 4 pad bytes are zero and it reads back as `tag as i64`.
        *(base.add(HeapAdt::TAG_OFFSET as usize) as *mut u32) = tag;
        for i in 0..field_count {
            *(base.add(HeapAdt::field_offset(i) as usize) as *mut i64) = *fields_ptr.add(i);
        }
    }

    base as i64
}

/// Deallocate a heap object. Reads alloc_size from HeapHeader at base pointer.
///
/// Linker symbol: `runtime/dealloc` (per runtime/* JIT-name convention).
#[unsafe(export_name = "runtime/dealloc")]
pub extern "C" fn heap_dealloc(base_ptr: i64) -> i64 {
    // SAFETY: JIT code guarantees base_ptr was returned by heap_alloc
    // and the object's RC has reached zero.
    unsafe { dealloc(base_ptr as *mut u8) };
    0
}

/// The host's free handed to every platform DLL as `HostCallbacks::free`: a
/// platform wrapper's last release enters the same counted [`dealloc`] that
/// emitted code reaches, so the ledger, live set and diagnostic modes see it.
pub(crate) extern "C" fn platform_free(base: i64) {
    // SAFETY: the platform calls this once per block, with the base of a block
    // this allocator produced, when its reference count reaches zero.
    unsafe { dealloc(base as *mut u8) };
}

#[cfg(test)]
mod tests;
