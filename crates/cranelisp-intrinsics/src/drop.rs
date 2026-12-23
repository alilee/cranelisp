//! Full-dec primitives with recursive drop glue for complex heap types.
//!
//! Under Decision 24 (Sprint 56 Step 2c) every extern must dec its heap
//! arguments before returning. `rc::consume_shallow` handles simple types
//! (String, plain ADTs) but is unsafe for types that embed heap-typed
//! sub-references because it only dec's the outermost allocation.
//!
//! This module provides consume functions that match the backend's inline
//! drop glue (see `emit_rc_dec_with_inline_drop_glue` in
//! `cranelisp-backend::compiler::mod::rs`). Each function:
//!
//! 1. Atomically dec's the RC with Release ordering. Every entry but
//!    `consume_slist` takes a block; `consume_slist` asks `SLIST_REPR`
//!    whether its word is the `SNil` tag (`ownership-and-disposal.md` §2.1).
//! 2. If the old RC was 1 (sole reference): issues an Acquire fence, walks
//!    the heap-typed fields of the value, dec's each via the appropriate
//!    consume function, then frees the allocation.
//!
//! Supported types:
//!
//! - `consume_slist` — SList (an SCons chain ending in SNil, which is a tag or
//!   a block with no fields as `SLIST_REPR` says)
//! - `consume_sexp` — Sexp ADT (tag-dispatched: SexpInt/Float/Bool have no
//!   heap sub-refs; SexpStr/Sym have a String field; SexpList/Bracket have
//!   an SList field; SexpAnnotated has two Sexp fields). These two share
//!   one iterative walk whose stack use does not grow with nesting depth.
//! - `consume_vec_of_heap` — Vec whose elements are heap-typed String
//!   pointers (walks elements, dec's each, frees data buffer, frees Vec)
//! - `consume_io_tree` — IO ADT (tag-dispatched: Pure has a payload (may
//!   be heap-typed by context); Effect holds a thunk + token; Bind has
//!   inner IO + continuation closure; Par has N branches)
//!
//! `drain_discharge` (`runtime/drain_discharge`) is the per-thread release
//! drain: a final release whose discharge owns children hands it over rather
//! than running it beneath another discharge, so release stack use does not
//! grow with a value's depth (`ownership-and-disposal.md` §4.1). The IO tree
//! and closure releases go through it.
//!
//! Integration: each complex-heap extern (`sconcat`, `quote_sexp`,
//! `str_join`, `cranelisp_run_io`) calls the appropriate consume function
//! on its heap arguments before returning. The TraceCall consumer
//! (`consume_trace_call`) lives in this crate's [`crate::trace`] module
//! (S76 trace ruling — the `(trace ...)` runtime is intrinsics-hosted, BC §4b
//! invariant 12). It is a LEAF consumer of this module's generic
//! `consume_shallow` / SList glue; this module does NOT reference it (no
//! re-coupling — `tracing.md` §4.1).
//! Callers compile those args through `compile_consuming_arg_list`, incing
//! heap-typed Vars. See `design/backend/ring2-rc.md` §3.3.

use std::sync::atomic::{AtomicI64, Ordering};

use cranelisp_platform::{
    IO_PURE_GLUE_OFFSET, IO_TAG_BIND, IO_TAG_EFFECT, IO_TAG_EFFECT_POLL, IO_TAG_LAUNCH, IO_TAG_PAR,
    IO_TAG_PURE, IO_TAG_SELECT,
};
use cranelisp_types::{
    HeapHeader, SLIST_REPR, SumWord, TAG_SCONS, TAG_SEXP_ANNOTATED, TAG_SEXP_BOOL,
    TAG_SEXP_BRACKET, TAG_SEXP_FLOAT, TAG_SEXP_INT, TAG_SEXP_LIST, TAG_SEXP_STR, TAG_SEXP_SYM,
    TAG_SNIL,
};

use crate::alloc::{self, HeapAdt, HeapClosure};
use crate::handle::Owned;
use crate::heap_access;
use crate::rc;
// Vec layout authority — the blessed, `const _: () = assert!(…)`-locked offsets
// (`design/intrinsics/heap-layout.md` §1). This module reads them; it does not restate them.
use crate::vec_runtime::{CAP_OFFSET, DATA_PTR_OFFSET, LEN_OFFSET};

// ---------------------------------------------------------------------------
// Heap field access
// ---------------------------------------------------------------------------

// ADT field geometry from its owner, `alloc::HeapAdt`. `isize` so they feed
// `heap_access`'s offset type directly, so the conversion happens once, here.
const TAG_OFFSET: isize = HeapAdt::TAG_OFFSET as isize;
const FIELD0_OFFSET: isize = HeapAdt::field_offset(0) as isize;
const FIELD1_OFFSET: isize = HeapAdt::field_offset(1) as isize;
const CLOSURE_DROP_GLUE_OFFSET: isize = HeapClosure::DROP_GLUE_PTR_OFFSET as isize;
const PURE_WITNESS_OFFSET: isize = HeapHeader::SIZE as isize + IO_PURE_GLUE_OFFSET as isize;
const _: () = assert!(PURE_WITNESS_OFFSET == FIELD1_OFFSET);

/// What an ABI-10 `Pure` node's witness word says field 0 owes: nothing
/// (`Scalar`), or one counted reference discharged by the named `drop<T>` glue.
/// `1` is reserved and emitted by nothing; it decodes to its own named variant
/// so the reserved word can never become a call target (§6.1).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PurePayloadWitness {
    Scalar,
    Reserved,
    Owned(i64),
}

impl PurePayloadWitness {
    fn decode(raw: i64) -> Self {
        match raw {
            0 => Self::Scalar,
            1 => Self::Reserved,
            glue => Self::Owned(glue),
        }
    }
}

/// Read a published `Pure` node's payload witness.
///
/// A published node is immutable (§1 invariant 6): both words are written only
/// while the node is fresh and unpublished, so this is a plain field read under
/// the `Pure` arm — there is no modification order to linearise.
///
/// # Safety
/// `ptr` must be a live `IO_TAG_PURE` node using the ABI-10 three-word payload.
pub(crate) unsafe fn pure_payload_witness(ptr: i64) -> PurePayloadWitness {
    // SAFETY: the caller establishes the Pure shape before this offset is
    // formed; ABI 10 makes the witness an aligned i64 at absolute offset 32.
    PurePayloadWitness::decode(unsafe { heap_access::read_i64(ptr, PURE_WITNESS_OFFSET) })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IoTag {
    Pure,
    Effect,
    Bind,
    Par,
    EffectPoll,
    Launch,
    Select,
    Unknown(i64),
}

impl IoTag {
    fn decode(raw: i64) -> Self {
        match raw {
            IO_TAG_PURE => Self::Pure,
            IO_TAG_EFFECT => Self::Effect,
            IO_TAG_BIND => Self::Bind,
            IO_TAG_PAR => Self::Par,
            IO_TAG_EFFECT_POLL => Self::EffectPoll,
            IO_TAG_LAUNCH => Self::Launch,
            IO_TAG_SELECT => Self::Select,
            other => Self::Unknown(other),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SexpTag {
    Int,
    Float,
    Bool,
    Str,
    Sym,
    List,
    Bracket,
    Annotated,
    Unknown(i64),
}

impl SexpTag {
    fn decode(raw: i64) -> Self {
        match raw {
            TAG_SEXP_INT => Self::Int,
            TAG_SEXP_FLOAT => Self::Float,
            TAG_SEXP_BOOL => Self::Bool,
            TAG_SEXP_STR => Self::Str,
            TAG_SEXP_SYM => Self::Sym,
            TAG_SEXP_LIST => Self::List,
            TAG_SEXP_BRACKET => Self::Bracket,
            TAG_SEXP_ANNOTATED => Self::Annotated,
            other => Self::Unknown(other),
        }
    }
}

/// The tag an `SList` block stores. `SNil` held as a block has no fields.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SListTag {
    Nil,
    Cons,
    Unknown(i64),
}

impl SListTag {
    fn decode(raw: i64) -> Self {
        match raw {
            TAG_SNIL => Self::Nil,
            TAG_SCONS => Self::Cons,
            other => Self::Unknown(other),
        }
    }
}

#[derive(Clone, Copy)]
enum SexpFieldKind {
    Shallow,
    SList,
    Sexp,
}

#[derive(Clone, Copy)]
struct SexpField {
    offset: isize,
    kind: SexpFieldKind,
}

const NO_SEXP_FIELDS: &[SexpField] = &[];
const SHALLOW_SEXP_FIELD: &[SexpField] = &[SexpField {
    offset: FIELD0_OFFSET,
    kind: SexpFieldKind::Shallow,
}];
const SLIST_SEXP_FIELD: &[SexpField] = &[SexpField {
    offset: FIELD0_OFFSET,
    kind: SexpFieldKind::SList,
}];
const ANNOTATED_SEXP_FIELDS: &[SexpField] = &[
    SexpField {
        offset: FIELD0_OFFSET,
        kind: SexpFieldKind::Sexp,
    },
    SexpField {
        offset: FIELD1_OFFSET,
        kind: SexpFieldKind::Sexp,
    },
];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IoDisposition {
    Structural,
    SpineTransferred,
}

#[derive(Clone, Copy)]
enum IoFieldKind {
    IoTree,
    Closure,
    InlineIoBranches,
    IoBranchVec,
    /// A payload whose discharge is named by the node's own witness word — the
    /// `Pure` payload (§6.1). Declared only for `Pure`, under both dispositions.
    GlueWitnessedPayload,
    /// The platform-owned thunk of an `Effect` node, discharged through
    /// `cranelisp_platform::drop_effect_thunk` (§6.2). Declared only for
    /// `Effect`, under both dispositions.
    EffectThunk,
}

#[derive(Clone, Copy)]
struct IoField {
    offset: isize,
    kind: IoFieldKind,
}

const NO_IO_FIELDS: &[IoField] = &[];
const PURE_FIELDS: &[IoField] = &[IoField {
    offset: FIELD0_OFFSET,
    kind: IoFieldKind::GlueWitnessedPayload,
}];
const EFFECT_FIELDS: &[IoField] = &[IoField {
    offset: FIELD0_OFFSET,
    kind: IoFieldKind::EffectThunk,
}];
const BIND_FIELDS: &[IoField] = &[
    IoField {
        offset: FIELD0_OFFSET,
        kind: IoFieldKind::IoTree,
    },
    IoField {
        offset: FIELD1_OFFSET,
        kind: IoFieldKind::Closure,
    },
];
const PAR_FIELDS: &[IoField] = &[IoField {
    offset: FIELD0_OFFSET,
    kind: IoFieldKind::InlineIoBranches,
}];
const POLL_FIELDS: &[IoField] = &[IoField {
    offset: FIELD0_OFFSET,
    kind: IoFieldKind::Closure,
}];
const LAUNCH_FIELDS: &[IoField] = &[IoField {
    offset: FIELD0_OFFSET,
    kind: IoFieldKind::IoTree,
}];
const SELECT_FIELDS: &[IoField] = &[IoField {
    offset: FIELD0_OFFSET,
    kind: IoFieldKind::IoBranchVec,
}];

// The raw `*(base + off)` primitive is `heap_access::{read_i64, write_i64}` —
// the single mechanical owner (`design/intrinsics/diagnostic-modes.md` §9);
// every read below goes through it. `heap_access` does NOT own the header layout (`HeapHeader`) nor the
// Vec layout (`vec_runtime`) nor the consuming dec sequences (per-module by
// design) — only the accessor.

/// Transfer one owned field from a parent whose last-reference decrement and
/// Acquire fence have completed.
fn owned_field(base: i64, offset: isize) -> Owned {
    // SAFETY: callers use the closed field tables only after becoming the sole
    // owner of `base`; destroying that parent transfers this field reference.
    let raw = unsafe { heap_access::read_i64(base, offset) };
    // SAFETY: the parent transfer above supplies exactly the owned reference
    // adopted here. A field holding a tag of its type is a valid owned value.
    unsafe { Owned::from_abi(raw) }
}

/// Atomically decrement the RC at `ptr` with Release ordering.
/// Returns the OLD RC value.
///
/// # Safety
/// `ptr` must be a valid heap pointer with `rc > 0`.
#[inline]
unsafe fn atomic_dec_rc(ptr: i64) -> i64 {
    // A3 PREcheck (design §7.5): the env-gated seam validation runs FIRST — before
    // the `fetch_sub` below and before the always-on debug twin. This is the funnel
    // every recursive drop-glue leaf routes through, so the recursive-free seams
    // inherit validation-before-mutation. Callers pass a block. Off ⇒ one
    // cached bool load (byte-identical-off).
    crate::diagnostics::seam_precheck(ptr, "atomic_dec_rc (drop glue)");
    // Stale-dec localization (A3, `design/intrinsics/diagnostic-modes.md` §5): a
    // dec of an already-freed (stale) heap pointer writes
    // into reclaimed/reused memory (the atomic fetch_sub clobbers a smallbin chunk's
    // freelist pointer) — the UAF-write that surfaces later as `free(): chunks in
    // smallbin corrupted`. Validate liveness at the dec point so we abort AT the
    // stale dec, not tens of allocations later. Layout-neutral (side-table read).
    #[cfg(debug_assertions)]
    debug_assert!(
        alloc::is_live(ptr as usize),
        "STALE RC DEC (drop glue): dec of non-live heap pointer {ptr:#x} — this heap \
         value was already freed and its memory reclaimed; the dec corrupts the \
         reused chunk. (FIXME 0494 bug #2 — free-ownership defect on launched teardown.)"
    );
    // S99 Wave 0 instrumentation + non-atomic-RC probe (byte-identical-off).
    // See `crate::rc` for the switch contract; both gates are cached env reads.
    if rc::rc_stats_enabled() {
        rc::tally_rc_dec();
    }
    let old = if rc::nonatomic_rc_enabled() {
        // S99 measurement-only: NON-ATOMIC dec — UNSOUND above one worker.
        // SAFETY: caller guarantees ptr is a valid heap base with rc > 0.
        unsafe { rc::nonatomic_rc_rmw(ptr, -1) }
    } else {
        // SAFETY: this fn's `# Safety` contract requires `ptr` be a valid heap
        // base with `rc > 0`; every caller passes a block, so `ptr` is a real
        // allocation base. `RC_OFFSET` (8) lies
        // inside the 16-byte header that `alloc::alloc_with_rc` writes on every
        // allocation, and the base is 8-aligned, so the cell is a valid,
        // correctly-aligned `AtomicI64`. The borrow lives only for the
        // `fetch_sub` below — no other reference to the cell is created here,
        // and concurrent decs go through the same atomic.
        let rc_ptr = unsafe {
            &*((ptr as *const u8).add(HeapHeader::RC_OFFSET as usize) as *const AtomicI64)
        };
        rc_ptr.fetch_sub(1, Ordering::Release)
    };
    debug_assert!(
        old > 0,
        "RC underflow in drop glue: ptr={ptr:#x} had rc={old} before decrement"
    );
    // A3 release-gate (safety-invariants §5): the underflow half fires in the
    // release/`--link` lane too — this is the funnel every recursive drop-glue
    // leaf routes through, so the recursive-free seams inherit it.
    // Under M2 scrub a stale dec reads a poisoned (wild-negative) rc.
    if crate::diagnostics::rc_check_release_enabled() && old <= 0 {
        crate::diagnostics::seam_hard_fail(&format!(
            "atomic_dec_rc (drop glue): dec of ptr {ptr:#x} with rc={old} <= 0 (stale/poisoned dec)"
        ));
    }
    rc::rc_trace("dec", ptr, old - 1);
    old
}

// ---------------------------------------------------------------------------
// Sexp and SList release (`design/intrinsics/ownership-and-disposal.md` §5.1)
// ---------------------------------------------------------------------------

/// Consume an `SList` (an `SCons` chain of `Sexp` heads ending in `SNil`).
///
/// Releases the caller's one reference; on the last reference, everything the
/// chain solely owns is released too. `handle` holds an `SList` value, read as
/// `SLIST_REPR` says: the `SNil` tag is a no-op, and a block's stored tag
/// decides its fields. Stack use does not grow with the value's nesting depth
/// or length.
pub fn consume_slist(handle: Owned) {
    if let Some(item) = slist_item(handle) {
        release_walk(item);
    }
}

/// Consume a `Sexp` (tag-dispatched; releases its declared fields on the last
/// reference — see `sexp_fields`).
///
/// `handle` holds a block: every `Sexp` constructor has a field. Stack use
/// does not grow with the value's nesting depth.
pub fn consume_sexp(handle: Owned) {
    release_walk(ReleaseItem::Sexp(handle));
}

/// One pending release: exactly one owned reference to a block of the named
/// family. An `SList` item is never the `SNil` tag (`slist_item`).
enum ReleaseItem {
    Sexp(Owned),
    SList(Owned),
}

/// The one `Sexp`/`SList` teardown walk. Children become items rather than
/// calls: the first child a node yields is the next item, later ones are
/// deferred, so the deferred stack holds at most one item per open level.
fn release_walk(first: ReleaseItem) {
    let mut next = Some(first);
    let mut deferred: Vec<ReleaseItem> = Vec::new();
    #[cfg(test)]
    let mut peak = 0;
    while let Some(item) = next.take().or_else(|| deferred.pop()) {
        let mut queue = |child: Option<ReleaseItem>| {
            let Some(child) = child else { return };
            if next.is_none() {
                next = Some(child);
            } else {
                deferred.push(child);
            }
        };
        match item {
            ReleaseItem::Sexp(handle) => {
                let Some(ptr) = take_last_reference(handle) else {
                    continue;
                };
                // SAFETY: the zero-observing decrement and Acquire fence make
                // this walk the sole owner of the still-allocated node. Every
                // Sexp node carries its tag directly after the header.
                let tag = SexpTag::decode(unsafe { heap_access::read_i64(ptr, TAG_OFFSET) });
                if let SexpTag::Unknown(unknown) = tag
                    && crate::diagnostics::rc_check_release_enabled()
                {
                    crate::diagnostics::seam_hard_fail(&format!(
                        "consume_sexp: unknown Sexp tag {unknown} at ptr {ptr:#x}"
                    ));
                }
                for field in sexp_fields(tag) {
                    let value = owned_field(ptr, field.offset);
                    match field.kind {
                        SexpFieldKind::Shallow => rc::consume_shallow(value),
                        SexpFieldKind::SList => queue(slist_item(value)),
                        SexpFieldKind::Sexp => queue(Some(ReleaseItem::Sexp(value))),
                    }
                }
                // SAFETY: this walk dropped the last reference and no other
                // holder can observe the node; the Acquire fence orders prior
                // owners' writes before the free. Every field the decoded tag
                // declares has moved out; unknown tags declare none.
                unsafe { alloc::dealloc(ptr as *mut u8) };
            }
            ReleaseItem::SList(handle) => {
                let Some(ptr) = take_last_reference(handle) else {
                    continue;
                };
                // SAFETY: as for the Sexp node above; every SList block
                // carries its tag directly after the header.
                let tag = SListTag::decode(unsafe { heap_access::read_i64(ptr, TAG_OFFSET) });
                match tag {
                    SListTag::Cons => {
                        queue(Some(ReleaseItem::Sexp(owned_field(ptr, FIELD0_OFFSET))));
                        queue(slist_item(owned_field(ptr, FIELD1_OFFSET)));
                    }
                    SListTag::Nil => {}
                    SListTag::Unknown(unknown) => {
                        if crate::diagnostics::rc_check_release_enabled() {
                            crate::diagnostics::seam_hard_fail(&format!(
                                "consume_slist: unknown SList tag {unknown} at ptr {ptr:#x}"
                            ));
                        }
                    }
                }
                // SAFETY: as for the Sexp node above; a cons cell's head and
                // tail have moved out, and SNil and unknown tags declare none.
                unsafe { alloc::dealloc(ptr as *mut u8) };
            }
        }
        #[cfg(test)]
        {
            peak = peak.max(deferred.len());
        }
    }
    #[cfg(test)]
    RELEASE_PEAK.with(|cell| cell.set(peak));
}

/// The walk's item for an `SList` value, or `None` for the `SNil` tag, whose
/// release is a no-op.
fn slist_item(handle: Owned) -> Option<ReleaseItem> {
    match handle.as_borrowed().classify(SLIST_REPR) {
        SumWord::Tag(_) => {
            let _ = handle.into_raw();
            None
        }
        SumWord::Block => Some(ReleaseItem::SList(handle)),
    }
}

/// Release `handle`'s reference to a block. Returns the node when that was the
/// last reference, after the Acquire fence that makes the caller its sole
/// owner; otherwise the node's fields stay with their other holders.
fn take_last_reference(handle: Owned) -> Option<i64> {
    let ptr = handle.into_raw();
    // SAFETY: `ptr` names a live block whose one reference `handle`
    // transferred here.
    if unsafe { atomic_dec_rc(ptr) } != 1 {
        return None;
    }
    std::sync::atomic::fence(Ordering::Acquire);
    Some(ptr)
}

#[cfg(test)]
thread_local! {
    static RELEASE_PEAK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The deferred-stack peak of this thread's most recent `Sexp`/`SList` release.
#[cfg(test)]
fn last_release_peak() -> usize {
    RELEASE_PEAK.with(std::cell::Cell::get)
}

fn sexp_fields(tag: SexpTag) -> &'static [SexpField] {
    match tag {
        SexpTag::Int | SexpTag::Float | SexpTag::Bool | SexpTag::Unknown(_) => NO_SEXP_FIELDS,
        SexpTag::Str | SexpTag::Sym => SHALLOW_SEXP_FIELD,
        SexpTag::List | SexpTag::Bracket => SLIST_SEXP_FIELD,
        SexpTag::Annotated => ANNOTATED_SEXP_FIELDS,
    }
}

// ---------------------------------------------------------------------------
// Vec consumption
// ---------------------------------------------------------------------------

/// Consume a Vec whose elements are released via `elem_consume`.
///
/// On last ref: walk `len` live elements, call `elem_consume` on each;
/// free the data buffer with the stdlib allocator; dealloc the Vec struct.
///
/// `handle` must hold a live Vec struct block. The element consume function
/// must be safe to call on the in-Vec i64 values.
pub fn consume_vec_with(handle: Owned, elem_consume: fn(Owned)) {
    let ptr = handle.into_raw();
    // SAFETY: `atomic_dec_rc` requires a valid heap base with `rc > 0`; `ptr`
    // is a live Vec-struct base per this fn's contract. This call releases the
    // caller's reference.
    let old_rc = unsafe { atomic_dec_rc(ptr) };
    if old_rc != 1 {
        return;
    }
    std::sync::atomic::fence(Ordering::Acquire);

    // SAFETY (whole block): reached only on the last-ref path (`old_rc == 1`),
    // so this thread is the sole owner of a still-allocated Vec struct — the dec
    // does not free; the `alloc::dealloc` at the foot of this block is the one
    // free — and the Acquire fence above orders every prior owner's stores
    // before the reads. Per this fn's `# Safety` contract the base is a Vec
    // struct `[header | len@16 | cap@24 | data_ptr@32]` (`vec_runtime`'s locked
    // offsets), so the three reads are in bounds and 8-aligned. `data` is the
    // `cap * 8` element buffer that struct exclusively owns, so `data.add(i)`
    // for `i < len <= cap` stays inside it; the caller's contract makes
    // `elem_consume` safe on those in-Vec i64s. Both frees are the matching
    // deallocations for the Vec's two allocations (`free_data_buffer` takes the
    // same `data`/`cap` pair just read from the struct; `dealloc` takes the
    // `alloc_with_rc` base), each executed exactly once on this sole-owner path.
    unsafe {
        let base = ptr as *mut u8;
        // Layout authority: `vec_runtime`'s locked offsets. Mechanical access:
        // `heap_access`. Neither is restated here (`design/intrinsics/diagnostic-modes.md` §9).
        let len = heap_access::read_i64(ptr, LEN_OFFSET as isize);
        let cap = heap_access::read_i64(ptr, CAP_OFFSET as isize);
        let data = heap_access::read_i64(ptr, DATA_PTR_OFFSET as isize) as *mut i64;
        crate::vec_runtime::debug_assert_live_buffer(data as *const i64, cap, "consume_vec_with");

        for i in 0..len as usize {
            // SAFETY: on this last-reference path the Vec transfers its live
            // element reference to the callback before freeing the buffer.
            let elem = Owned::from_abi(*data.add(i));
            elem_consume(elem);
        }

        // Free the data buffer (plain allocation, not tracked by alloc_with_rc)
        // through the SINGLE vec-data-buffer free path (Principle 7), so the debug
        // untracked-buffer double-free guard sees this crossing too.
        crate::vec_runtime::free_data_buffer(data, cap, "consume_vec_with");

        alloc::dealloc(base);
    }
}

/// Consume a Vec of heap Strings (elements are consumed via `rc::consume_shallow`).
pub fn consume_vec_of_string(handle: Owned) {
    consume_vec_with(handle, rc::consume_shallow);
}

// ---------------------------------------------------------------------------
// IO tree consumption
// ---------------------------------------------------------------------------

/// Consume an IO ADT tree.
///
/// On the last reference, every field the node's tag declares is discharged
/// (`ownership-and-disposal.md` §6 table) and the node is freed, through this
/// thread's release drain, so stack use does not grow with the tree's depth.
///
/// `handle` must hold a live IO node block.
pub fn consume_io_tree(handle: Owned) {
    let Some(ptr) = take_last_reference(handle) else {
        return;
    };
    drain_discharge(ptr, free_io_node);
}

fn io_fields(tag: IoTag, disposition: IoDisposition) -> &'static [IoField] {
    match (tag, disposition) {
        // `Pure`'s payload and `Effect`'s thunk are never transferred out of
        // the node, so both dispositions discharge them (§6.1, §6.2).
        (IoTag::Pure, _) => PURE_FIELDS,
        (IoTag::Effect, _) => EFFECT_FIELDS,
        (IoTag::Unknown(_), _) => NO_IO_FIELDS,
        (IoTag::Bind, IoDisposition::Structural) => BIND_FIELDS,
        (IoTag::Bind, IoDisposition::SpineTransferred) => NO_IO_FIELDS,
        (IoTag::Par, _) => PAR_FIELDS,
        (IoTag::EffectPoll, _) => POLL_FIELDS,
        (IoTag::Launch, _) => LAUNCH_FIELDS,
        (IoTag::Select, _) => SELECT_FIELDS,
    }
}

fn discharge_io_field(ptr: i64, field: IoField) {
    match field.kind {
        IoFieldKind::IoTree => {
            // SAFETY: the closed tag-to-field table names an in-bounds word for
            // the decoded node shape; the last-reference fence has completed.
            let value = owned_field(ptr, field.offset);
            consume_io_tree(value);
        }
        IoFieldKind::Closure => {
            // SAFETY: same table-owned shape guarantee as the `IoTree` arm.
            let value = owned_field(ptr, field.offset);
            consume_closure(value);
        }
        IoFieldKind::InlineIoBranches => {
            // SAFETY: this kind is declared only for Par: `field.offset` is its
            // count word and the allocation carries exactly that many
            // `(branch, result-disposer)` pairs from `FIELD1_OFFSET`.
            let count = unsafe { heap_access::read_i64(ptr, field.offset) } as usize;
            for index in 0..count {
                // SAFETY: `index < count`; see the Par layout guarantee above.
                let branch = owned_field(ptr, FIELD1_OFFSET + (index as isize) * 16);
                consume_io_tree(branch);
            }
        }
        IoFieldKind::IoBranchVec => {
            // SAFETY: this kind is declared only for Select, whose field 0 is
            // the branch-carrier `Vec (IO a)`.
            let value = owned_field(ptr, field.offset);
            consume_vec_with(value, consume_io_tree);
        }
        IoFieldKind::GlueWitnessedPayload => {
            // SAFETY: this kind is declared only for Pure, whose ABI-10 payload
            // sits at `field.offset` with its witness in the following word.
            match unsafe { pure_payload_witness(ptr) } {
                PurePayloadWitness::Owned(glue) => {
                    // SAFETY: the same table-owned shape guarantee.
                    let payload = unsafe { heap_access::read_i64(ptr, field.offset) };
                    // SAFETY: every witness that is neither `0` nor the reserved
                    // `1` is the canonical backend-generated `drop<T>` entry for
                    // the payload's concrete type, with ABI `(i64) -> ()`.
                    let drop_payload: extern "C" fn(i64) =
                        unsafe { std::mem::transmute(glue as *const ()) };
                    drop_payload(payload);
                }
                PurePayloadWitness::Scalar => {}
                // The §4 `Unknown` precedent: discharge nothing, and report
                // under the existing gate rather than calling a reserved word.
                PurePayloadWitness::Reserved => {
                    if crate::diagnostics::rc_check_release_enabled() {
                        crate::diagnostics::seam_hard_fail(&format!(
                            "free_io_node: reserved Pure payload witness at ptr {ptr:#x}"
                        ));
                    }
                }
            }
        }
        IoFieldKind::EffectThunk => {
            // SAFETY: the same table-owned shape guarantee as the `IoTree` arm.
            let thunk = unsafe { heap_access::read_i64(ptr, field.offset) };
            // SAFETY: every `Effect` node is built by `CLIO::effect*`, whose
            // thunk word stays live until this, its one discharge. The node's
            // count has reached zero, so no lane can still force it.
            unsafe { cranelisp_platform::drop_effect_thunk(thunk) };
        }
    }
}

/// Release the fields and allocation of an IO node whose RC has reached zero.
///
/// The caller must have completed the Release decrement and Acquire fence. This
/// is the sole IO-node teardown tail; it performs no RC operation on `ptr`.
fn free_io_node_with_disposition(ptr: i64, disposition: IoDisposition) {
    // SAFETY: the caller guarantees `ptr` is the still-allocated, solely-owned
    // IO node after the zero-observing decrement and Acquire fence. Every node
    // has the tag word directly after its heap header.
    let raw_tag = unsafe { heap_access::read_i64(ptr, TAG_OFFSET) };
    let tag = IoTag::decode(raw_tag);

    if let IoTag::Unknown(unknown) = tag {
        if crate::diagnostics::rc_check_release_enabled() {
            crate::diagnostics::seam_hard_fail(&format!(
                "free_io_node: unknown IO tag {unknown} at ptr {ptr:#x}"
            ));
        }
    }

    for field in io_fields(tag, disposition) {
        discharge_io_field(ptr, *field);
    }

    // SAFETY: `ptr` is still allocated and solely owned; every declared field
    // has now been discharged. Unknown tags retain the conservative historical
    // direction: no field is touched before the outer node is freed.
    unsafe { alloc::dealloc(ptr as *mut u8) };
}

/// Backend-callable structural teardown tail for an IO node at RC zero.
///
/// # Safety
/// The caller must have decremented `ptr` from RC 1 to 0 and completed an
/// Acquire fence. `ptr` must still name the allocated IO node.
#[unsafe(export_name = "runtime/free_io_node")]
pub(crate) extern "C" fn free_io_node(ptr: i64) {
    free_io_node_with_disposition(ptr, IoDisposition::Structural);
}

// ---------------------------------------------------------------------------
// The release drain (`ownership-and-disposal.md` §4.1, row DG-1)
// ---------------------------------------------------------------------------

/// Releases what a block at count zero owns, then frees it.
pub(crate) type Discharge = extern "C" fn(i64);

#[derive(Clone, Copy)]
struct PendingDischarge {
    block: i64,
    discharge: Discharge,
}

type DrainRecord = Vec<PendingDischarge>;

std::thread_local! {
    /// The record of this thread's active drain, or null. Const-initialised
    /// with no destructor, so it is readable at every point of the thread's
    /// life, its teardown included.
    static ACTIVE_DRAIN: std::cell::Cell<*mut DrainRecord> =
        const { std::cell::Cell::new(std::ptr::null_mut()) };
}

/// The outermost drain's extent: restores the thread's previous cell value on
/// exit, before the record it published is freed.
struct DrainExtent {
    previous: *mut DrainRecord,
}

impl Drop for DrainExtent {
    fn drop(&mut self) {
        ACTIVE_DRAIN.set(self.previous);
    }
}

/// Run `discharge(block)` on this thread before the outermost drain returns.
///
/// With no drain active on the thread, this call is the drain: it runs the
/// discharge, then every pair recorded meanwhile, last recorded first, and
/// returns when none remain. With a drain active, it records the pair and
/// returns at once. The drain reads nothing of `block`; the caller has taken
/// its count to zero and fenced, or hands a word its `discharge` owns.
#[unsafe(export_name = "runtime/drain_discharge")]
pub(crate) extern "C" fn drain_discharge(block: i64, discharge: Discharge) {
    let pending = PendingDischarge { block, discharge };
    match ACTIVE_DRAIN.try_with(std::cell::Cell::get) {
        Ok(active) if active.is_null() => run_drain(pending),
        Ok(active) => {
            // SAFETY: a non-null cell names the outermost drain's live record
            // on this thread (`run_drain`), which holds no reference to it
            // across a discharge call, so this is the only one.
            let record = unsafe { &mut *active };
            record.push(pending);
            #[cfg(test)]
            DRAIN_PEAK.set(DRAIN_PEAK.get().max(record.len()));
        }
        Err(_) => discharge(block),
    }
}

fn run_drain(first: PendingDischarge) {
    let mut record = DrainRecord::new();
    let record: *mut DrainRecord = &mut record;
    let _extent = DrainExtent {
        previous: ACTIVE_DRAIN.replace(record),
    };
    #[cfg(test)]
    DRAIN_PEAK.set(0);
    let mut next = Some(first);
    while let Some(PendingDischarge { block, discharge }) = next {
        discharge(block);
        // SAFETY: `record` is this frame's live record; the borrow ends
        // before the next discharge, which may append through the cell.
        next = unsafe { (*record).pop() };
    }
}

#[cfg(test)]
std::thread_local! {
    static DRAIN_PEAK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The record peak of this thread's most recent outermost drain.
#[cfg(test)]
fn last_drain_peak() -> usize {
    DRAIN_PEAK.get()
}

// ---------------------------------------------------------------------------
// Spine-transferred IO-node release (ownership-and-disposal.md §6, §7)
// ---------------------------------------------------------------------------

/// Release the trampoline's reference to a fresh IO node under the
/// `SpineTransferred` disposition.
///
/// On the last reference the node goes through the same teardown tail as
/// `consume_io_tree`, discharging the fields the `SpineTransferred` column of
/// the `ownership-and-disposal.md` §6 table declares; that column differs from
/// the `Structural` walk only in skipping `Bind`'s two fields. This is not
/// `rc::consume_shallow`, which discharges no fields.
///
/// `handle` must hold a live IO node block. Every field its tag declares as
/// *transferred* — `Bind`'s
/// inner and continuation, the only such fields — must already have been
/// re-owned elsewhere. Fields the node still owns are not part of that
/// assertion: a `Pure` payload and an `Effect` thunk are never transferred,
/// are still owned through this pointer, and are discharged here by the same
/// declared field the structural walk discharges (`ownership-and-disposal.md`
/// §6.1, §6.2).
pub fn dec_shallow_io(handle: Owned) {
    let ptr = handle.into_raw();
    // SAFETY: `atomic_dec_rc` requires a valid heap base with `rc > 0`; `ptr`
    // is a live IO node per this fn's contract. This call releases the
    // caller's one reference.
    let old_rc = unsafe { atomic_dec_rc(ptr) };
    if old_rc != 1 {
        return; // other references remain; outer allocation stays live.
    }
    std::sync::atomic::fence(Ordering::Acquire);
    free_io_node_with_disposition(ptr, IoDisposition::SpineTransferred);
}

// ---------------------------------------------------------------------------
// Closure consumption
// ---------------------------------------------------------------------------

/// Consume a closure: on the last reference, its capture glue releases each
/// counted capture and the box is freed.
///
/// A box with capture glue is discharged through this thread's release drain,
/// so a chain of closures capturing closures releases at any depth. This
/// mirrors the backend's closure release.
///
/// `handle` must hold a live closure block.
pub fn consume_closure(handle: Owned) {
    let Some(ptr) = take_last_reference(handle) else {
        return;
    };
    // SAFETY: this thread holds the last reference to a live closure; every
    // closure has the `HeapClosure` layout, whose glue word is in bounds.
    if unsafe { heap_access::read_i64(ptr, CLOSURE_DROP_GLUE_OFFSET) } == 0 {
        // SAFETY: the last reference is released and the box owns nothing.
        unsafe { alloc::dealloc(ptr as *mut u8) };
    } else {
        drain_discharge(ptr, discharge_closure);
    }
}

/// The closure discharge: call the box's capture glue, then free the box.
extern "C" fn discharge_closure(ptr: i64) {
    // SAFETY: the drain hands over a closure box at count zero whose glue word
    // `consume_closure` read as non-zero.
    let glue = unsafe { heap_access::read_i64(ptr, CLOSURE_DROP_GLUE_OFFSET) };
    // SAFETY: a non-zero glue word is the backend-generated capture glue,
    // `extern "C" fn(i64)`, whose code lives as long as the module that built
    // the closure, which outlives the release in progress.
    let release_captures: extern "C" fn(i64) = unsafe { std::mem::transmute(glue as *const ()) };
    release_captures(ptr);
    // SAFETY: the captures are released; the box is solely owned at count zero.
    unsafe { alloc::dealloc(ptr as *mut u8) };
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests;

// ---------------------------------------------------------------------------
// RC balance (`design/intrinsics/ownership-and-disposal.md` §8)
// ---------------------------------------------------------------------------
//
// "alloc count == dealloc count for every category of heap value", asserted at
// the runtime allocator, where the counters (`crate::alloc`) and the drop glue
// (this module) live. The language-observable property is the e2e tier's
// (`tests/spec_12_runtime.rs`).
//
// These tests assemble each named heap-value category with the real runtime
// alloc + the real drop-glue consumers, then assert EXACT parity through the
// shared `assert_balanced` helper — the crate-internal analogue of the legacy
// `assert_rc_balanced`. They are stronger than the legacy `>=` checks: a leak
// (alloc without matching dealloc) OR a double-free (extra dealloc) fails the
// equality. Representatives, one per heap-value category:
//
//   - ADT heap field freed with container (product + sum)         [rc_balance_adt_*]
//   - String alloc/dealloc balance (via the Sexp/SList carriers)  [rc_balance_string_*]
//   - Closure environment freed (single + multiple capture)       [rc_balance_closure_*]
//   - Vec COW preserves alloc count when both buffers freed        [rc_balance_vec_cow]
//   - Nested ADT (Sexp-list-of-Sexp) recursive RC                 [rc_balance_nested]
//   - Lambda unused-heap-param freed (consuming convention)       [rc_balance_consume_*]

#[cfg(test)]
mod rc_balance;
