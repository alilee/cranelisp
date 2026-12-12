//! Runtime execution tracing for the `(trace ...)` special form
//! (`design/intrinsics/trace-runtime.md`; BC §4b invariant 12).
//!
//! A trace form is one bracket: [`cranelisp_trace_begin`], a
//! [`cranelisp_trace_swap_got`] per covered GOT, the body, the
//! [`cranelisp_trace_restore_got`]s, then one `cranelisp_collect_trace_*`.
//! `begin` decides once whether the form records and returns the
//! [`TraceForm`] the form's swaps and collect read. A thread records exactly
//! when it holds the trace role, which only a recording form's begin takes and
//! only its collect releases, and only the role holder touches the trace
//! stack. A wrapper hands each argument and its result to the runtime once,
//! through the `cranelisp_trace_param_*` and `cranelisp_trace_exit_*` entries,
//! which render a value only on the recording thread.
//!
//! The `TraceCall` layout and its consumer, [`consume_trace_call`], live here
//! with the rest of the trace machinery; the `drop` module does not reference
//! them (`tracing.md` §4.1). Heap values use the base-pointer convention
//! (Decision 10): `[alloc_size | rc | tag | field0 | field1 | ...]`.

use std::cell::Cell;
use std::ptr::{self, NonNull};
use std::sync::Mutex;
use std::sync::atomic::{AtomicI64, AtomicU64, Ordering};
use std::time::Instant;

use cranelisp_types::{GOT_TABLE_SIZE, HeapHeader, SLIST_REPR, SumRepr, SumWord};

use crate::alloc::{HeapAdt, alloc_with_rc};
use crate::handle::{Borrowed, Owned};
use crate::heap_string::alloc_owned_string;
use crate::trace_format::{render_bool, render_described, render_float, render_int};
use crate::{alloc as intrinsics_alloc, rc as intrinsics_rc};

pub use crate::trace_format::{DescriptorKind, DisplayDescriptor};

/// Lock the trace stack, recovering from mutex poisoning: a poisoned state
/// means only that a frame was partially built.
fn lock_trace_stack() -> std::sync::MutexGuard<'static, Vec<TraceFrame>> {
    TRACE_STACK.lock().unwrap_or_else(|e| e.into_inner())
}

// ADT offsets as this module's `usize` reads take them (`alloc::HeapAdt`).
const TAG_OFFSET: usize = HeapAdt::TAG_OFFSET as usize;
const FIELD0_OFFSET: usize = HeapAdt::field_offset(0) as usize;
const FIELD1_OFFSET: usize = HeapAdt::field_offset(1) as usize;

// TraceCall ADT constructor tag (single constructor)
const TAG_TRACE_CALL: i64 = 0;

// SList constructor tags (from cranelisp_types)
const TAG_SNIL: i64 = cranelisp_types::TAG_SNIL;
const TAG_SCONS: i64 = cranelisp_types::TAG_SCONS;

const ROOT_NAME: &str = "::trace::";
const UNTRACED_NAME: &str = "::untraced::";

// ── The trace role ───────────────────────────────────────────────────────────

/// ID of the thread currently holding the trace role. 0 = no active trace.
static TRACE_THREAD_ID: AtomicU64 = AtomicU64::new(0);

/// Counter used to assign unique IDs to threads.
/// Starts at 1 so that 0 means "no owner".
static THREAD_ID_COUNTER: AtomicU64 = AtomicU64::new(1);

thread_local! {
    /// Stable, unique ID for the current thread. Assigned once on first
    /// access. CRITICAL: Must use a counter, NOT stack address (stack
    /// addresses differ across call depths on the same thread, causing CAS
    /// failures).
    static THIS_THREAD_ID: u64 = THREAD_ID_COUNTER.fetch_add(1, Ordering::Relaxed);

    /// The unrecorded forms open on this thread, from each one's begin to its
    /// collect. While any is open, a form this thread begins is unrecorded
    /// (S124-Q18). Only begin reads it.
    static OPEN_UNRECORDED: Cell<usize> = const { Cell::new(0) };
}

fn current_thread_id() -> u64 {
    THIS_THREAD_ID.with(|&id| id)
}

/// Whether the calling thread holds the trace role, and so records
/// (`tracing.md` §4.2). The one reader of the role word for enter, the param
/// and exit entries, and spark admission.
///
/// A relaxed load suffices: only this thread writes its own id into the word
/// or clears it, and a stale view of another thread's change reads 0 or a
/// foreign id, both "not recording".
pub(crate) fn this_thread_records() -> bool {
    TRACE_THREAD_ID.load(Ordering::Relaxed) == current_thread_id()
}

// ── Trace stack ───────────────────────────────────────────────────────────────

/// An open call or root, owning what it has recorded. Every frame is consumed
/// into exactly one `TraceCall`.
struct TraceFrame {
    name: String,
    /// Rendered argument Strings, in order.
    params: Vec<Owned>,
    start: Instant,
    /// Completed `TraceCall`s, in call order.
    children: Vec<Owned>,
}

impl TraceFrame {
    fn open(name: String, start: Instant) -> Self {
        TraceFrame {
            name,
            params: vec![],
            start,
            children: vec![],
        }
    }
}

static TRACE_STACK: Mutex<Vec<TraceFrame>> = Mutex::new(Vec::new());

fn elapsed_nanos(start: Instant) -> i64 {
    start.elapsed().as_nanos() as i64
}

// ── Heap construction ────────────────────────────────────────────────────────

/// Write an i64 value at a byte offset from a base pointer.
///
/// # Safety
/// `base` must be a valid pointer with at least `offset + 8` bytes available.
unsafe fn write_i64(base: i64, offset: usize, value: i64) {
    unsafe { crate::heap_access::write_i64(base, offset as isize, value) }
}

/// Read an i64 value at a byte offset from a base pointer.
///
/// # Safety
/// `base` must be a valid pointer with at least `offset + 8` bytes readable.
unsafe fn read_i64(base: i64, offset: usize) -> i64 {
    unsafe { crate::heap_access::read_i64(base, offset as isize) }
}

/// Allocate an ADT cell holding `tag` and `fields`, which it takes.
fn alloc_adt(tag: i64, fields: &[i64]) -> Owned {
    let base = alloc_with_rc(HeapAdt::payload_size(fields.len())) as i64;
    // SAFETY: `base` was just allocated by `alloc_with_rc` with room for the
    // tag and every field.
    unsafe {
        write_i64(base, TAG_OFFSET, tag);
        for (i, &field) in fields.iter().enumerate() {
            write_i64(base, HeapAdt::field_offset(i) as usize, field);
        }
    }
    // SAFETY: `alloc_with_rc` returned the cell with rc 1, whose one reference
    // this handle adopts.
    unsafe { Owned::from_abi(base) }
}

/// The empty list of a list type held as `repr`: the `SNil` tag, or a block
/// with no fields.
fn empty_list(repr: SumRepr) -> i64 {
    if repr.fieldless_is_tag() {
        TAG_SNIL
    } else {
        alloc_adt(TAG_SNIL, &[]).into_raw()
    }
}

/// Build a runtime SList that takes `items`, in order.
fn build_runtime_list(items: Vec<Owned>) -> i64 {
    let mut list = empty_list(SLIST_REPR);
    for item in items.into_iter().rev() {
        list = alloc_adt(TAG_SCONS, &[item.into_raw(), list]).into_raw();
    }
    list
}

/// Build the `TraceCall` for a completed frame with its rendered `result`:
/// `[hdr | tag=0 | name | params | result | children | nanos]`.
fn build_trace_call(frame: TraceFrame, result: Owned, nanos: i64) -> Owned {
    let name = alloc_owned_string(frame.name.as_bytes());
    let params = build_runtime_list(frame.params);
    let children = build_runtime_list(frame.children);
    alloc_adt(
        TAG_TRACE_CALL,
        &[name.into_raw(), params, result.into_raw(), children, nanos],
    )
}

// ── The form ─────────────────────────────────────────────────────────────────

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FormKind {
    Recording,
    Unrecorded,
}

/// A form's whole state, allocated by begin and freed by collect.
struct FormRecord {
    kind: FormKind,
    start: Instant,
}

/// One trace form, from its begin to its collect.
///
/// Made by [`cranelisp_trace_begin`]; passed to every swap of the form and to
/// exactly one collect, on the thread that began it; invalid after the
/// collect.
#[repr(transparent)]
#[derive(Clone, Copy)]
pub struct TraceForm(i64);

impl TraceForm {
    fn open(kind: FormKind, start: Instant) -> Self {
        TraceForm(Box::into_raw(Box::new(FormRecord { kind, start })) as i64)
    }

    /// # Safety
    /// The form must have been begun and not yet collected.
    unsafe fn kind(self) -> FormKind {
        unsafe { (*(self.0 as *const FormRecord)).kind }
    }

    /// # Safety
    /// The form must have been begun and not yet collected; it is invalid
    /// afterwards.
    unsafe fn close(self) -> FormRecord {
        *unsafe { Box::from_raw(self.0 as *mut FormRecord) }
    }
}

/// The GOT a recording form's swap saved, for the matching restore; for an
/// unrecorded form, no table.
#[repr(transparent)]
pub struct SavedGot(i64);

impl SavedGot {
    const NONE: SavedGot = SavedGot(0);
}

/// Begin a trace form: the form's first call and its only decision.
///
/// The form records if the calling thread has no unrecorded form open and
/// takes the free trace role; it then pushes the `::trace::` root. Otherwise
/// it is unrecorded: the role is held, by this thread or another, or the
/// thread is inside an unrecorded form (S124-Q18). Either form holds its start
/// time. Emitted once per form, before any swap.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_begin() -> TraceForm {
    let start = Instant::now();
    let records = OPEN_UNRECORDED.with(Cell::get) == 0
        && TRACE_THREAD_ID
            .compare_exchange(0, current_thread_id(), Ordering::SeqCst, Ordering::Relaxed)
            .is_ok();
    if records {
        lock_trace_stack().push(TraceFrame::open(ROOT_NAME.into(), start));
        TraceForm::open(FormKind::Recording, start)
    } else {
        OPEN_UNRECORDED.with(|open| open.set(open.get() + 1));
        TraceForm::open(FormKind::Unrecorded, start)
    }
}

/// Install a recording form's wrappers in one GOT. For a recording form: save
/// the table, write `originals[i]` from the saved entry at `slots[i]` for every
/// `i` (an empty entry included), then, after a release fence, copy over the
/// table in one copy a version holding `wrappers[i]` at each slot whose saved
/// entry is not empty. Every original is therefore in place before any wrapper
/// is reachable through the table, and an empty slot stays empty. For an
/// unrecorded form this reads and writes nothing: neither the table nor either
/// buffer.
///
/// `got_base` is the module's GOT of `GOT_TABLE_SIZE` entries; `slots` and
/// `wrappers` are read-only, program-lifetime, `n_slots`-long arrays of GOT
/// indices and wrapper code pointers; `originals` is the site's `n_slots`-long
/// buffer its wrappers call through, written only here. The returned
/// [`SavedGot`] is passed to [`cranelisp_trace_restore_got`] for the same
/// table, whichever the form.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn cranelisp_trace_swap_got(
    form: TraceForm,
    got_base: *mut *const u8,
    n_slots: usize,
    slots: *const u32,
    wrappers: *const *const u8,
    originals: *mut *const u8,
) -> SavedGot {
    // SAFETY: the emitted sequence passes a form begun and not yet collected.
    match unsafe { form.kind() } {
        FormKind::Unrecorded => SavedGot::NONE,
        // SAFETY: the emitted call passes the module's GOT and the site's
        // slot, wrapper and originals arrays.
        FormKind::Recording => unsafe {
            install_wrappers(got_base, n_slots, slots, wrappers, originals)
        },
    }
}

/// # Safety
/// As [`cranelisp_trace_swap_got`] states for its pointer arguments.
unsafe fn install_wrappers(
    got_base: *mut *const u8,
    n_slots: usize,
    slots: *const u32,
    wrappers: *const *const u8,
    originals: *mut *const u8,
) -> SavedGot {
    // SAFETY: the caller's contract.
    let (got, slots, wrappers, originals) = unsafe {
        (
            std::slice::from_raw_parts_mut(got_base, GOT_TABLE_SIZE),
            std::slice::from_raw_parts(slots, n_slots),
            std::slice::from_raw_parts(wrappers, n_slots),
            std::slice::from_raw_parts_mut(originals, n_slots),
        )
    };
    let saved: Box<[*const u8]> = Box::from(&*got);
    let mut installed = saved.to_vec();
    for ((&slot, &wrapper), original) in slots.iter().zip(wrappers).zip(originals.iter_mut()) {
        let body = saved[slot as usize];
        *original = body;
        if !body.is_null() {
            installed[slot as usize] = wrapper;
        }
    }
    std::sync::atomic::fence(Ordering::Release);
    got.copy_from_slice(&installed);
    SavedGot(Box::into_raw(saved) as *mut *const u8 as i64)
}

/// Restore a GOT from the table its swap saved, and free the saved table. For
/// an unrecorded form's [`SavedGot`] this does nothing. The role is released
/// by the form's collect, not here.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn cranelisp_trace_restore_got(got_base: *mut *const u8, saved: SavedGot) {
    if saved.0 == 0 {
        return;
    }
    // SAFETY: a non-empty `SavedGot` is the table `install_wrappers` boxed
    // for this GOT, restored once.
    let saved = unsafe {
        Box::from_raw(ptr::slice_from_raw_parts_mut(
            saved.0 as *mut *const u8,
            GOT_TABLE_SIZE,
        ))
    };
    // SAFETY: `got_base` is the module's GOT of `GOT_TABLE_SIZE` entries.
    unsafe { ptr::copy_nonoverlapping(saved.as_ptr(), got_base, GOT_TABLE_SIZE) };
}

// ── The wrapper's entries ────────────────────────────────────────────────────

/// A wrapper's first call: on the recording thread, open a frame named by the
/// `name_len` UTF-8 bytes at `name`. Off it, nothing.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)]
pub extern "C" fn cranelisp_trace_enter(name: *const u8, name_len: usize) {
    if !this_thread_records() {
        return;
    }
    // SAFETY: the wrapper passes its program-lifetime name bytes.
    let name = unsafe { std::slice::from_raw_parts(name, name_len) };
    let name = String::from_utf8_lossy(name).into_owned();
    lock_trace_stack().push(TraceFrame::open(name, Instant::now()));
}

/// On the recording thread, append the rendered argument to the open frame.
fn record_param(render: impl FnOnce() -> String) {
    if !this_thread_records() {
        return;
    }
    let param = alloc_owned_string(render().as_bytes());
    match lock_trace_stack().last_mut() {
        Some(frame) => frame.params.push(param),
        None => intrinsics_rc::consume_shallow(param),
    }
}

/// On the recording thread, close the open frame with the rendered result and
/// append its `TraceCall` to the parent's children.
fn record_exit(render: impl FnOnce() -> String) {
    if !this_thread_records() {
        return;
    }
    let result = alloc_owned_string(render().as_bytes());
    let mut stack = lock_trace_stack();
    let Some(frame) = stack.pop() else {
        intrinsics_rc::consume_shallow(result);
        return;
    };
    let nanos = elapsed_nanos(frame.start);
    let call = build_trace_call(frame, result, nanos);
    match stack.last_mut() {
        Some(parent) => parent.children.push(call),
        None => consume_trace_call(call),
    }
}

/// A wrapper's `Int` argument. Off the recording thread, nothing.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_param_int(value: i64) {
    record_param(|| render_int(value));
}

/// A wrapper's `Float` argument. Off the recording thread, nothing.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_param_float(value: f64) {
    record_param(|| render_float(value));
}

/// A wrapper's `Bool` argument. Off the recording thread, nothing.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_param_bool(value: bool) {
    record_param(|| render_bool(value));
}

/// A wrapper's argument of any other type, borrowed and rendered by the
/// descriptor baked for its static type. Off the recording thread, nothing.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_param_described(
    value: Borrowed<'_>,
    descriptor: NonNull<DisplayDescriptor>,
) {
    // SAFETY: the wrapper passes a live argument with its type's descriptor.
    record_param(|| unsafe { render_described(value, descriptor) });
}

/// A wrapper's `Int` result, its last call. Off the recording thread, nothing.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_exit_int(value: i64) {
    record_exit(|| render_int(value));
}

/// A wrapper's `Float` result, its last call. Off the recording thread,
/// nothing.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_exit_float(value: f64) {
    record_exit(|| render_float(value));
}

/// A wrapper's `Bool` result, its last call. Off the recording thread,
/// nothing.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_exit_bool(value: bool) {
    record_exit(|| render_bool(value));
}

/// A wrapper's result of any other type, borrowed and rendered by the
/// descriptor baked for its static type; its last call. Off the recording
/// thread, nothing.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_exit_described(
    value: Borrowed<'_>,
    descriptor: NonNull<DisplayDescriptor>,
) {
    // SAFETY: the wrapper passes a live result with its type's descriptor.
    record_exit(|| unsafe { render_described(value, descriptor) });
}

// ── The form's close ─────────────────────────────────────────────────────────

/// Close `form` and return its root, whose result is the body's value
/// rendered by `render` (`tracing.md` §3.6).
///
/// A recording form stamps its elapsed time, pops its root while it holds the
/// role, then releases the role. An unrecorded form builds `::untraced::` with
/// no children and touches neither the role nor the stack. Both render after
/// the elapsed time is stamped.
fn collect(form: TraceForm, render: impl FnOnce() -> String) -> Owned {
    // SAFETY: the emitted sequence collects each form once, last, on the
    // thread that began it.
    let FormRecord { kind, start } = unsafe { form.close() };
    let (root, nanos) = match kind {
        FormKind::Recording => {
            let nanos = elapsed_nanos(start);
            let root = lock_trace_stack().pop();
            debug_assert!(root.is_some(), "a recording form's root is on the stack");
            TRACE_THREAD_ID.store(0, Ordering::SeqCst);
            let root = root.unwrap_or_else(|| TraceFrame::open(ROOT_NAME.into(), start));
            (root, nanos)
        }
        FormKind::Unrecorded => {
            let nanos = elapsed_nanos(start);
            OPEN_UNRECORDED.with(|open| open.set(open.get() - 1));
            (TraceFrame::open(UNTRACED_NAME.into(), start), nanos)
        }
    };
    let result = alloc_owned_string(render().as_bytes());
    build_trace_call(root, result, nanos)
}

/// Close a trace form whose body is an `Int`; returns the form's fresh
/// `TraceCall`, owned by the caller. Emitted once per form, last, after every
/// restore of the form.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_collect_trace_int(form: TraceForm, value: i64) -> Owned {
    collect(form, || render_int(value))
}

/// As [`cranelisp_collect_trace_int`], for a `Float` body.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_collect_trace_float(form: TraceForm, value: f64) -> Owned {
    collect(form, || render_float(value))
}

/// As [`cranelisp_collect_trace_int`], for a `Bool` body.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_collect_trace_bool(form: TraceForm, value: bool) -> Owned {
    collect(form, || render_bool(value))
}

/// As [`cranelisp_collect_trace_int`], for a body of any other type. The value
/// is borrowed: the entry neither consumes nor retains it.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_collect_trace_described(
    form: TraceForm,
    value: Borrowed<'_>,
    descriptor: NonNull<DisplayDescriptor>,
) -> Owned {
    // SAFETY: the emitted call passes the live body value with its type's
    // descriptor.
    collect(form, || unsafe { render_described(value, descriptor) })
}

// ── Field accessor extern API ─────────────────────────────────────────────────
//
// The Trace ADT field accessors. Each consumes the `TraceCall` (Decision 24)
// and returns its own reference to the field.

const TRACE_TNAME_OFFSET: usize = HeapAdt::field_offset(0) as usize;
const TRACE_TPARAMS_OFFSET: usize = HeapAdt::field_offset(1) as usize;
const TRACE_TRESULT_OFFSET: usize = HeapAdt::field_offset(2) as usize;
const TRACE_TCHILDREN_OFFSET: usize = HeapAdt::field_offset(3) as usize;
const TRACE_TNANOS_OFFSET: usize = HeapAdt::field_offset(4) as usize;

/// The type of a counted `TraceCall` field, which decides how it is minted.
#[derive(Clone, Copy)]
enum FieldType {
    /// A `String`: always a block.
    String,
    /// An `SList`: read as `SLIST_REPR` says.
    SList,
}

/// Take a counted field of a `TraceCall`: acquire the field, then consume the
/// node.
///
/// # Safety
/// `offset` must be one of the node's counted fields, of type `field_type`.
unsafe fn take_field(trace: Owned, offset: usize, field_type: FieldType) -> Owned {
    // SAFETY: `trace` is a live TraceCall holding a counted reference at
    // `offset`.
    let borrowed = unsafe { trace.as_borrowed().field(offset) };
    let field = match field_type {
        FieldType::String => borrowed.to_owned(),
        FieldType::SList => borrowed.to_owned_as(SLIST_REPR),
    };
    consume_trace_call(trace);
    field
}

/// The `name` accessor: the node's name String.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_name(trace: Owned) -> Owned {
    // SAFETY: `name` is a counted field.
    unsafe { take_field(trace, TRACE_TNAME_OFFSET, FieldType::String) }
}

/// The `params` accessor: the SList of rendered argument Strings.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_params(trace: Owned) -> Owned {
    // SAFETY: `params` is a counted field.
    unsafe { take_field(trace, TRACE_TPARAMS_OFFSET, FieldType::SList) }
}

/// The `result` accessor: the rendered result String.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_result(trace: Owned) -> Owned {
    // SAFETY: `result` is a counted field.
    unsafe { take_field(trace, TRACE_TRESULT_OFFSET, FieldType::String) }
}

/// The `children` accessor: the SList of child `TraceCall`s.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_children(trace: Owned) -> Owned {
    // SAFETY: `children` is a counted field.
    unsafe { take_field(trace, TRACE_TCHILDREN_OFFSET, FieldType::SList) }
}

/// The `nanos` accessor: the elapsed time, an `Int`.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_trace_nanos(trace: Owned) -> i64 {
    // SAFETY: `trace` is a live TraceCall; `nanos` is its last field.
    let nanos = unsafe { read_i64(trace.raw_for_read(), TRACE_TNANOS_OFFSET) };
    consume_trace_call(trace);
    nanos
}

// ── TraceCall drop glue ────────────────────────────────────────────────────────
//
// The TraceCall ADT layout is owned by intrinsics with the rest of the trace
// machinery; the per-type consumer fn lives with the layout it walks. The
// generic `consume_shallow` (Strings) helper lives in `crate::rc` and is called
// by name below. `consume_trace_call` is a LEAF consumer — intrinsics' `drop`
// module does NOT reference it (no re-coupling; `tracing.md` §4.1).

/// Atomically decrement the RC at `ptr` with Release ordering.
/// Returns the OLD RC value.
///
/// # Safety
/// `ptr` must be a valid heap pointer with `rc > 0`.
#[inline]
unsafe fn trace_atomic_dec_rc(ptr: i64) -> i64 {
    let rc_ptr =
        unsafe { &*((ptr as *const u8).add(HeapHeader::RC_OFFSET as usize) as *const AtomicI64) };
    let old = rc_ptr.fetch_sub(1, Ordering::Release);
    debug_assert!(
        old > 0,
        "RC underflow in trace drop glue: ptr={ptr:#x} had rc={old} before decrement"
    );
    intrinsics_rc::rc_trace("dec", ptr, old - 1);
    old
}

/// Consume an SList whose elements are heap Strings (TraceCall's `tparams`
/// field).
fn consume_slist_of_string(handle: Owned) {
    release_list(
        handle,
        intrinsics_rc::consume_shallow,
        "consume_slist_of_string",
    );
}

/// Consume an SList whose elements are TraceCall ADTs (TraceCall's
/// `tchildren` field).
fn consume_slist_of_trace(handle: Owned) {
    release_list(handle, consume_trace_call, "consume_slist_of_trace");
}

/// Release an `SList` read as `SLIST_REPR` says, each head through
/// `release_head`. The `SNil` tag ends the list. A block is decremented, and
/// on its last reference its stored tag decides: `SCons` releases its head and
/// continues with its tail; `SNil` held as a block has no fields; an unknown
/// tag reads no field and is reported, naming `site`, under the diagnostic
/// gate. The cell is then freed (`trace-runtime.md` §9).
fn release_list(mut list: Owned, release_head: fn(Owned), site: &str) {
    loop {
        if let SumWord::Tag(_) = list.as_borrowed().classify(SLIST_REPR) {
            let _ = list.into_raw();
            return;
        }
        let ptr = list.into_raw();
        // SAFETY: `ptr` is a live list block whose one reference `list` held.
        if unsafe { trace_atomic_dec_rc(ptr) } != 1 {
            return;
        }
        std::sync::atomic::fence(Ordering::Acquire);
        // SAFETY: the last decrement and the fence make this the sole owner of
        // the still-allocated cell, which stores its tag after the header.
        let tail = match unsafe { read_i64(ptr, TAG_OFFSET) } {
            TAG_SCONS => {
                // SAFETY: a cons cell holds its head and tail, whose
                // references move out of the dying cell.
                let (head, tail) = unsafe {
                    (
                        Owned::from_abi(read_i64(ptr, FIELD0_OFFSET)),
                        Owned::from_abi(read_i64(ptr, FIELD1_OFFSET)),
                    )
                };
                release_head(head);
                Some(tail)
            }
            TAG_SNIL => None,
            unknown => {
                if crate::diagnostics::rc_check_release_enabled() {
                    crate::diagnostics::seam_hard_fail(&format!(
                        "{site}: unknown SList tag {unknown} at ptr {ptr:#x}"
                    ));
                }
                None
            }
        };
        // SAFETY: sole owner; every field the tag declares has moved out.
        unsafe { intrinsics_alloc::dealloc(ptr as *mut u8) };
        match tail {
            Some(tail) => list = tail,
            None => return,
        }
    }
}

/// Consume a TraceCall ADT (Decision 24 — consuming convention).
///
/// On last ref: dec tname (String), tparams (`SList<String>`), tresult
/// (String), tchildren (`SList<TraceCall>`), then dealloc.
///
/// TraceCall layout (single constructor, tag 0):
/// `[header(16) | tag(16) | tname(24) | tparams(32) | tresult(40) | tchildren(48) | tnanos(56)]`
///
/// Leaf consumer of `crate::rc::consume_shallow` + `crate::alloc::dealloc`;
/// intrinsics' `drop` module does NOT reference this fn (`tracing.md` §4.1).
///
/// `handle` holds a block: a `TraceCall` has one constructor, with fields.
pub fn consume_trace_call(handle: Owned) {
    let ptr = handle.into_raw();
    let old_rc = unsafe { trace_atomic_dec_rc(ptr) };
    if old_rc != 1 {
        return;
    }
    std::sync::atomic::fence(Ordering::Acquire);

    let tname = unsafe { Owned::from_abi(read_i64(ptr, TRACE_TNAME_OFFSET)) };
    let tparams = unsafe { Owned::from_abi(read_i64(ptr, TRACE_TPARAMS_OFFSET)) };
    let tresult = unsafe { Owned::from_abi(read_i64(ptr, TRACE_TRESULT_OFFSET)) };
    let tchildren = unsafe { Owned::from_abi(read_i64(ptr, TRACE_TCHILDREN_OFFSET)) };
    intrinsics_rc::consume_shallow(tname);
    consume_slist_of_string(tparams);
    intrinsics_rc::consume_shallow(tresult);
    consume_slist_of_trace(tchildren);
    unsafe { intrinsics_alloc::dealloc(ptr as *mut u8) };
}

/// The trace role held by the calling thread for a test's extent, taken and
/// released through the entries a trace form calls: begin, a swap of a GOT
/// the guard owns, then restore and collect.
#[cfg(test)]
pub(crate) struct RecordingRole {
    form: TraceForm,
    got: Box<[*const u8]>,
    saved: Option<SavedGot>,
}

#[cfg(test)]
impl RecordingRole {
    pub(crate) fn acquire() -> Self {
        let form = cranelisp_trace_begin();
        assert!(this_thread_records(), "the trace role was free");
        let mut got = vec![ptr::null(); GOT_TABLE_SIZE].into_boxed_slice();
        let saved = cranelisp_trace_swap_got(
            form,
            got.as_mut_ptr(),
            0,
            NonNull::dangling().as_ptr(),
            NonNull::dangling().as_ptr(),
            NonNull::dangling().as_ptr(),
        );
        Self {
            form,
            got,
            saved: Some(saved),
        }
    }

    /// Close the form as emitted code does for an `Int` body, and return the
    /// node the collect entry built.
    pub(crate) fn close(mut self, value: i64) -> Owned {
        self.restore();
        cranelisp_collect_trace_int(self.form, value)
    }

    /// Close the form for a body rendered by `descriptor`.
    pub(crate) fn close_described(
        mut self,
        value: Borrowed<'_>,
        descriptor: NonNull<DisplayDescriptor>,
    ) -> Owned {
        self.restore();
        cranelisp_collect_trace_described(self.form, value, descriptor)
    }

    fn restore(&mut self) {
        let saved = self.saved.take().expect("the form is open");
        cranelisp_trace_restore_got(self.got.as_mut_ptr(), saved);
    }
}

#[cfg(test)]
impl Drop for RecordingRole {
    fn drop(&mut self) {
        if self.saved.is_some() {
            self.restore();
            consume_trace_call(cranelisp_collect_trace_int(self.form, 0));
        }
    }
}

#[cfg(test)]
mod tests;
