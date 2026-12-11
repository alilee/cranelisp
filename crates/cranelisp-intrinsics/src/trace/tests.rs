use super::*;
use std::sync::mpsc;
use std::time::Duration;

// ── Trace machinery basics ──────────────────────────────────────────────

#[test]
fn test_current_thread_id_stable() {
    let id1 = current_thread_id();
    let id2 = current_thread_id();
    assert_eq!(id1, id2, "thread ID must be stable across calls");
}

#[test]
fn test_alloc_adt_creates_valid_heap() {
    let adt = alloc_adt(TAG_TRACE_CALL, &[100, 200, 300, 400, 500]).into_raw();
    let tag = unsafe { read_i64(adt, TAG_OFFSET) };
    assert_eq!(tag, TAG_TRACE_CALL);
    let f0 = unsafe { read_i64(adt, FIELD0_OFFSET) };
    assert_eq!(f0, 100);
    let f4 = unsafe { read_i64(adt, FIELD0_OFFSET + 4 * 8) };
    assert_eq!(f4, 500);
    unsafe { intrinsics_alloc::dealloc(adt as *mut u8) };
}

#[test]
fn test_build_runtime_list_empty() {
    assert_eq!(build_runtime_list(vec![]), TAG_SNIL);
}

#[test]
fn test_build_runtime_list_items() {
    let items = vec![alloc_owned_string(b"10"), alloc_owned_string(b"20")];
    let list = build_runtime_list(items);
    assert!(
        !crate::handle::is_tag_word(list),
        "list head should be heap pointer"
    );
    assert_eq!(unsafe { read_i64(list, TAG_OFFSET) }, TAG_SCONS);
    let head = unsafe { read_i64(list, FIELD0_OFFSET) };
    assert_eq!(string_at(head), "10");
    consume_slist_of_string(crate::handle::test_owned(list));
}

// ── Reading a TraceCall ───────────────────────────────────────────────────

fn string_at(word: i64) -> String {
    // SAFETY: `word` is a live HeapString the caller keeps alive.
    unsafe { crate::heap_string::read_string_as_str(Borrowed::from_abi(&word)) }.to_string()
}

fn field_of(node: &Owned, offset: usize) -> i64 {
    // SAFETY: `node` is a live TraceCall.
    unsafe { read_i64(node.raw_for_read(), offset) }
}

fn name_of(node: &Owned) -> String {
    string_at(field_of(node, TRACE_TNAME_OFFSET))
}

fn result_of(node: &Owned) -> String {
    string_at(field_of(node, TRACE_TRESULT_OFFSET))
}

fn params_of(node: &Owned) -> i64 {
    field_of(node, TRACE_TPARAMS_OFFSET)
}

fn children_of(node: &Owned) -> i64 {
    field_of(node, TRACE_TCHILDREN_OFFSET)
}

fn nanos_of(node: &Owned) -> i64 {
    field_of(node, TRACE_TNANOS_OFFSET)
}

/// The Strings an SList of rendered Strings holds, in order.
fn strings_in(mut list: i64) -> Vec<String> {
    let mut strings = vec![];
    while !crate::handle::is_tag_word(list) {
        strings.push(string_at(unsafe { read_i64(list, FIELD0_OFFSET) }));
        list = unsafe { read_i64(list, FIELD1_OFFSET) };
    }
    strings
}

/// The names of the `TraceCall`s in an SList of children, in order.
fn child_names(mut list: i64) -> Vec<String> {
    let mut names = vec![];
    while !crate::handle::is_tag_word(list) {
        let child = unsafe { read_i64(list, FIELD0_OFFSET) };
        names.push(string_at(unsafe { read_i64(child, TRACE_TNAME_OFFSET) }));
        list = unsafe { read_i64(list, FIELD1_OFFSET) };
    }
    names
}

fn stack_names() -> Vec<String> {
    lock_trace_stack().iter().map(|f| f.name.clone()).collect()
}

/// One traced call of `name` with an `Int` argument and result, as a wrapper
/// makes it.
fn traced_call(name: &str, arg: i64, result: i64) {
    cranelisp_trace_enter(name.as_ptr(), name.len());
    cranelisp_trace_param_int(arg);
    cranelisp_trace_exit_int(result);
}

/// Another thread holding the trace role, with a call frame `user/planted`
/// open on the shared stack, until released.
struct ForeignOwner {
    release: mpsc::Sender<()>,
    done: std::thread::JoinHandle<()>,
}

fn install_foreign_owner() -> ForeignOwner {
    let (ready_tx, ready_rx) = mpsc::channel();
    let (release, release_rx) = mpsc::channel::<()>();
    let done = std::thread::spawn(move || {
        let role = RecordingRole::acquire();
        let name = "user/planted";
        cranelisp_trace_enter(name.as_ptr(), name.len());
        ready_tx.send(()).unwrap();
        release_rx.recv().unwrap();
        cranelisp_trace_exit_int(0);
        consume_trace_call(role.close(0));
    });
    ready_rx.recv().unwrap();
    ForeignOwner { release, done }
}

impl ForeignOwner {
    fn release(self) {
        self.release.send(()).unwrap();
        self.done.join().expect("the foreign owner");
    }
}

fn owner() -> u64 {
    TRACE_THREAD_ID.load(Ordering::SeqCst)
}

/// A one-record descriptor of `kind`, which needs no children, for the life of
/// the test process.
fn descriptor(kind: DescriptorKind) -> NonNull<DisplayDescriptor> {
    NonNull::from(Box::leak(Box::new(DisplayDescriptor {
        kind: kind as i32,
        _pad: 0,
        name_off: 0,
        child0_off: 0,
        ctors_off: 0,
        _pad2: 0,
    })))
}

fn string_descriptor() -> NonNull<DisplayDescriptor> {
    descriptor(DescriptorKind::String)
}

// ── `begin` decides once (`trace-runtime.md` §7.2) ─────────────────────────

// spec: spec/04-expressions.md §4.12.2 — with the role free, begin takes it
// and pushes the `::trace::` root.
#[test]
fn begin_with_the_role_free_records() {
    let form = cranelisp_trace_begin();
    assert_eq!(unsafe { form.kind() }, FormKind::Recording);
    assert!(this_thread_records());
    assert_eq!(stack_names(), ["::trace::"]);
    consume_trace_call(cranelisp_collect_trace_int(form, 0));
}

// spec: spec/04-expressions.md §4.12.6 — a form begun while another thread
// holds the role is unrecorded and touches neither the role nor the stack.
#[test]
fn begin_with_the_role_held_elsewhere_is_unrecorded() {
    let foreign = install_foreign_owner();
    let holder = owner();
    let depth = lock_trace_stack().len();

    let form = cranelisp_trace_begin();
    assert_eq!(unsafe { form.kind() }, FormKind::Unrecorded);
    assert!(!this_thread_records());
    assert_eq!(owner(), holder, "the foreign owner keeps the role");
    assert_eq!(lock_trace_stack().len(), depth, "nothing pushed");

    consume_trace_call(cranelisp_collect_trace_int(form, 0));
    foreign.release();
}

// spec: spec/04-expressions.md §4.12.5 — a form begun inside the active trace
// on its own thread is unrecorded; the active trace records the calls made
// inside it and closes with them.
#[test]
fn begin_on_the_recording_thread_is_unrecorded() {
    let outer = cranelisp_trace_begin();
    traced_call("user/before", 1, 1);
    let holder = owner();

    let inner = cranelisp_trace_begin();
    assert_eq!(unsafe { inner.kind() }, FormKind::Unrecorded);
    assert_eq!(owner(), holder, "the role is unchanged");
    assert_eq!(stack_names(), ["::trace::"], "the stack is unchanged");
    traced_call("user/inside", 2, 2);

    let inner_root = cranelisp_collect_trace_int(inner, 7);
    assert_eq!(name_of(&inner_root), "::untraced::");
    assert_eq!(children_of(&inner_root), TAG_SNIL);
    assert!(this_thread_records(), "the outer form still records");
    traced_call("user/after", 3, 3);

    let outer_root = cranelisp_collect_trace_int(outer, 9);
    assert_eq!(name_of(&outer_root), "::trace::");
    assert_eq!(
        child_names(children_of(&outer_root)),
        ["user/before", "user/inside", "user/after"]
    );
    assert!(!this_thread_records());
    consume_trace_call(inner_root);
    consume_trace_call(outer_root);
}

// spec: spec/04-expressions.md §4.12.5 (S124-Q18) — inside an open unrecorded
// form, a form begun on the same thread is unrecorded even after the active
// trace has completed; with no unrecorded form open, the same begin records.
#[test]
fn begin_inside_an_open_unrecorded_form_stays_unrecorded() {
    let foreign = install_foreign_owner();
    let outer = cranelisp_trace_begin();
    foreign.release();
    assert_eq!(owner(), 0, "the active trace has completed");

    let inner = cranelisp_trace_begin();
    assert_eq!(unsafe { inner.kind() }, FormKind::Unrecorded);
    assert_eq!(owner(), 0, "the role is not taken");
    consume_trace_call(cranelisp_collect_trace_int(inner, 0));
    consume_trace_call(cranelisp_collect_trace_int(outer, 0));

    let control = cranelisp_trace_begin();
    assert_eq!(unsafe { control.kind() }, FormKind::Recording);
    consume_trace_call(cranelisp_collect_trace_int(control, 0));
}

// ── Swap and restore (§7.3) ───────────────────────────────────────────────

fn test_got() -> Box<[*const u8]> {
    (0..GOT_TABLE_SIZE)
        .map(|i| (0x1000 + i * 8) as *const u8)
        .collect()
}

// spec: spec/04-expressions.md §4.12.3 — a recording form's swap installs its
// wrappers and its restore puts the table back.
#[test]
fn recording_swap_installs_and_restore_puts_the_table_back() {
    let mut got = test_got();
    let original = got.clone();
    let slots = [3u32, 5];
    let wrappers = [0xaaa0 as *const u8, 0xbbb0 as *const u8];
    let mut originals = [SENTINEL; 2];
    let form = cranelisp_trace_begin();

    let saved = cranelisp_trace_swap_got(
        form,
        got.as_mut_ptr(),
        2,
        slots.as_ptr(),
        wrappers.as_ptr(),
        originals.as_mut_ptr(),
    );
    assert_eq!(got[3], wrappers[0]);
    assert_eq!(got[5], wrappers[1]);
    assert_eq!(got[4], original[4], "an unlisted slot is unchanged");
    cranelisp_trace_restore_got(got.as_mut_ptr(), saved);
    assert_eq!(got, original);

    consume_trace_call(cranelisp_collect_trace_int(form, 0));
}

// spec: spec/04-expressions.md §4.12.5 — an unrecorded form's swap leaves the
// table unchanged and its restore does nothing.
#[test]
fn unrecorded_swap_leaves_the_table_unchanged() {
    let outer = cranelisp_trace_begin();
    let inner = cranelisp_trace_begin();
    let mut got = test_got();
    let original = got.clone();
    let slots = [3u32];
    let wrappers = [0xaaa0 as *const u8];
    let mut originals = [SENTINEL];

    let saved = cranelisp_trace_swap_got(
        inner,
        got.as_mut_ptr(),
        1,
        slots.as_ptr(),
        wrappers.as_ptr(),
        originals.as_mut_ptr(),
    );
    assert_eq!(got, original, "no wrapper installed");
    cranelisp_trace_restore_got(got.as_mut_ptr(), saved);
    assert_eq!(got, original, "restore changed nothing");

    consume_trace_call(cranelisp_collect_trace_int(inner, 0));
    consume_trace_call(cranelisp_collect_trace_int(outer, 0));
}

// ── The site's buffers (row TR-3) ─────────────────────────────────────────

/// An `originals` word no swap could write: neither a table entry nor a
/// wrapper.
const SENTINEL: *const u8 = 0x5e17 as *const u8;

// spec: spec/04-expressions.md §4.12.5 — a recording form's swap fills the
// site's originals from the table it saves, so a wrapper calls the slot's
// body, and it never writes the wrappers.
#[test]
fn recording_swap_fills_originals_from_the_saved_table() {
    let mut got = test_got();
    let before = got.clone();
    let slots = [3u32, 5];
    let wrappers = [0xaaa0 as *const u8, 0xbbb0 as *const u8];
    let wrappers_before = wrappers;
    let mut originals = [SENTINEL; 2];
    let form = cranelisp_trace_begin();

    let saved = cranelisp_trace_swap_got(
        form,
        got.as_mut_ptr(),
        2,
        slots.as_ptr(),
        wrappers.as_ptr(),
        originals.as_mut_ptr(),
    );
    assert_eq!(originals, [before[3], before[5]], "each slot's saved body");
    assert_eq!(wrappers, wrappers_before, "wrappers is read-only");
    cranelisp_trace_restore_got(got.as_mut_ptr(), saved);

    consume_trace_call(cranelisp_collect_trace_int(form, 0));
}

// spec: spec/04-expressions.md §4.12.5 — an unrecorded form's swap writes
// neither of the site's buffers.
#[test]
fn unrecorded_swap_writes_neither_buffer() {
    let outer = cranelisp_trace_begin();
    let inner = cranelisp_trace_begin();
    let mut got = test_got();
    let original = got.clone();
    let slots = [3u32, 5];
    let wrappers = [0xaaa0 as *const u8, 0xbbb0 as *const u8];
    let wrappers_before = wrappers;
    let mut originals = [SENTINEL; 2];

    let saved = cranelisp_trace_swap_got(
        inner,
        got.as_mut_ptr(),
        2,
        slots.as_ptr(),
        wrappers.as_ptr(),
        originals.as_mut_ptr(),
    );
    assert_eq!(originals, [SENTINEL; 2], "originals untouched");
    assert_eq!(wrappers, wrappers_before, "wrappers untouched");
    assert_eq!(got, original, "the table untouched");
    cranelisp_trace_restore_got(got.as_mut_ptr(), saved);

    consume_trace_call(cranelisp_collect_trace_int(inner, 0));
    consume_trace_call(cranelisp_collect_trace_int(outer, 0));
}

// spec: spec/04-expressions.md §4.12.3 — a slot that is empty when the form
// runs stays empty and gets no wrapper, so no wrapper calls a null original;
// its originals word is the empty entry.
#[test]
fn recording_swap_leaves_an_empty_slot_empty() {
    let mut got = test_got();
    got[5] = ptr::null();
    let before = got.clone();
    let slots = [3u32, 5];
    let wrappers = [0xaaa0 as *const u8, 0xbbb0 as *const u8];
    let mut originals = [SENTINEL; 2];
    let form = cranelisp_trace_begin();

    let saved = cranelisp_trace_swap_got(
        form,
        got.as_mut_ptr(),
        2,
        slots.as_ptr(),
        wrappers.as_ptr(),
        originals.as_mut_ptr(),
    );
    assert!(got[5].is_null(), "the empty slot stays empty");
    assert_eq!(got[3], wrappers[0], "a non-empty slot holds its wrapper");
    assert_eq!(
        originals,
        [before[3], ptr::null()],
        "the empty entry, not the sentinel"
    );
    cranelisp_trace_restore_got(got.as_mut_ptr(), saved);
    assert_eq!(got, before, "restore puts back the saved table");

    consume_trace_call(cranelisp_collect_trace_int(form, 0));
}

// ── Collect (§7.3) ────────────────────────────────────────────────────────

// spec: spec/04-expressions.md §4.12.6 — an unrecorded form's root is
// `::untraced::` with no parameters and no children, its result is the body's
// value rendered, and its elapsed time runs from begin. Its collect leaves the
// role, the stack and a foreign frame alone (ACT-1110).
#[test]
fn unrecorded_collect_renders_the_value_from_begin() {
    let foreign = install_foreign_owner();
    let holder = owner();
    let stack = stack_names();
    let form = cranelisp_trace_begin();
    std::thread::sleep(Duration::from_millis(5));

    let value = alloc_owned_string(b"hi");
    let root = cranelisp_collect_trace_described(form, value.as_borrowed(), string_descriptor());
    assert_eq!(name_of(&root), "::untraced::");
    assert_eq!(params_of(&root), TAG_SNIL);
    assert_eq!(children_of(&root), TAG_SNIL);
    assert_eq!(result_of(&root), "\"hi\"");
    assert!(nanos_of(&root) >= 5_000_000, "elapsed from begin");
    assert_eq!(owner(), holder, "the role is unchanged");
    assert_eq!(stack_names(), stack, "the stack and its planted frame");
    assert_eq!(stack.last().map(String::as_str), Some("user/planted"));

    consume_trace_call(root);
    intrinsics_rc::consume_shallow(value);
    foreign.release();
}

// spec: spec/04-expressions.md §4.12.2 — a recording form's root is
// `::trace::` with its recorded children and the body's value rendered; the
// collect ends the role and empties the stack.
#[test]
fn recorded_collect_keeps_children_and_renders_the_value() {
    let role = RecordingRole::acquire();
    traced_call("user/f", 7, 8);
    let root = role.close(42);

    assert_eq!(name_of(&root), "::trace::");
    assert_eq!(result_of(&root), "42");
    assert_eq!(params_of(&root), TAG_SNIL);
    assert_eq!(child_names(children_of(&root)), ["user/f"]);
    let child = unsafe { read_i64(children_of(&root), FIELD0_OFFSET) };
    assert_eq!(
        string_at(unsafe { read_i64(child, TRACE_TRESULT_OFFSET) }),
        "8"
    );
    assert!(!this_thread_records(), "the role is released");
    assert!(lock_trace_stack().is_empty(), "the root was popped");
    consume_trace_call(root);
}

// spec: spec/04-expressions.md §4.12.2 — the body's value is borrowed: the
// collect leaves its count unchanged, and the node's allocations balance once
// it is consumed.
#[test]
fn recorded_collect_borrows_a_heap_value() {
    let value = alloc_owned_string(b"hi");
    let rc = read_rc(value.raw_for_read());
    let role = RecordingRole::acquire();
    let allocs = crate::alloc::alloc_count();
    let deallocs = crate::alloc::dealloc_count();

    let root = role.close_described(value.as_borrowed(), string_descriptor());
    assert_eq!(result_of(&root), "\"hi\"");
    assert_eq!(read_rc(value.raw_for_read()), rc, "the value is borrowed");
    consume_trace_call(root);
    assert_eq!(
        crate::alloc::alloc_count() - allocs,
        crate::alloc::dealloc_count() - deallocs,
        "the node's allocations balance"
    );
    intrinsics_rc::consume_shallow(value);
}

// spec: spec/04-expressions.md §4.12.2 — each scalar collect renders its
// value by its representation.
#[test]
fn scalar_collects_render_by_representation() {
    let int = cranelisp_collect_trace_int(cranelisp_trace_begin(), -3);
    let float = cranelisp_collect_trace_float(cranelisp_trace_begin(), 2.0);
    let boolean = cranelisp_collect_trace_bool(cranelisp_trace_begin(), true);
    assert_eq!(result_of(&int), "-3");
    assert_eq!(result_of(&float), "2.0");
    assert_eq!(result_of(&boolean), "true");
    for root in [int, float, boolean] {
        consume_trace_call(root);
    }
}

// ── The wrapper's entries (§3) ────────────────────────────────────────────

// spec: spec/04-expressions.md §4.12.3 — a wrapper's calls record the call's
// name, its arguments and its result, each rendered by representation.
#[test]
fn wrapper_entries_record_name_arguments_and_result() {
    let role = RecordingRole::acquire();
    let name = "user/add";
    let text = alloc_owned_string(b"x");
    cranelisp_trace_enter(name.as_ptr(), name.len());
    cranelisp_trace_param_int(2);
    cranelisp_trace_param_float(0.5);
    cranelisp_trace_param_bool(false);
    cranelisp_trace_param_described(text.as_borrowed(), string_descriptor());
    cranelisp_trace_exit_described(text.as_borrowed(), string_descriptor());
    let root = role.close(0);

    let child = unsafe { read_i64(children_of(&root), FIELD0_OFFSET) };
    assert_eq!(
        string_at(unsafe { read_i64(child, TRACE_TNAME_OFFSET) }),
        "user/add"
    );
    assert_eq!(
        strings_in(unsafe { read_i64(child, TRACE_TPARAMS_OFFSET) }),
        ["2", "0.5", "false", "\"x\""]
    );
    assert_eq!(
        string_at(unsafe { read_i64(child, TRACE_TRESULT_OFFSET) }),
        "\"x\""
    );
    consume_trace_call(root);
    intrinsics_rc::consume_shallow(text);
}

// spec: spec/04-expressions.md §4.12.2 — off the recording thread a wrapper's
// enter, param and exit calls record nothing: no frame is pushed and nothing
// is allocated (M-1038).
#[test]
fn wrapper_entries_off_the_recording_thread_record_nothing() {
    let _role = RecordingRole::acquire();
    let frames = lock_trace_stack().len();
    std::thread::spawn(move || {
        let allocs = crate::alloc::alloc_count();
        let name = "user/f";
        cranelisp_trace_enter(name.as_ptr(), name.len());
        cranelisp_trace_param_int(1);
        cranelisp_trace_param_float(1.0);
        cranelisp_trace_param_bool(true);
        cranelisp_trace_exit_int(7);
        cranelisp_trace_exit_float(7.0);
        cranelisp_trace_exit_bool(true);
        assert_eq!(crate::alloc::alloc_count(), allocs, "nothing allocated");
    })
    .join()
    .expect("non-recording thread");
    assert_eq!(lock_trace_stack().len(), frames, "no frame pushed");
}

// ── Trace ADT field accessors (Decision 24) ───────────────────────────────

/// Read the RC field (offset 8) of a heap value.
fn read_rc(ptr: i64) -> i64 {
    unsafe { read_i64(ptr, HeapHeader::RC_OFFSET as usize) }
}

/// A fully populated TraceCall: name `user/add`, parameters `2` and `3`,
/// result `5`, one child and nanos 4242.
fn build_populated_trace_call() -> Owned {
    let child = build_trace_call(
        TraceFrame::open("child".into(), Instant::now()),
        alloc_owned_string(b"c"),
        7,
    );
    let frame = TraceFrame {
        params: vec![alloc_owned_string(b"2"), alloc_owned_string(b"3")],
        children: vec![child],
        ..TraceFrame::open("user/add".into(), Instant::now())
    };
    build_trace_call(frame, alloc_owned_string(b"5"), 4242)
}

// spec: spec/04-expressions.md §4.12.4 — each counted-field accessor returns
// the stored field with its own reference and consumes the TraceCall.
#[test]
fn accessors_return_their_field_and_consume_the_node() {
    type Accessor = extern "C" fn(Owned) -> Owned;
    let cases: [(Accessor, usize); 4] = [
        (cranelisp_trace_name, TRACE_TNAME_OFFSET),
        (cranelisp_trace_params, TRACE_TPARAMS_OFFSET),
        (cranelisp_trace_result, TRACE_TRESULT_OFFSET),
        (cranelisp_trace_children, TRACE_TCHILDREN_OFFSET),
    ];
    for (accessor, offset) in cases {
        let allocs = crate::alloc::alloc_count();
        let deallocs = crate::alloc::dealloc_count();
        let trace = build_populated_trace_call();
        let stored = field_of(&trace, offset);
        let rc_before = read_rc(stored);

        let got = accessor(trace);
        assert_eq!(got.raw_for_read(), stored, "the field at offset {offset}");
        assert_eq!(read_rc(stored), rc_before, "+1 accessor, -1 node consume");

        match offset {
            TRACE_TPARAMS_OFFSET => consume_slist_of_string(got),
            TRACE_TCHILDREN_OFFSET => consume_slist_of_trace(got),
            _ => intrinsics_rc::consume_shallow(got),
        }
        assert_eq!(
            crate::alloc::alloc_count() - allocs,
            crate::alloc::dealloc_count() - deallocs,
            "the node and field balance at offset {offset}"
        );
    }
}

// spec: spec/04-expressions.md §4.12.4 — `nanos` reads the Int field and
// consumes the TraceCall.
#[test]
fn accessor_nanos_reads_the_int_and_consumes_the_node() {
    let allocs = crate::alloc::alloc_count();
    let deallocs = crate::alloc::dealloc_count();
    assert_eq!(cranelisp_trace_nanos(build_populated_trace_call()), 4242);
    assert_eq!(
        crate::alloc::alloc_count() - allocs,
        crate::alloc::dealloc_count() - deallocs
    );
}
