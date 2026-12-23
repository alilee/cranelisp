use super::*;

const NON_OWNING_DISPOSER_SENTINEL: i64 = 0x5A5A_5A5A;
use crate::alloc::{alloc_count, alloc_with_rc, dealloc_count};
use crate::heap_string::alloc_string;
use cranelisp_types::TAG_SCONS;

// Helpers -----------------------------------------------------------------

fn alloc_slot(payload: usize) -> i64 {
    alloc_with_rc(payload) as i64
}

/// Write a field through the single mechanical owner (`design/intrinsics/diagnostic-modes.md` §9) — the fixtures use
/// the same accessor the production drop glue does.
fn write_field(base: i64, offset: isize, value: i64) {
    // SAFETY: `base` is a live fixture allocation with `offset + 8` bytes.
    unsafe { crate::heap_access::write_i64(base, offset, value) }
}

fn make_scons(head: i64, tail: i64) -> i64 {
    let base = alloc_slot(24); // tag + head + tail = 24
    write_field(base, TAG_OFFSET, TAG_SCONS);
    write_field(base, FIELD0_OFFSET, head);
    write_field(base, FIELD1_OFFSET, tail);
    base
}

fn make_sexp_str(s_ptr: i64) -> i64 {
    let base = alloc_slot(16); // tag + sval = 16
    write_field(base, TAG_OFFSET, TAG_SEXP_STR);
    write_field(base, FIELD0_OFFSET, s_ptr);
    base
}

fn make_sexp_sym(s_ptr: i64) -> i64 {
    let base = alloc_slot(16);
    write_field(base, TAG_OFFSET, TAG_SEXP_SYM);
    write_field(base, FIELD0_OFFSET, s_ptr);
    base
}

fn make_sexp_list(items: i64) -> i64 {
    let base = alloc_slot(16);
    write_field(base, TAG_OFFSET, TAG_SEXP_LIST);
    write_field(base, FIELD0_OFFSET, items);
    base
}

fn make_sexp_annotated(stype: i64, sform: i64) -> i64 {
    let base = alloc_slot(24); // tag + stype + sform
    write_field(base, TAG_OFFSET, TAG_SEXP_ANNOTATED);
    write_field(base, FIELD0_OFFSET, stype);
    write_field(base, FIELD1_OFFSET, sform);
    base
}

fn make_vec_struct(cap: i64) -> (i64, *mut i64) {
    let base = alloc_slot(24); // len + cap + data_ptr
    write_field(base, crate::vec_runtime::LEN_OFFSET as isize, 0);
    write_field(base, crate::vec_runtime::CAP_OFFSET as isize, cap);
    // Allocate through the tracked path (Principle 7 / Principle 22): a raw
    // `alloc_zeroed` here would bypass `databuf_guard::on_alloc`, so the guard's
    // "NOT live" tripwire in `consume_vec_with` would fire on a never-registered
    // buffer. `consume_vec_with` frees via `free_data_buffer`, closing the pair.
    let data: *mut i64 = crate::vec_runtime::alloc_data_buffer(cap);
    write_field(
        base,
        crate::vec_runtime::DATA_PTR_OFFSET as isize,
        data as i64,
    );
    (base, data)
}

fn make_io_pure(value: i64) -> i64 {
    let base = alloc_slot(24); // tag + value + payload witness
    write_field(base, TAG_OFFSET, IO_TAG_PURE);
    write_field(base, FIELD0_OFFSET, value);
    write_field(base, FIELD1_OFFSET, 0); // scalar payload
    base
}

// Tests -----------------------------------------------------------------

// spec: design/arch/AGENTS.md Decision 24 — consume_slist frees a shallow chain
#[test]
fn decision24_consume_slist_frees_chain() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    // Build SCons(SexpInt-style scalar, SCons(SexpInt, SNil)). We use
    // SexpInt because it has no heap sub-refs.
    let int0 = alloc_slot(16);
    write_field(int0, TAG_OFFSET, 0); // TAG_SEXP_INT
    write_field(int0, FIELD0_OFFSET, 10);

    let int1 = alloc_slot(16);
    write_field(int1, TAG_OFFSET, 0);
    write_field(int1, FIELD0_OFFSET, 20);

    let list = make_scons(int0, make_scons(int1, 0));

    consume_slist(crate::handle::test_owned(list));

    assert_eq!(alloc_count() - allocs, 4); // 2 SCons + 2 SexpInt
    assert_eq!(dealloc_count() - deallocs, 4);
}

// spec: design/arch/AGENTS.md Decision 24 — consume_sexp frees heap fields
#[test]
fn decision24_consume_sexp_sym_frees_string() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    let name = alloc_string(b"hello") as i64;
    let sym = make_sexp_sym(name);
    consume_sexp(crate::handle::test_owned(sym));

    assert_eq!(alloc_count() - allocs, 2); // string + sym
    assert_eq!(dealloc_count() - deallocs, 2);
}

// spec: design/arch/AGENTS.md Decision 24 — consume_sexp of SexpList recurses
#[test]
fn decision24_consume_sexp_list_recurses() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    let s1 = alloc_string(b"foo") as i64;
    let sym1 = make_sexp_sym(s1);
    let s2 = alloc_string(b"bar") as i64;
    let sym2 = make_sexp_str(s2);
    let list = make_scons(sym1, make_scons(sym2, 0));
    let sexp_list = make_sexp_list(list);

    consume_sexp(crate::handle::test_owned(sexp_list));
    // 2 strings + 2 Sexp wrappers + 2 SCons + 1 SexpList = 7
    assert_eq!(alloc_count() - allocs, 7);
    assert_eq!(dealloc_count() - deallocs, 7);
}

// spec: design/arch/AGENTS.md Decision 24 — consume_sexp preserves shared refs
#[test]
fn decision24_consume_sexp_preserves_shared_ref() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    let s = alloc_string(b"shared") as i64;
    let sym = make_sexp_sym(s);

    // Simulate a second reference (rc 1 -> 2).
    unsafe {
        let rc_ptr = &*((sym as *const u8).add(HeapHeader::RC_OFFSET as usize) as *const AtomicI64);
        rc_ptr.fetch_add(1, Ordering::Release);
    }

    consume_sexp(crate::handle::test_owned(sym)); // dec rc to 1 — must NOT free

    assert_eq!(alloc_count() - allocs, 2);
    assert_eq!(
        dealloc_count() - deallocs,
        0,
        "shared ref must not be freed"
    );

    // Clean up manually.
    consume_sexp(crate::handle::test_owned(sym));
    assert_eq!(dealloc_count() - deallocs, 2);
}

// spec: design/intrinsics/ownership-and-disposal.md §4, §5 — the closed
// runtime enum covers every published Sexp tag, including Annotated.
#[test]
fn sexp_tag_decode_covers_the_published_tag_set() {
    assert_eq!(SexpTag::decode(TAG_SEXP_INT), SexpTag::Int);
    assert_eq!(SexpTag::decode(TAG_SEXP_FLOAT), SexpTag::Float);
    assert_eq!(SexpTag::decode(TAG_SEXP_BOOL), SexpTag::Bool);
    assert_eq!(SexpTag::decode(TAG_SEXP_STR), SexpTag::Str);
    assert_eq!(SexpTag::decode(TAG_SEXP_SYM), SexpTag::Sym);
    assert_eq!(SexpTag::decode(TAG_SEXP_LIST), SexpTag::List);
    assert_eq!(SexpTag::decode(TAG_SEXP_BRACKET), SexpTag::Bracket);
    assert_eq!(SexpTag::decode(TAG_SEXP_ANNOTATED), SexpTag::Annotated);
    assert_eq!(SexpTag::decode(999), SexpTag::Unknown(999));
}

// spec: design/intrinsics/ownership-and-disposal.md §5 — every published
// unary heap constructor selects its declared field discharge.
#[test]
fn consume_sexp_unary_heap_tags_discharge_their_declared_field() {
    for tag in [TAG_SEXP_STR, TAG_SEXP_SYM] {
        let allocs = alloc_count();
        let deallocs = dealloc_count();
        let node = alloc_slot(16);
        write_field(node, TAG_OFFSET, tag);
        write_field(node, FIELD0_OFFSET, alloc_string(b"field") as i64);
        consume_sexp(crate::handle::test_owned(node));
        assert_eq!(alloc_count() - allocs, 2);
        assert_eq!(dealloc_count() - deallocs, 2, "shallow tag {tag}");
    }

    for tag in [TAG_SEXP_LIST, TAG_SEXP_BRACKET] {
        let allocs = alloc_count();
        let deallocs = dealloc_count();
        let int = alloc_slot(16);
        write_field(int, TAG_OFFSET, TAG_SEXP_INT);
        write_field(int, FIELD0_OFFSET, 42);
        let node = alloc_slot(16);
        write_field(node, TAG_OFFSET, tag);
        write_field(node, FIELD0_OFFSET, make_scons(int, 0));
        consume_sexp(crate::handle::test_owned(node));
        assert_eq!(alloc_count() - allocs, 3);
        assert_eq!(dealloc_count() - deallocs, 3, "SList tag {tag}");
    }
}

// spec: design/intrinsics/ownership-and-disposal.md §5 — Annotated owns two
// Sexp fields and structural teardown discharges both exactly once.
#[test]
fn consume_sexp_annotated_discharges_both_sexp_fields() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    let stype = make_sexp_sym(alloc_string(b"Int") as i64);
    let sform = make_sexp_str(alloc_string(b"value") as i64);
    consume_sexp(crate::handle::test_owned(make_sexp_annotated(stype, sform)));

    assert_eq!(alloc_count() - allocs, 5);
    assert_eq!(
        dealloc_count() - deallocs,
        5,
        "the Annotated node, both child Sexps, and both strings are released"
    );
}

// spec: design/intrinsics/ownership-and-disposal.md §5 — scalar Sexp tags
// never interpret field 0 as an owned heap reference.
#[test]
fn consume_sexp_scalar_tags_discharge_no_fields() {
    for tag in [TAG_SEXP_INT, TAG_SEXP_FLOAT, TAG_SEXP_BOOL] {
        let deallocs = dealloc_count();
        let scalar_bits = alloc_string(b"not-owned-by-the-scalar-node") as i64;
        let node = alloc_slot(16);
        write_field(node, TAG_OFFSET, tag);
        write_field(node, FIELD0_OFFSET, scalar_bits);

        consume_sexp(crate::handle::test_owned(node));

        assert_eq!(
            dealloc_count() - deallocs,
            1,
            "tag {tag} must release only its outer node"
        );
        rc::consume_shallow(crate::handle::test_owned(scalar_bits));
    }
}

// spec: design/intrinsics/ownership-and-disposal.md §4 — without the
// diagnostic gate, unknown tags discharge no guessed fields and still release
// the outer node. A tag-only allocation also guards against a field-0 snapshot.
#[test]
fn unknown_io_and_sexp_tags_release_only_the_outer_node_ordinarily() {
    let deallocs = dealloc_count();
    let sexp = alloc_slot(8);
    write_field(sexp, TAG_OFFSET, 998);
    consume_sexp(crate::handle::test_owned(sexp));
    let io = alloc_slot(8);
    write_field(io, TAG_OFFSET, 999);
    consume_io_tree(crate::handle::test_owned(io));
    assert_eq!(dealloc_count() - deallocs, 2);
}

/// A `Pure` node whose witness is the reserved `1`, over a live string the node
/// does not own.
fn make_reserved_witness_pure() -> (i64, i64) {
    let unowned = alloc_string(b"not-owned-by-a-reserved-witness") as i64;
    let node = alloc_slot(24);
    write_field(node, TAG_OFFSET, IO_TAG_PURE);
    write_field(node, FIELD0_OFFSET, unowned);
    write_field(node, FIELD1_OFFSET, 1);
    (node, unowned)
}

// spec: design/intrinsics/ownership-and-disposal.md §6.1 — R1-a: without the
// diagnostic gate, teardown of a reserved-witness `Pure` calls nothing and
// discharges no field; only the node is released.
#[test]
fn reserved_pure_witness_teardown_discharges_nothing() {
    let deallocs = dealloc_count();
    let (node, unowned) = make_reserved_witness_pure();

    consume_io_tree(crate::handle::test_owned(node));

    assert_eq!(dealloc_count() - deallocs, 1);
    assert!(!crate::alloc::is_live(node as usize));
    assert!(crate::alloc::is_live(unowned as usize));
    rc::consume_shallow(crate::handle::test_owned(unowned));
}

// The armed child is selected by exact test name in a fresh process because
// the diagnostics gate is process-cached. It is inert in the ordinary suite.
#[test]
fn unknown_sexp_tag_gate_child() {
    let family = std::env::var("CRANELISP_UNKNOWN_TAG_GATE_CHILD").ok();
    let unknown_tag_node = || {
        let node = alloc_slot(8);
        write_field(node, TAG_OFFSET, 999);
        crate::handle::test_owned(node)
    };
    match family.as_deref() {
        Some("sexp") => consume_sexp(unknown_tag_node()),
        Some("io") => consume_io_tree(unknown_tag_node()),
        Some("slist") => consume_slist(unknown_tag_node()),
        Some("reserved-pure") => {
            consume_io_tree(crate::handle::test_owned(make_reserved_witness_pure().0))
        }
        _ => {}
    }
}

// spec: design/intrinsics/ownership-and-disposal.md §4, §6.1 — the same unknown
// tags, and a reserved `Pure` witness (R1-b), become located hard failures when
// CRANELISP_RC_DEC_CHECK is enabled.
#[test]
fn unknown_tags_hard_fail_under_the_diagnostic_gate() {
    let exe = std::env::current_exe().expect("current intrinsics test binary");
    let module = module_path!();
    let module = module
        .split_once("::")
        .map(|(_, rest)| rest)
        .unwrap_or(module);
    let test_name = format!("{module}::unknown_sexp_tag_gate_child");
    for (family, expected) in [
        ("sexp", "unknown Sexp tag 999"),
        ("io", "unknown IO tag 999"),
        ("slist", "unknown SList tag 999"),
        ("reserved-pure", "reserved Pure payload witness"),
    ] {
        let mut command = std::process::Command::new(&exe);
        command.env_clear();
        if let Some(path) = std::env::var_os("LD_LIBRARY_PATH") {
            command.env("LD_LIBRARY_PATH", path);
        }
        let output = command
            .env("CRANELISP_RC_DEC_CHECK", "1")
            .env("CRANELISP_UNKNOWN_TAG_GATE_CHILD", family)
            .args([test_name.as_str(), "--exact", "--nocapture"])
            .output()
            .expect("run unknown-tag gate child");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success(),
            "the gated {family} child must hard-fail"
        );
        assert!(
            stderr.contains("[CRANELISP RC/ALLOC SEAM VIOLATION]") && stderr.contains(expected),
            "the failure must be located at the {family} seam: {stderr}"
        );
    }
}

// spec: design/arch/AGENTS.md Decision 24 — consume_vec_of_string frees elements
#[test]
fn decision24_consume_vec_of_string_frees_elements() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    let (vec, data) = make_vec_struct(3);
    unsafe {
        *data = alloc_string(b"a") as i64;
        *data.add(1) = alloc_string(b"b") as i64;
        *data.add(2) = alloc_string(b"c") as i64;
    }
    write_field(vec, crate::vec_runtime::LEN_OFFSET as isize, 3);

    consume_vec_of_string(crate::handle::test_owned(vec));
    assert_eq!(alloc_count() - allocs, 4); // vec struct + 3 strings
    assert_eq!(dealloc_count() - deallocs, 4);
}

// spec: design/arch/principles/22-published-pointers-have-retention-owners.md —
// the databuf guard's freed-buffer tripwire must stay armed for fixture-built
// vecs: after the product consume path frees the data buffer (via
// `free_data_buffer` → `databuf_guard::on_free`), touching the stale pointer
// fires "NOT live". Pins that routing `make_vec_struct` through the tracked
// `alloc_data_buffer` registers AND releases — the guard is not neutered.
// Deterministic: `assert_live` only reads, and nothing re-allocates the address
// between the consume and the assert.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "NOT live")]
fn databuf_guard_still_trips_on_stale_fixture_buffer_after_consume() {
    let (vec, data) = make_vec_struct(2);
    // len stays 0 — no elements to walk; consume frees the data buffer + struct.
    consume_vec_of_string(crate::handle::test_owned(vec));
    // The buffer is now deregistered (FREED). A stale touch must trip the guard.
    crate::vec_runtime::debug_assert_live_buffer(data, 2, "test(stale-fixture)");
}

// spec: design/arch/AGENTS.md Decision 24 — consume_io_tree Pure is scalar
#[test]
fn decision24_consume_io_pure_frees_node() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    let base = make_io_pure(42);
    consume_io_tree(crate::handle::test_owned(base));
    assert_eq!(alloc_count() - allocs, 1);
    assert_eq!(dealloc_count() - deallocs, 1);
}

// spec: io-trampoline.md §16.5/§16.7 — consume_io_tree on an IO_TAG_SELECT (= 6)
// node dec's the field-0 branch Vec, consuming EVERY branch IO sub-tree (winner +
// losers, exactly once) and freeing the Vec struct + the node. No move-out. RED
// on revert: without the `6 =>` arm the node falls through to the `_` no-op and
// only the node is freed → the Vec + both branches leak.
#[test]
fn consume_io_select_frees_branch_vec_and_all_branches() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    // Two Pure branches (each an IO_TAG_PURE leaf node).
    let b0 = make_io_pure(42);
    let b1 = make_io_pure(7);

    // The branch carrier Vec [b0, b1].
    let (vec, data) = make_vec_struct(2);
    unsafe {
        *data.add(0) = b0;
        *data.add(1) = b1;
    }
    write_field(vec, crate::vec_runtime::LEN_OFFSET as isize, 2);

    // The IO_TAG_SELECT (= 6) node: tag + field-0 = the Vec.
    let node = alloc_slot(24); // tag + branch Vec + result disposer
    write_field(node, TAG_OFFSET, 6); // IO_TAG_SELECT
    write_field(node, FIELD0_OFFSET, vec);
    write_field(node, FIELD1_OFFSET, NON_OWNING_DISPOSER_SENTINEL);

    consume_io_tree(crate::handle::test_owned(node));

    // alloc_with_rc-tracked allocations: node + vec struct + b0 + b1 = 4. (The Vec
    // data buffer is a plain allocation, freed by consume_vec_with but not counted.)
    assert_eq!(alloc_count() - allocs, 4);
    assert_eq!(
        dealloc_count() - deallocs,
        4,
        "the select node, its branch Vec, and BOTH branches must be freed exactly once"
    );
}

// spec: design/backend/ring2-rc.md §3.5.10 — the FRESH-node release
// path `dec_shallow_io` on a last-ref IO_TAG_SELECT (= 6) node must DEEP-free the
// field-0 branch carrier Vec + every branch IO sub-tree (a fresh select node — one
// a bind continuation built — is released here, NOT via consume_io_tree). RED on
// revert: a bare shallow dec frees only the node header → the Vec + both branches
// leak (the fresh-continuation-produced branch-Vec leak).
#[test]
fn dec_shallow_io_select_deep_frees_branch_vec_and_all_branches() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    // Two Pure branches.
    let b0 = make_io_pure(42);
    let b1 = make_io_pure(7);

    // Branch carrier Vec [b0, b1].
    let (vec, data) = make_vec_struct(2);
    unsafe {
        *data.add(0) = b0;
        *data.add(1) = b1;
    }
    write_field(vec, crate::vec_runtime::LEN_OFFSET as isize, 2);

    // Fresh IO_TAG_SELECT (= 6) node: tag + field-0 = the Vec.
    let node = alloc_slot(24);
    write_field(node, TAG_OFFSET, 6); // IO_TAG_SELECT
    write_field(node, FIELD0_OFFSET, vec);
    write_field(node, FIELD1_OFFSET, NON_OWNING_DISPOSER_SENTINEL);

    dec_shallow_io(crate::handle::test_owned(node));

    // node + vec struct + b0 + b1 = 4 alloc_with_rc-tracked allocations, all freed.
    assert_eq!(alloc_count() - allocs, 4);
    assert_eq!(
        dealloc_count() - deallocs,
        4,
        "dec_shallow_io on a fresh SELECT node must deep-free the branch Vec and \
         BOTH branches (FIXME 0474) — a shallow dec would leak the Vec + branches"
    );
}

// spec: design/backend/ring2-rc.md §3.5.10 — the same deep-free for a
// fresh IO_TAG_PAR (= 3) node. `dec_shallow_io` must walk the field0=count /
// FIELD1+i*8 branches and free each. RED on revert: shallow dec leaks both branches.
#[test]
fn dec_shallow_io_par_deep_frees_branches() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    let b0 = make_io_pure(1);
    let b1 = make_io_pure(2);

    // Fresh IO_TAG_PAR node: tag + count + 2 (branch, disposer) pairs.
    let par = alloc_slot(48);
    write_field(par, TAG_OFFSET, IO_TAG_PAR);
    write_field(par, FIELD0_OFFSET, 2); // count
    write_field(par, FIELD1_OFFSET, b0);
    write_field(par, FIELD1_OFFSET + 8, NON_OWNING_DISPOSER_SENTINEL);
    write_field(par, FIELD1_OFFSET + 16, b1);
    write_field(par, FIELD1_OFFSET + 24, NON_OWNING_DISPOSER_SENTINEL);

    dec_shallow_io(crate::handle::test_owned(par));

    assert_eq!(alloc_count() - allocs, 3);
    assert_eq!(
        dealloc_count() - deallocs,
        3,
        "dec_shallow_io on a fresh PAR node must deep-free both branches (FIXME 0474)"
    );
}

// spec: design/arch/AGENTS.md Decision 24 — consume_io_tree Bind recurses
#[test]
fn decision24_consume_io_bind_recurses_into_inner() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    // Inner Pure node.
    let inner = make_io_pure(42);

    // Continuation closure: [header | code_ptr | drop_glue_ptr=0]
    let cont = alloc_slot(16);
    write_field(cont, 16, 0); // code_ptr (not invoked)
    write_field(cont, 24, 0); // drop_glue_ptr = 0

    // Bind node.
    let bind = alloc_slot(32); // tag + inner + cont + input disposer
    write_field(bind, TAG_OFFSET, IO_TAG_BIND);
    write_field(bind, FIELD0_OFFSET, inner);
    write_field(bind, FIELD1_OFFSET, cont);
    write_field(bind, FIELD1_OFFSET + 8, NON_OWNING_DISPOSER_SENTINEL);

    consume_io_tree(crate::handle::test_owned(bind));
    assert_eq!(alloc_count() - allocs, 3);
    assert_eq!(dealloc_count() - deallocs, 3);
}

// spec: design/arch/AGENTS.md Decision 24 — consume_io_tree Par dec's each branch
#[test]
fn decision24_consume_io_par_walks_branches() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    // Build two Pure branches.
    let b0 = make_io_pure(1);
    let b1 = make_io_pure(2);

    // Par node: tag + count + 2 (branch, disposer) pairs = 48 bytes payload.
    let par = alloc_slot(48);
    write_field(par, TAG_OFFSET, IO_TAG_PAR);
    write_field(par, FIELD0_OFFSET, 2); // count
    write_field(par, FIELD1_OFFSET, b0);
    write_field(par, FIELD1_OFFSET + 8, NON_OWNING_DISPOSER_SENTINEL);
    write_field(par, FIELD1_OFFSET + 16, b1);
    write_field(par, FIELD1_OFFSET + 24, NON_OWNING_DISPOSER_SENTINEL);

    consume_io_tree(crate::handle::test_owned(par));
    assert_eq!(alloc_count() - allocs, 3);
    assert_eq!(dealloc_count() - deallocs, 3);
}

// spec: design/arch/AGENTS.md Decision 24 — consume_closure frees bare closure
#[test]
fn decision24_consume_closure_bare() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    // Bare closure: no captures, drop_glue_ptr=0.
    let c = alloc_slot(16); // code_ptr + drop_glue_ptr
    write_field(c, 16, 0);
    write_field(c, 24, 0);
    consume_closure(crate::handle::test_owned(c));
    assert_eq!(alloc_count() - allocs, 1);
    assert_eq!(dealloc_count() - deallocs, 1);
}

// spec: design/intrinsics/ownership-and-disposal.md §6 — dec_shallow_io on a Bind (SpineTransferred) discharges no fields; frees the node only
#[test]
fn dec_shallow_io_frees_outer_only() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    // Build a Bind node that points at an inner Pure and a continuation
    // closure. `dec_shallow_io` must free ONLY the Bind node, leaving the
    // inner Pure and the continuation untouched (they are the
    // transferred-out subfields, still held by other logical owners).
    let inner = make_io_pure(42);

    let cont = alloc_slot(16);
    write_field(cont, 16, 0); // code_ptr placeholder
    write_field(cont, 24, 0); // drop_glue_ptr = 0

    let bind = alloc_slot(32);
    write_field(bind, TAG_OFFSET, IO_TAG_BIND);
    write_field(bind, FIELD0_OFFSET, inner);
    write_field(bind, FIELD1_OFFSET, cont);
    write_field(bind, FIELD1_OFFSET + 8, NON_OWNING_DISPOSER_SENTINEL);

    dec_shallow_io(crate::handle::test_owned(bind));

    // Exactly one alloc was deallocated (the Bind node); inner + cont are
    // still live and owned by the test.
    assert_eq!(alloc_count() - allocs, 3, "three allocs expected");
    assert_eq!(
        dealloc_count() - deallocs,
        1,
        "dec_shallow_io must not walk fields"
    );

    // Clean up the leftover allocations so the test doesn't leak.
    unsafe {
        alloc::dealloc(inner as *mut u8);
        alloc::dealloc(cont as *mut u8);
    }
    assert_eq!(dealloc_count() - deallocs, 3);
}

// spec: design/backend/ring2-rc.md §3.5.4 — dec_shallow_io tears down only on the last reference
#[test]
fn dec_shallow_io_preserves_shared_reference() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    let node = make_io_pure(99);

    // Simulate a second reference (rc: 1 -> 2).
    unsafe {
        let rc_ptr =
            &*((node as *const u8).add(HeapHeader::RC_OFFSET as usize) as *const AtomicI64);
        rc_ptr.fetch_add(1, Ordering::Release);
    }

    dec_shallow_io(crate::handle::test_owned(node)); // rc: 2 -> 1, no free
    assert_eq!(alloc_count() - allocs, 1);
    assert_eq!(
        dealloc_count() - deallocs,
        0,
        "dec_shallow_io must not free when other refs exist"
    );

    // Clean up the remaining reference.
    dec_shallow_io(crate::handle::test_owned(node));
    assert_eq!(dealloc_count() - deallocs, 1);
}

// spec: design/runtime/s118-structural-embedding-ownership.md §2 RE-2 —
// `consume_*` are TREE-OWNERSHIP drop glue and stay so. The S118 W2b ruling
// fixed the producer (`marshal::sconcat`'s tail embed) and left this consumer
// untouched; deep-consume was rejected because it would tear down genuinely
// shared tails.
//
// The fence: `a = [x, y]`; `b = SCons(z, a)` takes its own reference to `a`.
// Releasing `b` must descend only as far as the first node that is NOT on its
// last reference — `a` — and stop there, leaving `a` readable. A change that
// made `consume_slist` descend past a live reference fails here.
#[test]
fn re2_consume_slist_stops_at_a_live_interior_reference() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    let x = make_sexp_sym(alloc_string(b"x") as i64);
    let y = make_sexp_sym(alloc_string(b"y") as i64);
    let z = make_sexp_sym(alloc_string(b"z") as i64);
    let a = make_scons(x, make_scons(y, 0));
    // `b` embeds `a` structurally: exactly ONE inc on the node it stores
    // (RE-1, the producer rule this consumer is the dual of).
    crate::rc::rc_inc(a);
    let b = make_scons(z, a);

    consume_slist(crate::handle::test_owned(b));

    // `a` is still on a live reference and must be intact.
    // SAFETY: `a` is still owned by this frame — `consume_slist(b)` released
    // only `b`'s reference to it (rc 2 -> 1).
    unsafe {
        assert_eq!(
            crate::heap_access::read_i64(a, HeapHeader::RC_OFFSET as isize),
            1,
            "RE-2: b's release must dec a's rc by exactly one, not free it"
        );
        assert_eq!(
            crate::heap_access::read_i64(a, FIELD0_OFFSET),
            x,
            "the shared tail must still read correctly after b's release"
        );
    }
    // b's own node + z + z's string: three frees, and nothing from `a`.
    assert_eq!(
        dealloc_count() - deallocs,
        3,
        "RE-2: the walk stops at the first node not on its last reference"
    );

    consume_slist(crate::handle::test_owned(a));
    assert_eq!(
        alloc_count() - allocs,
        dealloc_count() - deallocs,
        "both releases together balance exactly (no leak, no double-free)"
    );
}

// spec: design/intrinsics/ownership-and-disposal.md §5.1 — an `SList` that
// `SLIST_REPR` reads as a tag is `SNil`, and its release is a no-op.
#[test]
fn consume_slist_of_a_tag_is_a_no_op() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    consume_slist(crate::handle::test_owned(cranelisp_types::TAG_SNIL));
    assert_eq!(alloc_count() - allocs, 0);
    assert_eq!(dealloc_count() - deallocs, 0);
}

/// An `SNil` held as a block, as a producer builds it when `SNil` is not a
/// tag. Its two words past the tag hold `decoy`, a live `Sexp` the cell does
/// not own: a release that reads the cell as a cons cell consumes the decoy.
fn make_snil_block_over(decoy: i64) -> i64 {
    let base = alloc_slot(24);
    write_field(base, TAG_OFFSET, cranelisp_types::TAG_SNIL);
    write_field(base, FIELD0_OFFSET, decoy);
    write_field(base, FIELD1_OFFSET, 0);
    base
}

/// The decoy is live with its one reference; then release it.
fn assert_decoy_untouched_and_release(decoy: i64) {
    assert_eq!(
        // SAFETY: the decoy is live while the assertion holds.
        unsafe { crate::heap_access::read_i64(decoy, HeapHeader::RC_OFFSET as isize) },
        1,
        "the SNil block's release read no field"
    );
    consume_sexp(crate::handle::test_owned(decoy));
}

// spec: design/intrinsics/ownership-and-disposal.md §5.1, §8 — an `SNil` held
// as a block is freed on its last reference, with no field read, and balances.
#[test]
fn consume_slist_frees_an_snil_block_without_reading_a_field() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    let decoy = make_sexp_sym(alloc_string(b"decoy") as i64);
    let snil = make_snil_block_over(decoy);

    consume_slist(crate::handle::test_owned(snil));

    assert!(
        !crate::alloc::is_live(snil as usize),
        "the SNil block is freed"
    );
    assert_decoy_untouched_and_release(decoy);
    assert_eq!(alloc_count() - allocs, dealloc_count() - deallocs);
}

// spec: design/intrinsics/ownership-and-disposal.md §5.1, §8 — the same
// `SNil` block as a cons cell's tail ends the list.
#[test]
fn consume_slist_ends_at_an_snil_block_tail() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    let decoy = make_sexp_sym(alloc_string(b"decoy") as i64);
    let snil = make_snil_block_over(decoy);
    let head = make_sexp_sym(alloc_string(b"head") as i64);

    consume_slist(crate::handle::test_owned(make_scons(head, snil)));

    assert!(
        !crate::alloc::is_live(snil as usize),
        "the SNil tail is freed"
    );
    assert_decoy_untouched_and_release(decoy);
    assert_eq!(alloc_count() - allocs, dealloc_count() - deallocs);
}

// spec: design/intrinsics/ownership-and-disposal.md §4, §5.1 — without the
// diagnostic gate, an `SList` cell with an unknown stored tag is freed and
// none of its words is read as a field.
#[test]
fn unknown_slist_tag_releases_only_the_cell_ordinarily() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    let decoy = make_sexp_sym(alloc_string(b"decoy") as i64);
    let cell = make_snil_block_over(decoy);
    write_field(cell, TAG_OFFSET, 999);

    consume_slist(crate::handle::test_owned(cell));

    assert!(!crate::alloc::is_live(cell as usize));
    assert_decoy_untouched_and_release(decoy);
    assert_eq!(alloc_count() - allocs, dealloc_count() - deallocs);
}

// design: design/intrinsics/ownership-and-disposal.md §6.3 — the `IO_TAG_LAUNCH`
// (=5) node owns its field-0 sub-tree for its whole life, so its teardown
// discharges it through the declared `IoTree` field, forced or not. This is the
// unforced leg; the forced legs are in `io/tests.rs`.
#[test]
fn consume_launch_node_frees_live_subtree() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();

    // Pure 42 sub-tree (the launched effect, simplest IO leaf).
    let sub = make_io_pure(42);

    // IO_TAG_LAUNCH node holding the LIVE sub-tree at field 0: tag + field0 = 16.
    let launch = alloc_slot(24);
    write_field(launch, TAG_OFFSET, cranelisp_platform::IO_TAG_LAUNCH);
    write_field(launch, FIELD0_OFFSET, sub);
    write_field(launch, FIELD1_OFFSET, NON_OWNING_DISPOSER_SENTINEL);

    consume_io_tree(crate::handle::test_owned(launch));
    // Both the Launch node and its sub-tree are freed (no leak).
    assert_eq!(alloc_count() - allocs, 2);
    assert_eq!(dealloc_count() - deallocs, 2);
}

// ---------------------------------------------------------------------------
// Single-owner convergence (`design/intrinsics/diagnostic-modes.md` §9, §10 heap_access row)
// ---------------------------------------------------------------------------

// GREP-ZERO: `drop.rs` carries no local raw reader. `heap_access::{read_i64,
// write_i64}` is the single mechanical owner; a re-introduced private reader
// fails HERE, at the seam. Layout offset copies are the crate-wide census's
// (`alloc/tests.rs::no_layout_offset_is_defined_outside_its_owner`).
// spec: 12-runtime §12.3 — R8 (diagnostic-modes §9.1–§9.2, §10 grep-zero row)
#[test]
fn drop_module_declares_no_local_raw_reader() {
    let src = include_str!("../drop.rs");
    assert!(
        !src.contains("unsafe fn read_i64"),
        "drop.rs must not define a private raw reader — heap_access owns it"
    );
    assert!(
        !src.contains("fn write_i64"),
        "drop.rs must not define a private raw writer — heap_access owns it"
    );
}

// The offsets this module reads with are the owners' values.
// spec: 12-runtime §12.3 — R8 (diagnostic-modes §9.1–§9.3)
#[test]
fn derived_offsets_equal_their_layout_authorities() {
    assert_eq!(TAG_OFFSET, HeapAdt::TAG_OFFSET as isize);
    assert_eq!(FIELD0_OFFSET, HeapAdt::field_offset(0) as isize);
    assert_eq!(FIELD1_OFFSET, HeapAdt::field_offset(1) as isize);
    assert_eq!(
        CLOSURE_DROP_GLUE_OFFSET,
        HeapClosure::DROP_GLUE_PTR_OFFSET as isize
    );
    assert_eq!(
        (
            TAG_OFFSET,
            FIELD0_OFFSET,
            FIELD1_OFFSET,
            CLOSURE_DROP_GLUE_OFFSET
        ),
        (16, 24, 32, 24)
    );
    // Vec layout comes from `vec_runtime`, never a local copy.
    assert_eq!(LEN_OFFSET, 16);
    assert_eq!(CAP_OFFSET, 24);
    assert_eq!(DATA_PTR_OFFSET, 32);
}

// A typed round-trip through the shared accessor at the Vec field offsets: the
// three reads `consume_vec_with` performs now go through `heap_access` with
// `vec_runtime`'s constants, and read back exactly what a Vec struct holds.
// spec: 12-runtime §12.3 — R8 (diagnostic-modes §10 heap_access/vec_runtime row)
#[test]
fn vec_fields_round_trip_through_the_shared_accessor() {
    let v = alloc_slot(24); // len + cap + data_ptr
    let mut buf = [7i64, 8, 9];
    write_field(v, LEN_OFFSET as isize, 3);
    write_field(v, CAP_OFFSET as isize, 3);
    write_field(v, DATA_PTR_OFFSET as isize, buf.as_mut_ptr() as i64);
    // SAFETY: `v` is a live 40-byte allocation; all three offsets are payload.
    unsafe {
        assert_eq!(crate::heap_access::read_i64(v, LEN_OFFSET as isize), 3);
        assert_eq!(crate::heap_access::read_i64(v, CAP_OFFSET as isize), 3);
        let data = crate::heap_access::read_i64(v, DATA_PTR_OFFSET as isize) as *mut i64;
        assert_eq!(data, buf.as_mut_ptr(), "the data pointer field round-trips");
        assert_eq!(*data.add(2), 9, "and addresses the buffer");
    }
    // Largest field offset this module reads: a PAR node's last branch slot.
    let par = alloc_slot(8 * 8);
    write_field(par, FIELD1_OFFSET + 5 * 8, 0x1234);
    // SAFETY: `par` has 64 payload bytes; FIELD1_OFFSET + 40 is within it.
    unsafe {
        assert_eq!(
            crate::heap_access::read_i64(par, FIELD1_OFFSET + 5 * 8),
            0x1234
        );
    }
    crate::rc::consume_shallow(crate::handle::test_owned(v));
    crate::rc::consume_shallow(crate::handle::test_owned(par));
}

// Release at any depth (`design/intrinsics/ownership-and-disposal.md` §5.1, §8)
// -------------------------------------------------------------------------
//
// Each row builds its value iteratively and releases it on a thread whose
// stack a walk spending one frame per level exhausts several times over.

const DEPTH: usize = 100_000;
const SMALL_STACK: usize = 256 * 1024;

/// Release `root` through `consume` on a `SMALL_STACK` thread and return
/// that thread's deferred-stack peak.
fn release_on_small_stack(root: i64, consume: fn(Owned)) -> usize {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(move || {
            consume(crate::handle::test_owned(root));
            last_release_peak()
        })
        .expect("spawn the small-stack release thread")
        .join()
        .expect("the small-stack release thread completed")
}

/// Assert `build` allocates and the small-stack release frees the same count;
/// return the release's deferred-stack peak.
fn assert_deep_release_balances(build: impl FnOnce() -> i64, consume: fn(Owned)) -> usize {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    let root = build();
    let allocated = alloc_count() - allocs;
    let peak = release_on_small_stack(root, consume);
    assert_eq!(
        dealloc_count() - deallocs,
        allocated,
        "a deep release frees every node it allocated"
    );
    peak
}

fn leaf_str() -> i64 {
    make_sexp_str(alloc_string(b"leaf") as i64)
}

fn nest_lists(depth: usize, mut value: i64) -> i64 {
    for _ in 0..depth {
        value = make_sexp_list(make_scons(value, 0));
    }
    value
}

/// Build a list of `items` (in order) ending in `SNil`.
fn slist_of(items: &[i64]) -> i64 {
    items
        .iter()
        .rev()
        .fold(0, |tail, &head| make_scons(head, tail))
}

// spec: design/intrinsics/ownership-and-disposal.md §5.1 — nested SexpLists
// released through consume_sexp at depth 100,000
#[test]
fn deep_nested_lists_release_through_consume_sexp() {
    assert_deep_release_balances(|| nest_lists(DEPTH, leaf_str()), consume_sexp);
}

// spec: design/intrinsics/ownership-and-disposal.md §5.1 — the same nesting
// entered through consume_slist
#[test]
fn deep_nested_lists_release_through_consume_slist() {
    assert_deep_release_balances(
        || make_scons(nest_lists(DEPTH - 1, leaf_str()), 0),
        consume_slist,
    );
}

// spec: design/intrinsics/ownership-and-disposal.md §5.1 — Annotated nested
// through sform, with a heap stype at every level
#[test]
fn deep_annotated_through_sform_releases() {
    assert_deep_release_balances(
        || {
            let mut value = leaf_str();
            for _ in 0..DEPTH {
                value = make_sexp_annotated(leaf_str(), value);
            }
            value
        },
        consume_sexp,
    );
}

// spec: design/intrinsics/ownership-and-disposal.md §5.1 — Annotated nested
// through stype, with a heap sform at every level
#[test]
fn deep_annotated_through_stype_releases() {
    assert_deep_release_balances(
        || {
            let mut value = leaf_str();
            for _ in 0..DEPTH {
                value = make_sexp_annotated(value, leaf_str());
            }
            value
        },
        consume_sexp,
    );
}

// spec: design/intrinsics/ownership-and-disposal.md §5.1 — a list inside an
// Annotated inside a list, through stype and sform in turn
#[test]
fn deep_mixed_alternation_releases() {
    assert_deep_release_balances(
        || {
            let mut value = leaf_str();
            for level in 0..DEPTH {
                value = make_sexp_list(make_scons(value, 0));
                value = if level % 2 == 0 {
                    make_sexp_annotated(value, leaf_str())
                } else {
                    make_sexp_annotated(leaf_str(), value)
                };
            }
            make_sexp_list(make_scons(value, 0))
        },
        consume_sexp,
    );
}

// spec: design/intrinsics/ownership-and-disposal.md §5.1 — a flat list of
// 100,000 elements holds its deferred stack at one item
#[test]
fn flat_list_release_defers_one_item() {
    let peak = assert_deep_release_balances(
        || {
            let items: Vec<i64> = (0..DEPTH).map(|_| leaf_str()).collect();
            make_sexp_list(slist_of(&items))
        },
        consume_sexp,
    );
    // Exact, not a bound: each heap element is in hand while its tail waits,
    // so a disabled peak observer (reading 0) fails here too.
    assert_eq!(peak, 1, "a flat list defers exactly one item at a time");
}

// spec: design/intrinsics/ownership-and-disposal.md §5.1 — deep and wide:
// each of 100,000 levels holds four sibling elements around the deeper
// list. Each open level defers exactly the tail after its deeper element,
// so the peak is the depth: no more (the bound) and no less (the observer
// is live).
#[test]
fn deep_and_wide_release_bounds_the_deferred_stack_by_depth() {
    let peak = assert_deep_release_balances(
        || {
            let mut value = leaf_str();
            for _ in 0..DEPTH {
                let level = [leaf_str(), leaf_str(), value, leaf_str(), leaf_str()];
                value = make_sexp_list(slist_of(&level));
            }
            value
        },
        consume_sexp,
    );
    assert_eq!(
        peak, DEPTH,
        "the deferred stack holds one item per open level of {DEPTH}"
    );
}

// spec: design/intrinsics/ownership-and-disposal.md §5.1 — a shared subtree
// at the bottom of a deep value is decremented once, not freed, and its
// second release frees it
#[test]
fn deep_release_leaves_a_shared_subtree_live_with_one_reference() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    let shared = make_sexp_list(slist_of(&[leaf_str(), leaf_str()]));
    let shared_allocs = alloc_count() - allocs;
    // SAFETY: `shared` is a live fixture node; this models a second holder.
    unsafe {
        crate::heap_access::write_i64(shared, HeapHeader::RC_OFFSET as isize, 2);
    }
    let root = nest_lists(DEPTH, shared);
    let allocated = alloc_count() - allocs;

    release_on_small_stack(root, consume_sexp);
    assert_eq!(
        dealloc_count() - deallocs,
        allocated - shared_allocs,
        "everything above the shared subtree is freed and nothing in it"
    );
    // SAFETY: the subtree still has one holder, so its header is live.
    let rc = unsafe { crate::heap_access::read_i64(shared, HeapHeader::RC_OFFSET as isize) };
    assert_eq!(
        rc, 1,
        "the deep release decremented the shared subtree once"
    );

    consume_sexp(crate::handle::test_owned(shared));
    assert_eq!(
        dealloc_count() - deallocs,
        allocated,
        "the second release balances"
    );
}

/// Payload slots a node of `fields` occupies: the tag word plus one per field.
fn sexp_node_payload(fields: &[SexpField]) -> usize {
    8 * (1 + fields.len())
}

// spec: design/intrinsics/ownership-and-disposal.md §5.1 — every tag whose
// declared fields hold a Sexp or an SList releases at depth through each such
// field. The rows come from the decode table, not a written list.
#[test]
fn every_recursive_field_in_the_decode_table_releases_at_depth() {
    let mut rows = 0;
    // Past the highest tag the decode table names; unknown tags declare none.
    for raw in 0..256 {
        let fields = sexp_fields(SexpTag::decode(raw));
        for (through, field) in fields.iter().enumerate() {
            if matches!(field.kind, SexpFieldKind::Shallow) {
                continue;
            }
            rows += 1;
            assert_deep_release_balances(
                || {
                    let mut value = leaf_str();
                    for _ in 0..DEPTH {
                        let node = alloc_slot(sexp_node_payload(fields));
                        write_field(node, TAG_OFFSET, raw);
                        for (index, other) in fields.iter().enumerate() {
                            let word = match (index == through, other.kind) {
                                (true, SexpFieldKind::SList) => make_scons(value, 0),
                                (true, _) => value,
                                (false, SexpFieldKind::Shallow) => alloc_string(b"f") as i64,
                                (false, SexpFieldKind::SList) => cranelisp_types::TAG_SNIL,
                                (false, SexpFieldKind::Sexp) => leaf_str(),
                            };
                            write_field(node, other.offset, word);
                        }
                        value = node;
                    }
                    value
                },
                consume_sexp,
            );
        }
    }
    assert!(rows > 0, "the decode table declares recursive fields");
}

// spec: design/intrinsics/ownership-and-disposal.md §5.1, §8 — the source
// text from `fn release_walk(` to the Vec section banner contains no call
// spelled `consume_sexp(`, `consume_slist(` or `discharge_sexp_field(`, and
// names the walk only at its definition. A call through an alias or a helper
// defined outside that region is not seen; the depth rows catch the stack
// growth such a call would cause.
#[test]
fn release_walk_calls_no_recursive_release() {
    let src = include_str!("../drop.rs");
    let start = src
        .find("fn release_walk(")
        .expect("drop.rs defines the release walk");
    let region = &src[start..];
    let region = &region[..region
        .find("// Vec consumption")
        .expect("the walk's section ends at the Vec banner")];
    for call in ["consume_sexp(", "consume_slist(", "discharge_sexp_field("] {
        assert!(
            !region.contains(call),
            "the release walk must not call `{call}`: it would recurse per level"
        );
    }
    assert_eq!(
        region.matches("release_walk(").count(),
        1,
        "the release walk must not call itself"
    );
}

// The release drain (`design/intrinsics/ownership-and-disposal.md` §4.1, row DG-1)
// -------------------------------------------------------------------------
//
// A drain test block is `[header | child | child | child | id]`. Its discharge
// logs its id, releases each non-zero child through the entry, last to first,
// logging each nested call's return, then frees the block.

const CHILD_OFFSETS: [isize; 3] = [16, 24, 32];
const ID_OFFSET: isize = 40;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DrainEvent {
    Discharged(i64),
    NestedCallReturned(i64),
    VecTeardownReturned,
}

thread_local! {
    static DRAIN_LOG: std::cell::RefCell<Vec<DrainEvent>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Log `event` on this thread. A thread whose log is already destroyed (its
/// teardown) logs nothing.
fn log_drain(event: DrainEvent) {
    let _ = DRAIN_LOG.try_with(|log| log.borrow_mut().push(event));
}

fn take_drain_log() -> Vec<DrainEvent> {
    DRAIN_LOG.with(|log| std::mem::take(&mut *log.borrow_mut()))
}

fn drain_block(id: i64, children: [i64; 3]) -> i64 {
    let base = alloc_slot(32);
    for (offset, child) in CHILD_OFFSETS.into_iter().zip(children) {
        write_field(base, offset, child);
    }
    write_field(base, ID_OFFSET, id);
    base
}

fn block_id(block: i64) -> i64 {
    // SAFETY: `block` is a live drain test block.
    unsafe { heap_access::read_i64(block, ID_OFFSET) }
}

/// Release one reference to a drain test block; on the last, hand it to the
/// drain with `discharge`, as generated glue does.
fn release_drain_block(block: i64, discharge: extern "C" fn(i64)) {
    if let Some(block) = take_last_reference(crate::handle::test_owned(block)) {
        drain_discharge(block, discharge);
    }
}

/// The body every test discharge shares: release the children last to first
/// through `discharge`, then free the block.
fn discharge_drain_children(block: i64, discharge: extern "C" fn(i64)) {
    for offset in CHILD_OFFSETS.into_iter().rev() {
        // SAFETY: `block` is a live, solely owned drain test block.
        let child = unsafe { heap_access::read_i64(block, offset) };
        if child != 0 {
            let child_id = block_id(child);
            release_drain_block(child, discharge);
            log_drain(DrainEvent::NestedCallReturned(child_id));
        }
    }
    // SAFETY: the block's count is zero and its children are released.
    unsafe { alloc::dealloc(block as *mut u8) };
}

extern "C" fn logged_discharge(block: i64) {
    log_drain(DrainEvent::Discharged(block_id(block)));
    discharge_drain_children(block, logged_discharge);
}

fn discharged_ids(log: &[DrainEvent]) -> Vec<i64> {
    log.iter()
        .filter_map(|event| match event {
            DrainEvent::Discharged(id) => Some(*id),
            _ => None,
        })
        .collect()
}

fn position(log: &[DrainEvent], event: DrainEvent) -> usize {
    log.iter()
        .position(|e| *e == event)
        .unwrap_or_else(|| panic!("{event:?} not in {log:?}"))
}

/// Root 0 owns 1, 2 and 3; 2 owns 4. Four pairs beyond the root are recorded.
fn root_with_three_children_and_a_grandchild() -> i64 {
    let grandchild = drain_block(4, [0; 3]);
    drain_block(
        0,
        [
            drain_block(1, [0; 3]),
            drain_block(2, [grandchild, 0, 0]),
            drain_block(3, [0; 3]),
        ],
    )
}

// spec: design/intrinsics/ownership-and-disposal.md §4.1 — exactly once: each
// recorded pair is discharged once, and the ledger balances
#[test]
fn drain_runs_each_pair_once() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    let root = root_with_three_children_and_a_grandchild();
    release_drain_block(root, logged_discharge);
    let mut ids = discharged_ids(&take_drain_log());
    ids.sort();
    assert_eq!(ids, [0, 1, 2, 3, 4], "every block discharged exactly once");
    assert_eq!(alloc_count() - allocs, 5);
    assert_eq!(dealloc_count() - deallocs, 5, "every block freed once");
}

// spec: design/intrinsics/ownership-and-disposal.md §4.1 — every recorded
// pair is discharged before the outermost call returns
#[test]
fn drain_completes_before_outermost_returns() {
    let deallocs = dealloc_count();
    let root = root_with_three_children_and_a_grandchild();
    release_drain_block(root, logged_discharge);
    // Observed at the outermost call's return, before anything else runs.
    assert_eq!(dealloc_count() - deallocs, 5, "nothing is left pending");
    assert_eq!(discharged_ids(&take_drain_log()).len(), 5);
}

// spec: design/intrinsics/ownership-and-disposal.md §4.1 — order: last
// recorded, first discharged
#[test]
fn drain_discharges_last_recorded_first() {
    let root = root_with_three_children_and_a_grandchild();
    release_drain_block(root, logged_discharge);
    // The root records 3, 2, 1 (last child first); 1 is taken first. 2 then
    // records 4, which is taken before 3.
    assert_eq!(discharged_ids(&take_drain_log()), [0, 1, 2, 4, 3]);
}

// spec: design/intrinsics/ownership-and-disposal.md §4.1 — inside a
// discharge, a nested call records its pair and returns before it runs
#[test]
fn drain_nested_call_records_and_returns() {
    let root = drain_block(0, [drain_block(1, [0; 3]), 0, 0]);
    release_drain_block(root, logged_discharge);
    let log = take_drain_log();
    assert!(
        position(&log, DrainEvent::NestedCallReturned(1))
            < position(&log, DrainEvent::Discharged(1)),
        "the nested call returned before its discharge ran: {log:?}"
    );
}

static PER_THREAD_GATE: std::sync::Barrier = std::sync::Barrier::new(2);

/// Records child 11 inside thread A's drain, then holds that drain open while
/// thread B drains on its own.
extern "C" fn gated_discharge(block: i64) {
    log_drain(DrainEvent::Discharged(block_id(block)));
    release_drain_block(drain_block(11, [0; 3]), logged_discharge);
    PER_THREAD_GATE.wait(); // A's drain is active, with 11 pending
    PER_THREAD_GATE.wait(); // B has drained and checked
    // SAFETY: the block's count is zero; it owns nothing.
    unsafe { alloc::dealloc(block as *mut u8) };
}

// spec: design/intrinsics/ownership-and-disposal.md §4.1 — scope per thread:
// every discharge runs on the thread that recorded it, and a call on a thread
// with no active drain runs at once while another thread's drain is active
#[test]
fn drain_record_is_per_thread() {
    let a = std::thread::spawn(|| {
        release_drain_block(drain_block(10, [0; 3]), gated_discharge);
        take_drain_log()
    });
    let b = std::thread::spawn(|| {
        PER_THREAD_GATE.wait();
        let root = drain_block(20, [drain_block(21, [0; 3]), 0, 0]);
        release_drain_block(root, logged_discharge);
        let log = take_drain_log();
        PER_THREAD_GATE.wait();
        log
    });
    let b_log = b.join().expect("thread B completed");
    let a_log = a.join().expect("thread A completed");
    assert_eq!(
        discharged_ids(&b_log),
        [20, 21],
        "B drained completely on its own thread while A's drain was active"
    );
    assert_eq!(
        discharged_ids(&a_log),
        [10, 11],
        "A's pending pair ran on A, after its gate opened"
    );
}

/// The drain's record peak on a `SMALL_STACK` thread releasing `root`.
fn drain_on_small_stack(root: i64, discharge: extern "C" fn(i64)) -> usize {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(move || {
            release_drain_block(root, discharge);
            last_drain_peak()
        })
        .expect("spawn the small-stack drain thread")
        .join()
        .expect("the small-stack drain thread completed")
}

extern "C" fn quiet_discharge(block: i64) {
    discharge_drain_children(block, quiet_discharge);
}

/// A chain of `length` blocks, each owning the next in child slot `slot`, with
/// a leaf in slot 0 when `slot` is not 0.
fn drain_chain(length: usize, slot: usize) -> i64 {
    (0..length).fold(0, |next, _| {
        let mut children = [0; 3];
        children[slot] = next;
        if slot != 0 {
            children[0] = drain_block(-1, [0; 3]);
        }
        drain_block(0, children)
    })
}

// spec: design/intrinsics/ownership-and-disposal.md §4.1 — depth: a chain of
// 1,000,000 blocks, each discharge releasing the next through the entry, on a
// 256 KiB stack; allocations equal frees and the record peaks at one pair
#[test]
fn drain_releases_a_synthetic_chain_at_depth() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    let root = drain_chain(1_000_000, 0);
    let allocated = alloc_count() - allocs;
    let peak = drain_on_small_stack(root, quiet_discharge);
    assert_eq!(dealloc_count() - deallocs, allocated);
    assert_eq!(peak, 1, "one pair pending at a time");
}

// spec: design/intrinsics/ownership-and-disposal.md §4.1 — blocks with two
// owning fields, discharged last field first, peak at two pairs whatever the
// chain's length
#[test]
fn drain_record_peak_is_constant_for_a_last_field_chain() {
    for length in [10, 1_000, 100_000] {
        let deallocs = dealloc_count();
        let allocs = alloc_count();
        let root = drain_chain(length, 1);
        let allocated = alloc_count() - allocs;
        assert_eq!(
            drain_on_small_stack(root, quiet_discharge),
            2,
            "length {length}"
        );
        assert_eq!(dealloc_count() - deallocs, allocated);
    }
}

fn release_drain_element(element: Owned) {
    release_drain_block(element.into_raw(), logged_discharge);
}

/// Owns a Vec of drain test blocks in child slot 0 and releases it through the
/// runtime's Vec teardown.
extern "C" fn vec_owner_discharge(block: i64) {
    log_drain(DrainEvent::Discharged(block_id(block)));
    // SAFETY: `block` is a live, solely owned drain test block.
    let vec = unsafe { heap_access::read_i64(block, CHILD_OFFSETS[0]) };
    consume_vec_with(crate::handle::test_owned(vec), release_drain_element);
    log_drain(DrainEvent::VecTeardownReturned);
    // SAFETY: the block's count is zero and its Vec is released.
    unsafe { alloc::dealloc(block as *mut u8) };
}

// spec: design/intrinsics/ownership-and-disposal.md §4.1 — reentry is
// unconditional: a runtime teardown's element callback records through the
// active drain; the elements are discharged after the teardown returns
#[test]
fn drain_records_from_a_runtime_teardown() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    let (vec, data) = make_vec_struct(3);
    for (i, id) in [31, 32, 33].into_iter().enumerate() {
        // SAFETY: `i < cap`.
        unsafe { *data.add(i) = drain_block(id, [0; 3]) };
    }
    write_field(vec, crate::vec_runtime::LEN_OFFSET as isize, 3);
    let owner = drain_block(30, [vec, 0, 0]);

    release_drain_block(owner, vec_owner_discharge);

    let log = take_drain_log();
    let teardown_returned = position(&log, DrainEvent::VecTeardownReturned);
    for id in [31, 32, 33] {
        assert!(
            position(&log, DrainEvent::Discharged(id)) > teardown_returned,
            "element {id} was recorded, not run beneath the teardown: {log:?}"
        );
    }
    assert_eq!(discharged_ids(&log), [30, 33, 32, 31]);
    assert_eq!(alloc_count() - allocs, 5);
    assert_eq!(dealloc_count() - deallocs, 5);
}

static TEARDOWN_DISCHARGES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

extern "C" fn teardown_discharge(block: i64) {
    TEARDOWN_DISCHARGES.fetch_add(1, Ordering::SeqCst);
    discharge_drain_children(block, teardown_discharge);
}

/// Releases its chain when the thread's locals are destroyed.
struct ReleasesAtThreadExit(i64);

impl Drop for ReleasesAtThreadExit {
    fn drop(&mut self) {
        release_drain_block(self.0, teardown_discharge);
    }
}

thread_local! {
    static RELEASES_AT_EXIT: std::cell::RefCell<Option<ReleasesAtThreadExit>> =
        const { std::cell::RefCell::new(None) };
}

// spec: design/intrinsics/ownership-and-disposal.md §4.1 — callable at thread
// teardown: a thread-local's destructor releases a chain through the entry at
// thread exit; every discharge runs and the thread joins
#[test]
fn drain_runs_during_thread_teardown() {
    let deallocs = dealloc_count();
    let allocs = alloc_count();
    let root = drain_chain(1_000, 0);
    let allocated = alloc_count() - allocs;
    std::thread::spawn(move || {
        RELEASES_AT_EXIT.with(|slot| *slot.borrow_mut() = Some(ReleasesAtThreadExit(root)));
    })
    .join()
    .expect("the thread joins without a panic");
    assert_eq!(TEARDOWN_DISCHARGES.load(Ordering::SeqCst), 1_000);
    assert_eq!(dealloc_count() - deallocs, allocated);
}

// spec: design/intrinsics/ownership-and-disposal.md §4.1 — the record is an
// ordinary Rust allocation: around a nested drain the counted ledgers move by
// the test blocks alone
#[test]
fn drain_record_is_outside_the_counted_ledgers() {
    let root = drain_chain(1_000, 1);
    let blocks = 2_000;
    let block_bytes = crate::alloc::bytes_allocated();
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    let current = crate::alloc::bytes_current();
    release_drain_block(root, quiet_discharge);
    assert_eq!(
        alloc_count(),
        allocs,
        "the drain allocates no counted block"
    );
    assert_eq!(
        dealloc_count() - deallocs,
        blocks,
        "only the test blocks are freed"
    );
    assert_eq!(
        crate::alloc::bytes_allocated(),
        block_bytes,
        "no counted bytes allocated"
    );
    assert_eq!(
        current - crate::alloc::bytes_current(),
        blocks * (HeapHeader::SIZE + 32),
        "current bytes fall by the freed blocks alone"
    );
}

// The IO walk at depth (`design/intrinsics/ownership-and-disposal.md` §6.5)
// -------------------------------------------------------------------------

fn bare_closure() -> i64 {
    let closure = alloc_slot(HeapClosure::payload_size(0));
    write_field(closure, CLOSURE_DROP_GLUE_OFFSET, 0);
    closure
}

/// Capture glue for a closure holding one `IO` node: releases the node.
extern "C" fn release_captured_io(closure: i64) {
    let capture = HeapClosure::capture_offset(0) as isize;
    // SAFETY: `closure` is a live closure built by `closure_capturing`.
    let node = unsafe { heap_access::read_i64(closure, capture) };
    consume_io_tree(crate::handle::test_owned(node));
}

fn closure_capturing(node: i64) -> i64 {
    let closure = alloc_slot(HeapClosure::payload_size(1));
    write_field(
        closure,
        CLOSURE_DROP_GLUE_OFFSET,
        release_captured_io as extern "C" fn(i64) as usize as i64,
    );
    write_field(closure, HeapClosure::capture_offset(0) as isize, node);
    closure
}

fn make_io_bind(inner: i64, cont: i64) -> i64 {
    let bind = alloc_slot(32); // tag + inner + cont + input disposer
    write_field(bind, TAG_OFFSET, IO_TAG_BIND);
    write_field(bind, FIELD0_OFFSET, inner);
    write_field(bind, FIELD1_OFFSET, cont);
    write_field(bind, FIELD1_OFFSET + 8, NON_OWNING_DISPOSER_SENTINEL);
    bind
}

fn make_io_par1(branch: i64) -> i64 {
    let par = alloc_slot(32); // tag + count + one (branch, disposer) pair
    write_field(par, TAG_OFFSET, IO_TAG_PAR);
    write_field(par, FIELD0_OFFSET, 1);
    write_field(par, FIELD1_OFFSET, branch);
    write_field(par, FIELD1_OFFSET + 8, NON_OWNING_DISPOSER_SENTINEL);
    par
}

fn make_io_launch(sub: i64) -> i64 {
    let launch = alloc_slot(24); // tag + sub-tree + disposer
    write_field(launch, TAG_OFFSET, IO_TAG_LAUNCH);
    write_field(launch, FIELD0_OFFSET, sub);
    write_field(launch, FIELD1_OFFSET, NON_OWNING_DISPOSER_SENTINEL);
    launch
}

fn make_io_select1(branch: i64) -> i64 {
    let (vec, data) = make_vec_struct(1);
    // SAFETY: the buffer has capacity one.
    unsafe { *data = branch };
    write_field(vec, crate::vec_runtime::LEN_OFFSET as isize, 1);
    let select = alloc_slot(24); // tag + branch Vec + result disposer
    write_field(select, TAG_OFFSET, IO_TAG_SELECT);
    write_field(select, FIELD0_OFFSET, vec);
    write_field(select, FIELD1_OFFSET, NON_OWNING_DISPOSER_SENTINEL);
    select
}

/// Release `root` through `consume_io_tree` on a `SMALL_STACK` thread, assert
/// it frees what `build` allocated, and return the drain's record peak.
fn assert_deep_io_release_balances(build: impl FnOnce() -> i64) -> usize {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    let root = build();
    let allocated = alloc_count() - allocs;
    let peak = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(move || {
            consume_io_tree(crate::handle::test_owned(root));
            last_drain_peak()
        })
        .expect("spawn the small-stack release thread")
        .join()
        .expect("the small-stack release thread completed");
    assert_eq!(
        dealloc_count() - deallocs,
        allocated,
        "a deep release frees every node it allocated"
    );
    peak
}

// spec: design/intrinsics/ownership-and-disposal.md §6.5 — a bind chain deep
// through its inner trees, released at depth 100,000 on a 256 KiB stack, with
// a record peak of at most two pairs
#[test]
fn io_bind_chain_through_inner_released_at_depth() {
    let peak = assert_deep_io_release_balances(|| {
        (0..DEPTH).fold(make_io_pure(1), |inner, _| {
            make_io_bind(inner, bare_closure())
        })
    });
    assert!(peak <= 2, "record peak {peak} exceeds two pairs");
}

// spec: design/intrinsics/ownership-and-disposal.md §6.5 — each bind's
// continuation is a closure whose glue releases the next node through
// consume_io_tree
#[test]
fn io_closure_chain_released_at_depth() {
    assert_deep_io_release_balances(|| {
        (0..DEPTH).fold(make_io_pure(1), |next, _| {
            make_io_bind(make_io_pure(2), closure_capturing(next))
        })
    });
}

// spec: design/intrinsics/ownership-and-disposal.md §6.5 — Par, Launch and
// Select nesting, alternating with Bind, released at depth
#[test]
fn io_every_recursive_field_released_at_depth() {
    assert_deep_io_release_balances(|| {
        (0..DEPTH).fold(make_io_pure(1), |node, level| match level % 4 {
            0 => make_io_par1(node),
            1 => make_io_launch(node),
            2 => make_io_select1(node),
            _ => make_io_bind(node, bare_closure()),
        })
    });
}

// spec: design/intrinsics/ownership-and-disposal.md §6.5 — a node with count
// two at the bottom of a deep chain survives the chain's release with count
// one; its second release frees it and the ledger balances
#[test]
fn io_shared_node_survives_a_deep_release() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    let shared = make_io_pure(7);
    write_field(shared, HeapHeader::RC_OFFSET as isize, 2);
    let root = (0..DEPTH).fold(shared, |inner, _| make_io_bind(inner, bare_closure()));
    let allocated = alloc_count() - allocs;
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(move || consume_io_tree(crate::handle::test_owned(root)))
        .expect("spawn the small-stack release thread")
        .join()
        .expect("the small-stack release thread completed");
    // SAFETY: `shared` still holds the second reference.
    let count = unsafe { heap_access::read_i64(shared, HeapHeader::RC_OFFSET as isize) };
    assert_eq!(count, 1, "the shared node keeps its other reference");
    assert_eq!(dealloc_count() - deallocs, allocated - 1);
    consume_io_tree(crate::handle::test_owned(shared));
    assert_eq!(dealloc_count() - deallocs, allocated);
}

/// Capture glue for a closure holding one closure: releases it.
extern "C" fn release_captured_closure(closure: i64) {
    let capture = HeapClosure::capture_offset(0) as isize;
    // SAFETY: `closure` is a live closure built by this row's chain.
    let inner = unsafe { heap_access::read_i64(closure, capture) };
    consume_closure(crate::handle::test_owned(inner));
}

// spec: design/intrinsics/ownership-and-disposal.md §6.5 — closures capturing
// closures, with no IO node between, released through consume_closure at
// depth. The previous row's chain is also bounded by consume_io_tree's own
// deferral, so only this row discriminates consume_closure's.
#[test]
fn closure_capturing_closure_chain_released_at_depth() {
    let allocs = alloc_count();
    let deallocs = dealloc_count();
    let root = (0..DEPTH).fold(bare_closure(), |inner, _| {
        let closure = alloc_slot(HeapClosure::payload_size(1));
        write_field(
            closure,
            CLOSURE_DROP_GLUE_OFFSET,
            release_captured_closure as extern "C" fn(i64) as usize as i64,
        );
        write_field(closure, HeapClosure::capture_offset(0) as isize, inner);
        closure
    });
    let allocated = alloc_count() - allocs;
    let peak = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(move || {
            consume_closure(crate::handle::test_owned(root));
            last_drain_peak()
        })
        .expect("spawn the small-stack release thread")
        .join()
        .expect("the small-stack release thread completed");
    assert_eq!(dealloc_count() - deallocs, allocated);
    assert_eq!(peak, 1, "one closure pending at a time");
}
