use super::*;

fn consume_slist(raw: i64) {
    cranelisp_intrinsics::drop::consume_slist(crate::abi_facts::test_owned(raw));
}

fn consume_sexp(raw: i64) {
    cranelisp_intrinsics::drop::consume_sexp(crate::abi_facts::test_owned(raw));
}

fn alloc_adt_2(tag: i64, field: i64) -> i64 {
    let field = if matches!(tag, TAG_SEXP_INT | TAG_SEXP_FLOAT | TAG_SEXP_BOOL) {
        AdtField::Scalar(field)
    } else {
        AdtField::Owned(crate::abi_facts::test_owned(field))
    };
    adt_node(tag, [field]).into_raw()
}

fn alloc_adt_3(tag: i64, field0: i64, field1: i64) -> i64 {
    adt_node(
        tag,
        [
            AdtField::Owned(crate::abi_facts::test_owned(field0)),
            AdtField::Owned(crate::abi_facts::test_owned(field1)),
        ],
    )
    .into_raw()
}

fn build_runtime_list(items: &[i64]) -> i64 {
    items
        .iter()
        .rev()
        .fold(TAG_SNIL, |tail, &item| alloc_adt_3(TAG_SCONS, item, tail))
}

unsafe fn read_slist(raw: i64) -> Vec<i64> {
    unsafe { super::read_slist(crate::abi_facts::test_borrowed(&raw)) }
        .into_iter()
        .map(|item| item.raw_for_read())
        .collect()
}

fn make_sexp_sym(name: &str) -> i64 {
    super::make_sexp_sym(name).into_raw()
}

/// Take one more reference to the live block `raw`, as a caller holding a
/// second binding does.
fn mint(raw: i64) {
    let _ = crate::abi_facts::test_borrowed(&raw).to_owned().into_raw();
}

fn sconcat(xs: i64, ys: i64) -> i64 {
    super::sconcat(
        crate::abi_facts::test_owned(xs),
        crate::abi_facts::test_owned(ys),
    )
    .into_raw()
}

fn quote_sexp(raw: i64) -> i64 {
    super::quote_sexp(crate::abi_facts::test_owned(raw)).into_raw()
}

use cranelisp_intrinsics::alloc::{HeapAdt, alloc_count, dealloc_count};
use cranelisp_types::HeapHeader;

/// Word `offset` of a live heap allocation.
///
/// # Safety
///
/// `base` must be a live allocation whose extent covers `offset`.
unsafe fn read_i64(base: i64, offset: usize) -> i64 {
    unsafe { *((base as *const u8).add(offset) as *const i64) }
}

// spec: design/primitives/primitives.md §5 — the nodes marshal builds (an
// SList of a SexpSym and a SexpInt) read back at intrinsics' `HeapAdt`
// offsets, each sized for its field count.
#[test]
fn marshal_nodes_read_back_at_heap_adt_offsets() {
    /// # Safety
    /// `raw` must be a live heap node whose extent covers `offset`.
    unsafe fn word(raw: i64, offset: i32) -> i64 {
        unsafe { read_i64(raw, offset as usize) }
    }

    let sym = super::make_sexp_sym("name");
    let int = alloc_adt_2(TAG_SEXP_INT, 7);
    let sym_raw = sym.raw_for_read();
    let list = super::build_runtime_list([sym, crate::abi_facts::test_owned(int)]);
    let first = list.raw_for_read();
    // SAFETY: `list` owns the whole chain until the release below.
    unsafe {
        assert_eq!(word(first, HeapAdt::TAG_OFFSET), TAG_SCONS);
        assert_eq!(
            word(first, HeapHeader::ALLOC_SIZE_OFFSET) as usize,
            HeapHeader::SIZE + HeapAdt::payload_size(2)
        );
        assert_eq!(word(first, HeapAdt::field_offset(0)), sym_raw);
        assert_eq!(word(sym_raw, HeapAdt::TAG_OFFSET), TAG_SEXP_SYM);
        assert_eq!(
            word(sym_raw, HeapHeader::ALLOC_SIZE_OFFSET) as usize,
            HeapHeader::SIZE + HeapAdt::payload_size(1)
        );
        let name = word(sym_raw, HeapAdt::field_offset(0));
        assert_eq!(
            cranelisp_intrinsics::heap_string::read_string_as_str(crate::abi_facts::test_borrowed(
                &name
            )),
            "name"
        );
        let second = word(first, HeapAdt::field_offset(1));
        assert_eq!(word(second, HeapAdt::TAG_OFFSET), TAG_SCONS);
        assert_eq!(word(second, HeapAdt::field_offset(0)), int);
        assert_eq!(word(int, HeapAdt::field_offset(0)), 7);
        assert_eq!(word(second, HeapAdt::field_offset(1)), TAG_SNIL);
    }
    cranelisp_intrinsics::drop::consume_slist(list);
}

/// An SList of `SexpInt` elements, one per value: a value of `(SList Sexp)`.
fn int_slist(values: &[i64]) -> i64 {
    let items: Vec<i64> = values
        .iter()
        .map(|&value| alloc_adt_2(TAG_SEXP_INT, value))
        .collect();
    build_runtime_list(&items)
}

/// The values of an SList of `SexpInt` elements.
///
/// # Safety
///
/// `list` must be a live SList whose elements are `SexpInt` nodes.
unsafe fn int_values(list: i64) -> Vec<i64> {
    unsafe { read_slist(list) }
        .into_iter()
        .map(|item| {
            let item = crate::abi_facts::test_borrowed(&item);
            // SAFETY: each element is a live `SexpInt` node with a scalar field.
            unsafe {
                assert_eq!(tag_of(item), TAG_SEXP_INT);
                scalar_field(item, 0)
            }
        })
        .collect()
}

// spec: design/primitives/primitives.md §2.7 — `SNil ++ SNil` is `SNil`.
#[test]
fn test_sconcat_empty_empty() {
    let result = sconcat(TAG_SNIL, TAG_SNIL);
    assert_eq!(result, TAG_SNIL);
}

// spec: design/primitives/primitives.md §2.7 — with an empty `xs` the result
// is `ys`, whose `Sexp` elements read back unchanged.
#[test]
fn test_sconcat_empty_nonempty() {
    let result = sconcat(TAG_SNIL, int_slist(&[42]));
    // SAFETY: `result` is the live SList `sconcat` returned.
    assert_eq!(unsafe { int_values(result) }, vec![42]);
    consume_slist(result);
}

// spec: design/primitives/primitives.md §2.7 — `xs ++ SNil` copies `xs`'s
// `Sexp` elements onto the `SNil` tail.
#[test]
fn test_sconcat_nonempty_empty() {
    let result = sconcat(int_slist(&[1, 2]), TAG_SNIL);
    // SAFETY: `result` is the live SList `sconcat` returned.
    assert_eq!(unsafe { int_values(result) }, vec![1, 2]);
    consume_slist(result);
}

// spec: design/primitives/primitives.md §2.7 — `xs ++ ys` keeps the order of
// both lists' `Sexp` elements.
#[test]
fn test_sconcat_both_nonempty() {
    let result = sconcat(int_slist(&[1, 2]), int_slist(&[3]));
    // SAFETY: `result` is the live SList `sconcat` returned.
    assert_eq!(unsafe { int_values(result) }, vec![1, 2, 3]);
    consume_slist(result);
}

/// A block of no fields stored with `TAG_SNIL`, as a `Blocks` case holds
/// `SNil`. Built here, not by the crate's producer, so the walk's cell does
/// not depend on the producer being right.
fn block_snil() -> i64 {
    let base = cranelisp_intrinsics::alloc::alloc_with_rc(HeapAdt::payload_size(0));
    // SAFETY: `base` is a fresh allocation whose payload holds the tag word.
    unsafe { *(base.add(HeapAdt::TAG_OFFSET as usize) as *mut i64) = TAG_SNIL };
    base as i64
}

// spec: design/primitives/primitives.md §2.7 — the SList walk asks the case,
// then a block's stored tag: a list whose end is a block tagged `TAG_SNIL`
// reads as its one element and no more, and releases balanced.
#[test]
fn read_slist_ends_at_a_block_tagged_snil() {
    let a0 = alloc_count();
    let d0 = dealloc_count();
    let list = alloc_adt_3(TAG_SCONS, alloc_adt_2(TAG_SEXP_INT, 5), block_snil());
    // SAFETY: `list` is a live SList owned here until the release below.
    assert_eq!(unsafe { int_values(list) }, vec![5]);
    consume_slist(list);
    assert_eq!(alloc_count() - a0, 3);
    assert_eq!(
        dealloc_count() - d0,
        3,
        "every cell, the block SNil included"
    );
}

// ---------------------------------------------------------------------
// Decision 24 extern-consumption tests (Sprint 56 Step 2c)
//
// `sconcat` incs items of xs into new SCons nodes, takes ONE inc on ys so
// the result can splice it as a tail (RE-1), then releases the original xs
// and ys via `consume_slist`. The test verifies RC balance: after the caller
// drops the result (also via consume_slist), no leaks or double-frees.
//
// NOTE (S118 W2b, §2.2): this row's `ys` is a ONE-cell list, so it sits
// exactly on the point where the pre-fix deep walk's interior surplus
// `n − 1` was zero. It is retained as the arithmetic-invariance pin; the
// `re1_*` rows below are the ones that see the embed rule.
// ---------------------------------------------------------------------

// spec: design/arch/AGENTS.md Decision 24 — consuming convention, extern sconcat
#[test]
fn decision24_sconcat_rc_balanced() {
    let allocs_before = cranelisp_intrinsics::alloc::alloc_count();
    let deallocs_before = cranelisp_intrinsics::alloc::dealloc_count();

    // xs = SCons(SexpInt 1, SCons(SexpInt 2, SNil)) — 2 SCons + 2 SexpInt.
    // ys = SCons(SexpInt 3, SNil)                    — 1 SCons + 1 SexpInt.
    let xs = int_slist(&[1, 2]);
    let ys = int_slist(&[3]);

    // sconcat:
    //   - the single embed mint on ys — ys SCons rc 1→2.
    //   - builds 2 new SCons nodes, each minting its copied SexpInt (rc 1→2),
    //     tail chained to ys.
    //   - consume_slist(xs): last ref → frees both xs SCons nodes; each
    //     SexpInt rc 2→1.
    //   - consume_slist(ys): rc 2→1, not freed.
    let result = sconcat(xs, ys);
    // SAFETY: `result` is the live SList `sconcat` returned.
    assert_eq!(unsafe { int_values(result) }, vec![1, 2, 3]);

    // Caller releases the result (Decision 24 semantics — receiver owns).
    // consume_slist walks: frees the 2 new SCons and their SexpInts, then
    // ys SCons (rc 1→0) and its SexpInt.
    consume_slist(result);

    // allocs: 6 original (xs: 2 + 2, ys: 1 + 1) + 2 new result SCons = 8
    // deallocs: same 8 — no leaks, no double-frees.
    assert_eq!(
        cranelisp_intrinsics::alloc::alloc_count() - allocs_before,
        8,
        "alloc count mismatch"
    );
    assert_eq!(
        cranelisp_intrinsics::alloc::dealloc_count() - deallocs_before,
        8,
        "dealloc count mismatch (leak or double-free)"
    );
}

// =====================================================================
// RE-1 — the structural-embedding ownership contract
// (`design/runtime/s118-structural-embedding-ownership.md` §2, §5)
//
// > **RE-1.** When a runtime helper embeds an existing heap structure into
// > a new structure BY POINTER (structural sharing, not copying), it takes
// > exactly ONE `rc_inc` — on the node it stores — and no others. Interior
// > nodes are owned by their parent node; elements are owned by the node
// > that holds them. Those owners are unchanged by the embedding and MUST
// > NOT be re-counted.
// >
// > *Corollary (the auditable form):* the number of incs a producer
// > performs for one embed is 1, INDEPENDENT of the size and depth of the
// > embedded structure.
//
// Why `decision24_sconcat_rc_balanced` above was green and yet blind (§2.2):
// its `ys` was a ONE-cell list of scalar words, and the surplus is
// `over-incs = (n − 1) interior nodes + h heap-typed elements` = `0 + 0`.
// The seam's only pre-S118 row sat exactly on the one point where the
// defect is invisible. The rows below restore both missing axes — `|ys| ≥ 2`
// and heap-typed elements — plus the rate and inc-count fences.
// =====================================================================

/// Read the RC word of a heap value through the canonical header offset.
///
/// # Safety
///
/// `ptr` MUST be a **live, not-yet-released base pointer** produced by this
/// module's allocators (`alloc_adt_2` / `alloc_adt_3` / `alloc_string`, i.e.
/// `alloc_with_rc`) and still owned by the caller across the read.
///
/// That is a **caller** property and the reason this is an `unsafe fn`: a
/// word gives no evidence of provenance, liveness or shape. The callers pass
/// `SCons` nodes and `Sexp` elements, which are blocks by their types.
unsafe fn rc_of(ptr: i64) -> i64 {
    // SAFETY: the caller guarantees `ptr` is a live `alloc_with_rc` base, so
    // `RC_OFFSET` (8) is inside the header every such allocation carries.
    unsafe { read_i64(ptr, HeapHeader::RC_OFFSET as usize) }
}

/// An SList of `n` cells whose elements are HEAP-typed — each a `SexpSym`
/// owning a heap `String`, so both missing axes of §2.2 (`|ys| ≥ 2` and
/// `h > 0`) are exercised at once.
fn heap_slist(n: usize) -> i64 {
    let items: Vec<i64> = (0..n).map(|i| make_sexp_sym(&format!("e{i}"))).collect();
    build_runtime_list(&items)
}

/// Every SCons node and every heap-typed element of an SList, head first —
/// the complete set of reference holders RE-1 says an embed must not touch
/// beyond the head.
///
/// # Safety
///
/// `ptr` MUST be a **live, well-formed SList** of `Sexp` elements, ending in
/// the `SNil` tag, whose `SCons` nodes come from `alloc_adt_3` and whose whole
/// chain the caller still owns across the walk.
///
/// The loop condition (`SLIST_REPR` reads a block) is a *termination* test,
/// not a validity test: it cannot distinguish an SCons base from any other
/// block word, so provenance, liveness and three-slot shape are the caller's
/// to guarantee — hence `unsafe fn`. The returned element pointers inherit
/// that guarantee and are only as valid as the chain they were read from.
unsafe fn nodes_and_elements(mut ptr: i64) -> (Vec<i64>, Vec<i64>) {
    use cranelisp_types::{SLIST_REPR, SumWord};
    let (mut nodes, mut elements) = (Vec::new(), Vec::new());
    while SLIST_REPR.classify(ptr as u64) == SumWord::Block {
        nodes.push(ptr);
        // SAFETY: the caller guarantees `ptr` is a live three-slot SCons base,
        // so both field offsets are inside its payload. A `Sexp` element is
        // a block by its type.
        elements.push(unsafe { read_i64(ptr, HeapAdt::field_offset(0) as usize) });
        // SAFETY: as above — field 1 is the same node's tail cell, and the
        // caller's contract extends to the chain it points at.
        ptr = unsafe { read_i64(ptr, HeapAdt::field_offset(1) as usize) };
    }
    (nodes, elements)
}

/// `allocs − deallocs` across one full `sconcat`-and-release cycle: build a
/// one-cell heap-typed `xs`, build `ys` from `build_ys`, concatenate,
/// release the result. Zero is the contract; a positive value is exactly the
/// undischargeable surplus RE-1 forbids.
fn sconcat_residual(build_ys: impl FnOnce() -> i64) -> isize {
    let a0 = alloc_count();
    let d0 = dealloc_count();
    let xs = build_runtime_list(&[make_sexp_sym("x")]);
    let ys = build_ys();
    let result = sconcat(xs, ys);
    consume_slist(result);
    (alloc_count() - a0) as isize - (dealloc_count() - d0) as isize
}

// spec: design/runtime/s118-structural-embedding-ownership.md §2 RE-1 —
// `decision24_sconcat_rc_balanced` widened off its blind point (§2.2): a
// TWO-cell `ys` (one interior node) whose elements are HEAP-typed. The
// deleted `deep_rc_inc_slist` performed `n + h = 4` incs where RE-1 licenses
// one, and tree-ownership `consume_slist` cannot discharge the surplus.
#[test]
fn re1_sconcat_heap_typed_two_cell_tail_balances_exactly() {
    let a0 = alloc_count();
    let d0 = dealloc_count();

    let xs = build_runtime_list(&[make_sexp_sym("x")]);
    let ys = heap_slist(2);
    let result = sconcat(xs, ys);

    // Value half first: the contract is the right list, then exact balance.
    // SAFETY: `result` is the SList `sconcat` just returned.
    let items = unsafe { read_slist(result) };
    assert_eq!(items.len(), 3, "xs ++ ys must have |xs| + |ys| items");

    consume_slist(result);

    let allocs = alloc_count() - a0;
    let deallocs = dealloc_count() - d0;
    assert_eq!(
        allocs,
        deallocs,
        "RE-1: embedding a 2-cell heap-typed tail must leave nothing behind; \
         allocs={allocs} deallocs={deallocs} residual={}. A deep inc mints \
         (n−1) interior-node + h element references no structural owner holds.",
        allocs as isize - deallocs as isize
    );
}

// spec: design/runtime/s118-structural-embedding-ownership.md §2 RE-1
// corollary — the RATE property, the unit-tier twin of e2e repro B4. The
// residual must be zero AND independent of `|ys|`: a fix that trimmed a
// constant surplus while leaving a per-node one would pass a single size.
#[test]
fn re1_sconcat_residual_is_zero_and_independent_of_tail_length() {
    let r1 = sconcat_residual(|| heap_slist(1));
    let r4 = sconcat_residual(|| heap_slist(4));
    let r8 = sconcat_residual(|| heap_slist(8));
    assert_eq!(
        (r1, r4, r8),
        (0, 0, 0),
        "RE-1 corollary: one embed leaks nothing at any tail length; got \
         |ys|=1 -> {r1}, |ys|=4 -> {r4}, |ys|=8 -> {r8}. A residual that GROWS \
         with |ys| is the deep-walk signature (`(n−1) + h`)."
    );
}

// spec: design/runtime/s118-structural-embedding-ownership.md §2 RE-1 /
// RE-3 — the DEPTH axis of the same corollary. A `ys` element that is itself
// a nested structure (`SexpList` holding an `SList`) must not move the inc
// count either: the element is owned by the node holding it, whatever it
// contains.
#[test]
fn re1_sconcat_residual_does_not_move_with_element_depth() {
    let flat = sconcat_residual(|| heap_slist(2));
    let nested = sconcat_residual(|| {
        let inner = build_runtime_list(&[make_sexp_sym("a"), make_sexp_sym("b")]);
        let deep = alloc_adt_2(TAG_SEXP_LIST, inner);
        build_runtime_list(&[deep, make_sexp_sym("c")])
    });
    assert_eq!(
        (flat, nested),
        (0, 0),
        "RE-1: the embed's reference count is a property of the EMBED, not of \
         what the embedded structure contains; flat -> {flat}, nested -> {nested}"
    );
}

// spec: design/runtime/s118-structural-embedding-ownership.md §5 — the
// NET-DELTA half of the inc-count fence, asserted against the reference counts
// themselves rather than by inspection, so a deep-inc regression fails here
// even if some future accounting change re-balanced the totals.
//
// Across one `sconcat` call the whole of `ys` must see a NET RC delta of
// zero at every node and every element: the head takes the single embed inc
// (RE-1) and gives it straight back to the Decision-24 `consume_slist(ys)`
// epilogue, and nothing else in the structure is touched at all. The summed
// delta is size-independent by construction — under the deep walk it is
// `(n + h) − 1`, which GROWS with `|ys|`.
//
// SCOPE (FIXME 0885): this row proves interior holders were UNTOUCHED and that
// the surplus does not scale with `|ys|`. It cannot see the difference between
// "one inc paired with one consume" and "neither" — both net to zero — so it
// does NOT pin the §3 ruling that the pair stays unconditional and explicit.
// That is the GROSS-TALLY half's job:
// `re1_embed_inc_tally_is_one_per_call_plus_one_per_copied_item` below.
#[test]
fn re1_embed_takes_exactly_one_reference_whatever_the_tail_size() {
    for n in [1usize, 2, 4, 8] {
        let a0 = alloc_count();
        let d0 = dealloc_count();

        let xs = build_runtime_list(&[make_sexp_sym("x")]);
        let ys = heap_slist(n);
        // SAFETY: `ys` is the well-formed SList `heap_slist` just built and this
        // test still owns; nothing has released it.
        let (nodes, elements) = unsafe { nodes_and_elements(ys) };
        // SAFETY: every pointer here was just read out of that live chain — the
        // nodes are its SCons bases, the elements its heap-typed heads — and the
        // chain is still owned, so each is a live `alloc_with_rc` base.
        let before: Vec<i64> = nodes
            .iter()
            .chain(&elements)
            .map(|p| unsafe { rc_of(*p) })
            .collect();

        let result = sconcat(xs, ys);

        // SAFETY: the same live pointers. `sconcat` took a reference on the
        // embedded head and released only the references it was handed, so the
        // whole of `ys` is still owned here — through `result`, which this test
        // has not released yet.
        let after: Vec<i64> = nodes
            .iter()
            .chain(&elements)
            .map(|p| unsafe { rc_of(*p) })
            .collect();
        let deltas: Vec<i64> = before.iter().zip(&after).map(|(b, a)| a - b).collect();
        let summed: i64 = deltas.iter().sum();
        assert_eq!(
            summed,
            0,
            "RE-1 inc-count fence at |ys|={n}: one embed = exactly one inc on \
             the stored node, paired with the Decision-24 consume, so the net \
             RC delta over the whole tail is 0. Got per-holder deltas {deltas:?} \
             (nodes {} then elements {}), summing to {summed}. A summed delta \
             that scales with |ys| is a producer minting references no owner \
             holds.",
            nodes.len(),
            elements.len()
        );

        consume_slist(result);
        assert_eq!(
            alloc_count() - a0,
            dealloc_count() - d0,
            "|ys|={n}: the cycle must also balance"
        );
    }
}

// =====================================================================
// The GROSS inc tally (FIXME 0885) — the structural pin for the §3 ruling
// =====================================================================
//
// WHY A SECOND FENCE. The net-delta row above proves the RC words of `ys` come
// back where they started. It is blind to the §3-REJECTED "move instead of
// inc-then-consume" variant (delete BOTH the embed mint of `ys` and
// `consume_slist(ys)`), because deleting a +1 and a −1 leaves every net delta
// exactly as it was — and that variant also passes every balance row and the
// shared-tail row. So the ruling that the pair stays UNCONDITIONAL and EXPLICIT
// (Principle 18 — enforce invariants structurally; Principle 26) had no fence.
//
// WHAT THIS ROW ADDS. The RC-stats `rc_inc` tally counts RC operations, not net
// effect, so it separates "one inc plus one consume" from "neither". The
// arithmetic pins BOTH terms of RE-1's licensed count independently:
//
//     tally(one sconcat call) = |xs items copied| + 1 embed
//
// Two scenario children run the SAME four-size tail matrix and differ only in
// `|xs|` (1 vs 3), against a control child that builds and releases identical
// fixtures without concatenating. With `C = TALLY_TAIL_SIZES.len()` calls:
//
//     D1 = C × (1 + e)        D3 = C × (3 + e)
//
// so `(D3 − D1) / (2C) = 1` is the per-copied-item rate and `D1/C − 1 = e` is
// the per-CALL embed constant. Two equations, two unknowns, both forced to 1.
//
// WHY THIS EXCLUDES THE MOVE VARIANT. Deleting the embed inc sets `e = 0`, so
// the expected pair `(D1, D3) = (8, 16)` becomes `(4, 12)` and both halves of
// the assertion fail. The exclusion argument has to live in this comment and in
// the arithmetic rather than in a committed red row: the rejected variant is a
// DELETION of shipped code, so it cannot be committed alongside the fix. What
// is committed is an assertion whose expected values are derived from the
// mechanism (`e = 1`), not observed from the implementation — `e` appears as a
// named constant below precisely so the derivation is auditable.
//
// WHY SUBPROCESSES. The `rc_inc` tally is a process-global counter gated on
// `CRANELISP_RC_STATS`, published only by the at-exit `[RC_STATS]` line. Arming
// is child-`Command` + `env_clear` ONLY — never `set_var` (a `LazyLock` already
// forced makes `set_var` a no-op that merely LOOKS armed; the standing gate is
// `tests/detector_arming_discipline_guard.rs`), and never suite-global. The
// three child bodies are ordinary non-`#[ignore]`d tests that assert their own
// alloc/dealloc balance, so the normal suite executes all of them unarmed on
// every run; only the parent reads their tallies.

/// The tail sizes every tally child sweeps. `|ys|` must not move the count.
const TALLY_TAIL_SIZES: [usize; 4] = [1, 2, 4, 8];

/// The embed constant RE-1 licenses: ONE reference per structural embed,
/// whatever the size and depth of the embedded structure. Derived from the
/// contract, not from the implementation — it is what this row asserts.
const EMBED_INCS_PER_CALL: i64 = 1;

/// One real retain, paired with its release. Every tally child runs this
/// first: `rc_stats_enabled()` (and with it the at-exit `[RC_STATS]` printer)
/// is only forced by the first `rc_inc`, so without it the
/// control child — which performs no incs of its own — would print no line at
/// all. It contributes exactly 1 to every child and cancels in the differences.
fn arm_rc_stats_printer() {
    let cell = alloc_adt_2(TAG_SEXP_INT, 0);
    mint(cell);
    consume_sexp(cell);
    consume_sexp(cell);
}

/// The fixture set every tally child builds, identically, for one tail size: a
/// one-item `xs`, a three-item `xs`, and a tail of size `n` for each. Building
/// and releasing an SList performs no RC incs; making the fixtures common
/// anyway means anything that is NOT `sconcat`'s inc traffic is identical
/// across the three children and cancels in the parent's differences.
fn tally_fixtures(n: usize) -> (i64, i64, i64, i64) {
    (heap_slist(1), heap_slist(3), heap_slist(n), heap_slist(n))
}

/// CONTROL child: builds the fixtures, concatenates NOTHING, releases both
/// pairs directly. Its tally is the process floor the scenarios subtract.
#[test]
fn re1_tally_child_control() {
    let (a0, d0) = (alloc_count(), dealloc_count());
    arm_rc_stats_printer();
    for n in TALLY_TAIL_SIZES {
        let (xs1, xs3, ys_a, ys_b) = tally_fixtures(n);
        consume_slist(xs1);
        consume_slist(ys_a);
        consume_slist(xs3);
        consume_slist(ys_b);
    }
    assert_eq!(
        alloc_count() - a0,
        dealloc_count() - d0,
        "the tally control child must balance"
    );
}

/// SCENARIO child, `|xs| = 1`: one `sconcat` per tail size; the three-item
/// fixture is released directly so the allocation work matches the control.
#[test]
fn re1_tally_child_xs1() {
    let (a0, d0) = (alloc_count(), dealloc_count());
    arm_rc_stats_printer();
    for n in TALLY_TAIL_SIZES {
        let (xs1, xs3, ys_a, ys_b) = tally_fixtures(n);
        consume_slist(sconcat(xs1, ys_a));
        consume_slist(xs3);
        consume_slist(ys_b);
    }
    assert_eq!(
        alloc_count() - a0,
        dealloc_count() - d0,
        "the |xs|=1 tally child must balance"
    );
}

/// SCENARIO child, `|xs| = 3`: the same shape with the other fixture pair
/// routed through `sconcat`, isolating the per-copied-item term.
#[test]
fn re1_tally_child_xs3() {
    let (a0, d0) = (alloc_count(), dealloc_count());
    arm_rc_stats_printer();
    for n in TALLY_TAIL_SIZES {
        let (xs1, xs3, ys_a, ys_b) = tally_fixtures(n);
        consume_slist(sconcat(xs3, ys_b));
        consume_slist(xs1);
        consume_slist(ys_a);
    }
    assert_eq!(
        alloc_count() - a0,
        dealloc_count() - d0,
        "the |xs|=3 tally child must balance"
    );
}

/// The libtest name of a child body in this binary (`module::path::fn`, with
/// the crate name stripped — libtest names are crate-root-relative).
fn tally_child_path(name: &str) -> String {
    let m = module_path!();
    let m = m.split_once("::").map(|(_, rest)| rest).unwrap_or(m);
    format!("{m}::{name}")
}

/// Run ONE child body in a fresh process with the RC-stats tally armed, and
/// return its at-exit `rc_inc` count. `env_clear` + an enumerated allow-list:
/// the arming reaches this child and nothing else, and no ambient `CRANELISP_*`
/// is inherited.
fn rc_inc_tally_of_child(child: &str) -> i64 {
    let exe = std::env::current_exe().expect("current_exe for the RC-stats tally child");
    let mut cmd = std::process::Command::new(&exe);
    cmd.env_clear();
    // The one inherited value: the dynamic-loader path this binary may need.
    if let Some(p) = std::env::var_os("LD_LIBRARY_PATH") {
        cmd.env("LD_LIBRARY_PATH", p);
    }
    cmd.env("CRANELISP_RC_STATS", "1");
    cmd.args([&tally_child_path(child), "--exact", "--nocapture"]);
    let out = cmd.output().expect("spawn the RC-stats tally child");
    let mut text = String::from_utf8_lossy(&out.stderr).into_owned();
    text.push_str(&String::from_utf8_lossy(&out.stdout));
    assert!(
        out.status.success(),
        "[{child}] the tally child must exit normally:\n{text}"
    );
    let line = text
        .lines()
        .find(|l| l.contains("[RC_STATS]"))
        .unwrap_or_else(|| panic!("[{child}] no [RC_STATS] line in child output:\n{text}"));
    let tok = line
        .split_whitespace()
        .find_map(|t| t.strip_prefix("rc_inc="))
        .unwrap_or_else(|| panic!("[{child}] [RC_STATS] line carries no rc_inc field: {line}"));
    tok.parse()
        .unwrap_or_else(|e| panic!("[{child}] rc_inc={tok:?} is not an integer: {e}"))
}

// spec: design/runtime/s118-structural-embedding-ownership.md §3 (the
// unconditional inc/consume ruling; "move instead of inc-then-consume" listed
// under Rejected mechanism alternatives) + §5 — the GROSS-TALLY half of the
// inc-count fence. See the block comment above for the derivation and for why
// the move-variant exclusion argument lives in the arithmetic.
#[test]
fn re1_embed_inc_tally_is_one_per_call_plus_one_per_copied_item() {
    let control = rc_inc_tally_of_child("re1_tally_child_control");
    let one_item = rc_inc_tally_of_child("re1_tally_child_xs1");
    let three_items = rc_inc_tally_of_child("re1_tally_child_xs3");

    let calls = TALLY_TAIL_SIZES.len() as i64;
    let (d1, d3) = (one_item - control, three_items - control);
    let (want1, want3) = (
        calls * (1 + EMBED_INCS_PER_CALL),
        calls * (3 + EMBED_INCS_PER_CALL),
    );
    assert_eq!(
        (d1, d3),
        (want1, want3),
        "RE-1 gross inc tally over {calls} `sconcat` calls (tail sizes \
         {TALLY_TAIL_SIZES:?}): each call must perform exactly |xs| copy incs \
         plus {EMBED_INCS_PER_CALL} embed inc, independent of |ys|. Expected \
         |xs|=1 -> {want1} and |xs|=3 -> {want3}; got {d1} and {d3} (raw \
         tallies control={control} xs1={one_item} xs3={three_items}).\n\
         \x20 - Both LOW by {calls} (i.e. {}, {}): the embed inc is gone. If the \
         `consume_slist(ys)` epilogue went with it the totals still balance and \
         every other RE-1 row stays green — that is the §3-REJECTED move variant, \
         and this row is its only fence (Principle 18).\n\
         \x20 - Growing with |ys|: a deep walk has returned (RE-1 corollary).",
        want1 - calls * EMBED_INCS_PER_CALL,
        want3 - calls * EMBED_INCS_PER_CALL
    );
}

// spec: design/runtime/s118-structural-embedding-ownership.md §5 (shared
// tail) — the case the head inc is LOAD-BEARING for, and the fence against
// the rejected deep-consume fix. The caller still holds `ys` after the call
// (Decision 24: heap-typed Var args are inc'd at the call site), so releasing
// the result must NOT tear the tail down; the two releases together balance.
#[test]
fn re1_shared_tail_survives_the_results_release() {
    let a0 = alloc_count();
    let d0 = dealloc_count();

    let ys = heap_slist(2);
    // The caller's own reference, plus the one the call consumes.
    mint(ys);
    let xs = build_runtime_list(&[make_sexp_sym("x")]);
    let result = sconcat(xs, ys);

    consume_slist(result);

    // The caller's binding is still alive and still reads correctly. (A
    // premature free here would be a stale read; under M1 quarantine it is a
    // detector hit, and in this profile the double-free assert in
    // `alloc::dealloc` catches the release below.)
    // SAFETY: `ys` is the caller's own still-owned reference — the test took an
    // extra one with `mint` before the call, and only the call's
    // reference has been released.
    assert_eq!(
        unsafe { rc_of(ys) },
        1,
        "the tail the caller still holds must survive"
    );
    // SAFETY: `ys` is the caller's still-owned SList.
    let items = unsafe { read_slist(ys) };
    assert_eq!(items.len(), 2, "the shared tail must still read correctly");

    consume_slist(ys);
    let (allocs, deallocs) = (alloc_count() - a0, dealloc_count() - d0);
    assert_eq!(
        allocs, deallocs,
        "both releases together must balance exactly; allocs={allocs} \
         deallocs={deallocs}"
    );
}

// spec: design/runtime/s118-structural-embedding-ownership.md §5 (shared
// tail, edge) — `ys` ALIASES a suffix of `xs`. The items copied out of `xs`
// and the node embedded as the tail are then the same allocation graph; the
// single head inc is what keeps the aliased suffix alive across
// `consume_slist(xs)`.
#[test]
fn re1_tail_aliasing_a_suffix_of_xs_balances_and_reads() {
    let a0 = alloc_count();
    let d0 = dealloc_count();

    let xs = heap_slist(3);
    // SAFETY: `xs` is the well-formed SList `heap_slist` just built and this
    // test still owns; nothing has released it.
    let (nodes, _) = unsafe { nodes_and_elements(xs) };
    let ys = nodes[2]; // the last SCons of xs
    // Passing the suffix as a second owned argument takes its own reference.
    mint(ys);

    let result = sconcat(xs, ys);
    // SAFETY: `result` is the SList `sconcat` just returned.
    let items = unsafe { read_slist(result) };
    assert_eq!(items.len(), 4, "xs ++ (suffix of xs) = 3 + 1 items");

    consume_slist(result);
    let (allocs, deallocs) = (alloc_count() - a0, dealloc_count() - d0);
    assert_eq!(
        allocs, deallocs,
        "aliased-suffix embed must balance; allocs={allocs} deallocs={deallocs}"
    );
}

// spec: design/runtime/s118-structural-embedding-ownership.md §5 (empty /
// nullary) — the empty-`xs` path (result IS `ys`) and the three `SNil`
// shapes. The embed mint asks `SLIST_REPR`, so a `ys` of `SNil` must never
// reach the RC field of a non-existent header.
#[test]
fn re1_empty_and_nullary_shapes_balance() {
    // xs = SNil, ys = heap: the empty-xs path.
    let a0 = alloc_count();
    let d0 = dealloc_count();
    let ys = heap_slist(2);
    let result = sconcat(TAG_SNIL, ys);
    assert_eq!(result, ys, "the empty-xs arm returns ys itself");
    consume_slist(result);
    assert_eq!(
        alloc_count() - a0,
        dealloc_count() - d0,
        "empty-xs arm must balance"
    );

    // xs = heap, ys = SNil.
    let a1 = alloc_count();
    let d1 = dealloc_count();
    let xs = heap_slist(2);
    let result = sconcat(xs, TAG_SNIL);
    // SAFETY: `result` is the SList `sconcat` just returned.
    assert_eq!(unsafe { read_slist(result) }.len(), 2);
    consume_slist(result);
    assert_eq!(
        alloc_count() - a1,
        dealloc_count() - d1,
        "empty-ys arm must balance"
    );

    // Both SNil: the heap is not touched at all.
    let a2 = alloc_count();
    let d2 = dealloc_count();
    assert_eq!(sconcat(TAG_SNIL, TAG_SNIL), TAG_SNIL);
    assert_eq!(alloc_count() - a2, 0, "SNil ++ SNil must not allocate");
    assert_eq!(dealloc_count() - d2, 0, "SNil ++ SNil must not free");
}

// spec: design/runtime/s118-structural-embedding-ownership.md §2 RE-3 — the
// sibling producer's per-field choice. `quote_sexp`'s `TAG_SEXP_SYM` /
// `TAG_SEXP_STR` arms DEEP-COPY the wrapper but RE-USE the `String` pointer,
// so they take exactly one inc on the leaf they re-use. Nested `SexpList`
// recursion re-uses nothing and incs nothing.
#[test]
fn re3_quote_sexp_string_reuse_and_nested_list_balance() {
    let a0 = alloc_count();
    let d0 = dealloc_count();
    let sym = make_sexp_sym("hello");
    let quoted = quote_sexp(sym);
    consume_sexp(quoted);
    assert_eq!(
        alloc_count() - a0,
        dealloc_count() - d0,
        "SexpSym quote re-uses the String with ONE inc — balance is exact"
    );

    let a1 = alloc_count();
    let d1 = dealloc_count();
    let inner = build_runtime_list(&[make_sexp_sym("a"), alloc_adt_2(TAG_SEXP_INT, 7)]);
    let nested = alloc_adt_2(TAG_SEXP_LIST, inner);
    let quoted = quote_sexp(nested);
    consume_sexp(quoted);
    assert_eq!(
        alloc_count() - a1,
        dealloc_count() - d1,
        "nested SexpList quote balances exactly"
    );
}

// spec: design/runtime/s118-structural-embedding-ownership.md §5 (negative /
// fence, "grep-zero") — no producer in `marshal.rs` performs an inc whose
// count scales with the size of a structure it embeds. `deep_rc_inc_slist`
// was deleted at S118 W2b and must have no successor: an embed-site inc that
// sits inside a walk over the embedded structure is the defect class, not an
// implementation detail.
#[test]
fn re1_marshal_has_no_size_scaling_embed_inc() {
    let src = include_str!("../marshal.rs");
    assert!(
        !src.contains("deep_rc_inc"),
        "`deep_rc_inc_slist` was deleted at S118 W2b (RE-1); a successor by \
         any name re-introduces the class"
    );
}

/// Child body for `quote_sexp_unknown_tag_aborts_without_unwinding`: quotes a
/// node carrying no Sexp constructor tag. It acts only when its parent sets
/// the marker, so an ordinary run passes without quoting.
#[test]
fn quote_sexp_unknown_tag_child() {
    if std::env::var_os("CRANELISP_PRIMITIVES_DEFECT_CHILD").is_none() {
        return;
    }
    let not_a_sexp = adt_node(99, [AdtField::Scalar(0)]);
    let _ = super::quote_sexp(not_a_sexp);
}

/// Spawn `quote_sexp_unknown_tag_child` in a fresh process, with stderr either
/// piped (captured) or redirected to `/dev/full` (every write fails).
#[cfg(unix)]
fn run_unknown_tag_child(stderr_to_dev_full: bool) -> std::process::Output {
    let exe = std::env::current_exe().expect("current_exe for the defect child");
    let mut cmd = std::process::Command::new(&exe);
    cmd.env_clear();
    if let Some(p) = std::env::var_os("LD_LIBRARY_PATH") {
        cmd.env("LD_LIBRARY_PATH", p);
    }
    cmd.env("CRANELISP_PRIMITIVES_DEFECT_CHILD", "1");
    cmd.args([
        &tally_child_path("quote_sexp_unknown_tag_child"),
        "--exact",
        "--nocapture",
        "--test-threads=1",
    ]);
    if stderr_to_dev_full {
        let full = std::fs::OpenOptions::new()
            .write(true)
            .open("/dev/full")
            .expect("open /dev/full");
        cmd.stderr(full);
    }
    cmd.output().expect("spawn the defect child")
}

// spec: design/primitives/primitives.md §2.5 — the unknown-tag arm is a defect:
// it ends the process on the abort path, naming the tag, and does not unwind
// (an unwinding panic would be caught by libtest and exit with status 101).
#[cfg(unix)]
#[test]
fn quote_sexp_unknown_tag_aborts_without_unwinding() {
    use std::os::unix::process::ExitStatusExt;
    let out = run_unknown_tag_child(false);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        out.status.signal(),
        Some(6),
        "expected SIGABRT, got {:?}:\n{stderr}",
        out.status
    );
    assert!(
        stderr.contains("unknown Sexp tag 99"),
        "the defect names the tag:\n{stderr}"
    );
}

// spec: design/primitives/primitives.md §2.5 — the diagnostic write must not
// itself unwind: with stderr on `/dev/full` (every write fails) the arm still
// reaches `abort()`. `eprintln!` panics on a failed write, which libtest would
// catch and report as status 101.
#[cfg(target_os = "linux")]
#[test]
fn quote_sexp_unknown_tag_aborts_when_stderr_write_fails() {
    use std::os::unix::process::ExitStatusExt;
    let out = run_unknown_tag_child(true);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        out.status.signal(),
        Some(6),
        "expected SIGABRT with stderr on /dev/full, got {:?}:\n{stdout}",
        out.status
    );
}
