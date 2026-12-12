use super::*;
use crate::source_census::{expected, production_sources, token_sites};
use cranelisp_types::{SumRepr, SumWord};
use std::path::Path;

// spec: design/runtime/s119-typed-consume-funnel.md §5 — dropping an armed
// owner without discharging it is a located debug failure.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "LEAKED Owned heap handle")]
fn leaked_owner_trips_the_debug_drop_bomb() {
    let raw = crate::heap_string::alloc_string(b"leaked") as i64;
    let _owner = unsafe { Owned::from_abi(raw) };
}

// spec: design/runtime/s119-typed-consume-funnel.md §5 — consuming the same
// fixture disarms the owner and balances its allocation without a false alarm.
#[cfg(debug_assertions)]
#[test]
fn consumed_owner_is_silent_and_balanced() {
    let allocs_before = crate::alloc::alloc_count();
    let deallocs_before = crate::alloc::dealloc_count();
    let raw = crate::heap_string::alloc_string(b"consumed") as i64;
    let owner = unsafe { Owned::from_abi(raw) };

    crate::rc::consume_shallow(owner);

    assert_eq!(
        crate::alloc::alloc_count() - allocs_before,
        crate::alloc::dealloc_count() - deallocs_before,
        "the consumed handle fixture must balance"
    );
}

// spec: design/runtime/s119-typed-consume-funnel.md §5 — an unrelated unwind
// remains survivable while an owner is in scope.
#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "unrelated handle test panic")]
fn owner_drop_during_unrelated_unwind_does_not_double_panic() {
    let raw = crate::heap_string::alloc_string(b"unwind") as i64;
    let _owner = unsafe { Owned::from_abi(raw) };
    panic!("unrelated handle test panic");
}

// spec: design/runtime/s119-typed-consume-funnel.md §3 — the unsafe adoption
// and disarm vocabulary remains confined to the approved intrinsics seams.
#[test]
fn typed_handle_trusted_base_matches_the_approved_intrinsics_allow_list() {
    let sources = production_sources();

    // Entries receive their references as handles, so adoption at an entry is
    // not a site here; what remains mints a fresh allocation or takes a field
    // out of a node whose count reached zero.
    assert_eq!(
        token_sites(&sources, "Owned::from_abi"),
        expected(&[
            ("drop.rs::consume_vec_with", 1),
            ("drop.rs::owned_field", 1),
            ("handle.rs::Borrowed::to_owned", 1),
            ("handle.rs::Borrowed::to_owned_as", 1),
            ("handle.rs::test_owned", 1),
            ("heap_string.rs::alloc_owned_string", 1),
            ("io.rs::ProducedValue::drop", 1),
            ("io.rs::TrampolineFrame::drop", 2),
            ("io.rs::call_continuation", 1),
            ("io.rs::feed_continuation", 2),
            ("io.rs::read_bind_transition", 1),
            ("ivar.rs::ivar_create", 1),
            ("panic.rs::cranelisp_run_program", 1),
            ("reactor.rs::ForceState::release", 1),
            ("reactor.rs::supervised", 1),
            ("trace.rs::alloc_adt", 1),
            ("trace.rs::consume_trace_call", 4),
            ("trace.rs::release_list", 2),
            ("vec_runtime.rs::UnpublishedVecStrings::publish", 1),
            ("vec_runtime.rs::new_vec", 1),
        ])
    );
    assert_eq!(token_sites(&sources, "Borrowed::from_abi"), expected(&[]));
    // The parent-borrow projection.
    assert_eq!(
        token_sites(&sources, ".field("),
        expected(&[
            ("io.rs::read_bind_transition", 2),
            ("trace.rs::take_field", 1),
            ("trace_format.rs::render_adt", 1),
        ])
    );
    assert_eq!(
        token_sites(&sources, ".to_owned()"),
        expected(&[
            ("io.rs::read_bind_transition", 2),
            ("trace.rs::take_field", 1),
        ])
    );
    // The sum-typed mint.
    assert_eq!(
        token_sites(&sources, ".to_owned_as("),
        expected(&[("trace.rs::take_field", 1)])
    );

    assert_eq!(
        token_sites(&sources, "mem::forget"),
        expected(&[
            ("handle.rs::Owned::into_raw", 1),
            ("reactor.rs::OwnedCWaker::wake", 1),
        ])
    );

    let handle = &sources[Path::new("handle.rs")];
    let owned_decl = handle.find("pub struct Owned").unwrap();
    let owned_attributes = &handle[owned_decl.saturating_sub(300)..owned_decl];
    assert!(!owned_attributes.contains("derive(Clone"));
    assert!(!owned_attributes.contains("derive(Copy"));
    assert!(!handle.contains("impl Clone for Owned"));
    assert!(!handle.contains("impl Copy for Owned"));
    assert!(!sources[Path::new("drop.rs")].contains("pub type ElemConsumeFn"));
}

/// The count word of a live block.
fn count_of(base: i64) -> i64 {
    // SAFETY: callers pass a live block, whose header holds the count.
    unsafe { crate::heap_access::read_i64(base, cranelisp_types::HeapHeader::RC_OFFSET as isize) }
}

// spec: design/intrinsics/ownership-and-disposal.md §2.1, §8 — the reader asks
// the case: `Tags` reads every word as a tag, `Blocks` every word as a block,
// and `TagOrBlock` reads a word below its bound as a tag and the bound, a live
// block and a negative word as a block.
#[test]
fn classify_reads_a_word_as_its_case_says() {
    let bound = SumRepr::TagOrBlock
        .tag_bound()
        .expect("the mixed case has a bound") as i64;
    let block = crate::heap_string::alloc_string(b"block") as i64;
    let words = [0, bound - 1, bound, block, -1];
    let read = |repr: SumRepr| -> Vec<SumWord> {
        words
            .iter()
            .map(|word| {
                // SAFETY: each word is a tag or the live fixture block.
                unsafe { Borrowed::from_abi(word) }.classify(repr)
            })
            .collect()
    };

    assert_eq!(
        read(SumRepr::Tags),
        words.map(|word| SumWord::Tag(word as u64)).to_vec(),
        "every value of a `Tags` type is a tag, with no bound"
    );
    assert_eq!(read(SumRepr::Blocks), vec![SumWord::Block; words.len()]);
    assert_eq!(
        read(SumRepr::TagOrBlock),
        vec![
            SumWord::Tag(0),
            SumWord::Tag(bound as u64 - 1),
            SumWord::Block,
            SumWord::Block,
            SumWord::Block,
        ],
        "the bound is a block, and a negative word read unsigned is a block"
    );
    crate::rc::consume_shallow(crate::handle::test_owned(block));
}

// spec: design/intrinsics/ownership-and-disposal.md §2.1.2, §8 — the sum-typed
// mint takes no count for a tag and one for a block, and allocates nothing.
#[test]
fn to_owned_as_retains_a_block_and_takes_no_count_for_a_tag() {
    let block = crate::heap_string::alloc_string(b"block") as i64;
    let allocs = crate::alloc::alloc_count();
    let deallocs = crate::alloc::dealloc_count();

    // A tag: a word no allocation backs, which a retain would write through.
    let tag = 0i64;
    // SAFETY: `tag` is a value of a `TagOrBlock` type.
    let minted = unsafe { Borrowed::from_abi(&tag) }.to_owned_as(SumRepr::TagOrBlock);
    assert_eq!(minted.into_raw(), tag, "a tag mints as itself");

    // The live block read as a `Tags` value is a tag, so its count stays.
    // SAFETY: the block is live for the borrow.
    let as_tag = unsafe { Borrowed::from_abi(&block) }.to_owned_as(SumRepr::Tags);
    assert_eq!(
        count_of(block),
        1,
        "a word classified as a tag takes no count"
    );
    let _ = as_tag.into_raw();

    for repr in [SumRepr::TagOrBlock, SumRepr::Blocks] {
        // SAFETY: the block is live for the borrow.
        let retained = unsafe { Borrowed::from_abi(&block) }.to_owned_as(repr);
        assert_eq!(count_of(block), 2, "{repr:?}: a block is retained once");
        crate::rc::consume_shallow(retained);
        assert_eq!(count_of(block), 1);
    }

    assert_eq!(
        crate::alloc::alloc_count() - allocs,
        0,
        "the mint allocates nothing"
    );
    assert_eq!(crate::alloc::dealloc_count() - deallocs, 0);
    crate::rc::consume_shallow(crate::handle::test_owned(block));
}
