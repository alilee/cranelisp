use super::*;
use crate::{CLInt, CLString, HostCallbacks, HostContext};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

// Install a schema for the test process. OnceLock means the first install
// in this test binary wins; all fixtures share one combined schema.
fn ensure_test_schema() {
    let artifact = "\
;; layout-hash: test
(schema
  (shapes/Rectangle
    (Rectangle 0 ((w primitives/Int) (h primitives/Int))))
  (shapes/OptionInt
    (None 0 ())
    (Some 1 ((val primitives/Int))))
  (shapes/Pick
    (Left 0 ((l primitives/Int)))
    (Right 1 ((r primitives/Int) (extra primitives/Int))))
  ((shapes/Wrap shapes/Rectangle)
    (Empty 0 ())
    (Full 1 ((item shapes/Rectangle))))
  (shapes/Holder
    (Holder 0 ((wrapped (shapes/Wrap shapes/Rectangle)) (label primitives/String)))))";
    let schema = Schema::parse(artifact).expect("test schema parses");
    set_global_schema(schema);
}

/// Allocate a block in the host's layout:
///   `[alloc_size: i64][rc: i64 = 1][tag: u32][pad: u32][field0: i64]…`
/// and return its base.
fn alloc_block(tag: u32, fields: &[i64]) -> i64 {
    let total_size = HEAP_HEADER_SIZE as usize + 8 + fields.len() * 8;
    // SAFETY: the layout is non-zero-sized and 8-aligned; every write is in
    // bounds of `total_size`.
    unsafe {
        let layout = std::alloc::Layout::from_size_align_unchecked(total_size, 8);
        let base = std::alloc::alloc_zeroed(layout);
        *(base as *mut i64) = total_size as i64;
        *((base as *mut i64).add(1)) = 1;
        let payload = base.add(HEAP_HEADER_SIZE as usize);
        *(payload as *mut u32) = tag;
        for (i, val) in fields.iter().enumerate() {
            *((payload.add(8 + i * 8)) as *mut i64) = *val;
        }
        base as i64
    }
}

/// The mock host's free: give a block back through the size its header records.
fn free_block(base: i64) {
    // SAFETY: `base` came from `alloc_block` or `test_alloc_with_tag`, whose
    // header records the allocation's total size at base+0.
    unsafe {
        let total_size = *(base as *const i64) as usize;
        let layout = std::alloc::Layout::from_size_align_unchecked(total_size, 8);
        std::alloc::dealloc(base as *mut u8, layout);
    }
}

fn read_rc(base: i64) -> i64 {
    // SAFETY: `base` is a live block from `alloc_block`.
    unsafe { *((base + 8) as *const i64) }
}

// A host whose `alloc_with_tag` builds a real block and counts its calls, whose
// `free` records the base it is handed, and whose `release` records the base
// and key. The mock blocks hold no counted words, so a release is one free.
static ALLOC_WITH_TAG_CALLS: AtomicUsize = AtomicUsize::new(0);
static FREED: Mutex<Vec<i64>> = Mutex::new(Vec::new());
static RELEASED: Mutex<Vec<(i64, String)>> = Mutex::new(Vec::new());

extern "C" fn unused_alloc(_size: i64) -> i64 {
    panic!("these tests build no string or IO node")
}

extern "C" fn test_alloc_with_tag(tag: u32, field_count: u32, fields_ptr: *const i64) -> i64 {
    ALLOC_WITH_TAG_CALLS.fetch_add(1, Ordering::SeqCst);
    // SAFETY: `construct` passes its field slice's pointer and length.
    let fields = unsafe { std::slice::from_raw_parts(fields_ptr, field_count as usize) };
    alloc_block(tag, fields)
}

extern "C" fn recording_free(base: i64) {
    FREED.lock().unwrap().push(base);
    free_block(base);
}

extern "C" fn recording_release(base: i64, type_key: *const u8, type_key_len: usize) {
    // SAFETY: the wrapper passes its marker's `TYPE_NAME`, a `&'static str`.
    let key = unsafe { std::slice::from_raw_parts(type_key, type_key_len) };
    let key = String::from_utf8(key.to_vec()).expect("the key is UTF-8");
    RELEASED.lock().unwrap().push((base, key));
    free_block(base);
}

fn wire_test_host() {
    let cb = HostCallbacks {
        alloc: unused_alloc,
        alloc_with_tag: test_alloc_with_tag,
        free: recording_free,
        release: recording_release,
    };
    let host = HostContext::new();
    // SAFETY: `&cb` is a valid HostCallbacks for the duration of init.
    unsafe { host.init(&cb) };
}

fn frees_of(base: i64) -> usize {
    FREED.lock().unwrap().iter().filter(|&&b| b == base).count()
}

/// The keys `release` received for `base`, in call order.
fn release_keys_of(base: i64) -> Vec<String> {
    RELEASED
        .lock()
        .unwrap()
        .iter()
        .filter(|(b, _)| *b == base)
        .map(|(_, key)| key.clone())
        .collect()
}

/// Drop the last reference to a block through its wrapper, as a platform does.
fn release_last<T: CLAdtType>(base: i64) {
    drop(CLAdt::<T>::from_raw(base).into_owned_consuming());
}

fn panic_text(result: std::thread::Result<()>) -> String {
    let payload = result.expect_err("the call must panic");
    payload
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
        .expect("panic payload is text")
}

fn block_of<T: CLAdtType>(adt: CLAdt<T>) -> CLAdtBlock<T> {
    match adt.view() {
        CLAdtView::Block(block) => block,
        CLAdtView::Tag(tag) => panic!("expected a block, the word is tag {tag}"),
    }
}

fn tag_of<T: CLAdtType>(adt: CLAdt<T>) -> Option<u32> {
    match adt.view() {
        CLAdtView::Tag(tag) => Some(tag),
        CLAdtView::Block(_) => None,
    }
}

struct Rectangle;
impl CLAdtType for Rectangle {
    const TYPE_NAME: &'static str = "shapes/Rectangle";
}

struct OptionInt;
impl CLAdtType for OptionInt {
    const TYPE_NAME: &'static str = "shapes/OptionInt";
}

struct Pick;
impl CLAdtType for Pick {
    const TYPE_NAME: &'static str = "shapes/Pick";
}

struct Holder;
impl CLAdtType for Holder {
    const TYPE_NAME: &'static str = "shapes/Holder";
}

/// The schema key of the applied field type, in the generator's text.
struct WrapRectangle;
impl CLAdtType for WrapRectangle {
    const TYPE_NAME: &'static str = "(shapes/Wrap shapes/Rectangle)";
}

/// The head of the applied field type only.
struct WrapHead;
impl CLAdtType for WrapHead {
    const TYPE_NAME: &'static str = "shapes/Wrap";
}

struct MissingType;
impl CLAdtType for MissingType {
    const TYPE_NAME: &'static str = "shapes/Missing";
}

// ---------------------------------------------------------------------
// The view: a word is a tag or a block (row TB-1)
// ---------------------------------------------------------------------

// spec: design/arch/platform-interface.md §5.6 — a word read as unsigned below
// NULLARY_TAG_THRESHOLD is a tag; at or above it, a block. The view reads no
// memory, so no block is needed for any of these words.
#[test]
fn view_classes_words_at_the_threshold_boundary() {
    let threshold = cranelisp_types::NULLARY_TAG_THRESHOLD as i64;
    assert_eq!(tag_of(CLAdt::<OptionInt>::from_raw(0)), Some(0));
    assert_eq!(
        tag_of(CLAdt::<OptionInt>::from_raw(threshold - 1)),
        Some(threshold as u32 - 1)
    );
    assert_eq!(tag_of(CLAdt::<OptionInt>::from_raw(threshold)), None);
    // Unsigned: a negative word is not a tag, so `Tag(u32)` never truncates.
    assert_eq!(tag_of(CLAdt::<OptionInt>::from_raw(-1)), None);
}

// spec: design/platform/platform.md §4.5 — `read_tag` on a tag is the word
// itself; on a block it is the u32 at payload+0.
#[test]
fn read_tag_answers_for_either_case() {
    wire_test_host();
    assert_eq!(CLAdt::<OptionInt>::from_raw(2).read_tag(), 2);
    let base = alloc_block(1, &[7]);
    assert_eq!(CLAdt::<OptionInt>::from_raw(base).read_tag(), 1);
    release_last::<OptionInt>(base);
}

// spec: design/platform/platform.md §4.5 — a tag is not counted: no count
// operation dereferences it and no owned wrapper over it is released.
#[test]
fn tag_counts_nothing() {
    wire_test_host();
    let tag = CLAdt::<OptionInt>::from_raw(2);
    tag.inc_rc();
    tag.dec_rc();
    drop(tag.own());
    drop(tag.into_owned_consuming());
    assert_eq!(frees_of(2), 0, "a tag is never handed to the host");
    assert!(
        release_keys_of(2).is_empty(),
        "a tag is never handed to the host"
    );
}

// spec: design/platform/platform.md §4.5, §4.6 — control: a block is counted at
// base+8, and its last reference is released by its type once, never freed.
#[test]
fn block_counts_and_its_last_reference_is_released_once() {
    wire_test_host();
    let base = alloc_block(1, &[7]);
    let adt = CLAdt::<OptionInt>::from_raw(base);
    adt.inc_rc();
    assert_eq!(read_rc(base), 2);
    adt.dec_rc();
    assert_eq!(read_rc(base), 1);
    assert!(release_keys_of(base).is_empty());
    drop(adt.into_owned_consuming());
    assert_eq!(release_keys_of(base), vec!["shapes/OptionInt".to_string()]);
    assert_eq!(frees_of(base), 0);
}

// ---------------------------------------------------------------------
// `construct` (rows TB-1, TB-1a)
// ---------------------------------------------------------------------

// spec: design/arch/platform-interface.md §5.6 — `construct` with no fields
// returns the tag and calls no host entry.
#[test]
fn construct_without_fields_returns_the_tag_without_the_host() {
    wire_test_host();
    let before = ALLOC_WITH_TAG_CALLS.load(Ordering::SeqCst);
    let below = cranelisp_types::NULLARY_TAG_THRESHOLD as u32 - 1;
    for tag in [0, 2, below] {
        let owned = CLAdt::<OptionInt>::construct(tag, &[]);
        assert_eq!(owned.to_raw(), tag as i64);
        assert_eq!(tag_of(*owned), Some(tag));
        drop(owned);
        assert_eq!(frees_of(tag as i64), 0);
        assert!(release_keys_of(tag as i64).is_empty());
    }
    assert_eq!(ALLOC_WITH_TAG_CALLS.load(Ordering::SeqCst), before);
}

// spec: design/platform/platform.md §4.5 (row TB-1a) — a field-less tag at the
// threshold would read back as a block's base, so `construct` refuses it,
// naming the tag and the type, before any host call.
#[test]
fn construct_without_fields_refuses_a_tag_at_the_threshold() {
    wire_test_host();
    let before = ALLOC_WITH_TAG_CALLS.load(Ordering::SeqCst);
    let threshold = cranelisp_types::NULLARY_TAG_THRESHOLD as u32;
    let text = panic_text(catch_unwind(|| {
        drop(CLAdt::<OptionInt>::construct(threshold, &[]));
    }));
    assert!(
        text.contains(&threshold.to_string()),
        "names the tag: {text}"
    );
    assert!(text.contains("shapes/OptionInt"), "names the type: {text}");
    assert_eq!(ALLOC_WITH_TAG_CALLS.load(Ordering::SeqCst), before);
}

// spec: tests/plan/s128-evidence-delta.md §7 — `construct` with fields makes
// one host call and takes its counted fields without counting them; the built
// block reads them back.
#[test]
fn construct_with_fields_takes_counted_fields_without_counting_them() {
    wire_test_host();
    ensure_test_schema();
    let string = alloc_block(0, &[0]);
    let wrapped = alloc_block(0, &[]);
    let before = ALLOC_WITH_TAG_CALLS.load(Ordering::SeqCst);

    let built = CLAdt::<Holder>::construct(0, &[wrapped, string]);

    assert_eq!(ALLOC_WITH_TAG_CALLS.load(Ordering::SeqCst), before + 1);
    assert_eq!(read_rc(string), 1, "the string field is not counted");
    assert_eq!(read_rc(wrapped), 1, "the block field is not counted");
    let block = block_of(*built);
    assert_eq!(block.read_field::<CLString>("label").to_raw(), string);
    assert_eq!(
        block.read_field::<CLAdt<WrapRectangle>>("wrapped").to_raw(),
        wrapped
    );
    let built_base = built.to_raw();
    drop(built);
    assert_eq!(
        release_keys_of(built_base),
        vec!["shapes/Holder".to_string()]
    );
    drop(CLString::from_raw_i64(string).into_owned_consuming());
    release_last::<WrapRectangle>(wrapped);
}

// ---------------------------------------------------------------------
// Field reads on the block
// ---------------------------------------------------------------------

// spec: design/arch/platform-interface.md §5.5 — read_field on a product
// resolves byte offsets BY NAME from the embedded schema.
#[test]
fn read_field_product_by_name() {
    wire_test_host();
    ensure_test_schema();
    let base = alloc_block(0, &[3, 4]);
    let r = block_of(CLAdt::<Rectangle>::from_raw(base));
    assert_eq!(i64::from(r.read_field::<CLInt>("w")), 3);
    assert_eq!(i64::from(r.read_field::<CLInt>("h")), 4);
    // Self-qualified product field works too.
    assert_eq!(i64::from(r.read_field::<CLInt>("Rectangle.w")), 3);
    release_last::<Rectangle>(base);
}

// spec: design/arch/platform-interface.md §5.5 — sum-type field access is
// dot-qualified by constructor name.
#[test]
fn read_field_sum_dot_qualified() {
    wire_test_host();
    ensure_test_schema();
    let base = alloc_block(1, &[7]);
    let opt = block_of(CLAdt::<OptionInt>::from_raw(base));
    assert_eq!(i64::from(opt.read_field::<CLInt>("Some.val")), 7);
    release_last::<OptionInt>(base);
}

// spec: design/platform/platform.md §6.1 (row TB-1b) — control: a read naming
// the block's own constructor reads the field.
#[test]
fn field_read_on_the_named_constructor_reads() {
    wire_test_host();
    ensure_test_schema();
    let base = alloc_block(1, &[5, 9]);
    let pick = block_of(CLAdt::<Pick>::from_raw(base));
    assert_eq!(i64::from(pick.read_field::<CLInt>("Right.extra")), 9);
    release_last::<Pick>(base);
}

// spec: design/platform/platform.md §6.1 (row TB-1b) — a read naming another
// constructor than the block holds is refused, naming the type, the field,
// the constructor asked for and the one the block holds.
#[test]
fn field_read_on_another_constructor_is_refused() {
    wire_test_host();
    ensure_test_schema();
    let base = alloc_block(0, &[5]);
    let pick = block_of(CLAdt::<Pick>::from_raw(base));
    let text = panic_text(catch_unwind(|| {
        let _ = pick.read_field::<CLInt>("Right.extra");
    }));
    for part in ["shapes/Pick", "Right.extra", "Right", "Left"] {
        assert!(text.contains(part), "names {part}: {text}");
    }
    release_last::<Pick>(base);
}

// spec: design/platform/platform.md §6.1 (row TB-1b) — `own_field` makes the
// same check before it counts the word it would read.
#[test]
fn own_field_on_another_constructor_is_refused_before_counting() {
    wire_test_host();
    ensure_test_schema();
    let child = alloc_block(0, &[1, 2]);
    let base = alloc_block(0, &[child]);
    let full = block_of(CLAdt::<WrapRectangle>::from_raw(base));
    // The block is `Empty`'s tag 0 with a word in field 0: asking for
    // `Full.item` must not count that word.
    let result = catch_unwind(AssertUnwindSafe(|| {
        drop(full.own_field::<CLAdt<Rectangle>>("Full.item"));
    }));
    assert!(panic_text(result).contains("Empty"));
    assert_eq!(read_rc(child), 1, "the refused read counted nothing");
    release_last::<WrapRectangle>(base);
    release_last::<Rectangle>(child);
}

// spec: design/arch/platform-interface.md §5.5 — a witness mismatch panics.
#[test]
#[should_panic(expected = "witness mismatch")]
fn field_type_witness_mismatch_panics() {
    ensure_test_schema();
    let base = alloc_block(0, &[3, 4]);
    let r = block_of(CLAdt::<Rectangle>::from_raw(base));
    let _ = r.read_field::<crate::CLBool>("w");
}

// spec: design/platform/platform.md §6.1 (row HR-1a) — an ADT witness passes
// when the marker's key is the field type's whole schema key.
#[test]
fn applied_field_witness_passes_on_the_whole_key() {
    wire_test_host();
    ensure_test_schema();
    let base = alloc_block(0, &[0, 0]);
    let holder = block_of(CLAdt::<Holder>::from_raw(base));
    let wrapped: CLAdt<WrapRectangle> = holder.read_field("wrapped");
    assert_eq!(tag_of(wrapped), Some(0));
    release_last::<Holder>(base);
}

// spec: design/platform/platform.md §6.1 (row HR-1a) — a head-only marker on an
// applied field is refused at the read.
#[test]
#[should_panic(expected = "witness mismatch")]
fn applied_field_witness_refuses_a_head_only_key() {
    ensure_test_schema();
    let base = alloc_block(0, &[0, 0]);
    let holder = block_of(CLAdt::<Holder>::from_raw(base));
    let _: CLAdt<WrapHead> = holder.read_field("wrapped");
}

// spec: design/platform/platform.md §4.5 — `own_field` of a field that holds a
// tag hands back an owned tag, which counts nothing.
#[test]
fn own_field_of_a_tag_counts_nothing() {
    wire_test_host();
    ensure_test_schema();
    let base = alloc_block(0, &[0, 0]);
    let holder = block_of(CLAdt::<Holder>::from_raw(base));
    let wrapped = holder.own_field::<CLAdt<WrapRectangle>>("wrapped");
    assert_eq!(tag_of(*wrapped), Some(0));
    drop(wrapped);
    assert_eq!(frees_of(0), 0);
    release_last::<Holder>(base);
}

// spec: design/arch/platform-interface.md §5.5 — an unqualified field on a
// sum is rejected (ambiguous).
#[test]
#[should_panic(expected = "schema lookup miss")]
fn sum_unqualified_field_rejected() {
    ensure_test_schema();
    let base = alloc_block(1, &[7]);
    let opt = block_of(CLAdt::<OptionInt>::from_raw(base));
    let _ = opt.read_field::<CLInt>("val");
}

// spec: design/platform/adt-marker-binding.md §6 — an unknown marker key is
// diagnosed as a type-key miss and lists the artifact's known keys, rather
// than blaming the requested field with an empty constructor list.
#[test]
#[should_panic(expected = "schema type-key miss")]
fn unknown_type_key_is_not_misattributed_to_the_field() {
    ensure_test_schema();
    let _ = resolve_field::<MissingType>("anything");
}

// CLAdt is #[repr(transparent)] — round-trips through i64.
#[test]
fn cladt_repr_transparent_roundtrips() {
    let raw: i64 = 0xDEAD_BEEF_CAFE_BABEu64 as i64;
    let r: CLAdt<Rectangle> = CLAdt::from_raw(raw);
    assert_eq!(r.to_raw(), raw);
    assert_eq!(
        std::mem::size_of::<CLAdt<Rectangle>>(),
        std::mem::size_of::<i64>()
    );
}
