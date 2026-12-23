use super::*;
use crate::test_child::{self, selected};
use cranelisp_platform::{
    CLAdt, CLAdtType, CLHeap, CLString, CLType, HostCallbacks, HostContext, Schema,
    set_global_schema,
};
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

/// The count word of a host block, as the canonical release reads it.
fn count_of(base: i64) -> &'static AtomicI64 {
    // SAFETY: `base` is a live block from this allocator; the count is the
    // 8-aligned word at `RC_OFFSET`.
    unsafe {
        &*((base as *const u8).add(cranelisp_types::HeapHeader::RC_OFFSET as usize)
            as *const AtomicI64)
    }
}

/// A host block holding one scalar field, whose count a platform has taken to
/// zero and handed over.
fn handed_over_block() -> i64 {
    let base = crate::alloc::alloc_with_rc(8) as i64;
    count_of(base).store(0, Ordering::SeqCst);
    base
}

/// What the canonical release does with a block that holds no counted field:
/// decrement, then free on the last reference. Returns the count it was
/// entered with.
fn release_as_canonical(base: i64) -> i64 {
    let entered_with = count_of(base).fetch_sub(1, Ordering::SeqCst);
    if entered_with == 1 {
        // SAFETY: this was the last reference to a block from this allocator.
        unsafe { crate::alloc::dealloc(base as *mut u8) };
    }
    entered_with
}

extern "C" fn plain_release(base: i64) {
    release_as_canonical(base);
}

/// What one test release observed.
struct Observed {
    calls: AtomicUsize,
    base: AtomicI64,
    entered_with: AtomicI64,
}

impl Observed {
    const fn new() -> Self {
        Self {
            calls: AtomicUsize::new(0),
            base: AtomicI64::new(0),
            entered_with: AtomicI64::new(i64::MIN),
        }
    }

    fn record(&self, base: i64) {
        self.calls.fetch_add(1, Ordering::SeqCst);
        self.base.store(base, Ordering::SeqCst);
        self.entered_with
            .store(release_as_canonical(base), Ordering::SeqCst);
    }

    #[track_caller]
    fn assert_one_release_of(&self, base: i64) {
        assert_eq!(self.calls.load(Ordering::SeqCst), 1, "called once");
        assert_eq!(
            self.base.load(Ordering::SeqCst),
            base,
            "with the block's base"
        );
        assert_eq!(
            self.entered_with.load(Ordering::SeqCst),
            1,
            "the canonical release is entered with a count of one"
        );
    }
}

/// A block the release freed has left the host's ledger and live set.
#[track_caller]
fn assert_freed_once(base: i64, deallocs_before: usize) {
    assert_eq!(
        crate::alloc::dealloc_count(),
        deallocs_before + 1,
        "the block is freed once, through the counted free"
    );
    #[cfg(debug_assertions)]
    assert!(
        !crate::alloc::is_live(base as usize),
        "the block is no longer live"
    );
    let _ = base;
}

fn release_key(base: i64, key: &str) {
    release(base, key.as_ptr(), key.len());
}

struct NoOwner;

fn owner() -> Arc<dyn Send + Sync> {
    Arc::new(NoOwner)
}

// --- Cell 1: a registered key --------------------------------------------

static CELL1: Observed = Observed::new();
extern "C" fn cell1_release(base: i64) {
    CELL1.record(base);
}

// spec: design/intrinsics/platform-host.md §4 — the callback enters the
// registered release once, at a restored count of one, and the block is freed
// through the counted free.
#[test]
fn a_registered_key_is_released_at_a_restored_count_of_one() {
    const KEY: &str = "intrinsics-test/Cell1";
    unsafe { register_platform_release(KEY, cell1_release, owner()) };
    let base = handed_over_block();
    let deallocs_before = crate::alloc::dealloc_count();

    release_key(base, KEY);

    CELL1.assert_one_release_of(base);
    assert_freed_once(base, deallocs_before);
}

// --- Cell 2: through the platform crate ----------------------------------

struct Probe;
impl CLAdtType for Probe {
    const TYPE_NAME: &'static str = "(intrinsics-test/Probe core/Int)";
}

static CELL2: Observed = Observed::new();
extern "C" fn cell2_release(base: i64) {
    CELL2.record(base);
}

static PLATFORM: HostContext = HostContext::new();

/// Install the schema entry `Probe`'s operations look up: one constructor,
/// tag 1, with one field. A one-constructor type with fields is held as
/// blocks under every policy.
fn install_probe_schema() {
    let artifact = "\
;; layout-hash: test
(schema
  ((intrinsics-test/Probe core/Int) 1
    (Probe 1 ((value primitives/Int)))))";
    set_global_schema(Schema::parse(artifact).expect("the probe schema parses"));
}

/// The part of a platform's entry this crate's tests need: install the host's
/// callbacks.
unsafe extern "C" fn wiring_entry(callbacks: *const HostCallbacks) -> PlatformManifest {
    // SAFETY: the door passes a table that is live for this call.
    unsafe { PLATFORM.init(callbacks) };
    empty_manifest()
}

fn wire_platform() {
    let manifest = unsafe { load_platform_manifest(cranelisp_platform::ABI_VERSION, wiring_entry) };
    assert!(manifest.is_some(), "a matching stamp enters the platform");
}

// spec: design/intrinsics/platform-host.md §8 cell 2 — a block the platform
// constructed and dropped reaches the release registered under its marker's
// key, once, and never the plain free.
#[test]
fn a_platform_adt_block_reaches_the_release_registered_for_its_key() {
    wire_platform();
    install_probe_schema();
    unsafe { register_platform_release(Probe::TYPE_NAME, cell2_release, owner()) };
    let value = CLAdt::<Probe>::construct(1, &[7]);
    let base = value.to_raw();
    let deallocs_before = crate::alloc::dealloc_count();

    drop(value);

    CELL2.assert_one_release_of(base);
    assert_freed_once(base, deallocs_before);
}

// spec: design/platform/platform.md §4.6 — a platform wrapper's last
// release of a string reaches this allocator's counted free (row HF-1).
#[test]
fn platform_last_release_is_counted_by_the_host_allocator() {
    wire_platform();
    let s = CLString::from("released by the platform");
    let base = s.to_raw();
    let deallocs_before = crate::alloc::dealloc_count();
    #[cfg(debug_assertions)]
    assert!(
        crate::alloc::is_live(base as usize),
        "the host allocated the string"
    );

    drop(s.into_owned_consuming());

    assert_freed_once(base, deallocs_before);
}

// --- Cell 3: an unknown key ----------------------------------------------

const UNKNOWN_KEY: &str = "(intrinsics-test/Unregistered core/Int)";

fn child(name: &str) -> String {
    test_child::child_path(module_path!(), name)
}

#[test]
fn child_releases_an_unregistered_key() {
    if !selected("child_releases_an_unregistered_key") {
        return;
    }
    release_key(handed_over_block(), UNKNOWN_KEY);
    eprintln!("RETURNED-FROM-RELEASE");
}

#[test]
fn child_releases_the_same_key_registered() {
    if !selected("child_releases_the_same_key_registered") {
        return;
    }
    unsafe { register_platform_release(UNKNOWN_KEY, plain_release, owner()) };
    release_key(handed_over_block(), UNKNOWN_KEY);
    eprintln!("RETURNED-FROM-RELEASE");
}

// spec: design/intrinsics/platform-host.md §6 — a release under a key the map
// does not hold ends the process with status 1 and one line naming the key.
#[test]
fn an_unknown_key_ends_the_process_naming_the_key() {
    let end = test_child::run(&child("child_releases_an_unregistered_key"), &[]);
    assert_eq!(
        end.code,
        Some(crate::panic::FAULT_EXIT_STATUS),
        "{}",
        end.stderr
    );
    let expected = format!("error: platform release: no release is registered for `{UNKNOWN_KEY}`");
    let reports: Vec<_> = end
        .stderr
        .lines()
        .filter(|l| l.starts_with("error: "))
        .collect();
    assert_eq!(reports, [expected.as_str()], "{}", end.stderr);
    assert!(
        !end.stderr.contains("RETURNED-FROM-RELEASE"),
        "{}",
        end.stderr
    );
}

// spec: design/intrinsics/platform-host.md §8 cell 3 — the control: the same
// child with the key registered releases and exits cleanly.
#[test]
fn the_same_key_registered_releases_and_exits_cleanly() {
    let end = test_child::run(&child("child_releases_the_same_key_registered"), &[]);
    assert_eq!(end.code, Some(0), "{}", end.stderr);
    assert!(
        end.stderr.contains("RETURNED-FROM-RELEASE"),
        "{}",
        end.stderr
    );
}

// --- Cell 4: in-flight retention -----------------------------------------

struct DropFlag(&'static AtomicBool);
impl Drop for DropFlag {
    fn drop(&mut self) {
        self.0.store(true, Ordering::SeqCst);
    }
}

const CELL4_KEY: &str = "intrinsics-test/Cell4";
static CELL4_FIRST_DROPPED: AtomicBool = AtomicBool::new(false);
static CELL4_FIRST_DROPPED_IN_FLIGHT: AtomicBool = AtomicBool::new(true);
static CELL4_SECOND_DROPPED: AtomicBool = AtomicBool::new(false);

extern "C" fn cell4_reregistering_release(base: i64) {
    unsafe {
        register_platform_release(
            CELL4_KEY,
            plain_release,
            Arc::new(DropFlag(&CELL4_SECOND_DROPPED)),
        )
    };
    CELL4_FIRST_DROPPED_IN_FLIGHT
        .store(CELL4_FIRST_DROPPED.load(Ordering::SeqCst), Ordering::SeqCst);
    release_as_canonical(base);
}

// spec: design/intrinsics/platform-host.md §3.2 — a replacement made while the
// replaced release runs does not drop that release's owner until it returns.
#[test]
fn a_release_in_flight_keeps_its_owner_across_its_replacement() {
    unsafe {
        register_platform_release(
            CELL4_KEY,
            cell4_reregistering_release,
            Arc::new(DropFlag(&CELL4_FIRST_DROPPED)),
        )
    };

    completes_within_ten_seconds(|| release_key(handed_over_block(), CELL4_KEY));

    assert!(
        !CELL4_FIRST_DROPPED_IN_FLIGHT.load(Ordering::SeqCst),
        "the replaced owner must live while its release runs"
    );
    assert!(
        CELL4_FIRST_DROPPED.load(Ordering::SeqCst),
        "the replaced owner is dropped once its release returns"
    );
    assert!(
        !CELL4_SECOND_DROPPED.load(Ordering::SeqCst),
        "the map holds the replacing owner"
    );
}

// --- Cell 5: re-entrance --------------------------------------------------

const CELL5_INNER_KEY: &str = "intrinsics-test/Cell5Inner";
const CELL5_OUTER_KEY: &str = "intrinsics-test/Cell5Outer";
const CELL5_REGISTERING_KEY: &str = "intrinsics-test/Cell5Registering";

extern "C" fn cell5_nesting_release(base: i64) {
    release_key(handed_over_block(), CELL5_INNER_KEY);
    release_as_canonical(base);
}

extern "C" fn cell5_registering_release(base: i64) {
    unsafe { register_platform_release("intrinsics-test/Cell5Late", plain_release, owner()) };
    release_as_canonical(base);
}

/// Run `f` on its own thread; a deadlock shows as a timeout, not a hung suite.
#[track_caller]
fn completes_within_ten_seconds(f: impl FnOnce() + Send + 'static) {
    let (done, finished) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        f();
        let _ = done.send(());
    });
    finished
        .recv_timeout(Duration::from_secs(10))
        .expect("the release completes without deadlock");
}

// spec: design/intrinsics/platform-host.md §4 — no lock is held across a
// release: one that releases another key, and one that registers a key, each
// complete.
#[test]
fn a_release_can_release_again_and_register_without_deadlock() {
    unsafe {
        register_platform_release(CELL5_INNER_KEY, plain_release, owner());
        register_platform_release(CELL5_OUTER_KEY, cell5_nesting_release, owner());
        register_platform_release(CELL5_REGISTERING_KEY, cell5_registering_release, owner());
    }
    let deallocs_before = crate::alloc::dealloc_count();

    completes_within_ten_seconds(|| release_key(handed_over_block(), CELL5_OUTER_KEY));
    completes_within_ten_seconds(|| release_key(handed_over_block(), CELL5_REGISTERING_KEY));

    assert_eq!(
        crate::alloc::dealloc_count(),
        deallocs_before + 3,
        "the outer, the inner and the registering release each free their block"
    );
}

// --- Cell 6: the door -----------------------------------------------------

fn empty_manifest() -> PlatformManifest {
    PlatformManifest {
        name: std::ptr::null(),
        name_len: 0,
        version: std::ptr::null(),
        version_len: 0,
        functions: std::ptr::null(),
        function_count: 0,
    }
}

static ENTRY_CALLS: AtomicUsize = AtomicUsize::new(0);
static ENTRY_SAW: Mutex<Option<[usize; 4]>> = Mutex::new(None);

unsafe extern "C" fn recording_entry(callbacks: *const HostCallbacks) -> PlatformManifest {
    ENTRY_CALLS.fetch_add(1, Ordering::SeqCst);
    // SAFETY: the door passes a table that is live for this call.
    let cb = unsafe { &*callbacks };
    *ENTRY_SAW.lock().unwrap() = Some([
        cb.alloc as usize,
        cb.alloc_with_tag as usize,
        cb.free as usize,
        cb.release as usize,
    ]);
    empty_manifest()
}

// spec: design/arch/platform-interface.md §5.8 — a stamp one below or one
// above the host's version is refused before the entry is called; an equal
// stamp calls it once, with the host's four callbacks.
#[test]
fn the_door_calls_the_entry_only_for_an_equal_stamp() {
    let host = cranelisp_platform::ABI_VERSION;

    let below = unsafe { load_platform_manifest(host - 1, recording_entry) };
    let above = unsafe { load_platform_manifest(host + 1, recording_entry) };
    assert!(
        below.is_none() && above.is_none(),
        "a differing stamp is refused"
    );
    assert_eq!(
        ENTRY_CALLS.load(Ordering::SeqCst),
        0,
        "a refused entry is not called"
    );

    let equal = unsafe { load_platform_manifest(host, recording_entry) };
    assert!(equal.is_some(), "an equal stamp yields the manifest");
    assert_eq!(
        ENTRY_CALLS.load(Ordering::SeqCst),
        1,
        "the entry is called once"
    );
    assert_eq!(
        *ENTRY_SAW.lock().unwrap(),
        Some([
            crate::alloc::heap_alloc_payload as *const () as usize,
            crate::alloc::cranelisp_alloc_with_tag as *const () as usize,
            crate::alloc::platform_free as *const () as usize,
            release as *const () as usize,
        ]),
        "the entry receives the host's callbacks"
    );
}

// spec: design/arch/platform-interface.md §6.6 — DEF-6 divergence-proofing.
// The one builder wires `alloc` to the PAYLOAD-returning `heap_alloc_payload`,
// never the base-returning `heap_alloc`, and each other entry to the host's.
#[test]
fn host_callbacks_alloc_is_payload_returning() {
    let cb = host_callbacks();
    assert_eq!(
        cb.alloc as usize,
        crate::alloc::heap_alloc_payload as *const () as usize,
        "DEF-6: alloc must be the payload-returning heap_alloc_payload"
    );
    assert_ne!(
        cb.alloc as usize,
        crate::alloc::heap_alloc as *const () as usize,
        "DEF-6: alloc must NOT be the base-returning heap_alloc"
    );
    assert_eq!(
        cb.alloc_with_tag as usize,
        crate::alloc::cranelisp_alloc_with_tag as *const () as usize
    );
    assert_eq!(
        cb.free as usize,
        crate::alloc::platform_free as *const () as usize
    );
    assert_eq!(cb.release as usize, release as *const () as usize);
}

// --- Cell 7: the linked start's door -------------------------------------

static CELL7_LINKED: Observed = Observed::new();
extern "C" fn cell7_linked_release(base: i64) {
    CELL7_LINKED.record(base);
}

static CELL7_REPLACING: Observed = Observed::new();
extern "C" fn cell7_replacing_release(base: i64) {
    CELL7_REPLACING.record(base);
}

// spec: design/intrinsics/platform-host.md §3.2 — a release registered through
// the C door, with no owner, is served as a Rust registration is, and a later
// Rust registration of the same key replaces it.
#[test]
fn the_c_door_registers_a_release_that_a_rust_registration_replaces() {
    const KEY: &str = "intrinsics-test/Cell7";
    cranelisp_register_platform_release(KEY.as_ptr(), KEY.len(), cell7_linked_release);
    let first = handed_over_block();
    let deallocs_before = crate::alloc::dealloc_count();

    release_key(first, KEY);

    CELL7_LINKED.assert_one_release_of(first);
    assert_freed_once(first, deallocs_before);

    unsafe { register_platform_release(KEY, cell7_replacing_release, owner()) };
    let second = handed_over_block();
    release_key(second, KEY);

    CELL7_REPLACING.assert_one_release_of(second);
    assert_eq!(
        CELL7_LINKED.calls.load(Ordering::SeqCst),
        1,
        "the replaced release is not called again"
    );
}

// --- Cell 9: in-flight retention under a drain ---------------------------

const CELL9_KEY: &str = "intrinsics-test/Cell9";
static CELL9_PAIR_RAN: AtomicBool = AtomicBool::new(false);
static CELL9_OWNER_DROPPED: AtomicBool = AtomicBool::new(false);
static CELL9_OWNER_DROPPED_AFTER_PAIR: AtomicBool = AtomicBool::new(false);

/// The owner whose code a recorded pair names: it notes whether that pair had
/// run when it was dropped.
struct Cell9Owner;
impl Drop for Cell9Owner {
    fn drop(&mut self) {
        CELL9_OWNER_DROPPED_AFTER_PAIR
            .store(CELL9_PAIR_RAN.load(Ordering::SeqCst), Ordering::SeqCst);
        CELL9_OWNER_DROPPED.store(true, Ordering::SeqCst);
    }
}

extern "C" fn cell9_pending_discharge(base: i64) {
    CELL9_PAIR_RAN.store(true, Ordering::SeqCst);
    // SAFETY: the release took the block's count to zero; it owns nothing.
    unsafe { crate::alloc::dealloc(base as *mut u8) };
}

/// A canonical release that defers: it decrements, then hands the block to
/// the drain. It first replaces its own registration, so the callback's
/// in-flight clone is the owner's last.
extern "C" fn cell9_deferring_release(base: i64) {
    unsafe { register_platform_release(CELL9_KEY, plain_release, owner()) };
    assert_eq!(count_of(base).fetch_sub(1, Ordering::SeqCst), 1);
    crate::drop::drain_discharge(base, cell9_pending_discharge);
}

/// Runs inside a drain: the platform's release of a handed-over block.
extern "C" fn cell9_discharge_releasing_through_the_callback(block: i64) {
    release_key(handed_over_block(), CELL9_KEY);
    // SAFETY: a drain test block at count zero; it owns nothing.
    unsafe { crate::alloc::dealloc(block as *mut u8) };
}

// spec: design/intrinsics/platform-host.md §4, §8 cell 9 — under a drain, the
// callback's retention is dropped after the pair its release recorded has run
#[test]
fn a_release_deferred_by_a_drain_keeps_its_owner_until_the_pair_runs() {
    unsafe { register_platform_release(CELL9_KEY, cell9_deferring_release, Arc::new(Cell9Owner)) };
    let deallocs_before = crate::alloc::dealloc_count();
    let outer = crate::alloc::alloc_with_rc(8) as i64;

    crate::drop::drain_discharge(outer, cell9_discharge_releasing_through_the_callback);

    assert!(
        CELL9_PAIR_RAN.load(Ordering::SeqCst),
        "the recorded pair ran"
    );
    assert!(
        CELL9_OWNER_DROPPED.load(Ordering::SeqCst),
        "the owner is dropped"
    );
    assert!(
        CELL9_OWNER_DROPPED_AFTER_PAIR.load(Ordering::SeqCst),
        "the owner outlives the pair that names its code"
    );
    assert_eq!(
        crate::alloc::dealloc_count(),
        deallocs_before + 2,
        "the outer block and the released block are each freed once"
    );
}
