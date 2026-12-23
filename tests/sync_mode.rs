// sync_mode.rs — which tests run with disk syncs as no-ops.
//
// The setup script `tests/scripts/nosync.sh` preloads a library that makes
// `fsync` and `fdatasync` succeed at once, for every test but the small set that
// the filter in `.config/nextest.toml` leaves out. A sync of a descriptor that
// cannot exist tells the two apart: a real one fails. Without the first test, a
// library that was not loaded would show only as slowness.
//
// QA: tests/plan/s130-evidence-delta.md §13.216 item 6.
#![cfg(target_os = "linux")]

unsafe extern "C" {
    fn fsync(fd: i32) -> i32;
    fn fdatasync(fd: i32) -> i32;
}

fn syncs_of_no_descriptor() -> (i32, i32) {
    // SAFETY: both calls take an integer and touch no memory of this process.
    unsafe { (fsync(-1), fdatasync(-1)) }
}

// spec: tests/AGENTS.md §Disk syncs — the run's syncs are no-ops, in the test and in the processes it starts.
#[test]
fn syncs_are_no_ops_in_the_run() {
    assert_eq!(
        syncs_of_no_descriptor(),
        (0, 0),
        "the no-op sync library is not loaded; run through `cargo nextest run`, \
         whose setup script preloads it"
    );
    let preload = std::env::var("LD_PRELOAD").unwrap_or_default();
    assert!(
        preload.contains("libnosync.so"),
        "a started compiler does not get the library: {preload:?}"
    );
}

// spec: tests/AGENTS.md §Disk syncs — the kept set, to which this test belongs, has real syncs.
#[test]
fn syncs_are_real_in_the_kept_set() {
    assert_eq!(
        syncs_of_no_descriptor(),
        (-1, -1),
        "a test of the kept set runs with no-op syncs"
    );
}
