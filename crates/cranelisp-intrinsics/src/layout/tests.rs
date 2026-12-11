use super::*;
use crate::test_child::{self, selected};
use std::ffi::CString;

fn check(linked: &[u8], expected: &str, name: &str) {
    let expected = CString::new(expected).unwrap();
    let name = CString::new(name).unwrap();
    cranelisp_check_layout_hash(
        linked.as_ptr(),
        expected.as_ptr().cast::<u8>(),
        name.as_ptr().cast::<u8>(),
    );
}

// spec: design/intrinsics/platform-host.md §5 — `linked` is the platform's
// NUL-terminated hash; a matching hash returns, and bytes after the NUL are
// not part of it.
#[test]
fn matching_hashes_return() {
    // Reaching the end without aborting is the test.
    check(
        b"239228b4b2e2ecb1\0(schema (shapes/Rectangle))",
        "239228b4b2e2ecb1",
        "shapes",
    );
}

// spec: design/intrinsics/platform-host.md §5 — an empty hash is a lone NUL and
// matches an empty `expected`.
#[test]
fn an_empty_hash_matches_an_empty_expected() {
    check(b"\0", "", "shapes");
}

fn child(name: &str) -> String {
    test_child::child_path(module_path!(), name)
}

#[test]
fn child_checks_a_drifted_hash() {
    if !selected("child_checks_a_drifted_hash") {
        return;
    }
    check(b"deadbeefdeadbeef\0", "239228b4b2e2ecb1", "shapes");
    eprintln!("RETURNED-FROM-CHECK");
}

#[test]
fn child_checks_a_hash_extending_the_expected() {
    if !selected("child_checks_a_hash_extending_the_expected") {
        return;
    }
    check(b"239228b4b2e2ecb1ff\0", "239228b4b2e2ecb1", "shapes");
    eprintln!("RETURNED-FROM-CHECK");
}

#[track_caller]
fn assert_refused(end: &test_child::Ending) {
    assert_eq!(end.signal, Some(libc::SIGABRT), "{}", end.stderr);
    assert!(
        end.stderr.contains(
            "platform 'shapes' layout hash mismatch — run /platform-schema shapes and rebuild"
        ),
        "{}",
        end.stderr
    );
    assert!(
        !end.stderr.contains("RETURNED-FROM-CHECK"),
        "{}",
        end.stderr
    );
}

// spec: design/arch/platform-interface.md §5.5.4 — a drifted hash prints the
// rebuild guidance and aborts before `main`.
#[test]
fn a_drifted_hash_aborts_with_rebuild_guidance() {
    assert_refused(&test_child::run(&child("child_checks_a_drifted_hash"), &[]));
}

// spec: design/intrinsics/platform-host.md §5 — the hash ends at its NUL: one
// that extends the expected text is a mismatch, not a prefix match.
#[test]
fn a_hash_extending_the_expected_aborts() {
    assert_refused(&test_child::run(
        &child("child_checks_a_hash_extending_the_expected"),
        &[],
    ));
}
