use super::*;

// spec: design/arch/test-discovery.md §6 — the wrapper closure reads its
// captured GOT-slot address and indirects to the current code pointer.
#[test]
fn wrapper_indirects_through_captured_slot_and_is_late_bound() {
    // Stand up a slot (an AtomicPtr-shaped i64 cell) holding a code pointer.
    extern "C" fn test_a() -> i64 {
        0
    } // None (pass)
    extern "C" fn test_b() -> i64 {
        12345
    } // some heap ptr sentinel

    let mut slot: i64 = test_a as *const u8 as i64;
    let slot_addr = (&raw mut slot) as i64;

    let closure = unsafe { alloc_test_wrapper_closure(slot_addr) };
    // The closure's code_ptr is the wrapper; capture[0] is the slot address.
    unsafe {
        assert_eq!(
            *((closure as *const u8).add(16) as *const i64),
            discovered_test_wrapper as *const u8 as i64
        );
        assert_eq!(*((closure as *const u8).add(32) as *const i64), slot_addr);
    }

    // Invoke the wrapper: indirects through the slot to test_a → 0.
    assert_eq!(discovered_test_wrapper(closure), 0);

    // Late binding: redefine the slot's contents (write THROUGH the slot
    // address, exactly as a redefinition's GOT store would) → the wrapper
    // runs the new body. Writing via the pointer (not the local) is also
    // what the wrapper reads, so there is no dead-store.
    unsafe {
        *(slot_addr as *mut i64) = test_b as *const u8 as i64;
    }
    assert_eq!(discovered_test_wrapper(closure), 12345);

    // Null env / null slot guard.
    assert_eq!(discovered_test_wrapper(0), 0);
}

// spec: design/arch/test-discovery.md §6 — null TEST_RUNNER → empty Vec.
#[test]
fn extern_returns_empty_vec_when_no_session() {
    // No TEST_RUNNER set on this thread.
    let v = discover_tests_extern(0);
    assert_ne!(v, 0, "should return a heap (Vec ...), even if empty");
    // len field at offset 16 must be 0.
    let len = unsafe { *((v as *const u8).add(16) as *const i64) };
    assert_eq!(len, 0);
}

// spec: design/arch/test-discovery.md §6 — the `(Vec String)` argument is
// read as module paths, in order; a null argument reads as no paths.
#[test]
fn module_path_argument_reads_each_string_in_order() {
    let elements = ["alpha", "beta/gamma"]
        .iter()
        .map(|s| {
            let bytes = s.as_bytes();
            cranelisp_intrinsics::heap_string::heap_alloc_string(bytes.as_ptr(), bytes.len())
        })
        .collect();
    // SAFETY: each element is one owned reference to a fresh HeapString.
    let vec = unsafe { cranelisp_intrinsics::vec_runtime::vec_strings_from_owned(elements) };

    let paths = unsafe { read_module_paths(vec.raw_for_read()) };
    assert_eq!(
        paths,
        [
            ModuleFullPath::from("alpha"),
            ModuleFullPath::from("beta/gamma")
        ]
    );
    assert!(unsafe { read_module_paths(0) }.is_empty());

    cranelisp_intrinsics::drop::consume_vec_of_string(vec);
}
