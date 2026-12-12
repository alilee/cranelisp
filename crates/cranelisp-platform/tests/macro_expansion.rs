//! Crate-integration tests for the `declare_platform!` macro's exports
//! (platform-interface.md §5.5.5): the ABI stamp
//! (`__cranelisp_abi_version_<name>`), the exported GOT
//! (`__cranelisp_got_platform_<name>`), the manifest entry
//! (`cranelisp_platform_manifest_<name>`), and the embedded generated schema
//! with its layout hash (`__cranelisp_layout_hash_<name>`).
//!
//! These assert the *behaviour* of the macro's emitted exports; the
//! *compilation contract* of the arm surface is in `macro_full_arm_compile.rs`.

use cranelisp_platform::{
    CLAdt, CLAdtType, CLAdtView, CLHeap, CLInt, HostContext, SchedulingClass, Schema,
    set_global_schema,
};
use std::sync::atomic::Ordering;

// Static HOST required by declare_platform!.
static HOST: HostContext = HostContext::new();

// An author-defined marker type keyed by FQ name (the macro no longer emits
// these; the author declares them — a few lines).
struct Rectangle;
impl CLAdtType for Rectangle {
    const TYPE_NAME: &'static str = "shapes/Rectangle";
}

// Two trivial extern fns the macro references. We do not call them through the
// language; we only need them to populate the GOT + manifest.
#[allow(unsafe_op_in_unsafe_fn)]
pub extern "C" fn noop_fn() -> cranelisp_platform::CLIO<CLInt> {
    cranelisp_platform::CLIO::pure(CLInt::from(0i64))
}

#[allow(unsafe_op_in_unsafe_fn)]
pub extern "C" fn second_fn() -> cranelisp_platform::CLIO<CLInt> {
    cranelisp_platform::CLIO::pure(CLInt::from(1i64))
}

cranelisp_platform::declare_platform! {
    name: "macro-test",
    version: "0.1.0",
    host: HOST,
    schema: "\
;; layout-hash: macrotesthash
(schema
  (shapes/Rectangle 1
    (Rectangle 0 ((w primitives/Int) (h primitives/Int)))))",
    functions: [
        noop_fn {
            cl_name: "noop",
            sig: "(Fn [] (IO primitives/Int))",
            doc: "noop",
            params: [],
            scheduling: SchedulingClass::Commutative,
        },
        second_fn {
            cl_name: "second",
            sig: "(Fn [] (IO primitives/Int))",
            doc: "second",
            params: [],
            scheduling: SchedulingClass::Sequential,
        },
    ]
}

// The macro emits these `pub` items at this module's root (the GOT static + the
// manifest entry fn). The GOT carries `export_name`/`no_mangle` link names for
// the host; the Rust identifiers `__CRANELISP_PLATFORM_GOT` /
// `cranelisp_platform_manifest` are reachable in-crate directly.

extern "C" fn test_alloc(_size: i64) -> i64 {
    0
}

// No string is built in this test binary, so none is freed.
extern "C" fn unreached_free(_base: i64) {
    unreachable!("no string is freed in this test binary")
}

// The one block this binary builds holds no counted word, so its release is
// its own free.
extern "C" fn test_release(base: i64, _type_key: *const u8, _type_key_len: usize) {
    // SAFETY: `base` is the test's block, whose header records its size.
    unsafe {
        let total = *(base as *const i64) as usize;
        let layout = std::alloc::Layout::from_size_align_unchecked(total, 8);
        std::alloc::dealloc(base as *mut u8, layout);
    }
}

/// Call the macro-emitted manifest entry point exactly as the host would, so
/// the GOT-populate + schema-install side effects run.
fn invoke_manifest() -> cranelisp_platform::PlatformManifest {
    let callbacks = cranelisp_platform::HostCallbacks {
        alloc: test_alloc,
        alloc_with_tag: cranelisp_platform::null_alloc_with_tag,
        free: unreached_free,
        release: test_release,
    };
    unsafe { cranelisp_platform_manifest(&callbacks) }
}

// spec: design/arch/platform-interface.md §5.1 — the macro exports the GOT
// `__cranelisp_got_platform_<name>` and populates slot i with functions[i]'s
// pointer (manifest order IS GOT slot order).
#[test]
fn macro_exports_got_in_manifest_order() {
    let manifest = invoke_manifest();
    assert_eq!(manifest.function_count, 2);

    // GOT slot i must equal manifest functions[i].ptr — one declared order.
    let functions =
        unsafe { std::slice::from_raw_parts(manifest.functions, manifest.function_count) };
    for (i, f) in functions.iter().enumerate() {
        let got_ptr = __CRANELISP_PLATFORM_GOT[i].load(Ordering::Acquire) as *const u8;
        assert_eq!(
            got_ptr, f.ptr,
            "GOT slot {i} must hold the fn pointer of manifest functions[{i}]"
        );
    }
    // Slot 0 is noop_fn, slot 1 is second_fn — distinct, non-null.
    let s0 = __CRANELISP_PLATFORM_GOT[0].load(Ordering::Acquire);
    let s1 = __CRANELISP_PLATFORM_GOT[1].load(Ordering::Acquire);
    assert!(!s0.is_null() && !s1.is_null());
    assert_ne!(s0, s1, "the two functions occupy distinct GOT slots");
}

// The exports read back by their linked names, as a loader reads them.
unsafe extern "C" {
    #[link_name = "__cranelisp_abi_version_macro-test"]
    static STAMP: u32;
    #[link_name = "__cranelisp_layout_hash_macro-test"]
    static LAYOUT_HASH: core::ffi::c_char;
}

// spec: design/arch/platform-interface.md §5.8 — the schema arm exports the
// stamp: one `u32` holding the crate's `ABI_VERSION`, under the name the host
// computes with `platform_abi_version_symbol`.
#[test]
fn macro_exports_abi_stamp_under_the_helper_name() {
    assert_eq!(
        cranelisp_platform::platform_abi_version_symbol("macro-test"),
        "__cranelisp_abi_version_macro-test"
    );
    // SAFETY: the macro defines the symbol as a `u32` static.
    assert_eq!(unsafe { STAMP }, cranelisp_platform::ABI_VERSION);
}

// spec: design/arch/platform-interface.md §5.5.4 — the layout hash is the
// header's text followed by one NUL, so a reader that stops at the first NUL
// reads the whole hash.
#[test]
fn macro_exports_layout_hash_as_nul_terminated_bytes() {
    assert_eq!(&__CRANELISP_LAYOUT_HASH, b"macrotesthash\0");
    // SAFETY: the export is a NUL-terminated byte array.
    let read = unsafe { core::ffi::CStr::from_ptr(&raw const LAYOUT_HASH) };
    assert_eq!(read.to_bytes(), b"macrotesthash");
}

// spec: design/arch/platform-interface.md §5.5 — the macro installs the
// embedded generated schema so a block's read_field resolves fields by name.
#[test]
fn macro_installs_schema_for_name_based_read() {
    invoke_manifest(); // installs the global schema
    // Allocate a synthetic Rectangle and read its fields by name.
    let base = {
        let total = 16 + 8 + 2 * 8; // header + tag-slot + 2 fields
        unsafe {
            let layout = std::alloc::Layout::from_size_align_unchecked(total, 8);
            let p = std::alloc::alloc_zeroed(layout);
            *(p as *mut i64) = total as i64;
            *((p as *mut i64).add(1)) = 1;
            let payload = p.add(16);
            *(payload as *mut u32) = 0; // tag
            *((payload.add(8)) as *mut i64) = 11; // w
            *((payload.add(16)) as *mut i64) = 22; // h
            p as i64
        }
    };
    let CLAdtView::Block(r) = CLAdt::<Rectangle>::from_raw(base).view() else {
        panic!("a Rectangle is never a tag");
    };
    assert_eq!(i64::from(r.read_field::<CLInt>("w")), 11);
    assert_eq!(i64::from(r.read_field::<CLInt>("h")), 22);
    drop(CLAdt::<Rectangle>::from_raw(base).into_owned_consuming());
    // Belt-and-braces: a freshly parsed copy of the same artifact agrees.
    let _ = set_global_schema; // surface witness — the installer is public
    let schema = Schema::parse(
        ";; layout-hash: x\n(schema (shapes/Rectangle 1 (Rectangle 0 ((w primitives/Int)))))",
    )
    .unwrap();
    assert!(schema.lookup_type("shapes/Rectangle").is_some());
}
