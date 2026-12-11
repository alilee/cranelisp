//! Static library bundle for standalone Cranelisp executables.
//!
//! This crate produces a single `.a` file (`libcranelisp_exe_bundle.a`) that
//! bundles the Cranelisp runtime (allocator, RC, string ops, IO trampoline,
//! primitives, marshal) with the Rust standard library. Platform functions
//! are linked separately as rlibs via the system linker.
//!
//! Build with: `cargo build -p cranelisp-exe-bundle`
//!
//! The resulting `.a` appears in `target/debug/` or `target/release/`.
//!
//! ## Force-link incantation — intrinsics
//!
//! The `pub use` re-exports below exist to force the linker to include
//! intrinsics symbols in the produced staticlib. Without these references,
//! the `.a` would contain only symbols defined in this crate, and the linker
//! would strip the `#[no_mangle]` / `#[export_name]` runtime functions from
//! `cranelisp-intrinsics` as unreferenced.
//!
//! Wave 4a.pre.exe-bundle (Sprint 66) migrated these re-exports from the
//! since-retired `cranelisp-runtime` shim crate to the terminal
//! `cranelisp-intrinsics` crate directly — backend-emitted-call targets
//! (alloc, drop, io, ivar, panic, rc, trace, string-internal, vec-internal).
//!
//! `trace` rejoined the force-linked set in Sprint 76 (FIXME 0255): `(trace ...)`
//! works in ALL modes including `--link` (`design/arch/tracing.md`). The trace
//! family — begin, GOT swap/restore, enter, the typed param/exit/collect entries
//! and the trace-value field readers — consists of ordinary intrinsics published by the
//! intrinsics catalog, and backend bakes self-contained display descriptors that
//! survive `.o` caching. The trace symbols must therefore be present in
//! `libcranelisp_exe_bundle.a` like every other intrinsic.
//!
//! ## Startup-hook discipline — primitives
//!
//! `cranelisp-primitives`' force-link `pub use` re-exports were retired in
//! Sprint 68 Wave 3 (Decision 48). The replacement is the explicit
//! `cranelisp_init_primitives()`
//! startup hook (below) — the standalone binary's startup stub calls it
//! UNCONDITIONALLY before user code runs (FIXME 0280 made the call
//! unconditional; pre-0280 it rode on `cranelisp_init_platform`, so a
//! no-platform program calling an extern primitive reached user code with an
//! unpopulated GOT); the hook forces `LazyLock::force(&PRIMITIVES_TABLE)`,
//! which references every primitive's fn ptr via the static-init body, so
//! the linker preserves them as transitive dependencies of the static.
//!
//! Since FIXME 0280 (S76 Wave 3) the force ALSO populates the exported writable
//! static slab `cranelisp_primitives::PRIMITIVES_GOT_SLAB`
//! (`#[unsafe(export_name = "__cranelisp_got_primitives")]`), over which
//! `PRIMITIVES_TABLE`'s `GotTable` is constructed. That export is what makes
//! `__cranelisp_got_primitives` a link-time symbol — `--link`-mode
//! extern-primitive dispatch (`(str-len (str-concat …))`) now resolves at `ld`
//! time instead of failing with "symbol not found: ___cranelisp_got_primitives".
//! The startup hook populates the slab's slots before the first GOT-indirect
//! dispatch reads them (null slots → SIGSEGV).
//! This startup ordering is the exe-bundle contract.

// Force-link intrinsics submodules (backend-emitted calls).
pub use cranelisp_intrinsics::alloc;
pub use cranelisp_intrinsics::drop;
pub use cranelisp_intrinsics::io;
pub use cranelisp_intrinsics::ivar;
// `cranelisp_check_layout_hash` — the `--link` platform layout-hash gate
// (platform-interface.md §5.5.4 / FIXME 0287 seam). Backend declares it
// `Linkage::Import` in the startup stub and never names the Rust symbol, so it
// is force-linked here like every other startup intrinsic.
pub use cranelisp_intrinsics::layout;
pub use cranelisp_intrinsics::panic;
// `cranelisp_register_platform_release` — the linked start's release
// registration (io-integration.md §2.8). The startup stub imports it by symbol
// and nothing in Rust names it.
pub use cranelisp_intrinsics::platform_host;
pub use cranelisp_intrinsics::rc;
pub use cranelisp_intrinsics::runtime_switches;
// `(trace ...)` works in all modes incl. `--link` (S76, FIXME 0255), so
// `libcranelisp_exe_bundle.a` must carry the `cranelisp_trace_*` /
// `cranelisp_collect_trace_*` family.
pub use cranelisp_intrinsics::heap_string as intrinsics_string;
pub use cranelisp_intrinsics::trace;
pub use cranelisp_intrinsics::vec_runtime as intrinsics_vec;

// Primitives force-link `pub use` lines RETIRED in S68 Wave 3 per
// Decision 48. The replacement is the explicit
// `cranelisp_init_primitives()` startup hook below — see crate-level docs.

extern crate cranelisp_platform;

/// Force population of `cranelisp-primitives`' static `SymbolTable` + `GotTable`
/// before any compiled code runs.
///
/// Per Decision 48 (design/arch/bounded-contexts.md §4a invariant 6),
/// this hook replaces the pre-S68 force-link
/// `pub use cranelisp_primitives::*` re-exports. The standalone binary's
/// startup stub calls it (alongside `cranelisp_init_platform`) before user
/// code runs.
///
/// `LazyLock::force(&PRIMITIVES_TABLE)` triggers the static-init body, which
/// references every primitive's `extern "C"` fn ptr via `extern_shims()`.
/// The linker preserves those symbols in `libcranelisp_exe_bundle.a` as
/// transitive dependencies of the static-init body — making the dependency
/// legible at the site that needs it (Principle 7, single source of truth),
/// rather than relying on implicit `pub use` force-link discipline.
#[unsafe(no_mangle)]
pub extern "C" fn cranelisp_init_primitives() {
    std::sync::LazyLock::force(&cranelisp_primitives::PRIMITIVES_TABLE);
}

/// Enter one linked platform, before `main`, if its ABI stamp matches.
///
/// Called from the startup stub of a standalone executable with the address
/// of the platform's manifest entry (`func_addr` in Cranelift IR), the value
/// of its linked `__cranelisp_abi_version_<name>` stamp, and its name as a
/// NUL-terminated string. Populates the primitives GOT first, so it is ready
/// whichever platform the stub enters first.
///
/// On a matching stamp the entry runs once with the host's callbacks and its
/// manifest is discarded: a linked program needs no descriptors. On any other
/// stamp the entry is not called; one line naming the platform and both
/// versions goes to stderr and the process aborts, as the layout-hash refusal
/// does.
#[unsafe(no_mangle)]
#[allow(clippy::not_unsafe_ptr_arg_deref)] // Called from the startup stub; cannot be marked unsafe.
pub extern "C" fn cranelisp_init_platform(manifest_fn: i64, abi_version: u32, name: *const u8) {
    cranelisp_init_primitives();

    // SAFETY: the stub passes the address of the platform's manifest entry.
    let entry: cranelisp_platform::PlatformManifestEntry =
        unsafe { std::mem::transmute(manifest_fn) };
    // SAFETY: the stamp and the entry come from the same linked platform.
    if unsafe { platform_host::load_platform_manifest(abi_version, entry) }.is_some() {
        return;
    }

    // SAFETY: the stub bakes the platform's name as a NUL-terminated string.
    let name = unsafe { std::ffi::CStr::from_ptr(name.cast()) }.to_string_lossy();
    let expected = cranelisp_platform::ABI_VERSION;
    eprintln!(
        "platform '{name}' ABI version {abi_version} does not match the executable's {expected} — rebuild the platform and relink"
    );
    std::process::abort();
}

// ── Tests ───────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use cranelisp_platform::{ABI_VERSION, HostCallbacks, PlatformManifest};

    /// Names the child body a re-executed test binary runs; unset, every
    /// child body returns at once.
    const CHILD_SELECTOR: &str = "EXE_BUNDLE_TEST_CHILD";

    fn selected(name: &str) -> bool {
        std::env::var(CHILD_SELECTOR).as_deref() == Ok(name)
    }

    /// Re-run this test binary on the child body `name` alone.
    fn run_child(name: &str) -> std::process::Output {
        std::process::Command::new(std::env::current_exe().expect("current_exe"))
            .env(CHILD_SELECTOR, name)
            .args([
                &format!("tests::{name}"),
                "--exact",
                "--nocapture",
                "--test-threads=1",
            ])
            .output()
            .expect("spawn child")
    }

    unsafe extern "C" fn recording_entry(_callbacks: *const HostCallbacks) -> PlatformManifest {
        eprintln!("ENTRY-CALLED");
        PlatformManifest {
            name: std::ptr::null(),
            name_len: 0,
            version: std::ptr::null(),
            version_len: 0,
            functions: std::ptr::null(),
            function_count: 0,
        }
    }

    fn init_with_stamp(abi_version: u32) {
        crate::cranelisp_init_platform(
            recording_entry as *const () as i64,
            abi_version,
            c"bundle-test".as_ptr().cast(),
        );
        eprintln!("RETURNED-FROM-INIT");
    }

    #[test]
    fn child_inits_with_a_later_stamp() {
        if selected("child_inits_with_a_later_stamp") {
            init_with_stamp(ABI_VERSION + 1);
        }
    }

    #[test]
    fn child_inits_with_the_host_stamp() {
        if selected("child_inits_with_the_host_stamp") {
            init_with_stamp(ABI_VERSION);
        }
    }

    // spec: design/int/io-integration.md §2.10 cell 5 — a stamp other than
    // `ABI_VERSION` ends the process before the entry is called, with one line
    // naming the platform and both versions.
    #[test]
    fn the_init_door_aborts_on_a_differing_stamp_naming_both_versions() {
        use std::os::unix::process::ExitStatusExt;
        let end = run_child("child_inits_with_a_later_stamp");
        let stderr = String::from_utf8_lossy(&end.stderr);
        assert_eq!(end.status.signal(), Some(6), "SIGABRT:\n{stderr}");
        let found = ABI_VERSION + 1;
        let expected = format!(
            "platform 'bundle-test' ABI version {found} does not match the executable's {ABI_VERSION} — rebuild the platform and relink"
        );
        assert!(
            stderr.lines().any(|l| l == expected),
            "expected `{expected}` in:\n{stderr}"
        );
        assert!(!stderr.contains("ENTRY-CALLED"), "{stderr}");
        assert!(!stderr.contains("RETURNED-FROM-INIT"), "{stderr}");
    }

    // spec: design/int/io-integration.md §2.10 cell 5 — the control: the
    // matching stamp calls the entry once and returns.
    #[test]
    fn the_init_door_enters_a_matching_platform_once_and_returns() {
        let end = run_child("child_inits_with_the_host_stamp");
        let stderr = String::from_utf8_lossy(&end.stderr);
        assert_eq!(end.status.code(), Some(0), "{stderr}");
        assert_eq!(stderr.matches("ENTRY-CALLED").count(), 1, "{stderr}");
        assert!(stderr.contains("RETURNED-FROM-INIT"), "{stderr}");
    }

    /// The linked start imports `cranelisp_register_platform_release` by symbol
    /// and nothing in Rust names it; the re-export is what keeps it in the
    /// archive (`design/int/io-integration.md` §2.8).
    #[test]
    fn the_release_registration_door_is_re_exported() {
        let door: extern "C" fn(*const u8, usize, extern "C" fn(i64)) =
            crate::platform_host::cranelisp_register_platform_release;
        assert_ne!(door as usize, 0);
    }

    /// The generated per-concrete drop glue that `--link` relocates (S118 W4,
    /// FIXME 0745 / `design/int/result-owner.md` §3.3 + §6 row 7) calls exactly
    /// runtime symbols from its body: `runtime/dealloc` (every shape's outer
    /// free) and the `Vec` shape's count-zero drop tail — `runtime/vec_drop_scalar`
    /// for scalar elements, `runtime/vec_drop_counted` (with the element
    /// releaser) for counted ones. All must stay in `libcranelisp_exe_bundle.a`, or a linked
    /// program whose `main` returns an owning result fails at `ld` time with an
    /// undefined reference from a symbol nothing in Rust names.
    ///
    /// This pins the force-link contract at the seam that depends on it: the
    /// bundle defines NO wrapper releaser and interprets NO result type — the
    /// startup stub imports backend's own exported glue and the linker resolves
    /// it — so the ONLY thing the bundle owes is that the glue's callees are
    /// present.
    ///
    /// spec: design/int/result-owner.md §3.3 (final paragraph) + §6 row 7
    #[test]
    fn generated_result_glue_dependencies_stay_force_linked() {
        // Naming the functions IS the force-link reference; taking their
        // addresses proves the re-exported paths still resolve.
        let dealloc: extern "C" fn(i64) -> i64 = cranelisp_intrinsics::alloc::heap_dealloc;
        let vec_drop_scalar: extern "C" fn(i64) = crate::intrinsics_vec::vec_drop_scalar;
        let vec_drop_counted: extern "C" fn(i64, crate::intrinsics_vec::ElemFn) =
            crate::intrinsics_vec::vec_drop_counted;
        assert_ne!(dealloc as usize, 0, "runtime/dealloc must be linked");
        assert_ne!(
            vec_drop_scalar as usize, 0,
            "runtime/vec_drop_scalar must be linked"
        );
        assert_ne!(
            vec_drop_counted as usize, 0,
            "runtime/vec_drop_counted must be linked"
        );
    }
}
