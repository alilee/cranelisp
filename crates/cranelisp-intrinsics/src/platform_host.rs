//! The host side of the platform boundary: entering a platform, and releasing
//! the values a platform hands back by type
//! (`design/intrinsics/platform-host.md`).
//!
//! A platform is entered only through [`load_platform_manifest`], which
//! compares the platform's ABI stamp before it builds the host's callbacks or
//! calls the entry. A platform that takes an ADT block's count to zero hands
//! the block to the host's `release` callback with its schema key; the host
//! enters the canonical release registered for that key.

use cranelisp_platform::{HostCallbacks, PlatformManifest, PlatformManifestEntry};
use std::collections::HashMap;
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Arc, LazyLock, Mutex, MutexGuard, PoisonError};

/// Compare a platform's ABI stamp with the host's and, only on a match, enter
/// the platform.
///
/// `abi_version` is the value of the platform's
/// `__cranelisp_abi_version_<name>` stamp. When it equals
/// [`cranelisp_platform::ABI_VERSION`], the host's callbacks are built and
/// `entry` is called once with them, and its manifest is returned. Otherwise
/// the result is `None` and `entry` was not called. Reading the stamp,
/// refusing a platform that exports none and reporting a refusal with both
/// versions are the caller's.
///
/// # Safety
///
/// `entry` is the platform's manifest entry, read from the same library as
/// `abi_version`. It is called as code.
pub unsafe fn load_platform_manifest(
    abi_version: u32,
    entry: PlatformManifestEntry,
) -> Option<PlatformManifest> {
    if abi_version != cranelisp_platform::ABI_VERSION {
        return None;
    }
    let callbacks = host_callbacks();
    // SAFETY: the stamp matched, so the entry reads this table at the host's
    // layout; the platform copies the entries during the call.
    Some(unsafe { entry(&callbacks) })
}

/// The callbacks a platform receives: the host heap's surface. The one place
/// the table is built.
pub(crate) fn host_callbacks() -> HostCallbacks {
    HostCallbacks {
        // DEF-6 (Sprint 86): a platform writes from payload 0, so `alloc` returns
        // the payload. The base-returning `heap_alloc` corrupts the count word.
        alloc: crate::alloc::heap_alloc_payload,
        alloc_with_tag: crate::alloc::cranelisp_alloc_with_tag,
        free: crate::alloc::platform_free,
        release,
    }
}

/// Register the release a platform's `release` callback enters for `key`.
///
/// A later registration of the same key replaces this one. The replaced
/// owner is dropped after the map is unlocked, and a release already running
/// keeps its own clone until its work is done: it has returned and the
/// thread's drain has discharged every pair it recorded. The map is never
/// cleared.
///
/// # Safety
///
/// - `release` is the canonical release of the concrete type whose schema key
///   is `key`, callable as `extern "C"`, and entered with a count of one.
/// - It stays callable while `owner`, or any clone of it, lives.
/// - `key` is the schema generator's text, unaltered.
/// - The owner's last clone can be dropped on any thread, including one a
///   platform started.
pub unsafe fn register_platform_release(
    key: &str,
    release: extern "C" fn(i64),
    owner: Arc<dyn Send + Sync>,
) {
    insert(
        key.as_bytes(),
        Registered {
            release,
            retention: Retention::Owner(owner),
        },
    );
}

/// Register a release that is in the executable's own text, which is never
/// unmapped, so it takes no owner. The linked start's door: its stub calls
/// this before `main`. Otherwise as [`register_platform_release`].
///
/// `key` addresses `key_len` bytes of the schema key, read during the call.
#[unsafe(export_name = "cranelisp_register_platform_release")]
#[allow(clippy::not_unsafe_ptr_arg_deref)] // Called from the startup stub; cannot be marked unsafe.
pub extern "C" fn cranelisp_register_platform_release(
    key: *const u8,
    key_len: usize,
    release: extern "C" fn(i64),
) {
    // SAFETY: the stub passes its baked key bytes, live for the call.
    let key = unsafe { std::slice::from_raw_parts(key, key_len) };
    insert(
        key,
        Registered {
            release,
            retention: Retention::ProcessImage,
        },
    );
}

/// A release and what keeps its code mapped, held as one value.
#[derive(Clone)]
struct Registered {
    release: extern "C" fn(i64),
    retention: Retention,
}

#[derive(Clone)]
enum Retention {
    /// Constructed only behind the C door, for code in the executable's text.
    ProcessImage,
    /// Held, never read: dropping the last clone may unmap the release.
    Owner(#[allow(dead_code)] Arc<dyn Send + Sync>),
}

/// Schema key bytes to the release registered for them. The key is opaque and
/// never parsed.
static RELEASES: LazyLock<Mutex<HashMap<Box<[u8]>, Registered>>> =
    LazyLock::new(|| Mutex::new(HashMap::new()));

/// Nothing that can panic or end the process runs under the lock, so a
/// poisoned map is still consistent.
fn releases() -> MutexGuard<'static, HashMap<Box<[u8]>, Registered>> {
    RELEASES.lock().unwrap_or_else(PoisonError::into_inner)
}

fn insert(key: &[u8], registered: Registered) {
    let replaced = releases().insert(key.into(), registered);
    drop(replaced);
}

/// `HostCallbacks::release`: a platform's decrement took the block at `base`
/// from one to zero, and it hands the block over with its type's schema key.
/// Restores the count the platform gave up and enters the canonical release.
/// An unknown key ends the process naming it.
pub(crate) extern "C" fn release(base: i64, type_key: *const u8, type_key_len: usize) {
    // SAFETY: the key's bytes are valid for the call (the callback's contract).
    let key = unsafe { std::slice::from_raw_parts(type_key, type_key_len) };
    let registered = releases().get(key).cloned();
    let Some(Registered { release, retention }) = registered else {
        let key = String::from_utf8_lossy(key);
        crate::panic::terminate(crate::panic::Fault::UnknownReleaseKey(&key));
    };
    // The platform held the only reference and handed it over, so no other
    // thread reads or writes this count; the release's decrement follows on
    // this thread.
    // SAFETY: `base` is a live block from this allocator; its count word is
    // the 8-aligned word at `RC_OFFSET`.
    let count = unsafe {
        &*((base as *const u8).add(cranelisp_types::HeapHeader::RC_OFFSET as usize)
            as *const AtomicI64)
    };
    count.store(1, Ordering::Relaxed);
    let pending = Box::new(PendingRelease {
        base,
        release,
        retention,
    });
    crate::drop::drain_discharge(Box::into_raw(pending) as i64, run_pending_release);
}

/// A release the callback hands to the drain with the retention that keeps
/// its code mapped. It is not a heap block: the drain carries its address.
struct PendingRelease {
    base: i64,
    release: extern "C" fn(i64),
    /// Held, never read: dropped with the box, after the release's pairs.
    #[allow(dead_code)]
    retention: Retention,
}

/// Runs inside a drain. Records the retention's drop before it enters the
/// release, so every pair the release records is discharged first.
extern "C" fn run_pending_release(pending: i64) {
    // SAFETY: `pending` is the box `release` leaked; it lives until
    // `drop_pending_release`, recorded next, takes it back.
    let PendingRelease { base, release, .. } = *unsafe { &*(pending as *const PendingRelease) };
    crate::drop::drain_discharge(pending, drop_pending_release);
    release(base);
}

extern "C" fn drop_pending_release(pending: i64) {
    // SAFETY: the box `release` leaked, taken back once, after its release.
    drop(unsafe { Box::from_raw(pending as *mut PendingRelease) });
}

#[cfg(test)]
mod tests;
