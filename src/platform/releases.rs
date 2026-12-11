//! A loaded platform's releases: owed when its load is retained, registered
//! at one settle before compiled code next runs
//! (`design/int/io-integration.md` §2.7).
//!
//! A platform that takes an ADT block's count to zero hands the block to the
//! host's `release` with its schema key. The backend compiles the canonical
//! release of each owning key of the platform's schema into one unit; the
//! settle registers each key with intrinsics, the unit's `Code` as owner. The
//! release map is the retention structure: the binary keeps no copy of the
//! unit, and a later settle for the platform replaces its keys.

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex, Weak};

use cranelisp_types::{CranelispError, ErrorLocation, ModuleFullPath, Span};

use crate::code::{Code, SessionSymbolTable};

/// The platforms whose releases are owed, each with the span of the
/// `platform` form whose load was retained last.
#[derive(Debug, Default)]
pub(crate) struct OwedPlatformReleases {
    owed: Mutex<OwedSet>,
}

#[derive(Debug, Default)]
struct OwedSet {
    platforms: BTreeMap<ModuleFullPath, Owed>,
    /// Counts retained loads, so each entry names the load that wrote it.
    loads: u64,
}

#[derive(Debug, Clone, Copy)]
struct Owed {
    span: Span,
    load: u64,
}

impl OwedPlatformReleases {
    /// Owe `platform`'s releases for the load at `span`. A load that runs
    /// again replaces the entry, so the set never holds a platform twice.
    pub(crate) fn owe(&self, platform: ModuleFullPath, span: Span) {
        let mut set = self.owed.lock().unwrap_or_else(|e| e.into_inner());
        set.loads += 1;
        let load = set.loads;
        set.platforms.insert(platform, Owed { span, load });
    }

    fn snapshot(&self) -> Vec<(ModuleFullPath, Owed)> {
        let set = self.owed.lock().unwrap_or_else(|e| e.into_inner());
        set.platforms
            .iter()
            .map(|(platform, owed)| (platform.clone(), *owed))
            .collect()
    }

    /// Clear `platform` after a settle registered `settled`, unless a load
    /// has owed it again since: that load's releases are still owed.
    fn finish(&self, platform: &ModuleFullPath, settled: Owed) {
        let mut set = self.owed.lock().unwrap_or_else(|e| e.into_inner());
        if set
            .platforms
            .get(platform)
            .is_some_and(|owed| owed.load == settled.load)
        {
            set.platforms.remove(platform);
        }
    }

    #[cfg(test)]
    pub(crate) fn owed(&self) -> Vec<ModuleFullPath> {
        self.owed
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .platforms
            .keys()
            .cloned()
            .collect()
    }
}

/// One platform a settle registered, and the unit it registered, held
/// weakly. `unit` is `None` when the schema owns nothing to release.
#[derive(Debug)]
pub(crate) struct SettledPlatform {
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) platform: ModuleFullPath,
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) unit: Option<Weak<Code>>,
}

/// Register the releases of every owed platform, in turn, and clear each one
/// as it is registered.
///
/// A refusal from the release entry is an error located at the platform's
/// `platform` form. It leaves that platform owed, so every later run refuses
/// until a load replaces the entry; platforms already settled stay settled.
/// The caller holds no symbol-table guard.
pub(crate) fn settle(
    owed: &OwedPlatformReleases,
    tables: &dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
) -> Result<Vec<SettledPlatform>, CranelispError> {
    let mut settled = Vec::new();
    for (platform, entry) in owed.snapshot() {
        let unit = register_releases(&platform, tables, entry.span)?;
        owed.finish(&platform, entry);
        settled.push(SettledPlatform { platform, unit });
    }
    Ok(settled)
}

/// Compile `platform`'s release unit into a fresh session JIT and register
/// each of its keys with the unit's `Code` as owner. An empty unit registers
/// nothing and is dropped at once.
fn register_releases(
    platform: &ModuleFullPath,
    tables: &dashmap::DashMap<ModuleFullPath, SessionSymbolTable>,
    span: Span,
) -> Result<Option<Weak<Code>>, CranelispError> {
    let refused = |message: String| CranelispError::CodegenError {
        message,
        location: ErrorLocation::from_span(span),
    };
    let mut jit = crate::worker::build_session_jit(tables)?;
    let releases = cranelisp_backend::compile_platform_releases(platform, tables, jit.jit_module())
        .map_err(|error| refused(error.to_string()))?;
    if releases.is_empty() {
        return Ok(None);
    }
    let mut registrations: BTreeMap<String, extern "C" fn(i64)> = BTreeMap::new();
    for (key, artifact) in releases {
        let address = artifact
            .jit_address
            .filter(|address| *address != 0)
            .ok_or_else(|| {
                refused(format!(
                    "the release for platform key '{key}' was compiled without an address"
                ))
            })?;
        // SAFETY: a non-null finalised address of the canonical release
        // `compile_platform_releases` declares `extern "C" fn(i64)`.
        let release: extern "C" fn(i64) = unsafe { std::mem::transmute(address) };
        registrations.insert(key, release);
    }
    let owner = Arc::new(Code::jit(Arc::new(jit)));
    for (key, release) in registrations {
        // SAFETY: each pair is one returned map entry unaltered, and the
        // address was finalised in the JIT `owner` retains.
        unsafe {
            cranelisp_intrinsics::platform_host::register_platform_release(
                &key,
                release,
                owner.clone(),
            )
        };
    }
    Ok(Some(Arc::downgrade(&owner)))
}

#[cfg(test)]
mod tests;
