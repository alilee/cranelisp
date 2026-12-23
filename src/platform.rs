// Platform DLL loading: resolve, load, validate, and register platform functions.
//
// Platform DLLs are cdylib crates that implement IO effects (e.g., stdio).
// They export a `cranelisp_platform_manifest` entry point per the C-ABI
// contract in `cranelisp-platform`.
//
// No `unwrap()` in this module -- all errors use `?`.

use std::path::{Path, PathBuf};

use cranelisp_platform::{ABI_VERSION, OwnedPlatformFnDescriptor, PlatformManifestEntry};
use cranelisp_types::{
    CranelispError, ErrorLocation, LinkerSymbol, ModuleFullPath, Scheme, Sexp, Span, Symbol, Type,
    Visibility,
};

/// A loaded platform DLL. Must remain alive for the process lifetime
/// (function pointers point into the library's code segment, and the
/// exported GOT slab lives in the DLL's writable data segment).
pub struct LoadedPlatform {
    /// The loaded dynamic library handle.
    _library: libloading::Library,
    /// Platform name from the manifest.
    pub name: String,
    /// Platform version from the manifest.
    pub version: String,
    /// Descriptors for each platform function.
    pub descriptors: Vec<OwnedPlatformFnDescriptor>,
    /// The address of the DLL's exported GOT slab
    /// (`__cranelisp_got_platform_<name>`), already populated by the manifest
    /// fn (manifest order IS GOT slot order, platform-interface.md §5.1). The
    /// host wraps this in place via `GotTable::with_static_backing` — no copy
    /// (§5.3, §6.4). Lifetime = the dlopen handle (`_library`), kept for the
    /// session in `SharedState::kept_dlls`. `None` only if the symbol was
    /// absent (a pre-GOT-export DLL — load aborts before this is consulted).
    pub got_base: *const std::sync::atomic::AtomicPtr<u8>,
    /// The symbol `got_base` was looked up by: the slab's export, which the
    /// platform's table answers as its GOT symbol.
    pub got_symbol: LinkerSymbol,
    /// The DLL's exported layout-hash string
    /// (`__cranelisp_layout_hash_<name>`), or `None` if the platform declared
    /// no schema (scalar-only platform — first-build/absent tolerated,
    /// §5.5.4). Used by the load-time hash gate.
    pub layout_hash: Option<String>,
    /// The span of the `platform` form whose load produced this handle: where
    /// a later refusal for the platform, at the settle or the link, is located.
    pub span: Span,
}

// SAFETY: LoadedPlatform holds a Library handle whose code+data segments are
// mapped for the process lifetime (DLLs are never unloaded). Function pointers
// into the code segment, and the `got_base` pointer into the DLL's writable
// GOT slab, are valid from any thread. The `_library` field is never read after
// construction — only its drop side effect (unloading the DLL) is load-bearing.
// `OwnedPlatformFnDescriptor` fields are `String`/`usize`/`*const` and are
// read-only after manifest parsing; `got_base` is a stable slab address (the
// slab's `AtomicPtr` slots provide their own interior synchronisation).
// Send+Sync are needed for retention in
// `SharedState::kept_dlls: Mutex<Vec<LoadedPlatform>>`.
unsafe impl Send for LoadedPlatform {}
unsafe impl Sync for LoadedPlatform {}

/// Platform extension for the current OS.
#[cfg(target_os = "macos")]
const PLATFORM_EXT: &str = "dylib";
#[cfg(target_os = "linux")]
const PLATFORM_EXT: &str = "so";
#[cfg(target_os = "windows")]
const PLATFORM_EXT: &str = "dll";

/// Resolve a platform name to a DLL file path.
///
/// Search order per spec §8.11.3:
/// 1. Project root — `{project_root}/platforms/{name}.{ext}`
/// 2. Lib directories — `{lib_dir}/platforms/{name}.{ext}` for each lib dir
/// 3. Platform directories — extra dirs from `CRANELISP_PLATFORM_PATH` env var
///    or explicit programmatic additions
///
/// At each location, tries both `{name}.{ext}` and the Cargo naming convention
/// `libcranelisp_{name}.{ext}`.
pub fn resolve_platform_path(
    name: &str,
    project_root: &Path,
    lib_dirs: &[PathBuf],
    platform_dirs: &[PathBuf],
) -> Option<PathBuf> {
    // Explicit path bypass: if name looks like a filesystem path.
    if name.contains('/')
        || name.ends_with(".dylib")
        || name.ends_with(".so")
        || name.ends_with(".dll")
    {
        let path = PathBuf::from(name);
        if path.is_file() {
            return Some(path);
        }
        return None;
    }

    let crate_name = format!("cranelisp_{}", name.replace('-', "_"));

    // Check a single directory for the platform DLL (both naming conventions).
    let check_dir = |dir: &Path| -> Option<PathBuf> {
        // Try plain name: {name}.{ext}
        let candidate = dir.join(format!("{name}.{PLATFORM_EXT}"));
        if candidate.is_file() {
            return Some(candidate);
        }
        // Try Cargo library naming: libcranelisp_{name}.{ext}
        let cargo_candidate = dir.join(format!("lib{crate_name}.{PLATFORM_EXT}"));
        if cargo_candidate.is_file() {
            return Some(cargo_candidate);
        }
        None
    };

    // Tier 1: {project_root}/platforms/
    let root_platforms = project_root.join("platforms");
    if let Some(path) = check_dir(&root_platforms) {
        return Some(path);
    }

    // Tier 2: {lib_dir}/platforms/ for each lib dir.
    for lib_dir in lib_dirs {
        let lib_platforms = lib_dir.join("platforms");
        if let Some(path) = check_dir(&lib_platforms) {
            return Some(path);
        }
    }

    // Tier 3: extra platform directories (from env var, config, or code).
    for dir in platform_dirs {
        if let Some(path) = check_dir(dir) {
            return Some(path);
        }
    }

    None
}

/// Load a platform library: read its ABI stamp, enter it only if the stamp
/// matches, and lift its manifest (`design/int/io-integration.md` §2.3).
///
/// 1. Open the library.
/// 2. Read the stamp `platform_abi_version_symbol(name)`. A library that
///    exports none was built against an older `cranelisp-platform` and is
///    refused with `PlatformError::LoadFailed` and rebuild guidance.
/// 3. Resolve the entry `platform_manifest_symbol(name)`, or refuse with
///    `PlatformError::ManifestNotFound`.
/// 4. Enter it through `platform_host::load_platform_manifest`, which compares
///    the stamp first; a refusal is `PlatformError::AbiVersionMismatch`, and
///    the entry was not called.
/// 5. Lift the descriptors, then resolve the GOT slab and the NUL-terminated
///    layout hash the entry left behind.
///
/// Every refusal carries the library's path, which names the platform, and
/// the `platform` form's span. The returned library must stay loaded while
/// anything wraps its GOT.
pub fn load_platform_dll(
    platform_name: &str,
    dll_path: &Path,
    span: Span,
) -> Result<LoadedPlatform, CranelispError> {
    let location = || ErrorLocation::from_span_file(span, Some(dll_path.to_path_buf()));
    let load_failed = |cause: String| {
        CranelispError::Platform(cranelisp_types::PlatformError::LoadFailed {
            dll: dll_path.to_path_buf(),
            cause,
            location: location(),
        })
    };

    // SAFETY: opening a library runs its initialisers; a platform is trusted
    // code the program declared.
    let library =
        unsafe { libloading::Library::new(dll_path) }.map_err(|e| load_failed(e.to_string()))?;

    let stamp_symbol = cranelisp_platform::platform_abi_version_symbol(platform_name);
    // SAFETY: the stamp is one exported `u32` (platform-interface.md §5.8),
    // a representation outside `ABI_VERSION` that never changes.
    let abi_version = unsafe {
        library
            .get::<*const u32>(stamp_symbol.as_bytes())
            .map(|stamp| stamp.read())
    }
    .map_err(|_| {
        load_failed(format!(
            "platform '{platform_name}' exports no ABI stamp '{stamp_symbol}', so it was built \
             against an older cranelisp-platform; rebuild it against the current \
             cranelisp-platform (ABI version {ABI_VERSION})"
        ))
    })?;

    let entry_symbol = cranelisp_platform::platform_manifest_symbol(platform_name);
    // SAFETY: the entry's type is the one `declare_platform!` binds it to.
    let entry: PlatformManifestEntry = unsafe {
        library
            .get::<PlatformManifestEntry>(entry_symbol.as_bytes())
            .map(|entry| *entry)
    }
    .map_err(|_| {
        CranelispError::Platform(cranelisp_types::PlatformError::ManifestNotFound {
            dll: dll_path.to_path_buf(),
            location: location(),
        })
    })?;

    // SAFETY: the stamp and the entry come from the same library.
    let manifest =
        unsafe { cranelisp_intrinsics::platform_host::load_platform_manifest(abi_version, entry) }
            .ok_or_else(|| {
                CranelispError::Platform(cranelisp_types::PlatformError::AbiVersionMismatch {
                    dll: dll_path.to_path_buf(),
                    expected: ABI_VERSION,
                    found: abi_version,
                    location: location(),
                })
            })?;

    // `manifest_to_descriptors` reports an unlocated `LoadFailed`; locate it
    // at the form.
    let (name, version, descriptors) =
        unsafe { cranelisp_platform::manifest_to_descriptors(&manifest) }.map_err(|e| match e {
            cranelisp_types::PlatformError::LoadFailed { cause, .. } => load_failed(cause),
            other => CranelispError::Platform(other),
        })?;

    // The entry populated the exported GOT slab (slot i = functions[i]).
    let got_symbol = LinkerSymbol::from(format!("__cranelisp_got_platform_{name}"));
    // SAFETY: the symbol is the slab `[AtomicPtr<u8>; GOT_TABLE_SIZE]`; the
    // `Symbol` is its address.
    let got_base = unsafe {
        library
            .get::<*const std::sync::atomic::AtomicPtr<u8>>(got_symbol.as_ref().as_bytes())
            .map(|sym| *sym)
    }
    .map_err(|_| {
        load_failed(format!(
            "platform DLL does not export its GOT symbol '{got_symbol}' \
             (rebuild the platform with the current declare_platform! macro)"
        ))
    })?;

    // The hash's bytes and one NUL; absent for a platform with no schema
    // (§5.5.4).
    let layout_hash_sym_name = format!("__cranelisp_layout_hash_{name}");
    // SAFETY: the export is NUL-terminated (platform design §4.7), and a
    // stamped platform never exports the fat reference ABI 12 did.
    let layout_hash: Option<String> = unsafe {
        library
            .get::<*const std::ffi::c_char>(layout_hash_sym_name.as_bytes())
            .ok()
            .map(|sym| {
                std::ffi::CStr::from_ptr(*sym)
                    .to_string_lossy()
                    .into_owned()
            })
    };

    Ok(LoadedPlatform {
        _library: library,
        name,
        version,
        descriptors,
        got_base,
        got_symbol,
        layout_hash,
        span,
    })
}

/// A loaded platform whose signatures have all been checked, with its
/// `platform.<name>` table built aside from the session's tables
/// (`design/int/io-integration.md` §2.4).
///
/// Nothing of it is in the session until [`StagedPlatform::retain`]. Dropping
/// it instead drops the table and then closes the library.
pub struct StagedPlatform {
    table: crate::code::SessionSymbolTable,
    platform: LoadedPlatform,
    interface: PlatformInterface,
}

/// What an importer's object embeds of a platform, as a cache key: a
/// fingerprint of every staged effect with its slot, and the modules its
/// signatures name (`design/int/s130-src-defects.md` §7.1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct PlatformInterface {
    key: String,
    signature_modules: Vec<ModuleFullPath>,
}

impl PlatformInterface {
    /// The interface of the effects `specs`, each at its slot, whose
    /// signatures name `signature_modules`.
    fn of(specs: &[PlatformFnSpec<'_>], signature_modules: Vec<ModuleFullPath>) -> Self {
        let mut rendered = String::new();
        for (slot, spec) in specs.iter().enumerate() {
            let PlatformFnSpec {
                name,
                type_sig,
                docstring,
                param_names,
                scheduling_class,
                poll_shape,
            } = spec;
            rendered.push_str(&format!(
                "{slot}\t{name}\t{type_sig}\t{docstring:?}\t{param_names:?}\t{scheduling_class:?}\t{poll_shape}\n"
            ));
        }
        PlatformInterface {
            key: format!(
                "platform:{}",
                cranelisp_backend::cache::manifest::hash_source(&rendered)
            ),
            signature_modules,
        }
    }

    /// The member key an importer's record holds for the platform: disjoint
    /// from a source member's `<hash>+slots:<hash>`.
    pub(crate) fn key(&self) -> &str {
        &self.key
    }

    /// The modules the platform's signatures name: members of an importer's
    /// record beside the platform.
    pub(crate) fn signature_modules(&self) -> &[ModuleFullPath] {
        &self.signature_modules
    }
}

/// The interface of every platform the session holds, by its
/// `platform.<name>` module, published with its table.
#[derive(Debug, Default)]
pub(crate) struct PlatformInterfaces(dashmap::DashMap<ModuleFullPath, PlatformInterface>);

impl PlatformInterfaces {
    pub(crate) fn get(&self, module: &ModuleFullPath) -> Option<PlatformInterface> {
        self.0.get(module).map(|interface| interface.clone())
    }

    #[cfg(test)]
    pub(crate) fn publish_for_test(
        &self,
        module: ModuleFullPath,
        key: &str,
        signature_modules: Vec<ModuleFullPath>,
    ) {
        self.0.insert(
            module,
            PlatformInterface {
                key: key.to_string(),
                signature_modules,
            },
        );
    }
}

/// Check every signature of `platform` against the session's tables and
/// install its functions, each at its manifest index, into a table that is not
/// in `symbol_tables`.
///
/// A signature names only fully qualified types of other modules
/// (platform-interface.md §5.3), so the check needs nothing from the
/// platform's own table. It is resolved from `primitives`, which every session
/// mounts: resolving from `platform.<name>` would create that table in the
/// session before the load is accepted.
pub fn stage_platform(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &cranelisp_types::ModuleAliases,
    platform: LoadedPlatform,
) -> Result<StagedPlatform, CranelispError> {
    let module_path = platform_module_path(&platform.name);
    let mut table = crate::code::SessionSymbolTable::new_with_params(module_path);
    for (slot, desc) in platform.descriptors.iter().enumerate() {
        install_platform_fn(
            symbol_tables,
            module_aliases,
            &mut table,
            &platform.name,
            slot,
            &PlatformFnSpec::of(desc),
        )?;
    }
    let specs: Vec<PlatformFnSpec<'_>> = platform
        .descriptors
        .iter()
        .map(PlatformFnSpec::of)
        .collect();
    let interface = PlatformInterface::of(&specs, referenced_sig_modules(&platform.descriptors));
    drop(specs);
    Ok(StagedPlatform {
        table,
        platform,
        interface,
    })
}

impl StagedPlatform {
    /// The staged `platform.<name>` table, for the layout-hash gate's roots.
    pub fn table(&self) -> &crate::code::SessionSymbolTable {
        &self.table
    }

    pub fn platform(&self) -> &LoadedPlatform {
        &self.platform
    }

    /// The one step that puts a platform in the session: retain the library,
    /// wrap its exported GOT slab as the table's GOT, publish the table in
    /// place of any earlier one, record its module as loaded, and owe the
    /// platform's releases (`design/int/io-integration.md` §2.4, §2.6, §2.7).
    /// The table is published under the scheduler's claim of the module, so a
    /// reader that meets it before the record waits; a module the search index
    /// holds on the platform is then returned to its worklist
    /// (`design/int/s130-src-defects.md` §20.6).
    ///
    /// The library is retained before the table is published, so no table in
    /// the session wraps a slab whose library is not held (Principle 22).
    /// Without session state there is nothing to owe or retain in, and the
    /// library is kept loaded for the process.
    pub fn retain(
        self,
        symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
        shared: Option<&crate::session_v4::SharedState>,
    ) {
        let StagedPlatform {
            mut table,
            platform,
            interface,
        } = self;
        // SAFETY: `got_base` is the library's exported
        // `[AtomicPtr<u8>; GOT_TABLE_SIZE]` static, populated by its entry.
        // The library is retained below for the session (or the process), so
        // the slab outlives every reader of this `GotTable`. The static is the
        // writable array `with_static_backing` requires.
        let slab: &'static [std::sync::atomic::AtomicPtr<u8>; cranelisp_types::GOT_TABLE_SIZE] =
            unsafe { &*(platform.got_base as *const _) };
        table.got = std::sync::Arc::new(cranelisp_types::GotTable::with_static_backing(
            slab,
            platform.got_symbol.clone(),
        ));
        let module_path = platform_module_path(&platform.name);
        let span = platform.span;
        match shared {
            Some(shared) => shared
                .kept_dlls
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .push(platform),
            None => std::mem::forget(platform),
        }
        let Some(shared) = shared else {
            symbol_tables.insert(module_path, table);
            return;
        };
        shared.scheduler.install_ready(&module_path, || {
            shared
                .platform_interfaces
                .0
                .insert(module_path.clone(), interface);
            symbol_tables.insert(module_path.clone(), table);
            #[cfg(test)]
            crate::session_v4::nice_worker::hooks::reach(
                &crate::session_v4::nice_worker::hooks::PLATFORM_INSERTED,
                &module_path,
            );
        });
        crate::session_v4::index_worker::release_deferred(shared, &module_path);
        shared.owed_platform_releases.owe(module_path, span);
    }
}

/// The module a platform's functions live in, `platform.<name>`.
pub fn platform_module_path(name: &str) -> ModuleFullPath {
    ModuleFullPath::from(format!("platform.{name}"))
}

/// The manifest facts `install_platform_fn` reads from one descriptor.
struct PlatformFnSpec<'a> {
    name: &'a str,
    type_sig: &'a str,
    docstring: &'a str,
    param_names: &'a [String],
    scheduling_class: cranelisp_types::SchedulingClass,
    /// `concurrency.blocking == 0`: a poll-shape async leaf (§6.8.0).
    poll_shape: bool,
}

impl<'a> PlatformFnSpec<'a> {
    fn of(desc: &'a cranelisp_platform::OwnedPlatformFnDescriptor) -> Self {
        Self {
            name: &desc.name,
            type_sig: &desc.type_sig,
            docstring: &desc.docstring,
            param_names: &desc.param_names,
            scheduling_class: desc.scheduling_class,
            poll_shape: desc.concurrency.blocking == 0,
        }
    }
}

/// Check one manifest function's signature and install it as a platform
/// effect at GOT slot `slot` of `module_path`.
fn install_platform_fn(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &cranelisp_types::ModuleAliases,
    table: &mut crate::code::SessionSymbolTable,
    platform_name: &str,
    slot: usize,
    desc: &PlatformFnSpec<'_>,
) -> Result<(), CranelispError> {
    // Parse + typecheck the FQ signature through the shared frontend +
    // typecheck surface. `parse_type_expr` lowers the one S-expr type form
    // to a `TypeExpr`; `check_type_expr` resolves its FQ leaf names
    // (`primitives/Int`, `shapes/Rectangle`) directly against the named
    // modules (auto-loaded per FIXME 0268) — NO injected imports (§5.3).
    let ty =
        parse_and_check_platform_type_sig(symbol_tables, module_aliases, desc.type_sig, desc.name)?;

    // Spec §8.9.3: a platform fn MUST return `IO _`. Foreign
    // native code's purity is unverifiable — the compiler can only trust the
    // declared signature — so a platform fn typed pure would be memoized /
    // reordered / elided / sparked under lenient eval while the host does
    // arbitrary effects: unsound. The only sound treatment of foreign code is
    // to sequence its effects, which the `IO` return type forces.
    require_io_return(&ty, platform_name, desc.name)?;
    refuse_function_types(&ty, symbol_tables, platform_name, desc.name)?;

    let scheme = Scheme {
        type_vars: vec![],
        constraints: std::collections::HashMap::new(),
        ty,
    };

    let param_names: Vec<Symbol> = desc
        .param_names
        .iter()
        .map(|n| Symbol::from(n.as_str()))
        .collect();

    let module_path = table.path.clone();
    table
        .install_platform(
            Symbol::from(desc.name),
            scheme,
            param_names,
            (!desc.docstring.is_empty()).then(|| desc.docstring.to_string()),
            slot as u64,
            desc.scheduling_class,
            desc.poll_shape,
            slot,
            Visibility::Public,
        )
        .map_err(|error| platform_install_error(error, &module_path, platform_name, desc))?;
    Ok(())
}

/// The load error for a refused platform-effect install. A residual type
/// variable is reported against the written signature, not the internal
/// variable (`design/arch/total-concreteness.md` §3.5).
fn platform_install_error(
    error: cranelisp_types::LifecycleError,
    module_path: &ModuleFullPath,
    platform_name: &str,
    desc: &PlatformFnSpec<'_>,
) -> CranelispError {
    let message = match error {
        cranelisp_types::LifecycleError::SlotMint(cranelisp_types::SlotMintError::NotConcrete(
            _,
        )) => {
            format!(
                "platform function '{platform_name}/{}' has signature '{}', which contains \
                 a type variable; a platform signature must be fully concrete \
                 (design/arch/total-concreteness.md §3.5)",
                desc.name, desc.type_sig
            )
        }
        other => format!(
            "could not register platform effect '{module_path}/{}': {other}",
            desc.name
        ),
    };
    CranelispError::ModuleError {
        message,
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    }
}

/// Inject `(import [primitives [*]])` into the synthetic `platform.<name>`
/// module so platform-sig leaf type-names (`Int`/`Bool`/`Float`/`String` and
/// the `IO` ADT) resolve through the normal symbol-table view, the same way
/// every user module reaches them (spec §8.8.1; FIXME 0233 step 1).
///
/// Idempotent: `install_imports` appends per-symbol `ModuleEntry::Import`
/// bindings; re-installing a glob import over an already-imported module
/// re-writes the same bindings (no duplication hazard for resolution).
/// Normalise FQ leaf names the frontend type-expr parser leaves under-qualified.
///
/// `cranelisp_frontend::parse_type_expr` (`build_type_expr`) lowers a slashed
/// type leaf with the WHOLE slashed string in one field:
/// - `primitives/String` is classified by its post-slash leaf (`String`,
///   uppercase) as a type, but `build_type_expr`/`parse_annotation_name` puts
///   the whole string into the leaf so a leading-lowercase form parses to
///   `TypeExpr::TypeVar("primitives/String")` (a free type variable);
/// - `shapes/Rectangle` parses uppercase-first to
///   `TypeExpr::Named(TypeRef { module: None, name: "shapes/Rectangle" })`.
///
/// In BOTH cases the slashed module prefix sits inside the leaf string, NOT in
/// `TypeRef.module`. `check_type_expr`'s resolver builds its lookup key from
/// `tref.module` + `tref.name` (qualified only when `module: Some(_)`), so a
/// `module: None` node whose `name` literally contains a slash is looked up as
/// a type named `"shapes/Rectangle"` in module `''` — which never resolves
/// (Root B-shapes, FIXME 0321). This pass re-partitions every such slashed leaf
/// (in `TypeVar`, `Named`, and `Applied` heads) into
/// `TypeRef { module: Some(prefix), name: leaf }` via `split_slashed_type_ref`,
/// so the resolver names the module directly.
///
/// This is the int-side bridge for the FQ-sig design (platform-interface.md §5.3)
/// — frontend type-expr parsing of `module/Type` leaves is a separate concern
/// (the parser change is FIXME 0230's neighbourhood). Keeping the normalisation
/// at the platform boundary avoids a frontend change for this cut.
fn fqize_type_expr(expr: cranelisp_types::TypeExpr) -> cranelisp_types::TypeExpr {
    use cranelisp_types::TypeExpr;
    match expr {
        // `primitives/String` parses lowercase-first → `TypeVar`; a slashed leaf
        // with an uppercase post-slash name is really a qualified TYPE. Split it.
        TypeExpr::TypeVar(name) => match split_slashed_type_ref(name.as_ref()) {
            Some(tref) => TypeExpr::Named(tref),
            None => TypeExpr::TypeVar(name),
        },
        // `shapes/Rectangle` parses uppercase-first (the reader classifies on the
        // post-slash leaf) → `Named(TypeRef { module: None, name:
        // "shapes/Rectangle" })` — the WHOLE slashed string lands in `name`.
        // `check_type_expr`'s resolver builds its lookup key from `tref.module` +
        // `tref.name`, so an un-split `name` names a type literally called
        // `"shapes/Rectangle"` in module `''` (never resolves). Re-partition the
        // slash into `{ module: Some("shapes"), name: "Rectangle" }`.
        TypeExpr::Named(tref) => match split_slashed_type_ref(tref.name.as_ref()) {
            Some(split) => TypeExpr::Named(split),
            None => TypeExpr::Named(tref),
        },
        TypeExpr::FnType(params, ret) => TypeExpr::FnType(
            params.into_iter().map(fqize_type_expr).collect(),
            Box::new(fqize_type_expr(*ret)),
        ),
        TypeExpr::Applied(head, args) => {
            // The applied head may itself be slashed (`(option/Option Int)`);
            // re-partition it, and recurse into the type arguments.
            let head = split_slashed_type_ref(head.name.as_ref()).unwrap_or(head);
            TypeExpr::Applied(head, args.into_iter().map(fqize_type_expr).collect())
        }
        other => other,
    }
}

/// Re-partition a slashed type-leaf string (`shapes/Rectangle`) into a
/// `TypeRef { module: Some("shapes"), name: "Rectangle" }`, matching the
/// `TypeRef` doc convention (`(option/Option Int)` →
/// `{ module: Some("option"), name: "Option" }`). Returns `None` when the
/// string carries no `/` or its post-slash leaf is not an uppercase TYPE (a
/// type variable, not a type) — the caller keeps the node unchanged.
///
/// This mirrors `cranelisp_types::resolve::split_qualified` (crate-private
/// there), kept inline at the platform boundary so the FQ-leaf repair does not
/// reach across the int→types edge for a one-line split.
fn split_slashed_type_ref(name: &str) -> Option<cranelisp_types::TypeRef> {
    use cranelisp_types::{ModuleFullPath, TypeName, TypeRef};
    let (module_part, leaf) = name.split_once('/')?;
    if leaf.chars().next().is_some_and(|c| c.is_uppercase()) {
        Some(TypeRef::new(
            Some(ModuleFullPath::from(module_part)),
            TypeName::from(leaf),
            cranelisp_types::ReferenceScope::Enclosing,
        ))
    } else {
        None
    }
}

/// Parse + typecheck a platform function's FQ type signature.
///
/// The signature is one type-expr S-form with FQ leaf refs
/// (`primitives/Int`, `shapes/Rectangle`); `cranelisp_frontend::parse_type_expr`
/// lowers it to a `TypeExpr`, `fqize_type_expr` repairs under-qualified leaves
/// the parser left as type-vars, and `cranelisp_typecheck::check_type_expr`
/// resolves the FQ leaf names directly against the named modules (auto-loaded
/// per FIXME 0268), returning the resolved `Type`. NO imports are injected into
/// the platform module (platform-interface.md §5.3) — the sigs are FQ.
fn parse_and_check_platform_type_sig(
    symbol_tables: &dashmap::DashMap<
        cranelisp_types::ModuleFullPath,
        crate::code::SessionSymbolTable,
    >,
    module_aliases: &cranelisp_types::ModuleAliases,
    sig: &str,
    fn_name: &str,
) -> Result<Type, CranelispError> {
    let resolution_root = ModuleFullPath::from("primitives");
    let expr = cranelisp_frontend::parse_type_expr(sig).map_err(|e| {
        // The reader's span counts from the signature the message quotes.
        let e = crate::source_text::SourceText::of_input(sig).located(e);
        CranelispError::ModuleError {
            message: format!(
                "invalid type signature for platform function '{}': {} ({})",
                fn_name, sig, e
            ),
            location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
        }
    })?;
    let expr = fqize_type_expr(expr);

    let mut ctx =
        cranelisp_typecheck::SymbolTableAccess::live(symbol_tables, resolution_root.clone());
    // Platform type signatures are FULLY QUALIFIED (`primitives/Int`,
    // `shapes/Rectangle`; platform-interface.md §5.3 — NO injected imports),
    // so the prelude bare-name outer-scope fallback (S78 §2.7) never fires
    // here. An empty map (all-OFF) is the correct, complete input.
    let prelude_fallback = cranelisp_typecheck::PreludeFallback::default();
    cranelisp_typecheck::check_type_expr(
        &expr,
        &mut ctx,
        symbol_tables,
        module_aliases,
        &prelude_fallback,
        &resolution_root,
        Span::SYNTHETIC,
    )
    .map_err(|e| CranelispError::ModuleError {
        message: format!(
            "type error in platform function '{}' signature '{}': {}",
            fn_name, sig, e
        ),
        location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
    })
}

/// Enforce that a platform fn's checked type returns `IO _` (spec §8.9.3,
/// §10.10.2).
///
/// `ty` is the platform fn's resolved type. The acceptable shape is a function
/// whose return type is the `IO` ADT (`(Fn [..] (IO a))`); a zero-param IO value
/// (`(IO a)` with no `Fn` wrapper) is also accepted defensively. Anything else —
/// a pure return (`(Fn [..] Int)`), or a non-`IO` ADT return — is rejected with a
/// diagnostic naming the platform, the function, and the requirement.
///
/// Rationale (spec §8.9.3): foreign native code's purity is unverifiable, so the
/// compiler must trust the declared signature; the only sound treatment of a
/// foreign effect is to sequence it, which `IO` forces.
fn require_io_return(ty: &Type, platform_name: &str, fn_name: &str) -> Result<(), CranelispError> {
    let ret = match ty {
        Type::Fn(_, ret) => ret.as_ref(),
        other => other,
    };
    let is_io = matches!(ret, Type::ADT(name, _) if name.name.as_ref() == "IO");
    if is_io {
        return Ok(());
    }
    Err(CranelispError::ModuleError {
        message: format!(
            "platform function '{platform_name}/{fn_name}' must return `IO _` \
             (declared signature is not IO); every platform function MUST return \
             `IO _` because foreign code's purity is unverifiable — the compiler \
             trusts the declared signature, so a non-IO platform fn would be \
             treated as pure (memoized, reordered, elided) while the host performs \
             effects. Wrap the return in IO."
        ),
        location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
    })
}

/// Refuse a platform signature whose parameter or result types contain a
/// function type (spec §10.10.1): no function value crosses the platform
/// boundary. Containment follows type arguments and the declared field types
/// of each named ADT, transitively. The diagnostic names the platform
/// function and the site of the first function type found.
fn refuse_function_types(
    ty: &Type,
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    platform_name: &str,
    fn_name: &str,
) -> Result<(), CranelispError> {
    let (params, ret): (&[Type], &Type) = match ty {
        Type::Fn(params, ret) => (params, ret),
        other => (&[], other),
    };
    let mut expanded = std::collections::HashSet::new();
    let site = params
        .iter()
        .enumerate()
        .find_map(|(index, param)| {
            function_type_within(param, symbol_tables, &mut expanded)
                .map(|within| format!("parameter {}{within}", index + 1))
        })
        .or_else(|| {
            function_type_within(ret, symbol_tables, &mut expanded)
                .map(|within| format!("result{within}"))
        });
    let Some(site) = site else {
        return Ok(());
    };
    Err(CranelispError::ModuleError {
        message: format!(
            "platform function '{platform_name}/{fn_name}' has a function type in its \
             {site}; no function value crosses the platform boundary, so a platform \
             signature must not contain a function type (spec §10.10.1)"
        ),
        location: ErrorLocation::from_span_file(Span::SYNTHETIC, None),
    })
}

/// The site of the first function type inside `ty`, as a suffix of the
/// enclosing site's description, or `None` when `ty` is function-free.
///
/// A named ADT's declared fields are walked once per type (`expanded`): its
/// type arguments are checked at every use, so a field typed by a parameter is
/// covered there, and a recursive type terminates.
fn function_type_within(
    ty: &Type,
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    expanded: &mut std::collections::HashSet<cranelisp_types::FQTypeName>,
) -> Option<String> {
    let args = match ty {
        Type::Fn(..) => return Some(String::new()),
        Type::ADT(_, args) | Type::TyConApp(_, args) => args,
        Type::Int | Type::Bool | Type::String | Type::Float | Type::Var(_) => return None,
    };
    let owner = match ty {
        Type::ADT(name, _) => Some(name),
        _ => None,
    };
    let describe = |what: String| match owner {
        Some(name) => format!(", {what} of {name}"),
        None => format!(", {what}"),
    };
    for (index, arg) in args.iter().enumerate() {
        if let Some(within) = function_type_within(arg, symbol_tables, expanded) {
            return Some(format!(
                "{}{within}",
                describe(format!("type argument {}", index + 1))
            ));
        }
    }
    let name = owner?;
    if !expanded.insert(name.clone()) {
        return None;
    }
    for (ctor, fields) in declared_ctor_fields(name, symbol_tables) {
        for (index, field) in fields.iter().enumerate() {
            if let Some(within) = function_type_within(field, symbol_tables, expanded) {
                return Some(format!(
                    ", field {} of constructor {ctor} of {name}{within}",
                    index + 1
                ));
            }
        }
    }
    None
}

/// Each constructor of `name` with its declared field types, read from the
/// type's home table. An intrinsic or opaque type has no constructors.
fn declared_ctor_fields(
    name: &cranelisp_types::FQTypeName,
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
) -> Vec<(Symbol, Vec<Type>)> {
    let Some(table) = symbol_tables.get(&name.module) else {
        return Vec::new();
    };
    let Some(info) = table
        .get(name.name.as_ref())
        .and_then(|binding| binding.type_def_info())
    else {
        return Vec::new();
    };
    info.constructors
        .iter()
        .map(|ctor| {
            let key = crate::display::ctor_storage_key(&table, name, ctor.as_ref());
            let fields = match table
                .get(key.as_ref())
                .and_then(|binding| binding.callable())
                .map(|callable| &callable.arm.scheme.ty)
            {
                Some(Type::Fn(fields, _)) => fields.clone(),
                _ => Vec::new(),
            };
            (ctor.clone(), fields)
        })
        .collect()
}

/// Check if a Sexp is a `(platform name)` form.
///
/// No production caller — structural-decl extraction in
/// `worker::extract_module_declarations` inlines the shape check; referenced
/// only by this module's unit tests. Retained for symmetry with
/// `extract_platform_name`, so `#[allow(dead_code)]` (dead in a non-test build).
#[allow(dead_code)]
pub(crate) fn is_platform_form(sexp: &Sexp) -> bool {
    if let Sexp::List(elems, _) = sexp
        && elems.len() == 2
        && let Sexp::Symbol(head, _, _) = &elems[0]
    {
        return head.as_str() == "platform";
    }
    false
}

/// Extract the platform name from a `(platform name)` form.
///
/// No production caller (call sites inlined into worker decl extraction);
/// referenced only by this module's unit tests. Retained for the canonical
/// shape, so `#[allow(dead_code)]` (dead in a non-test build).
#[allow(dead_code)]
pub(crate) fn extract_platform_name(sexp: &Sexp) -> Option<(String, Span)> {
    if let Sexp::List(elems, span) = sexp
        && elems.len() == 2
        && let Sexp::Symbol(head, _, _) = &elems[0]
        && head.as_str() == "platform"
        && let Sexp::Symbol(name, _, _) = &elems[1]
    {
        return Some((name.to_string(), *span));
    }
    None
}

/// Resolve a platform's DLL path, load + validate it, and confirm the manifest
/// name matches the declared name — but do NOT register the sigs in the symbol
/// tables.
///
/// This is the load half of `load_and_stage_platform`, split out so the
/// worker can interpose the §7.2 "resolve + compile associated `.cl` type
/// module(s) BEFORE sigs" step between loading the DLL (which surfaces the
/// descriptor sig strings naming `shapes/Rectangle` etc.) and registering the
/// sigs (which resolve those FQ type refs against the now-loaded type modules).
pub fn load_platform_checked(
    platform_name: &str,
    project_root: &Path,
    lib_dirs: &[PathBuf],
    platform_dirs: &[PathBuf],
    span: Span,
) -> Result<LoadedPlatform, CranelispError> {
    // Step 1: Resolve the DLL path (§8.11.3).
    let dll_path = resolve_platform_path(platform_name, project_root, lib_dirs, platform_dirs)
        .ok_or_else(|| CranelispError::ModuleError {
            message: format!("platform '{}' not found", platform_name),
            location: ErrorLocation::from_span_file(span, None),
        })?;

    // Step 2: Load and validate the DLL (dlsym GOT + layout-hash).
    let platform = load_platform_dll(platform_name, &dll_path, span)?;

    // Step 3: Validate manifest name matches declared name.
    if platform.name != platform_name {
        return Err(CranelispError::ModuleError {
            message: format!(
                "platform manifest name '{}' does not match declared name '{}'",
                platform.name, platform_name
            ),
            location: ErrorLocation::from_span_file(span, Some(dll_path)),
        });
    }

    Ok(platform)
}

/// The set of EXTERNAL `.cl` type-modules a platform's function signatures
/// reference (platform-interface.md §7.2 "q-assoc-discovery").
///
/// A platform sig like `(Fn [shapes/Rectangle] (primitives/IO primitives/Int))`
/// references the user type-module `shapes` (via `shapes/Rectangle`). Such a
/// module must be resolved + registered BEFORE the sig is checked, because the
/// sig-check resolves `shapes/Rectangle` against module `shapes`'s symbol table
/// — and an unresolved FQ sig type-ref surfaces as a `ModuleError`, NOT a
/// `ResolutionGap`, so the ordinary FQ-autoload retry (FIXME 0268) never fires
/// for platform sigs. This pre-resolve closes that gap.
///
/// Modules that are always synthetically present are excluded: `primitives`
/// (intrinsic types + `IO`), `macros`, and any already-loaded module the caller
/// filters out. Returns the distinct external module paths in first-seen order
/// (deterministic, so the worker drives a stable dep at a time).
pub fn referenced_sig_modules(descriptors: &[OwnedPlatformFnDescriptor]) -> Vec<ModuleFullPath> {
    let mut seen: Vec<ModuleFullPath> = Vec::new();
    for desc in descriptors {
        // A sig that fails to parse here is not our concern — the sig-check
        // loop reports the parse error with the proper diagnostic. We only
        // harvest the module prefixes from sigs that DO parse.
        let Ok(expr) = cranelisp_frontend::parse_type_expr(&desc.type_sig) else {
            continue;
        };
        let expr = fqize_type_expr(expr);
        collect_type_expr_modules(&expr, &mut seen);
    }
    seen
}

/// Walk a (already `fqize`d) `TypeExpr`, pushing every distinct external module
/// prefix carried on a qualified `Named`/`Applied` leaf into `acc`. The
/// always-synthetic `primitives` / `macros` modules are skipped — they are
/// mounted at session init and never need a `.cl` file load.
fn collect_type_expr_modules(expr: &cranelisp_types::TypeExpr, acc: &mut Vec<ModuleFullPath>) {
    use cranelisp_types::TypeExpr;
    let push_module = |m: &Option<ModuleFullPath>, acc: &mut Vec<ModuleFullPath>| {
        if let Some(module) = m {
            let s = module.as_ref();
            if s != "primitives" && s != "macros" && !acc.iter().any(|seen| seen == module) {
                acc.push(module.clone());
            }
        }
    };
    match expr {
        TypeExpr::Named(tref) => push_module(&tref.module, acc),
        TypeExpr::Applied(head, args) => {
            push_module(&head.module, acc);
            for arg in args {
                collect_type_expr_modules(arg, acc);
            }
        }
        TypeExpr::FnType(params, ret) => {
            for p in params {
                collect_type_expr_modules(p, acc);
            }
            collect_type_expr_modules(ret, acc);
        }
        TypeExpr::TypeVar(_) => {}
        _ => {}
    }
}

/// Resolve, load and stage a platform with no associated-module pre-resolve:
/// for the cache restore, whose signatures' type modules the restored table
/// already names, and for loads whose signatures name only `primitives`.
/// The caller retains the result ([`StagedPlatform::retain`]) or drops it.
pub fn load_and_stage_platform(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &cranelisp_types::ModuleAliases,
    platform_name: &str,
    search: &PlatformSearch<'_>,
    span: Span,
) -> Result<StagedPlatform, CranelispError> {
    let platform = load_platform_checked(
        platform_name,
        search.project_root,
        search.lib_dirs,
        search.platform_dirs,
        span,
    )?;
    stage_platform(symbol_tables, module_aliases, platform)
}

/// The directories a platform name is resolved in (spec §8.11.3).
pub struct PlatformSearch<'a> {
    pub project_root: &'a Path,
    pub lib_dirs: &'a [PathBuf],
    pub platform_dirs: &'a [PathBuf],
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

pub(crate) mod releases;

#[cfg(test)]
mod tests;
