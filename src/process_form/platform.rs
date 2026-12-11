//! Platform-form handling (S87 §1.1 optional sub-cut from `process_form.rs`).
//!
//! `handle_platform` (DLL load + §7.2 type-module pre-resolve drive + sig
//! registration) and the `layout_hash_gate` decision (platform-interface.md
//! §5.5.4). The only structural handler that touches the DLL/schema subsystem;
//! `layout_hash_gate` is extracted-for-testability (the unit test drives a
//! mismatched hash pair without dlopening a real DLL). Cross-submodule: the
//! §7.2 pre-resolve drives a dependency via `super::{fq_module_is_loaded,
//! drive_module_dep}` and returns the shared `super::BlockAction`.

use cranelisp_types::{CranelispError, ModuleFullPath, PlatformSpec};

use crate::worker::ModuleCompiler;

use super::{BlockAction, drive_module_dep, fq_module_is_loaded};

/// Outcome of the layout-hash gate (platform-interface.md §5.5.4).
///
/// Separating the decision from its enaction (`eprintln!` / `return Err`) makes
/// the gate's three branches unit-testable without capturing stderr or
/// dlopening a real DLL: a matching pair → `Accept`, a mismatched pair in the
/// REPL → `WarnAndLoad` (the regeneration bootstrap), a mismatched pair in
/// `--run`/`--link` → `Refuse` carrying `PlatformError::LayoutHashMismatch`.
pub(crate) enum LayoutHashGate {
    /// Hashes match (or the host hash is empty — first-build/absent tolerated).
    Accept,
    /// Mismatch in the REPL: warn and load anyway (the only place the schema
    /// can be regenerated). Carries the warning text.
    WarnAndLoad(String),
    /// Mismatch in `--run`/`--link`: hard refusal carrying both hashes.
    Refuse(CranelispError),
}

/// Decide the layout-hash gate outcome from a (DLL hash, host-regenerated hash)
/// pair (platform-interface.md §5.5.4). Extracted from `handle_platform` as the
/// smallest pure owner of the compare + REPL/`--run` branch — the surrounding
/// `handle_platform` needs a full `ModuleCompiler` (and dlopens the platform),
/// so the dual-gate decision cannot otherwise be driven with a mismatched pair.
/// Minimum mechanism, no behaviour change: the load path and the unit test call
/// the same decision.
pub(crate) fn layout_hash_gate(
    dll_hash: &str,
    host_hash: &str,
    platform_name: &str,
    is_repl: bool,
    span: cranelisp_types::Span,
) -> LayoutHashGate {
    // A matching pair, or an empty host hash (the host regenerated nothing —
    // first-build/absent, §5.5.4), accepts.
    if host_hash == dll_hash || host_hash.is_empty() {
        return LayoutHashGate::Accept;
    }
    if is_repl {
        LayoutHashGate::WarnAndLoad(format!(
            "warning: platform '{platform_name}' layout hash mismatch (DLL embedded \
             {dll_hash}, host regenerated {host_hash}); loading anyway — run \
             `/platform-schema {platform_name}` and rebuild the platform to refresh \
             its embedded schema."
        ))
    } else {
        LayoutHashGate::Refuse(CranelispError::Platform(
            cranelisp_types::PlatformError::LayoutHashMismatch {
                dll: std::path::PathBuf::from(format!("platform.{platform_name}")),
                platform: platform_name.to_string(),
                expected: host_hash.to_string(),
                found: dll_hash.to_string(),
                location: cranelisp_types::ErrorLocation::from_span(span),
            },
        ))
    }
}

/// Only the session's entry module may declare a platform (`spec/10-io.md`
/// §10.9.1); any other module's form is a compile-time error located at the
/// form. Decided by module identity, never by the shape of the module's name
/// (`design/int/io-integration.md` §2.1). `entry` is `None` only for a
/// compiling context without session state, which has no entry.
pub(crate) fn platform_declaration_scope(
    module: &ModuleFullPath,
    entry: Option<&ModuleFullPath>,
    spec: &PlatformSpec,
) -> Result<(), CranelispError> {
    if entry == Some(module) {
        return Ok(());
    }
    Err(CranelispError::ModuleError {
        message: format!(
            "platform '{}' is declared in module '{module}', which is not the entry module; only the entry module may declare a platform — declare it there and use (import [platform.{} [...]]) here",
            spec.name, spec.name
        ),
        location: cranelisp_types::ErrorLocation::from_span(spec.span),
    })
}

/// Handle platform forms: load DLL, pre-resolve associated type modules, and
/// register type signatures.
///
/// Platform loading is NOT a cross-module blocking operation for the DLL load
/// itself (it is synchronous). But a platform whose function signatures name
/// types from a user `.cl` type-module (`shapes/Rectangle`) MUST have those
/// modules resolved + registered BEFORE its sigs are checked
/// (platform-interface.md §7.2 "q-assoc-discovery (c); BEFORE sigs"). An
/// unresolved FQ sig type-ref surfaces as a `ModuleError`, NOT a
/// `ResolutionGap`, so the ordinary FQ-autoload retry (FIXME 0268) never fires
/// for platform sigs — this function closes that gap by driving each referenced
/// type module via the same dependency mechanism as `import`, blocking the
/// referencing cluster and retrying from the top once the dep is live.
///
/// Returns `BlockAction::Block { dep }` when a referenced type module is not yet
/// loaded (the cluster retries; this fn re-runs once the dep is live, at which
/// point all sigs resolve and it proceeds to register). Returns
/// `BlockAction::Continue` once every referenced type module is present and the
/// platform is fully registered.
///
/// A platform form outside the session's entry module is refused before
/// anything loads (`platform_declaration_scope`).
pub(super) fn handle_platform(
    ctx: &mut ModuleCompiler,
    module: &ModuleFullPath,
    spec: &PlatformSpec,
) -> Result<BlockAction, CranelispError> {
    platform_declaration_scope(module, ctx.shared_state.map(|s| &s.entry_module), spec)?;

    // Load + validate the DLL (without registering sigs yet) so we can read its
    // descriptor sig strings to discover the associated type modules.
    let platform = crate::platform::load_platform_checked(
        &spec.name,
        ctx.project_root,
        ctx.lib_dirs,
        ctx.platform_dirs,
        spec.span,
    )?;

    // §7.2 pre-resolve: for each EXTERNAL type module a sig references
    // (`shapes` from `shapes/Rectangle`), drive it as a dependency BEFORE the
    // sig-check loop runs. If any is not yet loaded, block + retry-from-top —
    // the DLL handle drops at this return; the next pass re-dlopens (OS-cached)
    // and finds the now-loaded module, so the sigs resolve.
    for dep in crate::platform::referenced_sig_modules(&platform.descriptors) {
        if !fq_module_is_loaded(ctx, &dep) {
            let driven = drive_module_dep(ctx, module, &dep, spec.span)?;
            return Ok(BlockAction::Block { dep_module: driven });
        }
    }

    let is_repl = ctx
        .shared_state
        .map(|s| s.run_mode.is_repl())
        .unwrap_or(false);
    admit_platform(
        ctx.symbol_tables,
        ctx.module_aliases,
        ctx.shared_state,
        platform,
        is_repl,
    )?;
    Ok(BlockAction::Continue)
}

/// Admit a loaded platform whose signatures' type modules are live: stage its
/// table aside, gate the staged table, and only then retain it, so a refusal
/// leaves the session as it was (`design/int/io-integration.md` §2.4).
///
/// The layout-hash gate regenerates the schema from the staged table's roots
/// and the live type modules and compares its hash with the library's
/// (platform-interface.md §5.5.4). A mismatch warns and loads in the REPL, the
/// regeneration bootstrap, and refuses in `--run` and `--link`. A platform
/// with no schema exports no hash and is not gated.
pub(crate) fn admit_platform(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    module_aliases: &cranelisp_types::ModuleAliases,
    shared: Option<&crate::session_v4::SharedState>,
    platform: crate::platform::LoadedPlatform,
    is_repl: bool,
) -> Result<(), CranelispError> {
    let staged = crate::platform::stage_platform(symbol_tables, module_aliases, platform)?;
    let loaded = staged.platform();
    if let Some(dll_hash) = &loaded.layout_hash {
        let roots = cranelisp_backend::schema::platform_effect_roots(staged.table());
        let host_hash = cranelisp_backend::schema::compute_layout_hash(symbol_tables, &roots);
        match layout_hash_gate(dll_hash, &host_hash, &loaded.name, is_repl, loaded.span) {
            LayoutHashGate::Accept => {}
            LayoutHashGate::WarnAndLoad(msg) => eprintln!("{msg}"),
            LayoutHashGate::Refuse(err) => return Err(err),
        }
    }
    staged.retain(symbol_tables, shared);
    Ok(())
}
