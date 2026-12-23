// Standalone executable generation — binary crate orchestration.
//
// Validates `main`, collects `.o` paths, locates the bundle library and
// platform rlibs, and invokes the system linker. The Cranelift-dependent
// startup stub generation lives in `cranelisp-backend::exe`.
//
// See design/backend/executable-generation.md for the full design.
//
// Owned by /backend (design, startup stub, main validation).
// Wired into the CLI by /int.

use std::path::{Path, PathBuf};

use cranelisp_types::{
    CallableOrigin, CranelispError, ErrorLocation, FQSymbol, Life, ModuleFullPath, Span,
    TemplateBody, Type,
};

/// Generate a startup `.o` that defines `start` (exported, referenced by the
/// linker via `-e _start`) which initializes platforms, calls `main()`,
/// optionally runs the IO trampoline, and calls `exit()`.
///
/// S76 §4.4 (/arch RULED, Phase-2 Q1): int owns startup-object emission — the
/// `--link` `_main`/`start` alias is int's link-orchestration (BC §3 invariant
/// 7), NOT a backend boundary. The body was relocated here from the backend's
/// `pub(crate) generate_startup_object`; it uses Cranelift directly (no
/// codegen-from-`symbol_tables`), so it does not belong behind
/// `compile_to_module`. Mirrors the existing `generate_main_alias_object`.
///
/// # Arguments
/// * `platforms` — one record per linked platform, read in order for each of
///   the stub's platform steps (`design/int/io-integration.md` §2.8). Empty
///   if no platforms.
/// * `main_returns_io` — passed to `cranelisp_run_program` as the flag that
///   decides whether the unified driver forces the IO task tree before
///   producing the exit code (FIXME 0366 — the stub no longer emits a direct
///   `cranelisp_run_io` call).
/// * `entry_fn_name` — the user-main symbol the stub imports and calls. macOS
///   `"main"`; Linux `"cranelisp_user_main"` (the alias `.o`'s Export). Read
///   from `host_entry_symbols()` at the call site (design §11.3).
/// * `stub_entry_symbol` — the symbol this stub exports as the executable entry.
///   macOS `"start"` (linked `-e _start`); Linux `"main"` (crt calls it, so the
///   stub IS C `main` — glibc/TLS/malloc are initialised before it runs, design
///   §11.3). Read from `host_entry_symbols()` at the call site.
/// * `result_exit` — how the stub must dispose of `main`'s result
///   (`design/int/result-owner.md` §3.3): whether the result word IS the
///   process exit code (`Int`) or the process exits 0, and the canonical
///   per-concrete drop-glue symbol to import, relocate, and call exactly once
///   between the conversion and `exit`. `release_symbol: None` ⇒ a
///   scalar/value-layout result ⇒ the emitted stub is byte-identical to the
///   pre-0745 one.
/// * `runtime_switches` — the opaque capture from
///   `cranelisp_intrinsics::runtime_switches::capture_runtime_switches`, baked
///   as read-only data and installed by the stub's first call
///   (`design/int/environment.md` §3.1). Never parsed here.
pub fn generate_startup_object(
    platforms: &[LinkedPlatform],
    main_returns_io: bool,
    entry_fn_name: &str,
    stub_entry_symbol: &str,
    result_exit: &crate::result_owner::StartupResultExit,
    runtime_switches: &[u8],
) -> Result<Vec<u8>, CranelispError> {
    use cranelisp_backend::cranelift_module::{Module, default_libcall_names};
    use cranelisp_backend::cranelift_object::{ObjectBuilder, ObjectModule};

    let isa = cranelisp_backend::build_isa(true)?;

    let obj_builder = ObjectBuilder::new(isa, "cranelisp_startup", default_libcall_names())
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to create ObjectBuilder: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;
    let mut obj_module = ObjectModule::new(obj_builder);

    // Declare all imported symbols (phases separated by concern), then emit the
    // entry-stub body from the collected ids.
    let rt = declare_runtime_imports(
        &mut obj_module,
        entry_fn_name,
        result_exit.release_symbol.as_ref(),
        runtime_switches,
    )?;
    let platform_imports = declare_platform_imports(&mut obj_module, platforms)?;
    let start_func_id = declare_start_export(&mut obj_module, stub_entry_symbol)?;

    let func = build_startup_func(
        &mut obj_module,
        &rt,
        &platform_imports,
        start_func_id,
        main_returns_io,
        result_exit,
    )?;

    let mut ctx = cranelift::codegen::Context::for_function(func);
    obj_module
        .define_function(start_func_id, &mut ctx)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to define {stub_entry_symbol}: {e:?}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;

    let product = obj_module.finish();
    product.emit().map_err(|e| CranelispError::CodegenError {
        message: format!("failed to emit startup object: {e}"),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    })
}

/// The runtime's switch-install entry the stub calls first.
const INSTALL_SWITCHES_SYMBOL: &str = "cranelisp_install_runtime_switches";
/// The stub-local read-only data holding the link-time switch capture.
const SWITCHES_DATA_SYMBOL: &str = "__cranelisp_runtime_switches";

// Bake a NUL-terminated rodata string and return its DataId (for the
// expected-hash + platform-name constants the layout-hash gate reads).
fn define_cstr_data(
    obj_module: &mut cranelisp_backend::cranelift_object::ObjectModule,
    sym: &str,
    text: &str,
) -> Result<cranelisp_backend::cranelift_module::DataId, CranelispError> {
    use cranelisp_backend::cranelift_module::{DataDescription, Linkage, Module};
    let id = obj_module
        .declare_data(sym, Linkage::Local, false, false)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to declare {sym}: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;
    let mut desc = DataDescription::new();
    let mut bytes = text.as_bytes().to_vec();
    bytes.push(0);
    desc.define(bytes.into_boxed_slice());
    obj_module
        .define_data(id, &desc)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to define {sym}: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;
    Ok(id)
}

/// The always-present imported runtime functions the startup stub calls: the
/// runtime-switch install, user `main`, the program driver
/// (`cranelisp_run_program`), libc `exit`, and the primitives-GOT initialiser;
/// plus the baked switch capture the install reads.
struct RuntimeImports {
    install_switches: cranelisp_backend::cranelift_module::FuncId,
    switches: cranelisp_backend::cranelift_module::DataId,
    switches_len: usize,
    main: cranelisp_backend::cranelift_module::FuncId,
    run_program: cranelisp_backend::cranelift_module::FuncId,
    exit: cranelisp_backend::cranelift_module::FuncId,
    init_primitives: cranelisp_backend::cranelift_module::FuncId,
    /// The canonical per-concrete drop glue for `main`'s inner result type
    /// (`design/int/result-owner.md` §3.3). `None` for a scalar/value-layout
    /// result — the fifth import exists only when there is something to
    /// release. The defining module's own `.o` carries the exported body (the
    /// object path runs the same result-root pre-request the JIT path does), so
    /// the system linker resolves the relocation; a missing one is a LINK
    /// failure, never a silent skip.
    release: Option<cranelisp_backend::cranelift_module::FuncId>,
}

/// One linked platform as the startup stub reads it
/// (`design/int/io-integration.md` §2.8): its name, its layout check if it
/// exported a hash, and the release of each owning schema key. One record per
/// platform keeps its stamp, entry, check and registrations aligned.
#[derive(Debug, Clone)]
pub struct LinkedPlatform {
    pub name: String,
    pub layout_check: Option<cranelisp_backend::exe::PlatformLayoutCheck>,
    pub releases: Vec<LinkedRelease>,
}

/// One owning schema key and the symbol of its release in the platform's
/// release object.
#[derive(Debug, Clone)]
pub struct LinkedRelease {
    pub key: String,
    pub symbol: cranelisp_types::LinkerSymbol,
}

/// The startup stub's platform imports: the three doors, each present only
/// when a platform needs it, and each platform's own symbols.
struct PlatformImports {
    init: Option<cranelisp_backend::cranelift_module::FuncId>,
    check_layout: Option<cranelisp_backend::cranelift_module::FuncId>,
    register_release: Option<cranelisp_backend::cranelift_module::FuncId>,
    platforms: Vec<PlatformIds>,
}

/// One platform's symbols in the stub.
struct PlatformIds {
    /// The manifest entry, imported; only its address is taken.
    entry: cranelisp_backend::cranelift_module::FuncId,
    /// The archive's `__cranelisp_abi_version_<name>`, imported as data and
    /// loaded at start, never baked.
    stamp: cranelisp_backend::cranelift_module::DataId,
    /// The baked NUL-terminated name, shared by the init door and the check.
    name: cranelisp_backend::cranelift_module::DataId,
    /// The imported linked hash and the baked expected hash.
    layout: Option<(
        cranelisp_backend::cranelift_module::DataId,
        cranelisp_backend::cranelift_module::DataId,
    )>,
    releases: Vec<ReleaseIds>,
}

/// One registration: the baked key bytes, their length, and the imported
/// release.
struct ReleaseIds {
    key: cranelisp_backend::cranelift_module::DataId,
    key_len: usize,
    release: cranelisp_backend::cranelift_module::FuncId,
}

/// Declare the always-present imported runtime functions and bake the switch
/// capture.
fn declare_runtime_imports(
    obj_module: &mut cranelisp_backend::cranelift_object::ObjectModule,
    entry_fn_name: &str,
    release_symbol: Option<&cranelisp_types::LinkerSymbol>,
    runtime_switches: &[u8],
) -> Result<RuntimeImports, CranelispError> {
    use cranelift::prelude::*;
    use cranelisp_backend::cranelift_module::{DataDescription, Linkage, Module};

    // `cranelisp_install_runtime_switches(ptr, len)` and its read-only capture.
    let mut install_sig = obj_module.make_signature();
    install_sig.params.push(AbiParam::new(types::I64)); // capture ptr
    install_sig.params.push(AbiParam::new(types::I64)); // capture len
    let install_switches = obj_module
        .declare_function(INSTALL_SWITCHES_SYMBOL, Linkage::Import, &install_sig)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to declare {INSTALL_SWITCHES_SYMBOL}: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;
    let switches = obj_module
        .declare_data(SWITCHES_DATA_SYMBOL, Linkage::Local, false, false)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to declare {SWITCHES_DATA_SYMBOL}: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;
    let mut desc = DataDescription::new();
    desc.define(runtime_switches.to_vec().into_boxed_slice());
    obj_module
        .define_data(switches, &desc)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to define {SWITCHES_DATA_SYMBOL}: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;

    // Declare entry function as imported (user's main function, returns i64).
    let mut main_sig = obj_module.make_signature();
    main_sig.returns.push(AbiParam::new(types::I64));
    let main = obj_module
        .declare_function(entry_fn_name, Linkage::Import, &main_sig)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to declare {entry_fn_name}: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;

    // Declare `cranelisp_run_program` as imported — the program driver the
    // `--run` host also calls. A fault ends the process inside it, so it
    // returns only the program's result word:
    //   `(main_ptr: i64, main_returns_io: i8) -> i64`.
    // `main_returns_io` is passed as an i8 bool (the C-ABI `bool` width).
    let mut run_program_sig = obj_module.make_signature();
    run_program_sig.params.push(AbiParam::new(types::I64)); // main_ptr
    run_program_sig.params.push(AbiParam::new(types::I8)); // main_returns_io (bool)
    run_program_sig.returns.push(AbiParam::new(types::I64)); // result word
    let run_program = obj_module
        .declare_function("cranelisp_run_program", Linkage::Import, &run_program_sig)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to declare cranelisp_run_program: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;

    // Declare `exit` as imported (libc, takes i32).
    let mut exit_sig = obj_module.make_signature();
    exit_sig.params.push(AbiParam::new(types::I32));
    let exit = obj_module
        .declare_function("exit", Linkage::Import, &exit_sig)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to declare exit: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;

    // Declare `cranelisp_init_primitives` as imported (zero-arg). The startup
    // stub MUST call this unconditionally before user code runs (FIXME 0280):
    // it forces `cranelisp_primitives::PRIMITIVES_TABLE`'s `LazyLock`, which
    // populates the exported `__cranelisp_got_primitives` static slab with the
    // extern primitives' fn addresses. Without it the slab slots stay null and
    // the first GOT-indirect extern-primitive dispatch jumps to null (SIGSEGV).
    // `cranelisp_init_platform` ALSO forces it (so platform programs were
    // covered), but a no-platform program calling an extern primitive
    // (`(str-len (str-concat …))`) reaches user code with an unpopulated GOT
    // unless we call it here directly. `LazyLock::force` is idempotent.
    let init_primitives_sig = obj_module.make_signature();
    let init_primitives = obj_module
        .declare_function(
            "cranelisp_init_primitives",
            Linkage::Import,
            &init_primitives_sig,
        )
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to declare cranelisp_init_primitives: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;

    // Declare the result-release glue as imported, `extern "C" fn(i64)`, only
    // when `main`'s inner result type owns heap. Same canonical spelling the
    // JIT and cache-hit adapters use (`drop_glue_symbol_name`) — one grammar.
    let release = match release_symbol {
        None => None,
        Some(symbol) => {
            let mut release_sig = obj_module.make_signature();
            release_sig.params.push(AbiParam::new(types::I64));
            Some(
                obj_module
                    .declare_function(symbol.as_ref(), Linkage::Import, &release_sig)
                    .map_err(|e| CranelispError::CodegenError {
                        message: format!("failed to declare result drop glue {symbol}: {e}"),
                        location: ErrorLocation::from_span(Span::SYNTHETIC),
                    })?,
            )
        }
    };

    Ok(RuntimeImports {
        install_switches,
        switches,
        switches_len: runtime_switches.len(),
        main,
        run_program,
        exit,
        init_primitives,
        release,
    })
}

/// The bundle's door that enters a linked platform after comparing its stamp.
const INIT_PLATFORM_SYMBOL: &str = "cranelisp_init_platform";
/// Intrinsics' layout-hash compare-and-abort.
const CHECK_LAYOUT_SYMBOL: &str = "cranelisp_check_layout_hash";
/// Intrinsics' owner-less door to the platform release map.
const REGISTER_RELEASE_SYMBOL: &str = "cranelisp_register_platform_release";

/// Declare an imported function taking `params` and returning nothing.
fn declare_import(
    obj_module: &mut cranelisp_backend::cranelift_object::ObjectModule,
    symbol: &str,
    params: &[cranelift::prelude::Type],
) -> Result<cranelisp_backend::cranelift_module::FuncId, CranelispError> {
    use cranelift::prelude::AbiParam;
    use cranelisp_backend::cranelift_module::{Linkage, Module};
    let mut sig = obj_module.make_signature();
    sig.params
        .extend(params.iter().map(|ty| AbiParam::new(*ty)));
    obj_module
        .declare_function(symbol, Linkage::Import, &sig)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to declare {symbol}: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })
}

fn declare_imported_data(
    obj_module: &mut cranelisp_backend::cranelift_object::ObjectModule,
    symbol: &str,
) -> Result<cranelisp_backend::cranelift_module::DataId, CranelispError> {
    use cranelisp_backend::cranelift_module::{Linkage, Module};
    obj_module
        .declare_data(symbol, Linkage::Import, false, false)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to declare {symbol}: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })
}

/// Declare the platform doors and each platform's entry, stamp, name, layout
/// check and releases.
fn declare_platform_imports(
    obj_module: &mut cranelisp_backend::cranelift_object::ObjectModule,
    platforms: &[LinkedPlatform],
) -> Result<PlatformImports, CranelispError> {
    use cranelift::prelude::types;

    // `cranelisp_init_platform(manifest_fn: i64, abi_version: u32, name: *const u8)`.
    let init = match platforms.is_empty() {
        true => None,
        false => Some(declare_import(
            obj_module,
            INIT_PLATFORM_SYMBOL,
            &[types::I64, types::I32, types::I64],
        )?),
    };
    // `cranelisp_check_layout_hash(linked, expected, name)`.
    let check_layout = match platforms.iter().any(|p| p.layout_check.is_some()) {
        true => Some(declare_import(
            obj_module,
            CHECK_LAYOUT_SYMBOL,
            &[types::I64, types::I64, types::I64],
        )?),
        false => None,
    };
    // `cranelisp_register_platform_release(key, key_len, release)`.
    let register_release = match platforms.iter().any(|p| !p.releases.is_empty()) {
        true => Some(declare_import(
            obj_module,
            REGISTER_RELEASE_SYMBOL,
            &[types::I64, types::I64, types::I64],
        )?),
        false => None,
    };

    let mut ids = Vec::with_capacity(platforms.len());
    for platform in platforms {
        let name = &platform.name;
        let entry = declare_import(
            obj_module,
            &cranelisp_platform::platform_manifest_symbol(name),
            &[],
        )?;
        let stamp = declare_imported_data(
            obj_module,
            &cranelisp_platform::platform_abi_version_symbol(name),
        )?;
        let name_id = define_cstr_data(
            obj_module,
            &format!("__cranelisp_platform_name_{name}"),
            name,
        )?;
        let layout = match &platform.layout_check {
            None => None,
            Some(check) => Some((
                declare_imported_data(obj_module, &format!("__cranelisp_layout_hash_{name}"))?,
                define_cstr_data(
                    obj_module,
                    &format!("__cranelisp_expected_hash_{name}"),
                    &check.expected_hash,
                )?,
            )),
        };
        let mut releases = Vec::with_capacity(platform.releases.len());
        for (index, release) in platform.releases.iter().enumerate() {
            releases.push(ReleaseIds {
                key: define_cstr_data(
                    obj_module,
                    &format!("__cranelisp_release_key_{name}_{index}"),
                    &release.key,
                )?,
                key_len: release.key.len(),
                release: declare_import(obj_module, release.symbol.as_ref(), &[types::I64])?,
            });
        }
        ids.push(PlatformIds {
            entry,
            stamp,
            name: name_id,
            layout,
            releases,
        });
    }
    Ok(PlatformImports {
        init,
        check_layout,
        register_release,
        platforms: ids,
    })
}

/// Declare the entry stub (exported). macOS exports `start` (linked `-e _start`);
/// Linux exports `main` (crt calls it — the stub IS C `main`, so glibc/TLS/malloc
/// are up before any user code runs; design §11.3).
fn declare_start_export(
    obj_module: &mut cranelisp_backend::cranelift_object::ObjectModule,
    stub_entry_symbol: &str,
) -> Result<cranelisp_backend::cranelift_module::FuncId, CranelispError> {
    use cranelisp_backend::cranelift_module::{Linkage, Module};
    let start_sig = obj_module.make_signature();
    obj_module
        .declare_function(stub_entry_symbol, Linkage::Export, &start_sig)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to declare {stub_entry_symbol}: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })
}

/// Emit the entry-stub body: install the switches, populate the primitives
/// GOT, enter each platform with its archive's stamp, check each layout hash,
/// register each release, drive the program via `cranelisp_run_program`, then
/// observe, release and exit with its result
/// (`design/int/io-integration.md` §2.8).
fn build_startup_func(
    obj_module: &mut cranelisp_backend::cranelift_object::ObjectModule,
    rt: &RuntimeImports,
    platform_imports: &PlatformImports,
    start_func_id: cranelisp_backend::cranelift_module::FuncId,
    main_returns_io: bool,
    result_exit: &crate::result_owner::StartupResultExit,
) -> Result<cranelift::codegen::ir::Function, CranelispError> {
    use cranelift::prelude::*;
    use cranelisp_backend::cranelift_module::Module;

    let start_sig = obj_module.make_signature();
    let mut func = cranelift::codegen::ir::Function::with_name_signature(
        cranelift::codegen::ir::UserFuncName::user(0, start_func_id.as_u32()),
        start_sig,
    );

    let mut func_ctx = FunctionBuilderContext::new();
    {
        let mut builder = FunctionBuilder::new(&mut func, &mut func_ctx);
        let entry_block = builder.create_block();
        builder.append_block_params_for_function_params(entry_block);
        builder.switch_to_block(entry_block);
        builder.seal_block(entry_block);

        // Install the baked runtime switches before anything else: an
        // allocation already reads a switch, and an install after a read ends
        // the process (`design/int/environment.md` §3.1).
        let switches_gv = obj_module.declare_data_in_func(rt.switches, builder.func);
        let switches_ptr = builder.ins().global_value(types::I64, switches_gv);
        let switches_len = builder.ins().iconst(types::I64, rt.switches_len as i64);
        let install_ref = obj_module.declare_func_in_func(rt.install_switches, builder.func);
        builder
            .ins()
            .call(install_ref, &[switches_ptr, switches_len]);

        // 0. Populate the primitives GOT slab (FIXME 0280).
        let init_primitives_ref = obj_module.declare_func_in_func(rt.init_primitives, builder.func);
        builder.ins().call(init_primitives_ref, &[]);

        emit_platform_steps(obj_module, &mut builder, platform_imports);

        // 2. Run the program via the driver. Take main's address (it is
        // imported `Linkage::Import` and never called directly) and the
        // `main_returns_io` flag. The driver returns the result word only after
        // a clean run.
        let main_ref = obj_module.declare_func_in_func(rt.main, builder.func);
        let main_addr = builder.ins().func_addr(types::I64, main_ref);
        let returns_io_flag = builder
            .ins()
            .iconst(types::I8, if main_returns_io { 1 } else { 0 });
        let run_program_ref = obj_module.declare_func_in_func(rt.run_program, builder.func);
        let run_inst = builder
            .ins()
            .call(run_program_ref, &[main_addr, returns_io_flag]);
        let exit_code_i64 = builder.inst_results(run_inst)[0];

        // 3. The typed-context exit (`design/int/result-owner.md` §3.3). The
        // order is binding and is the SAME order `--run` and the REPL obey:
        //
        //   1. retain the driver's result word (`exit_code_i64`);
        //   2. OBSERVE it — compute the process `i32` exit code while it is
        //      still live. `Int` narrows (`ireduce`); every other inner type
        //      exits 0, so a non-`Int` `main` never exits with the low 32 bits
        //      of a heap pointer;
        //   3. RELEASE it — one call to the relocated `extern "C" fn(i64)`
        //      glue, when the inner type owns heap;
        //   4. `exit(computed_code)`.
        let exit_code = if result_exit.result_is_exit_code {
            builder.ins().ireduce(types::I32, exit_code_i64)
        } else {
            builder.ins().iconst(types::I32, 0)
        };
        if let Some(release_fid) = rt.release {
            let release_ref = obj_module.declare_func_in_func(release_fid, builder.func);
            builder.ins().call(release_ref, &[exit_code_i64]);
        }
        let exit_ref = obj_module.declare_func_in_func(rt.exit, builder.func);
        builder.ins().call(exit_ref, &[exit_code]);
        builder.ins().trap(TrapCode::user(1).unwrap());

        builder.finalize();
    }

    Ok(func)
}

/// The stub's platform steps, each over every platform in turn: enter it with
/// its archive's stamp, then check each layout hash, then register each
/// release. The check precedes registration, so a refused layout registers
/// nothing; the entry precedes the check, so the NUL reader never meets an
/// ABI 12 hash (`design/int/io-integration.md` §2.8).
fn emit_platform_steps(
    obj_module: &mut cranelisp_backend::cranelift_object::ObjectModule,
    builder: &mut cranelift::prelude::FunctionBuilder<'_>,
    imports: &PlatformImports,
) {
    use cranelift::prelude::*;
    use cranelisp_backend::cranelift_module::Module;

    let data_ptr = |obj_module: &mut cranelisp_backend::cranelift_object::ObjectModule,
                    builder: &mut FunctionBuilder<'_>,
                    id| {
        let gv = obj_module.declare_data_in_func(id, builder.func);
        builder.ins().global_value(types::I64, gv)
    };

    if let Some(init) = imports.init {
        let init_ref = obj_module.declare_func_in_func(init, builder.func);
        for platform in &imports.platforms {
            let entry_ref = obj_module.declare_func_in_func(platform.entry, builder.func);
            let entry = builder.ins().func_addr(types::I64, entry_ref);
            let stamp_ptr = data_ptr(obj_module, builder, platform.stamp);
            let stamp = builder
                .ins()
                .load(types::I32, MemFlags::trusted(), stamp_ptr, 0); // stamp: u32
            let name = data_ptr(obj_module, builder, platform.name);
            builder.ins().call(init_ref, &[entry, stamp, name]);
        }
    }
    if let Some(check) = imports.check_layout {
        let check_ref = obj_module.declare_func_in_func(check, builder.func);
        for platform in &imports.platforms {
            let Some((linked, expected)) = platform.layout else {
                continue;
            };
            let linked = data_ptr(obj_module, builder, linked);
            let expected = data_ptr(obj_module, builder, expected);
            let name = data_ptr(obj_module, builder, platform.name);
            builder.ins().call(check_ref, &[linked, expected, name]);
        }
    }
    if let Some(register) = imports.register_release {
        let register_ref = obj_module.declare_func_in_func(register, builder.func);
        for release in imports.platforms.iter().flat_map(|p| &p.releases) {
            let key = data_ptr(obj_module, builder, release.key);
            let key_len = builder.ins().iconst(types::I64, release.key_len as i64);
            let release_ref = obj_module.declare_func_in_func(release.release, builder.func);
            let address = builder.ins().func_addr(types::I64, release_ref);
            builder.ins().call(register_ref, &[key, key_len, address]);
        }
    }
}

// ── Main return type ────────────────────────────────────────────────────

/// Validate that the entry module exports a `main` function with the required
/// batch-mode signature `(Fn [] (IO _))` (spec §10.6 / §12.6 / §2.1 / §8.11).
///
/// A batch `main` MUST return `IO _`: a non-IO `main` that drives the program's
/// effects is a category error against the §10.1.2 purity invariant — a pure
/// (`Int`/`Bool`/…) result could be memoized, reordered, or elided while the
/// host performs effects. The exit code is the *inner* `Int` of the resulting
/// `IO Int` (§10.6.1) — a bare-`Int` main would need special-casing. The REPL
/// is exempt (§10.6.2 — no `main` requirement), so this seam (reached only by
/// the two batch entry modes) is the correct enforcement point, NOT typecheck.
///
/// The entry module binds no `main` (an absent table counts): the unlocated
/// [`BatchError::MissingMain`] naming `entry_file`. Every refusal about a
/// bound `main` — its shape, or a binding that is not a single function — is
/// located at `main`'s written origin in the entry table, the written
/// top-level form that declared it (`design/int/io-integration.md` §1,
/// Location; §1.4). An unresolved return dispatch in `main`'s body keeps its
/// own site.
pub(crate) fn validate_main(
    entry_symbols: Option<&crate::code::SessionSymbolTable>,
    unresolved_dispatch: &[cranelisp_typecheck::UnresolvedDispatchSite],
    entry_file: &Path,
) -> Result<(), crate::session_v4::BatchError> {
    let Some((table, entry)) =
        entry_symbols.and_then(|table| table.get("main").map(|entry| (table, entry)))
    else {
        return Err(crate::session_v4::BatchError::MissingMain {
            entry_file: entry_file.to_path_buf(),
        });
    };
    let origin = table
        .written_origin(&cranelisp_types::Symbol::from("main"))
        .unwrap_or_else(|| {
            unreachable!("invariant: a published `main` has a recorded definition origin")
        });
    let at_origin = ErrorLocation::from_span_file(origin, Some(entry_file.to_path_buf()));

    match entry.callable() {
        Some(callable) => {
            // 0611 class-(b) leg (Principle 19): typecheck records the
            // unresolved-return-poly-dispatch signal but never rejects a
            // poly-returning `main` (legitimate as a library defn). int owns the
            // entry decision — a `main` whose evaluated body carries an
            // unresolved return dispatch (`(defn main [] (pure (zed)))`) is
            // ambiguous at THIS execution boundary. Filtered to main's own body
            // span so a sibling poly defn in the same module is not implicated.
            let body_span = match &callable.arm.life {
                Life::Concrete { ast, .. } => ast.as_ref().map(|variant| variant.body.span()),
                Life::Template {
                    body: TemplateBody::Ast(variant),
                    ..
                } => Some(variant.body.span()),
                _ => None,
            };
            if let Some(body_span) = body_span
                && let Some(site) = first_dispatch_within(unresolved_dispatch, body_span)
            {
                return Err(unresolved_dispatch_error(site).into());
            }
            classify_main_return_type(&callable.arm.scheme.ty, at_origin.clone())?;
            refuse_unfixed_main_type(&callable.arm.scheme, at_origin).map_err(Into::into)
        }
        _ => Err(CranelispError::CodegenError {
            message: "'main' in entry module is not a function definition".to_string(),
            location: at_origin,
        }
        .into()),
    }
}

/// A `main` whose type keeps a type variable has nothing at the batch call to
/// pin it, and no variable is defaulted: the spec §3.11 ambiguity. An accepted
/// `main` therefore always has published concrete code.
fn refuse_unfixed_main_type(
    scheme: &cranelisp_types::Scheme,
    location: ErrorLocation,
) -> Result<(), CranelispError> {
    if !scheme.ty.contains_var() {
        return Ok(());
    }
    Err(CranelispError::TypeError {
        message: format!(
            "ambiguous type: `main` has type `{}`, whose result type is not fixed — \
             nothing pins it when the program runs; add a `:Type` annotation to \
             fix it (spec §3.11)",
            crate::display::format_scheme_type(scheme)
        ),
        location,
    })
}

/// The ONE §3.11 ambiguity diagnostic shared by both class-(b) consumers — the
/// REPL `(expression)` eval path and [`validate_main`] (Principle 7 single source). An
/// unresolved return-type-polymorphic dispatch (`(zed)` with no argument,
/// annotation, or context to select an impl) reaching an execution boundary is
/// a §3.11 ambiguity, NOT a backend GOT-slot leak. The message deliberately
/// omits `GOT slot` / `(expression)` / `codegen error` / `has no \`main\`` — the
/// 0568 message-quality contract (spec §3.3.3 MUST (e)).
pub fn unresolved_dispatch_error(
    site: &cranelisp_typecheck::UnresolvedDispatchSite,
) -> CranelispError {
    CranelispError::TypeError {
        message: format!(
            "ambiguous type: the return-type-polymorphic call to `{}` selects no \
             impl — no argument, annotation, or context pins its return type; add \
             a `:Type` annotation to disambiguate (spec §3.11)",
            site.method
        ),
        location: ErrorLocation::from_span(site.span),
    }
}

/// The first unresolved-return-poly-dispatch site (if any) whose span lies
/// WITHIN `body` — i.e. an unresolved dispatch reaching this execution
/// boundary's evaluated body. Span containment filters the entry/eval body's
/// own sites from a batch cluster's other (legitimately polymorphic) defns.
pub fn first_dispatch_within(
    sites: &[cranelisp_typecheck::UnresolvedDispatchSite],
    body: Span,
) -> Option<&cranelisp_typecheck::UnresolvedDispatchSite> {
    sites
        .iter()
        .find(|s| s.span.start >= body.start && s.span.end <= body.end)
}

/// Refuse a batch program that references a **dev-session-only** host-promised
/// `RustPrimitive` (today: `discover-tests`), which is available only in the
/// REPL (`repl/spec/16-test-discovery.md` §16.6).
///
/// The one gate for the three batch driver seams — `trampoline` (`--run`),
/// `link_by_name` (`--link`) and `run_tests` (`--test`) — each of which calls
/// it before it runs or writes anything (`design/int/test-runner.md` §7.3). The
/// diagnostic takes no mode, so the three cannot differ. The REPL runs code
/// through none of these seams.
///
/// **Detection is structural, not a name match.** The dev-session-only set is
/// the single-source list `worker::DEV_SESSION_ONLY_EXTERNS` (the same names
/// `build_session_jit` promises). A `--link` reference is read off the
/// **function body ASTs** — the only signal that pins a REAL reference that
/// reaches the linked objects:
///
/// - A `discover-tests` reference resolves to a `ResolvedCall::BuiltinFn`, so it
///   never lands in the Decision-21 `callees` graph — detection reads the
///   reference itself.
/// - An *import* entry alone is NOT a reference: the prelude's
///   `(export [primitives [*]])` glob re-exports every primitive (incl.
///   `discover-tests`), and a module may import a name it never calls. Neither
///   drags the extern into the link. Only a body call site (an `Expr::Var`
///   naming the extern — by the bare imported name OR a `module/extern` FQ form)
///   compiles to a `Linkage::Import` against the unresolved symbol, so the body
///   walk is the precise signal. A bare name is matched against the single-source
///   list directly; an FQ name is confirmed by resolving its terminal entry to a
///   dev-session-only `PrimitiveExtern` (so a user `mod/discover-tests` UserFn is
///   not caught).
///
/// Every other host-promised primitive, such as `bind`, resolves in `--link`
/// and is never rejected here.
///
/// Each referencing function is located at its written origin in the table
/// being scanned (`design/int/io-integration.md` §1.4). Bodies restored from
/// the module cache are scanned too, and a restored table carries its
/// origins. A function with no origin falls back to its declaration span.
/// `locate` fixes the refusal's position in the text of the module it names.
pub(crate) fn refuse_dev_session_externs(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    locate: impl Fn(&ModuleFullPath, CranelispError) -> CranelispError,
) -> Result<(), CranelispError> {
    // Is FQ `fq` a dev-session-only `PrimitiveExtern` (the structural
    // confirmation: named in the single-source list AND its home entry really is
    // that kind)? Used for `module/extern` FQ body references.
    let resolves_to_dev_session_extern = |fq: &FQSymbol| -> bool {
        crate::worker::DEV_SESSION_ONLY_EXTERNS.contains(&fq.symbol.as_ref())
            && symbol_tables.get(&fq.module).is_some_and(|st| {
                st.get(fq.symbol.as_ref()).is_some_and(|entry| {
                    entry.callable().is_some_and(|callable| {
                        matches!(callable.origin, CallableOrigin::RustPrimitive)
                            && matches!(callable.arm.life, Life::HostPromised)
                    })
                })
            })
    };

    let mut named: Option<DevSessionReference> = None;
    for st_entry in symbol_tables.iter() {
        let module = st_entry.key();
        let table = st_entry.value();
        for (caller, entry) in table.all_symbols() {
            if let Some(callable) = entry.callable()
                && let Life::Concrete {
                    ast: Some(variant), ..
                } = &callable.arm.life
                && let Some(sym) = body_references_dev_session_extern(
                    &variant.body,
                    &resolves_to_dev_session_extern,
                )
            {
                let function = FQSymbol {
                    module: module.clone(),
                    symbol: caller.clone(),
                };
                let span = table
                    .written_origin(caller)
                    .or((variant.span != Span::SYNTHETIC).then_some(variant.span));
                let candidate = DevSessionReference {
                    function,
                    span,
                    sym,
                };
                if named.as_ref().is_none_or(|best| candidate.precedes(best)) {
                    named = Some(candidate);
                }
            }
        }
    }
    match named {
        None => Ok(()),
        Some(reference) => {
            let module = &reference.function.module;
            Err(locate(module, dev_session_extern_error(&reference)))
        }
    }
}

/// One function body's reference to a dev-session-only extern, with the
/// written form that defined the function when one is known.
struct DevSessionReference {
    function: FQSymbol,
    span: Option<Span>,
    sym: cranelisp_types::Symbol,
}

impl DevSessionReference {
    /// The refusal names one function whatever the table order: a located
    /// candidate before an unlocated one, then the first by module path, then
    /// the earliest origin in that module (`design/int/test-runner.md` §7.3).
    fn precedes(&self, other: &Self) -> bool {
        let key = |r: &Self| {
            (
                r.span.is_none(),
                r.function.module.clone(),
                r.span.map(|span| span.start),
                r.function.symbol.clone(),
            )
        };
        key(self) < key(other)
    }
}

/// The one §16.6 refusal: the primitive, one referencing function, the REPL
/// as where it is available and `--test` as the way to run the tests.
/// Located at the referencing function's written form in its module;
/// an unlocated function keeps the synthetic location (§7.3, Residual).
fn dev_session_extern_error(reference: &DevSessionReference) -> CranelispError {
    let DevSessionReference {
        function: FQSymbol { module, symbol },
        span,
        sym,
    } = reference;
    let location = match span {
        Some(span) => ErrorLocation::from_span(*span),
        None => ErrorLocation::from_span(Span::SYNTHETIC),
    };
    CranelispError::CodegenError {
        message: format!(
            "`{module}/{symbol}` references `{sym}`, which is available only in the \
             REPL. Remove the reference; to have the compiler discover and run the \
             program's tests, use `cranelisp --test`.",
        ),
        location,
    }
}

/// Walk a body `Expr`, returning the first `Var` whose name resolves to a
/// dev-session-only extern — either the bare-import name (e.g. `discover-tests`,
/// matched against the single-source list directly) or a `module/extern` FQ
/// reference (confirmed via `is_dev_session_extern`). Returns the referenced
/// symbol name for the diagnostic.
fn body_references_dev_session_extern(
    expr: &cranelisp_types::Expr,
    is_dev_session_extern: &impl Fn(&FQSymbol) -> bool,
) -> Option<cranelisp_types::Symbol> {
    use cranelisp_types::{Expr, Symbol};

    // A `Var` name is a hit if it is a bare dev-session-only name, or a
    // `module/extern` FQ form whose terminal entry is a dev-session extern.
    let var_is_hit = |name: &Symbol| -> Option<Symbol> {
        let n = name.as_ref();
        if crate::worker::DEV_SESSION_ONLY_EXTERNS.contains(&n) {
            return Some(name.clone());
        }
        if let Some(slash) = n.find('/') {
            let (m, s) = (&n[..slash], &n[slash + 1..]);
            if !m.is_empty() && !s.is_empty() {
                let fq = FQSymbol {
                    module: ModuleFullPath::from(m),
                    symbol: Symbol::from(s),
                };
                if is_dev_session_extern(&fq) {
                    return Some(Symbol::from(s));
                }
            }
        }
        None
    };

    match expr {
        Expr::Var { name, .. } => var_is_hit(name),
        Expr::IntLit { .. }
        | Expr::FloatLit { .. }
        | Expr::BoolLit { .. }
        | Expr::StringLit { .. } => None,
        Expr::Let { bindings, body, .. } | Expr::ParBind { bindings, body, .. } => bindings
            .iter()
            .find_map(|(_, e)| body_references_dev_session_extern(e, is_dev_session_extern))
            .or_else(|| body_references_dev_session_extern(body, is_dev_session_extern)),
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => body_references_dev_session_extern(cond, is_dev_session_extern)
            .or_else(|| body_references_dev_session_extern(then_branch, is_dev_session_extern))
            .or_else(|| body_references_dev_session_extern(else_branch, is_dev_session_extern)),
        Expr::Lambda { body, .. }
        | Expr::Annotate { expr: body, .. }
        | Expr::Trace { body, .. } => {
            body_references_dev_session_extern(body, is_dev_session_extern)
        }
        Expr::Apply { callee, args, .. } => {
            body_references_dev_session_extern(callee, is_dev_session_extern).or_else(|| {
                args.iter()
                    .find_map(|a| body_references_dev_session_extern(a, is_dev_session_extern))
            })
        }
        Expr::Match {
            scrutinee, arms, ..
        } => body_references_dev_session_extern(scrutinee, is_dev_session_extern).or_else(|| {
            arms.iter().find_map(|arm| {
                body_references_dev_session_extern(&arm.body, is_dev_session_extern)
            })
        }),
        Expr::VecLit { elements, .. } => elements
            .iter()
            .find_map(|e| body_references_dev_session_extern(e, is_dev_session_extern)),
        Expr::LaunchContinue {
            launched,
            continuation,
            ..
        } => body_references_dev_session_extern(launched, is_dev_session_extern)
            .or_else(|| body_references_dev_session_extern(continuation, is_dev_session_extern)),
        Expr::ConstrADT { fields, .. } => fields
            .iter()
            .find_map(|e| body_references_dev_session_extern(e, is_dev_session_extern)),
    }
}

/// Enforce that `main`'s type is `(Fn [] (IO _))`.
///
/// Only the `IO` ADT return satisfies the gate; a bare `Int`/`Bool`/… return is
/// rejected (no lenient "or Int" acceptance — spec §10.6 / §12.6, ruling
/// SPRINT.md 0317 fork). A non-zero-arity main is also rejected.
fn classify_main_return_type(ty: &Type, location: ErrorLocation) -> Result<(), CranelispError> {
    match ty {
        Type::Fn(params, ret) if params.is_empty() => match ret.as_ref() {
            Type::ADT(name, _) if name.name.as_ref() == "IO" => Ok(()),
            other => Err(CranelispError::CodegenError {
                message: format!(
                    "main must return `IO _` (required shape `(Fn [] (IO _))`), found: {}",
                    type_display_brief(other)
                ),
                location,
            }),
        },
        _ => Err(CranelispError::CodegenError {
            message: format!(
                "main must be a zero-argument function returning `IO _` \
                 (required shape `(Fn [] (IO _))`), found: {}",
                type_display_brief(ty)
            ),
            location,
        }),
    }
}

/// Brief type display for error messages.
fn type_display_brief(ty: &Type) -> String {
    match ty {
        Type::Int => "Int".to_string(),
        Type::Bool => "Bool".to_string(),
        Type::Float => "Float".to_string(),
        Type::String => "String".to_string(),
        Type::Var(_) => "<inferred>".to_string(),
        Type::TyConApp(_, _) => "<type-app>".to_string(),
        Type::ADT(name, args) => {
            if args.is_empty() {
                name.to_string()
            } else {
                format!(
                    "({} {})",
                    name,
                    args.iter()
                        .map(type_display_brief)
                        .collect::<Vec<_>>()
                        .join(" ")
                )
            }
        }
        Type::Fn(params, ret) => {
            let param_strs: Vec<String> = params.iter().map(type_display_brief).collect();
            format!(
                "(Fn [{}] {})",
                param_strs.join(" "),
                type_display_brief(ret)
            )
        }
    }
}

// ── `_main` entry-point alias (Decision 36 `--link` exception) ──────────

/// Generate a small alias `.o` defining `main` as `Linkage::Export`, body =
/// GOT-indirect tail-call into the entry module's `__cranelisp_got_{M}`
/// data symbol at the slot allocated for `main`.
///
/// This satisfies Decision 36's "`--link` entry point exception": every
/// user-defined function is declared bare-`Linkage::Local` by
/// `compile_to_module`, but the system linker requires `_main` (or the
/// configured entry stub's referenced name) as a globally-visible symbol.
/// Rather than punching a per-module-name special case back into
/// `compile_to_module`, the `--link` layer emits a separate alias `.o` that
/// tail-calls through the GOT — the same indirection mechanism every
/// cross-module call uses (Decision 23 + 31). The entry module's
/// `__cranelisp_got_{M}` data symbol is `Linkage::Export` per the
/// Bug B fix in `define_module_got_data` (Sprint 58 Wave 2 / Decision 23),
/// so the alias `.o` can resolve it at link time.
///
/// # Arguments
/// * `entry_got_symbol` — the entry module's GOT data symbol, as its table
///   answers it (`SymbolTable::got_data_symbol`).
/// * `main_got_slot` — the GOT slot index that the entry module's symbol
///   table allocated for `main`. Read off
///   `symbol_tables[entry_module].symbols["main"].got_slot.unwrap()`.
/// * `user_main_symbol` — the name this alias exports. macOS `"main"` (the
///   stub's import); Linux `"cranelisp_user_main"`, renamed to avoid colliding
///   with the C `main` the Linux stub itself exports (design §11.3). Read from
///   `host_entry_symbols()` at the call site.
///
/// # Returns
/// Raw bytes of a relocatable ELF/Mach-O `.o` file containing one Export symbol
/// (`user_main_symbol`) whose body loads
/// `entry_got_symbol[main_got_slot]` and tail-calls the resulting
/// function pointer.
pub fn generate_main_alias_object(
    entry_got_symbol: &cranelisp_types::LinkerSymbol,
    main_got_slot: usize,
    user_main_symbol: &str,
) -> Result<Vec<u8>, CranelispError> {
    use cranelift::prelude::*;
    use cranelisp_backend::cranelift_module::{Linkage, Module, default_libcall_names};
    use cranelisp_backend::cranelift_object::{ObjectBuilder, ObjectModule};

    let isa = cranelisp_backend::build_isa(true)?;
    let obj_builder = ObjectBuilder::new(isa, "cranelisp_main_alias", default_libcall_names())
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to create ObjectBuilder for main alias: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;
    let mut obj_module = ObjectModule::new(obj_builder);

    // Declare the per-entry-module GOT data symbol as Linkage::Import.
    // The entry module's `.o` defines this symbol as Export (per Bug B fix
    // in `define_module_got_data` — Sprint 58 Wave 2 / Decision 23).
    let got_data_id = obj_module
        .declare_data(entry_got_symbol.as_ref(), Linkage::Import, false, false)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to declare {entry_got_symbol} as Import: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;

    // Declare the user-main alias as Linkage::Export. The startup stub's
    // import of the user-main symbol resolves against this. macOS: `main`;
    // Linux: `cranelisp_user_main` (the C `main` is the stub itself).
    let mut main_sig = obj_module.make_signature();
    main_sig.returns.push(AbiParam::new(types::I64));
    let main_func_id = obj_module
        .declare_function(user_main_symbol, Linkage::Export, &main_sig)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to declare {user_main_symbol} alias as Export: {e}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;

    let mut func = cranelift::codegen::ir::Function::with_name_signature(
        cranelift::codegen::ir::UserFuncName::user(0, main_func_id.as_u32()),
        main_sig,
    );

    let mut func_ctx = FunctionBuilderContext::new();
    {
        let mut builder = FunctionBuilder::new(&mut func, &mut func_ctx);
        let entry_block = builder.create_block();
        builder.append_block_params_for_function_params(entry_block);
        builder.switch_to_block(entry_block);
        builder.seal_block(entry_block);

        // Load the GOT base address.
        let got_global = obj_module.declare_data_in_func(got_data_id, builder.func);
        let got_base = builder.ins().symbol_value(types::I64, got_global);

        // Load the function pointer at slot `main_got_slot * 8`.
        let slot_offset: i32 =
            (main_got_slot * 8)
                .try_into()
                .map_err(|_| CranelispError::CodegenError {
                    message: format!("main GOT slot offset overflows i32 for slot {main_got_slot}"),
                    location: ErrorLocation::from_span(Span::SYNTHETIC),
                })?;
        let fn_ptr = builder.ins().load(
            types::I64,
            cranelift::codegen::ir::MemFlags::trusted(),
            got_base,
            slot_offset,
        );

        // Tail-call via `call_indirect`. The signature: `() -> i64`.
        let mut ind_sig = obj_module.make_signature();
        ind_sig.returns.push(AbiParam::new(types::I64));
        let sig_ref = builder.import_signature(ind_sig);
        let call = builder.ins().call_indirect(sig_ref, fn_ptr, &[]);
        let result = builder.inst_results(call)[0];
        builder.ins().return_(&[result]);
        builder.finalize();
    }

    let mut ctx = cranelift::codegen::Context::for_function(func);
    obj_module
        .define_function(main_func_id, &mut ctx)
        .map_err(|e| CranelispError::CodegenError {
            message: format!("failed to define {user_main_symbol} alias: {e:?}"),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })?;

    let product = obj_module.finish();
    product.emit().map_err(|e| CranelispError::CodegenError {
        message: format!("failed to emit main alias object: {e}"),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    })
}

/// Look up the `main` GOT slot for the given entry module's symbol table.
///
/// Returns the slot index pinned at typecheck time. Reached only after the
/// `main` gate accepted a bound, callable `main`; errors if typecheck pinned
/// it no slot.
pub(crate) fn entry_main_got_slot(
    entry_table: &crate::code::SessionSymbolTable,
) -> Result<usize, CranelispError> {
    let entry = entry_table
        .get("main")
        .unwrap_or_else(|| unreachable!("invariant: the `main` gate accepted a bound `main`"));
    if entry.callable().is_none() {
        unreachable!("invariant: the `main` gate accepted a callable `main`");
    }
    // The callable slot rides on the `DefKind` variant (S83 reshape, FIXME
    // 0356/0357) — read it through the `callable_got_slot()` chokepoint.
    entry
        .callable_got_slot()
        .ok_or_else(|| CranelispError::CodegenError {
            message: "entry module's 'main' has no GOT slot — typecheck did \
                      not pin a slot index"
                .to_string(),
            location: ErrorLocation::from_span(Span::SYNTHETIC),
        })
}

// ── Link executable ─────────────────────────────────────────────────────

/// The startup-stub export symbol and the user-main alias symbol for the host
/// (design §11.3). Re-exported from the `link` module so `session_v4.rs` keeps
/// its `crate::exe::host_entry_symbols()` call site.
pub(crate) use crate::link::host_entry_symbols;

/// Link module `.o` files and startup `.o` with the runtime bundle and platform
/// rlibs into a native executable.
///
/// Composes a platform-neutral [`crate::link::LinkRequest`] from its params and
/// hands it to the host's [`crate::link::Linker`] (S80 Wave 2E). No platform
/// link token (`-force_load`, `--whole-archive`, `-arch`, …) appears here — they
/// are rendered solely inside the chosen driver impl, which also produces the
/// `; Linking: …` diagnostic from the same arg-building path (the D4 fix). Uses
/// absolute paths throughout (design divergence from sketch §2).
pub fn link_executable(
    output_path: &Path,
    module_o_paths: &[PathBuf],
    startup_o_path: &Path,
    bundle_lib_path: &Path,
    platform_rlib_paths: &[PathBuf],
) -> Result<(), CranelispError> {
    // Extract bundle directory and library name (the `lib`-stripped stem).
    let bundle_dir = bundle_lib_path
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();
    let bundle_stem = bundle_lib_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("cranelisp_exe_bundle");
    let lib_name = bundle_stem.strip_prefix("lib").unwrap_or(bundle_stem);

    // `entry_symbol` is the host's stub-entry symbol — the same name the stub
    // actually exported (`host_entry_symbols().0`), so the linker references it.
    let (stub_entry_symbol, _user_main_symbol) = crate::link::host_entry_symbols()?;

    let req = crate::link::LinkRequest {
        startup_obj: startup_o_path.to_path_buf(),
        module_objs: module_o_paths.to_vec(),
        bundle_lib: crate::link::BundleLib {
            dir: bundle_dir,
            name: lib_name.to_string(),
        },
        force_include: platform_rlib_paths
            .iter()
            .map(|rlib| crate::link::ForceIncludeArchive { rlib: rlib.clone() })
            .collect(),
        entry_symbol: stub_entry_symbol.to_string(),
        dead_strip: true,
        output: output_path.to_path_buf(),
    };

    let linker = crate::link::for_host()?;
    // The diagnostic is rendered by the SAME driver that executes the link,
    // from its own `build_args` — so the printed command cannot drift from the
    // real one (the D4 fix). On Linux it shows GNU tokens; on macOS Apple tokens.
    eprintln!("{}", linker.describe(&req));
    linker.link(&req)
}

// ── Platform rlib locator ───────────────────────────────────────────────

/// Find the static `.rlib` for each linked platform (platform-interface.md §1).
///
/// A `--link` of a platform-using program statically links the platform's rlib
/// (`-force_load`ed by [`link_executable`]) so the platform's `#[export_name]`
/// GOT + manifest + layout-hash symbols (`__cranelisp_got_platform_<name>`,
/// `cranelisp_platform_manifest`, `__cranelisp_layout_hash_<name>`) resolve as
/// ordinary linker symbols in the produced binary — no `dlopen` exists in a
/// linked program (§1, §7.3).
///
/// The cdylib the live session `dlopen`ed and the rlib `--link` needs are sibling
/// artifacts the platform crate builds together (`crate-type = ["cdylib",
/// "rlib"]`); only the rlib carries the archive members `-force_load` needs. We
/// re-resolve the rlib by platform name against the same search roots
/// [`crate::platform::resolve_platform_path`] uses for the dylib, swapping the
/// extension to `rlib` and the Cargo `libcranelisp_<name>` naming (rlibs are
/// always lib-prefixed).
///
/// A platform whose rlib cannot be located is an error: the program declared
/// `(platform "<name>")`, so the standalone binary cannot run without it.
pub fn find_platform_rlibs(
    platform_names: &[String],
    project_root: &Path,
    lib_dirs: &[PathBuf],
    platform_dirs: &[PathBuf],
) -> Result<Vec<PathBuf>, CranelispError> {
    let mut rlibs = Vec::with_capacity(platform_names.len());
    for name in platform_names {
        let rlib = resolve_platform_rlib(name, project_root, lib_dirs, platform_dirs).ok_or_else(
            || CranelispError::CodegenError {
                message: format!(
                    "platform '{name}' was loaded at compile time but its static \
                     rlib (lib{}.rlib) could not be found for --link; build the \
                     platform crate (it must produce both a cdylib and an rlib) \
                     or place the rlib on the platform search path",
                    format!("cranelisp_{}", name.replace('-', "_")),
                ),
                location: ErrorLocation::from_span(Span::SYNTHETIC),
            },
        )?;
        rlibs.push(rlib);
    }
    Ok(rlibs)
}

/// Resolve a single platform's static `.rlib` against the dylib search roots.
///
/// Mirrors [`crate::platform::resolve_platform_path`] (project tree → lib dirs →
/// platform dirs) but for the `lib{crate_name}.rlib` artifact. The bare
/// `{name}.rlib` form is also tried for an explicitly-placed rlib.
fn resolve_platform_rlib(
    name: &str,
    project_root: &Path,
    lib_dirs: &[PathBuf],
    platform_dirs: &[PathBuf],
) -> Option<PathBuf> {
    let crate_name = format!("cranelisp_{}", name.replace('-', "_"));

    let check_dir = |dir: &Path| -> Option<PathBuf> {
        let cargo_candidate = dir.join(format!("lib{crate_name}.rlib"));
        if cargo_candidate.is_file() {
            return Some(cargo_candidate);
        }
        let plain = dir.join(format!("{name}.rlib"));
        if plain.is_file() {
            return Some(plain);
        }
        None
    };

    // Tier 1: {project_root}/platforms/
    if let Some(path) = check_dir(&project_root.join("platforms")) {
        return Some(path);
    }
    // Tier 2: {lib_dir}/platforms/
    for lib_dir in lib_dirs {
        if let Some(path) = check_dir(&lib_dir.join("platforms")) {
            return Some(path);
        }
    }
    // Tier 3: extra platform dirs (includes target/debug, target/release).
    for dir in platform_dirs {
        if let Some(path) = check_dir(dir) {
            return Some(path);
        }
    }
    None
}

// ── Bundle library locator ──────────────────────────────────────────────

/// Find the `libcranelisp_exe_bundle.a` static library.
///
/// Search order:
/// 1. `CRANELISP_BUNDLE_PATH` environment variable
/// 2. Same directory as the `cranelisp` binary
/// 3. Sibling directories under `target/` (debug/release)
pub fn find_bundle_lib() -> Result<PathBuf, CranelispError> {
    // Try env var first
    if let Ok(path) = std::env::var("CRANELISP_BUNDLE_PATH") {
        let p = PathBuf::from(path);
        if p.exists() {
            return Ok(p);
        }
    }

    // Try relative to the current executable
    if let Ok(exe_path) = std::env::current_exe()
        && let Some(exe_dir) = exe_path.parent()
    {
        let candidate = exe_dir.join("libcranelisp_exe_bundle.a");
        if candidate.exists() {
            return Ok(candidate);
        }

        // Try sibling directories under target/
        if let Some(target_dir) = exe_dir.parent() {
            for profile in &["debug", "release"] {
                let candidate = target_dir.join(profile).join("libcranelisp_exe_bundle.a");
                if candidate.exists() {
                    return Ok(candidate);
                }
            }
        }
    }

    Err(CranelispError::CodegenError {
        message: "could not find libcranelisp_exe_bundle.a — \
                  build it with `cargo build -p cranelisp-exe-bundle` or \
                  set CRANELISP_BUNDLE_PATH"
            .to_string(),
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    })
}

// ── Platform release objects ────────────────────────────────────────

/// Compile `platform`'s release unit into an object for the stub's ISA and
/// write it beside the startup object, returning each owning key with its
/// release symbol and the object's path (`design/int/io-integration.md`
/// §2.8). An empty unit writes no object. A refusal from the release entry
/// is a link error located at `span`, the platform's form.
pub fn write_release_object(
    platform: &str,
    tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    span: Span,
    cache_dir: &Path,
) -> Result<(Vec<LinkedRelease>, Option<PathBuf>), CranelispError> {
    use cranelisp_backend::cranelift_module::default_libcall_names;
    use cranelisp_backend::cranelift_object::{ObjectBuilder, ObjectModule};

    let codegen_error = |message: String| CranelispError::CodegenError {
        message,
        location: ErrorLocation::from_span(Span::SYNTHETIC),
    };
    let isa = cranelisp_backend::build_isa(true)?;
    let builder = ObjectBuilder::new(
        isa,
        format!("cranelisp_releases_{platform}"),
        default_libcall_names(),
    )
    .map_err(|e| codegen_error(format!("failed to create ObjectBuilder: {e}")))?;
    let mut module = ObjectModule::new(builder);
    let releases = cranelisp_backend::compile_platform_releases(
        &crate::platform::platform_module_path(platform),
        tables,
        &mut module,
    )
    .map_err(|error| CranelispError::CodegenError {
        message: error.to_string(),
        location: ErrorLocation::from_span(span),
    })?;
    if releases.is_empty() {
        return Ok((Vec::new(), None));
    }
    let bytes = module
        .finish()
        .emit()
        .map_err(|e| codegen_error(format!("failed to emit platform release object: {e}")))?;
    let path = cache_dir.join(format!("__releases_{platform}.o"));
    std::fs::write(&path, &bytes).map_err(|e| CranelispError::ModuleError {
        message: format!("failed to write platform release object: {e}"),
        location: ErrorLocation::from_span_file(Span::SYNTHETIC, Some(path.clone())),
    })?;
    let releases = releases
        .into_iter()
        .map(|(key, artifact)| LinkedRelease {
            key,
            symbol: artifact.symbol,
        })
        .collect();
    Ok((releases, Some(path)))
}

// ── Tests ───────────────────────────────────────────────────────────────

/// The GOT data symbols the object `bytes` imports, and those it defines,
/// each without Mach-O's added underscore.
#[cfg(test)]
pub(crate) fn got_symbols(bytes: &[u8]) -> (Vec<String>, Vec<String>) {
    use cranelisp_backend::cranelift_object::object::{self, Object, ObjectSymbol};
    let object = object::File::parse(bytes).expect("the emitted object parses");
    let macho = object.format() == object::BinaryFormat::MachO;
    let (imported, defined): (Vec<_>, Vec<_>) = object
        .symbols()
        .filter(|symbol| symbol.name().unwrap_or("").contains("cranelisp_got"))
        .partition(|symbol| symbol.is_undefined());
    let name = |symbol: object::Symbol<'_, '_>| {
        let name = symbol.name().unwrap_or("");
        name[usize::from(macho)..].to_string()
    };
    (
        imported.into_iter().map(name).collect(),
        defined.into_iter().map(name).collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelisp_types::{DefnVariant, Realization, Scheme, Symbol, TypeName, Visibility};
    use std::collections::HashMap;

    fn install_user_fn(
        table: &mut crate::code::SessionSymbolTable,
        name: &str,
        ty: Type,
        body: Expr,
    ) {
        install_user_fn_declared_at(table, name, ty, body, Span::SYNTHETIC);
    }

    /// A user function whose declaration (its `DefnVariant`) spans `declared`.
    fn install_user_fn_declared_at(
        table: &mut crate::code::SessionSymbolTable,
        name: &str,
        ty: Type,
        body: Expr,
        declared: Span,
    ) {
        let param_count = match &ty {
            Type::Fn(params, _) => params.len(),
            _ => 0,
        };
        let params: Vec<_> = (0..param_count)
            .map(|index| (Symbol::from(format!("p{index}")), None))
            .collect();
        let variant = DefnVariant {
            params: params.clone(),
            body,
            span: declared,
        };
        let mono_body = cranelisp_types::test_support::lenient_from_expr(
            &variant.body,
            &Default::default(),
            &Default::default(),
            &Default::default(),
        );
        let view = cranelisp_types::MonoDefnVariant {
            name: Symbol::from(name),
            params: params.iter().map(|(name, _)| name.clone()).collect(),
            body: mono_body,
            span: Span::SYNTHETIC,
            mode_summary: None,
        };
        table
            .install_concrete(
                Symbol::from(name),
                Scheme {
                    type_vars: vec![],
                    constraints: HashMap::new(),
                    ty,
                },
                params.into_iter().map(|(name, _)| name).collect(),
                None,
                0,
                CallableOrigin::Plain,
                Realization::Body { view, code: None },
                Some(variant),
                Vec::new(),
                Visibility::Public,
            )
            .expect("user-function fixture installs");
    }

    /// A `main` whose scheme quantifies `type_var`: a template, which has no
    /// compiled code until a use pins it.
    fn install_template_main(
        table: &mut crate::code::SessionSymbolTable,
        ty: Type,
        type_var: cranelisp_types::TypeId,
    ) {
        let variant = DefnVariant {
            params: vec![],
            body: Expr::IntLit {
                value: 0,
                span: Span::SYNTHETIC,
                inferred_type: None,
            },
            span: Span::SYNTHETIC,
        };
        table
            .install_template(
                Symbol::from("main"),
                Scheme {
                    type_vars: vec![type_var],
                    constraints: HashMap::new(),
                    ty,
                },
                Vec::new(),
                None,
                0,
                CallableOrigin::Plain,
                TemplateBody::Ast(variant),
                cranelisp_types::TemplateKind::Parametric,
                Vec::new(),
                Visibility::Public,
            )
            .expect("template fixture installs");
    }

    fn install_main(table: &mut crate::code::SessionSymbolTable, ty: Type) {
        install_user_fn(
            table,
            "main",
            ty,
            Expr::IntLit {
                value: 0,
                span: Span::SYNTHETIC,
                inferred_type: None,
            },
        );
    }

    // -----------------------------------------------------------------------
    // §6 row 6 — startup CLIF (`design/int/result-owner.md` §3.3)
    // -----------------------------------------------------------------------

    fn startup_bytes_for(
        result_exit: &crate::result_owner::StartupResultExit,
    ) -> Result<Vec<u8>, CranelispError> {
        generate_startup_object(&[], true, "main", "start", result_exit, &[1])
    }

    fn scalar_exit() -> crate::result_owner::StartupResultExit {
        crate::result_owner::StartupResultExit {
            result_is_exit_code: true,
            release_symbol: None,
        }
    }

    // spec: design/int/result-owner.md §3.3 step 2 — a scalar/value-layout
    // inner result omits the release call ENTIRELY: the emitted stub is
    // byte-identical to one generated with no release symbol at all, and the
    // object names no drop-glue symbol.
    #[test]
    fn scalar_result_startup_stub_omits_the_release_call_entirely() {
        let a = startup_bytes_for(&scalar_exit()).expect("emit scalar stub");
        let b = startup_bytes_for(&scalar_exit()).expect("emit scalar stub again");
        assert_eq!(a, b, "emission is deterministic");
        let text = String::from_utf8_lossy(&a).into_owned();
        assert!(
            !text.contains("__cranelisp_drop_"),
            "a scalar result must import no drop glue"
        );
    }

    // spec: repl/spec/00-cli-invocation.md §0.8 — the stub bakes the capture it
    // is given, unparsed, and imports the install entry.
    #[test]
    fn startup_stub_bakes_the_switch_capture_verbatim() {
        let capture = b"\x01S123-OPAQUE-CAPTURE-BYTES";
        let bytes = generate_startup_object(&[], true, "main", "start", &scalar_exit(), capture)
            .expect("emit stub");
        assert!(
            bytes.windows(capture.len()).any(|w| w == capture),
            "the capture is embedded byte for byte"
        );
        let text = String::from_utf8_lossy(&bytes).into_owned();
        assert!(
            text.contains(INSTALL_SWITCHES_SYMBOL),
            "the install entry is imported"
        );
        let other = generate_startup_object(&[], true, "main", "start", &scalar_exit(), &[1])
            .expect("emit stub");
        assert!(
            !other.windows(capture.len()).any(|w| w == capture),
            "control: another capture is not present"
        );
    }

    // spec: design/int/environment.md §3.1 — the stub's first call is the
    // switch install, before `cranelisp_init_primitives`, with the baked length.
    #[test]
    fn startup_stub_installs_switches_before_anything_else() {
        use cranelift::codegen::ir::{ExternalName, InstructionData};
        use cranelisp_backend::cranelift_module::default_libcall_names;
        use cranelisp_backend::cranelift_object::{ObjectBuilder, ObjectModule};

        let isa = cranelisp_backend::build_isa(true).unwrap();
        let builder = ObjectBuilder::new(isa, "t", default_libcall_names()).unwrap();
        let mut module = ObjectModule::new(builder);
        let capture = [1u8, 2, 3, 4, 5];
        let rt = declare_runtime_imports(&mut module, "main", None, &capture).unwrap();
        let start = declare_start_export(&mut module, "start").unwrap();
        let platforms = declare_platform_imports(&mut module, &[]).unwrap();
        let func =
            build_startup_func(&mut module, &rt, &platforms, start, true, &scalar_exit()).unwrap();

        let callees: Vec<u32> = func
            .layout
            .blocks()
            .flat_map(|b| func.layout.block_insts(b))
            .filter_map(|inst| match func.dfg.insts[inst] {
                InstructionData::Call { func_ref, .. } => match func.dfg.ext_funcs[func_ref].name {
                    ExternalName::User(r) => Some(func.params.user_named_funcs()[r].index),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        assert_eq!(
            callees.first().copied(),
            Some(rt.install_switches.as_u32()),
            "the install is the first call: {callees:?}"
        );
        assert_eq!(
            callees.get(1).copied(),
            Some(rt.init_primitives.as_u32()),
            "primitives initialise second: {callees:?}"
        );
        assert_eq!(rt.switches_len, capture.len());
        assert!(
            func.display().to_string().contains("iconst.i64 5"),
            "the baked length is passed"
        );
    }

    // spec: design/int/io-integration.md §1.2 — a fault ends the process inside
    // the runtime, so the stub has no error block: it imports the program driver
    // and no runtime-error drain (S123 packet rows P4, P5).
    #[test]
    fn startup_stub_imports_no_runtime_error_drain() {
        let bytes = startup_bytes_for(&scalar_exit()).expect("emit scalar stub");
        let text = String::from_utf8_lossy(&bytes).into_owned();
        assert!(
            text.contains("cranelisp_run_program"),
            "control: the driver is imported"
        );
        assert!(
            !text.contains("cranelisp_check_runtime_error"),
            "the stub must not import the retired drain"
        );
    }

    // spec: design/int/result-owner.md §3.3 step 3 — an owning inner result
    // makes the stub import the canonical MODULE-QUALIFIED glue symbol, and
    // the object differs from the scalar stub (the call is really emitted).
    #[test]
    fn owning_result_startup_stub_imports_the_module_qualified_glue_symbol() {
        let user = ModuleFullPath::from("user");
        let other = ModuleFullPath::from("lib.util");
        let nested = cranelisp_types::ConcreteType::ADT(
            cranelisp_types::FQTypeName::new(user.clone(), TypeName::from("Branch")),
            vec![cranelisp_types::ConcreteType::ADT(
                cranelisp_types::FQTypeName::new(
                    ModuleFullPath::from("primitives"),
                    TypeName::from("Vec"),
                ),
                vec![cranelisp_types::ConcreteType::String],
            )],
        );
        let symbol = cranelisp_types::drop_glue_symbol_name(&user, &nested);
        let other_symbol = cranelisp_types::drop_glue_symbol_name(&other, &nested);
        assert_ne!(
            symbol, other_symbol,
            "the same concrete type in two modules must not collide"
        );
        let owning = crate::result_owner::StartupResultExit {
            result_is_exit_code: false,
            release_symbol: Some(symbol.clone()),
        };
        let bytes = startup_bytes_for(&owning).expect("emit owning stub");
        let text = String::from_utf8_lossy(&bytes).into_owned();
        assert!(
            text.contains(symbol.as_ref()),
            "the stub must import the canonical glue symbol"
        );
        assert!(
            !text.contains(other_symbol.as_ref()),
            "and no other module's spelling"
        );
        assert_ne!(
            bytes,
            startup_bytes_for(&scalar_exit()).expect("scalar"),
            "the release call must actually change the emitted stub"
        );
    }

    // spec: design/int/result-owner.md §3.3 — an `Int` inner result that OWNS
    // (an owning wrapper) still narrows the word to the exit code, while a
    // non-`Int` owning result exits 0. The two dispositions are independent
    // axes, so all four combinations must emit.
    #[test]
    fn exit_conversion_and_release_are_independent_axes() {
        let user = ModuleFullPath::from("user");
        let symbol =
            cranelisp_types::drop_glue_symbol_name(&user, &cranelisp_types::ConcreteType::String);
        let mut seen = Vec::new();
        for result_is_exit_code in [true, false] {
            for release_symbol in [None, Some(symbol.clone())] {
                let bytes = startup_bytes_for(&crate::result_owner::StartupResultExit {
                    result_is_exit_code,
                    release_symbol,
                })
                .expect("every combination must emit");
                seen.push(bytes);
            }
        }
        for (i, a) in seen.iter().enumerate() {
            for b in seen.iter().skip(i + 1) {
                assert_ne!(a, b, "the four dispositions must emit four distinct stubs");
            }
        }
    }

    // spec: spec/10-io.md §10.6 / spec/12-runtime.md §12.6 — a bare-`Int` batch
    // main `(Fn [] Int)` is REJECTED (no lenient "or Int" acceptance; SPRINT.md
    // 0317-fork ruling: `main : (Fn [] (IO _))` stands enforceable).
    #[test]
    fn validate_main_bare_int_return_is_rejected() {
        let mut st = crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("user"));
        install_main(&mut st, Type::Fn(vec![], Box::new(Type::Int)));
        let err = gate(&st).unwrap_err();
        match err {
            CranelispError::CodegenError { message, .. } => {
                assert!(
                    message.contains("IO"),
                    "names the IO requirement: {message}"
                );
                assert!(
                    message.contains("(Fn [] (IO _))"),
                    "names the required shape: {message}"
                );
            }
            _ => panic!("expected CodegenError"),
        }
    }

    // spec: spec/10-io.md §10.6 / spec/12-runtime.md §12.6 — a bare-`Bool` batch
    // main `(Fn [] Bool)` is REJECTED with the same `(Fn [] (IO _))` diagnostic.
    #[test]
    fn validate_main_bare_bool_return_is_rejected() {
        let mut st = crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("user"));
        install_main(&mut st, Type::Fn(vec![], Box::new(Type::Bool)));
        let err = gate(&st).unwrap_err();
        match err {
            CranelispError::CodegenError { message, .. } => {
                assert!(
                    message.contains("IO"),
                    "names the IO requirement: {message}"
                );
                assert!(
                    message.contains("(Fn [] (IO _))"),
                    "names the required shape: {message}"
                );
            }
            _ => panic!("expected CodegenError"),
        }
    }

    // spec: design/backend/executable-generation.md §7 — main :: () -> IO _ accepted
    #[test]
    fn validate_main_returns_io() {
        let mut st = crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("user"));
        install_main(
            &mut st,
            Type::Fn(
                vec![],
                Box::new(Type::ADT(
                    cranelisp_types::FQTypeName::new(
                        ModuleFullPath::from("primitives"),
                        TypeName::from("IO"),
                    ),
                    vec![Type::Int],
                )),
            ),
        );
        // An `(Fn [] (IO Int))` main is the canonical batch shape — accepted.
        assert!(gate(&st).is_ok());
    }

    fn nullary_io_option(inner: Type) -> Type {
        let fq = |name: &str| {
            cranelisp_types::FQTypeName::new(
                ModuleFullPath::from("primitives"),
                TypeName::from(name),
            )
        };
        Type::Fn(
            vec![],
            Box::new(Type::ADT(
                fq("IO"),
                vec![Type::ADT(fq("Option"), vec![inner])],
            )),
        )
    }

    // spec: spec/03-types.md §3.11; spec/10-io.md §10.6.1;
    // design/int/io-integration.md §1 — a `main` whose result type keeps a
    // type variable is the ambiguity type error at its definition origin; the
    // same shape with the variable fixed is accepted.
    #[test]
    fn validate_main_refuses_a_result_polymorphic_main() {
        let mut st = crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("user"));
        install_template_main(&mut st, nullary_io_option(Type::Var(0)), 0);
        match gate(&st).unwrap_err() {
            CranelispError::TypeError { message, location } => {
                assert!(
                    message.contains("ambiguous type")
                        && message.contains("`main`")
                        && message.contains("(Fn [] (primitives/IO (primitives/Option a)))")
                        && message.contains(":Type")
                        && message.contains("§3.11"),
                    "{message}"
                );
                assert_eq!(location.span, MAIN_ORIGIN);
            }
            other => panic!("expected a located TypeError, got {other:?}"),
        }

        let mut st = crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("user"));
        install_main(&mut st, nullary_io_option(Type::Int));
        assert!(gate(&st).is_ok());
    }

    /// The definition origin the gate fixtures record for `main`.
    const MAIN_ORIGIN: Span = Span { start: 2, end: 37 };

    /// The `main` gate over `st`, with `main`'s written origin recorded in
    /// the entry table, where a missing `main` is not expected.
    #[allow(clippy::result_large_err)] // CranelispError is the crate-wide error carrier
    fn gate(st: &crate::code::SessionSymbolTable) -> Result<(), CranelispError> {
        let mut st = st.clone();
        st.record_written_origin(Symbol::from("main"), MAIN_ORIGIN);
        match validate_main(Some(&st), &[], Path::new("p.cl")) {
            Ok(()) => Ok(()),
            Err(crate::session_v4::BatchError::Compiler(error)) => Err(error),
            Err(other) => panic!("expected a compiler refusal, got {other:?}"),
        }
    }

    // spec: spec/10-io.md §10.6; repl/spec/05-error-presentation.md §5.5 —
    // an entry that binds no `main`, or has no table, is the one unlocated
    // refusal: it names the entry file and carries no form span.
    #[test]
    fn validate_main_missing_is_the_unlocated_refusal() {
        let st = crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("user"));
        for table in [Some(&st), None] {
            match validate_main(table, &[], Path::new("p.cl")) {
                Err(crate::session_v4::BatchError::MissingMain { entry_file }) => {
                    assert_eq!(entry_file, Path::new("p.cl"));
                }
                other => panic!("expected MissingMain, got {other:?}"),
            }
        }
    }

    // spec: spec/10-io.md §10.6; repl/spec/05-error-presentation.md §5.5 —
    // every refusal about a bound `main` (its shape, or a binding that is not
    // a function) is located at its recorded definition origin in the entry
    // file, never at a synthetic span.
    #[test]
    fn validate_main_refusals_are_located_at_the_definition_origin() {
        let mut shaped =
            crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("user"));
        install_main(&mut shaped, Type::Fn(vec![Type::Int], Box::new(Type::Int)));
        let mut overloaded =
            crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("user"));
        overloaded
            .install_overloaded(
                Symbol::from("main"),
                None,
                0,
                vec![cranelisp_types::CallableArmDraft::template(
                    Scheme {
                        type_vars: vec![0],
                        constraints: Default::default(),
                        ty: Type::Fn(vec![Type::Var(0)], Box::new(Type::Int)),
                    },
                    Vec::new(),
                    TemplateBody::Ast(DefnVariant {
                        params: vec![(Symbol::from("x"), None)],
                        body: Expr::IntLit {
                            value: 0,
                            span: Span::SYNTHETIC,
                            inferred_type: None,
                        },
                        span: Span::SYNTHETIC,
                    }),
                    cranelisp_types::TemplateKind::Parametric,
                    Vec::new(),
                )],
                Visibility::Public,
            )
            .unwrap();
        for (label, table) in [("shape", &shaped), ("not a function", &overloaded)] {
            let refusal = gate(table).expect_err(label);
            assert_eq!(refusal.span(), MAIN_ORIGIN, "{label}: {refusal}");
            assert_eq!(
                refusal.location().file(),
                Some(Path::new("p.cl")),
                "{label}"
            );
        }
    }

    // spec: design/backend/executable-generation.md §7 — main :: () -> String is error
    #[test]
    fn validate_main_wrong_return_type() {
        let mut st = crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("user"));
        install_main(&mut st, Type::Fn(vec![], Box::new(Type::String)));
        let err = gate(&st).unwrap_err();
        match err {
            CranelispError::CodegenError { message, .. } => {
                assert!(
                    message.contains("IO"),
                    "names the IO requirement: {message}"
                );
            }
            _ => panic!("expected CodegenError"),
        }
    }

    // spec: design/backend/executable-generation.md §7 — main with params is error
    #[test]
    fn validate_main_with_params() {
        let mut st = crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("user"));
        install_main(&mut st, Type::Fn(vec![Type::Int], Box::new(Type::Int)));
        let err = gate(&st).unwrap_err();
        match err {
            CranelispError::CodegenError { message, .. } => {
                assert!(message.contains("zero-argument"));
            }
            _ => panic!("expected CodegenError"),
        }
    }

    // spec: design/backend/executable-generation.md §6 — bundle lib not found produces clear error
    #[test]
    fn find_bundle_lib_not_found() {
        unsafe { std::env::remove_var("CRANELISP_BUNDLE_PATH") };
        // May or may not find the lib depending on build state.
        if let Err(e) = find_bundle_lib() {
            match e {
                CranelispError::CodegenError { message, .. } => {
                    assert!(message.contains("libcranelisp_exe_bundle.a"));
                    assert!(message.contains("cargo build -p cranelisp-exe-bundle"));
                }
                _ => panic!("expected CodegenError"),
            }
        }
    }

    // spec: design/backend/executable-generation.md §6 — bundle lib found via env var
    #[test]
    fn find_bundle_lib_via_env() {
        let dir = tempfile::tempdir().unwrap();
        let bundle_path = dir.path().join("libcranelisp_exe_bundle.a");
        std::fs::write(&bundle_path, b"fake bundle").unwrap();
        unsafe { std::env::set_var("CRANELISP_BUNDLE_PATH", &bundle_path) };
        let result = find_bundle_lib().unwrap();
        assert_eq!(result, bundle_path);
        unsafe { std::env::remove_var("CRANELISP_BUNDLE_PATH") };
    }

    // spec: platform-interface.md §7.3 — no linked platforms ⇒ no rlibs.
    #[test]
    fn find_platform_rlibs_empty_when_no_platforms() {
        let dir = tempfile::tempdir().unwrap();
        let rlibs = find_platform_rlibs(&[], dir.path(), &[], &[]).unwrap();
        assert!(rlibs.is_empty());
    }

    // spec: platform-interface.md §7.3 — a declared platform whose rlib is
    // absent is a hard --link error (the standalone binary needs the static
    // platform code).
    #[test]
    fn find_platform_rlibs_missing_is_error() {
        let dir = tempfile::tempdir().unwrap();
        let err = find_platform_rlibs(&["shapes".to_string()], dir.path(), &[], &[]).unwrap_err();
        match err {
            CranelispError::CodegenError { message, .. } => {
                assert!(message.contains("shapes"));
                assert!(message.contains("rlib"));
            }
            _ => panic!("expected CodegenError"),
        }
    }

    // spec: platform-interface.md §7.3 — the rlib resolves against the platform
    // search roots (tier 3) under the Cargo `libcranelisp_<name>.rlib` name.
    #[test]
    fn find_platform_rlibs_resolves_cargo_rlib() {
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("target-debug");
        std::fs::create_dir_all(&target).unwrap();
        let rlib = target.join("libcranelisp_shapes.rlib");
        std::fs::write(&rlib, b"fake rlib").unwrap();

        let rlibs =
            find_platform_rlibs(&["shapes".to_string()], dir.path(), &[], &[target]).unwrap();
        assert_eq!(rlibs, vec![rlib]);
    }

    /// Build the stub for `platforms` and return its callees in order, as
    /// import symbol names, with the platform imports.
    fn stub_callees(platforms: &[LinkedPlatform]) -> (Vec<String>, String) {
        use cranelift::codegen::ir::{ExternalName, InstructionData};
        use cranelisp_backend::cranelift_module::{Module, default_libcall_names};
        use cranelisp_backend::cranelift_object::{ObjectBuilder, ObjectModule};

        let isa = cranelisp_backend::build_isa(true).unwrap();
        let builder = ObjectBuilder::new(isa, "t", default_libcall_names()).unwrap();
        let mut module = ObjectModule::new(builder);
        let rt = declare_runtime_imports(&mut module, "main", None, &[1]).unwrap();
        let imports = declare_platform_imports(&mut module, platforms).unwrap();
        let start = declare_start_export(&mut module, "start").unwrap();
        let func =
            build_startup_func(&mut module, &rt, &imports, start, true, &scalar_exit()).unwrap();
        let names: std::collections::HashMap<u32, String> = module
            .declarations()
            .get_functions()
            .map(|(id, decl)| (id.as_u32(), decl.linkage_name(id).into_owned()))
            .collect();
        let callees = func
            .layout
            .blocks()
            .flat_map(|b| func.layout.block_insts(b))
            .filter_map(|inst| match func.dfg.insts[inst] {
                InstructionData::Call { func_ref, .. } => match func.dfg.ext_funcs[func_ref].name {
                    ExternalName::User(r) => {
                        names.get(&func.params.user_named_funcs()[r].index).cloned()
                    }
                    _ => None,
                },
                _ => None,
            })
            .collect();
        (callees, func.display().to_string())
    }

    fn linked(name: &str, hash: bool, keys: &[&str]) -> LinkedPlatform {
        LinkedPlatform {
            name: name.to_string(),
            layout_check: hash.then(|| cranelisp_backend::exe::PlatformLayoutCheck {
                name: name.to_string(),
                expected_hash: format!("hash-{name}"),
            }),
            releases: keys
                .iter()
                .enumerate()
                .map(|(i, key)| LinkedRelease {
                    key: key.to_string(),
                    symbol: cranelisp_types::LinkerSymbol::from(format!("__release_{name}_{i}")),
                })
                .collect(),
        }
    }

    // spec: design/int/io-integration.md §2.10 int cell 4 — the stub's order:
    // primitives GOT, each platform entered with its archive's stamp, each
    // layout check, each release registration, then the driver. The stamp is
    // an imported data symbol loaded as 32 bits, never a baked constant.
    #[test]
    fn startup_stub_enters_checks_then_registers_before_the_driver() {
        let platforms = [
            linked("alpha", true, &["(user/Box primitives/Int)", "user/Tree"]),
            linked("beta", false, &["user/Leaf"]),
        ];
        let (callees, clif) = stub_callees(&platforms);
        let position = |symbol: &str| {
            callees
                .iter()
                .position(|c| c == symbol)
                .unwrap_or_else(|| panic!("{symbol} is called: {callees:?}"))
        };
        let count = |symbol: &str| callees.iter().filter(|c| *c == symbol).count();
        assert_eq!(count(INIT_PLATFORM_SYMBOL), 2, "{callees:?}");
        assert_eq!(count(CHECK_LAYOUT_SYMBOL), 1, "one platform has a hash");
        assert_eq!(count(REGISTER_RELEASE_SYMBOL), 3, "one call per key");
        let last_init = callees
            .iter()
            .rposition(|c| c == INIT_PLATFORM_SYMBOL)
            .unwrap();
        let first_register = position(REGISTER_RELEASE_SYMBOL);
        assert!(position("cranelisp_init_primitives") < position(INIT_PLATFORM_SYMBOL));
        assert!(last_init < position(CHECK_LAYOUT_SYMBOL), "{callees:?}");
        assert!(
            position(CHECK_LAYOUT_SYMBOL) < first_register,
            "{callees:?}"
        );
        let last_register = callees
            .iter()
            .rposition(|c| c == REGISTER_RELEASE_SYMBOL)
            .unwrap();
        assert!(
            last_register < position("cranelisp_run_program"),
            "{callees:?}"
        );
        assert!(
            clif.contains("load.i32"),
            "the stamp is loaded from the archive's symbol:\n{clif}"
        );
        assert!(
            !clif.contains(&format!("iconst.i32 {}", cranelisp_platform::ABI_VERSION)),
            "the stamp is not baked:\n{clif}"
        );
    }

    // spec: design/int/io-integration.md §2.10 int cell 4 (control) — a
    // platform with no hash and no owning key is entered and nothing else; no
    // platform, no platform door.
    #[test]
    fn startup_stub_without_hash_or_keys_only_enters_the_platform() {
        let (callees, _) = stub_callees(&[linked("gamma", false, &[])]);
        assert_eq!(
            callees
                .iter()
                .filter(|c| *c == INIT_PLATFORM_SYMBOL)
                .count(),
            1,
            "{callees:?}"
        );
        assert!(
            !callees.iter().any(|c| c == CHECK_LAYOUT_SYMBOL),
            "{callees:?}"
        );
        assert!(
            !callees.iter().any(|c| c == REGISTER_RELEASE_SYMBOL),
            "{callees:?}"
        );
        let (none, _) = stub_callees(&[]);
        assert!(!none.iter().any(|c| c == INIT_PLATFORM_SYMBOL), "{none:?}");
    }

    // spec: platform-interface.md §5.8 — the stub imports each archive's own
    // stamp symbol and the per-platform namespaced entry, one per platform.
    #[test]
    fn startup_object_imports_each_platform_stamp_and_entry() {
        let bytes = generate_startup_object(
            &[linked("web", false, &[]), linked("stdio", false, &[])],
            true,
            "main",
            "start",
            &scalar_exit(),
            &[1],
        )
        .expect("emit stub");
        let text = String::from_utf8_lossy(&bytes).into_owned();
        for name in ["web", "stdio"] {
            assert!(text.contains(&cranelisp_platform::platform_abi_version_symbol(name)));
            assert!(text.contains(&cranelisp_platform::platform_manifest_symbol(name)));
        }
    }

    // spec: spec/08-modules.md §8.9.3 — GOT symbol encoding: the alias
    // imports the symbol it is given and no other.
    #[test]
    fn main_alias_imports_exactly_the_got_symbol_it_is_given() {
        for symbol in ["__cranelisp_got_user", "__cranelisp_got__u000070latform__x"] {
            let bytes = generate_main_alias_object(&symbol.into(), 3, "user_main").unwrap();
            assert_eq!(got_symbols(&bytes), (vec![symbol.to_string()], vec![]));
        }
    }

    // spec: design/backend/executable-generation.md §12.6 — `for_host()` returns
    // a `Box<dyn Linker>` on the two supported aarch64 hosts (macOS Apple-ld /
    // Linux cc). The driver identity is now the impl type, not an enum field.
    #[test]
    fn link_for_host_resolves_on_supported_hosts() {
        if cfg!(all(
            target_arch = "aarch64",
            any(target_os = "macos", target_os = "linux")
        )) {
            assert!(crate::link::for_host().is_ok());
        }
    }

    // spec: design/backend/executable-generation.md §11.3 — host_entry_symbols
    // returns the (stub_entry, user_main) pair the call site threads into the
    // stub + alias generators.
    #[test]
    fn host_entry_symbols_match_config() {
        if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
            assert_eq!(host_entry_symbols().unwrap(), ("start", "main"));
        } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
            assert_eq!(
                host_entry_symbols().unwrap(),
                ("main", "cranelisp_user_main")
            );
        }
    }

    // ── refuse_dev_session_externs (REPL §16.6) ─────────────────────────────

    use cranelisp_types::Expr;

    /// A `primitives` table declaring `name` as a `PrimitiveExtern` (the
    /// dev-session-only `discover-tests`, or another extern that links) so
    /// callee-kind confirmation resolves.
    fn primitives_table_with_extern(name: &str) -> crate::code::SessionSymbolTable {
        use cranelisp_types::{Scheme, Symbol, Visibility};
        use std::collections::HashMap;
        let mut st =
            crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("primitives"));
        st.install_host_promised(
            Symbol::from(name),
            Scheme {
                type_vars: vec![],
                constraints: HashMap::new(),
                ty: Type::Fn(vec![], Box::new(Type::Int)),
            },
            Vec::new(),
            None,
            0,
            Visibility::Public,
        )
        .expect("dev-session extern fixture installs");
        st
    }

    /// A `Def` whose single-variant body is `body`. Mirrors a typechecked
    /// user-fn entry (`ast: Some(variant)`) so the body-Var signal is exercised.
    fn install_user_fn_with_body(
        table: &mut crate::code::SessionSymbolTable,
        name: &str,
        body: Expr,
    ) {
        install_user_fn(table, name, Type::Fn(vec![], Box::new(Type::Int)), body);
    }

    // spec: repl/spec/16-test-discovery.md §16.6 Availability by Invocation Mode —
    // a body call to `discover-tests` (by the bare imported name) is refused
    // with the one batch diagnostic: it names the primitive and the referencing
    // function, names the REPL as where it is available and `--test` as the
    // way to run the program's tests, and names no invoking mode
    // (design/int/test-runner.md §7.3; §10 refusal row 1).
    #[test]
    fn refuses_body_call_to_dev_session_extern_with_the_one_diagnostic() {
        use cranelisp_types::Symbol;
        let tables = dashmap::DashMap::new();
        tables.insert(
            ModuleFullPath::from("primitives"),
            primitives_table_with_extern("discover-tests"),
        );
        // `runner/run-all` imports + CALLS `discover-tests` by its bare name (the
        // tested shape). The bare name in the body is the real reference.
        let body = Expr::Apply {
            callee: Box::new(Expr::var(Symbol::from("discover-tests"), Span::SYNTHETIC)),
            args: vec![Expr::VecLit {
                elements: vec![],
                span: Span::SYNTHETIC,
                inferred_type: None,
            }],
            span: Span::SYNTHETIC,
            resolved_call: None,
            inferred_type: None,
        };
        let mut runner =
            crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("runner"));
        install_user_fn_with_body(&mut runner, "run-all", body);
        tables.insert(ModuleFullPath::from("runner"), runner);

        let err = refuse_dev_session_externs(&tables, |_, refusal| refusal).unwrap_err();
        match err {
            CranelispError::CodegenError { message, .. } => {
                for token in ["discover-tests", "runner/run-all", "REPL", "--test"] {
                    assert!(message.contains(token), "names `{token}`: {message}");
                }
                for mode in ["--run", "--link"] {
                    assert!(
                        !message.contains(mode),
                        "the one diagnostic names no invoking mode (`{mode}`): {message}"
                    );
                }
            }
            other => panic!("expected CodegenError, got {other:?}"),
        }
    }

    // spec: design/arch/test-discovery.md §4.5 — an IMPORT of the dev-session-only
    // extern that is NEVER CALLED is ACCEPTED. The prelude's
    // `(export [primitives [*]])` glob re-exports `discover-tests` into every
    // session, and a module may import a name it never uses; neither drags the
    // extern into the link. Only a body call site is a real reference. (Guards
    // against the false-positive that an import-entry scan would produce.)
    #[test]
    fn link_does_not_reject_unused_import_of_dev_session_extern() {
        use cranelisp_types::{Symbol, Visibility};
        let tables = dashmap::DashMap::new();
        tables.insert(
            ModuleFullPath::from("primitives"),
            primitives_table_with_extern("discover-tests"),
        );
        // `runner` imports `discover-tests` (a re-export edge) but its fn body
        // does NOT call it.
        let mut runner =
            crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("runner"));
        runner
            .expose_candidate(
                Symbol::from("discover-tests"),
                FQSymbol {
                    module: ModuleFullPath::from("primitives"),
                    symbol: Symbol::from("discover-tests"),
                },
                Visibility::Private,
            )
            .expect("unused import fixture installs");
        install_user_fn_with_body(
            &mut runner,
            "label",
            Expr::StringLit {
                value: "hi".into(),
                span: Span::SYNTHETIC,
                inferred_type: None,
            },
        );
        tables.insert(ModuleFullPath::from("runner"), runner);
        assert!(
            refuse_dev_session_externs(&tables, |_, refusal| refusal).is_ok(),
            "an unused import of discover-tests does not drag it into the link"
        );
    }

    // spec: design/arch/test-discovery.md §4.5 — a bare `primitives/discover-tests`
    // FQ reference in a fn body (no import) is ALSO rejected — the body-Var
    // signal. The structural confirmation reads the terminal `PrimitiveExtern`.
    #[test]
    fn link_rejects_fq_body_reference_to_dev_session_extern() {
        use cranelisp_types::Symbol;
        let tables = dashmap::DashMap::new();
        tables.insert(
            ModuleFullPath::from("primitives"),
            primitives_table_with_extern("discover-tests"),
        );
        // user/main calls (primitives/discover-tests []) — a Var inside an Apply.
        let body = Expr::Apply {
            callee: Box::new(Expr::var(
                Symbol::from("primitives/discover-tests"),
                Span::SYNTHETIC,
            )),
            args: vec![Expr::VecLit {
                elements: vec![],
                span: Span::SYNTHETIC,
                inferred_type: None,
            }],
            span: Span::SYNTHETIC,
            resolved_call: None,
            inferred_type: None,
        };
        let mut user =
            crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("user"));
        install_user_fn_with_body(&mut user, "main", body);
        tables.insert(ModuleFullPath::from("user"), user);

        let err = refuse_dev_session_externs(&tables, |_, refusal| refusal).unwrap_err();
        assert!(
            matches!(&err, CranelispError::CodegenError { message, .. } if message.contains("discover-tests")),
            "FQ body reference must be rejected naming the symbol: {err:?}"
        );
    }

    // spec: design/int/test-runner.md §7.3 — only the dev-session-only set is
    // refused: a call to another host-promised extern, which resolves in
    // `--link`, is ACCEPTED.
    #[test]
    fn link_does_not_reject_another_host_promised_extern() {
        use cranelisp_types::Symbol;
        let tables = dashmap::DashMap::new();
        tables.insert(
            ModuleFullPath::from("primitives"),
            primitives_table_with_extern("bind"),
        );
        // `safe/guarded` actually calls the extern — still accepted.
        let body = Expr::Apply {
            callee: Box::new(Expr::var(Symbol::from("bind"), Span::SYNTHETIC)),
            args: vec![Expr::IntLit {
                value: 0,
                span: Span::SYNTHETIC,
                inferred_type: None,
            }],
            span: Span::SYNTHETIC,
            resolved_call: None,
            inferred_type: None,
        };
        let mut safe =
            crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("safe"));
        install_user_fn_with_body(&mut safe, "guarded", body);
        tables.insert(ModuleFullPath::from("safe"), safe);
        assert!(
            refuse_dev_session_externs(&tables, |_, refusal| refusal).is_ok(),
            "an extern that links must not be rejected"
        );
    }

    // spec: design/arch/test-discovery.md §4.5 — the gate confirms the structural
    // host-promised `RustPrimitive` discriminator, NOT a bare name match: a user
    // symbol that merely shares the name `discover-tests` (an ordinary UserFn) is
    // NOT a dev-session extern and must NOT be rejected.
    #[test]
    fn link_does_not_reject_user_symbol_sharing_the_name() {
        use cranelisp_types::Symbol;
        let tables = dashmap::DashMap::new();
        // `user` defines its OWN `discover-tests` (a plain UserFn) and calls it
        // via a bare body Var. There is no `primitives` PrimitiveExtern at all.
        let body = Expr::var(Symbol::from("user/discover-tests"), Span::SYNTHETIC);
        let mut user =
            crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("user"));
        install_user_fn_with_body(
            &mut user,
            "discover-tests",
            Expr::IntLit {
                value: 1,
                span: Span::SYNTHETIC,
                inferred_type: None,
            },
        );
        install_user_fn_with_body(&mut user, "main", body);
        tables.insert(ModuleFullPath::from("user"), user);
        assert!(
            refuse_dev_session_externs(&tables, |_, refusal| refusal).is_ok(),
            "a user FQ symbol (user/discover-tests, a UserFn) is not a dev-session extern"
        );
    }

    // spec: design/arch/test-discovery.md §4.5 — a `--link` program that
    // references no dev-session extern is ACCEPTED (the gate is a no-op for the
    // common case).
    #[test]
    fn link_accepts_program_without_dev_session_externs() {
        use cranelisp_types::Symbol;
        let tables = dashmap::DashMap::new();
        let body = Expr::Apply {
            callee: Box::new(Expr::var(Symbol::from("str-concat"), Span::SYNTHETIC)),
            args: vec![Expr::StringLit {
                value: "hi".into(),
                span: Span::SYNTHETIC,
                inferred_type: None,
            }],
            span: Span::SYNTHETIC,
            resolved_call: None,
            inferred_type: None,
        };
        let mut user =
            crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from("user"));
        install_user_fn_with_body(&mut user, "main", body);
        tables.insert(ModuleFullPath::from("user"), user);
        assert!(refuse_dev_session_externs(&tables, |_, refusal| refusal).is_ok());
    }

    /// `(discover-tests [])`, the body of every referencing fixture below.
    fn discover_tests_call() -> Expr {
        Expr::Apply {
            callee: Box::new(Expr::var(Symbol::from("discover-tests"), Span::SYNTHETIC)),
            args: vec![Expr::VecLit {
                elements: vec![],
                span: Span::SYNTHETIC,
                inferred_type: None,
            }],
            span: Span::SYNTHETIC,
            resolved_call: None,
            inferred_type: None,
        }
    }

    /// One function of a referencing module: its name, its declaration span,
    /// and the written origin its table records, if any.
    struct Referencing<'a> {
        name: &'a str,
        declared: Span,
        origin: Option<Span>,
    }

    /// Install into `tables` a module `module` whose `functions` each call
    /// `discover-tests`, beside the `primitives` table.
    fn referencing_module(
        tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
        module: &str,
        functions: &[Referencing<'_>],
    ) {
        let mut table =
            crate::code::SessionSymbolTable::new_with_params(ModuleFullPath::from(module));
        for function in functions {
            install_user_fn_declared_at(
                &mut table,
                function.name,
                Type::Fn(vec![], Box::new(Type::Int)),
                discover_tests_call(),
                function.declared,
            );
            if let Some(origin) = function.origin {
                table.record_written_origin(Symbol::from(function.name), origin);
            }
        }
        tables.insert(ModuleFullPath::from(module), table);
    }

    fn in_module_file(module: &ModuleFullPath, refusal: CranelispError) -> CranelispError {
        let file = std::path::PathBuf::from(format!("/proj/{module}.cl"));
        crate::source_text::SourceText::of_file(&file, " ".repeat(100)).located(refusal)
    }

    fn refusal(
        tables: &dashmap::DashMap<ModuleFullPath, crate::code::SessionSymbolTable>,
    ) -> (String, ErrorLocation) {
        match refuse_dev_session_externs(tables, in_module_file) {
            Err(CranelispError::CodegenError { message, location }) => (message, location),
            other => panic!("expected the §16.6 refusal, got {other:?}"),
        }
    }

    // spec: repl/spec/05-error-presentation.md §5.5 — the refusal is located at
    // the written top-level form that defined the function it names, in that
    // function's module file (design/int/test-runner.md §7.3 Location; §10
    // refusal row 4). The origin record wins over the declaration span.
    #[test]
    fn refusal_is_located_at_the_referencing_function_origin_in_its_module_file() {
        let tables = dashmap::DashMap::new();
        tables.insert(
            ModuleFullPath::from("primitives"),
            primitives_table_with_extern("discover-tests"),
        );
        referencing_module(
            &tables,
            "runner",
            &[Referencing {
                name: "run-all",
                declared: Span::new(3, 9),
                origin: Some(Span::new(20, 64)),
            }],
        );

        let (message, location) = refusal(&tables);
        assert!(message.contains("runner/run-all"), "{message}");
        assert_eq!(location.span, Span::new(20, 64));
        assert_eq!(
            location.file(),
            Some(std::path::Path::new("/proj/runner.cl"))
        );
    }

    // spec: repl/spec/05-error-presentation.md §5.5 — a definition with no
    // origin record (a cache-restored one) is located at its declaration span
    // (design/int/test-runner.md §7.3 Location; §10 refusal row 4).
    #[test]
    fn refusal_without_an_origin_is_located_at_the_declaration_span() {
        let tables = dashmap::DashMap::new();
        tables.insert(
            ModuleFullPath::from("primitives"),
            primitives_table_with_extern("discover-tests"),
        );
        referencing_module(
            &tables,
            "restored",
            &[Referencing {
                name: "probe",
                declared: Span::new(7, 51),
                origin: None,
            }],
        );

        let (_, location) = refusal(&tables);
        assert_eq!(location.span, Span::new(7, 51));
        assert_eq!(
            location.file(),
            Some(std::path::Path::new("/proj/restored.cl"))
        );
    }

    // spec: design/int/test-runner.md §7.3 Which function — a located candidate
    // before an unlocated one, then the first by module path, then the earliest
    // origin in that module; the choice does not depend on table order (§10
    // refusal row 4).
    #[test]
    fn refusal_names_a_function_independent_of_table_order() {
        let at = |name, origin: Option<Span>| Referencing {
            name,
            declared: Span::SYNTHETIC,
            origin,
        };
        // `m-a` sorts first but its one function is unlocated.
        let build = |order: &[&str]| {
            let tables = dashmap::DashMap::new();
            tables.insert(
                ModuleFullPath::from("primitives"),
                primitives_table_with_extern("discover-tests"),
            );
            for module in order {
                let functions = match *module {
                    "m-a" => vec![at("unlocated", None)],
                    "m-b" => vec![
                        at("late", Some(Span::new(90, 99))),
                        at("early", Some(Span::new(10, 19))),
                    ],
                    _ => vec![at("only", Some(Span::new(1, 9)))],
                };
                referencing_module(&tables, module, &functions);
            }
            tables
        };
        for order in [
            ["m-a", "m-b", "m-c", "m-d"],
            ["m-d", "m-c", "m-b", "m-a"],
            ["m-c", "m-a", "m-d", "m-b"],
        ] {
            let (message, location) = refusal(&build(&order));
            assert!(
                message.contains("`m-b/early`"),
                "order {order:?}: {message}"
            );
            assert_eq!(location.span, Span::new(10, 19), "order {order:?}");
        }
    }
}
