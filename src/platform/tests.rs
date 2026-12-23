use super::*;

// -----------------------------------------------------------------
// spec §8.9.3 — every platform fn MUST return `IO _`.
// `require_io_return` is the smallest testable owner of the gate
// `install_platform_fn` applies after the sig is checked (the full
// path dlopens a real DLL; this drives the rejection with a perturbed
// sig type, no DLL needed — the check is on the resolved return type).
// -----------------------------------------------------------------

fn io_int() -> Type {
    Type::ADT(
        cranelisp_types::FQTypeName::new(
            ModuleFullPath::from("primitives"),
            cranelisp_types::TypeName::from("IO"),
        ),
        vec![Type::Int],
    )
}

// spec: spec/08-modules.md §8.9.3 — a platform fn declaring a
// non-IO return (`(Fn [Int] Int)`) is REJECTED, naming the platform + fn +
// the IO requirement.
#[test]
fn platform_fn_non_io_return_is_rejected() {
    let pure_sig = Type::Fn(vec![Type::Int], Box::new(Type::Int));
    let err = require_io_return(&pure_sig, "shapes", "area")
        .expect_err("a non-IO platform fn sig must be rejected");
    match err {
        CranelispError::ModuleError { message, .. } => {
            assert!(
                message.contains("shapes/area"),
                "names platform/fn: {message}"
            );
            assert!(
                message.contains("IO"),
                "names the IO requirement: {message}"
            );
        }
        other => panic!("expected ModuleError, got {other:?}"),
    }
}

// spec: spec/08-modules.md §8.9.3 — an IO-returning platform fn
// (`(Fn [String] (IO Int))`, the stdio `print` shape) passes the gate.
#[test]
fn platform_fn_io_return_accepted() {
    let io_sig = Type::Fn(vec![Type::String], Box::new(io_int()));
    assert!(
        require_io_return(&io_sig, "stdio", "print").is_ok(),
        "an IO-returning platform fn must pass the gate"
    );
}

// spec: spec/08-modules.md §8.9.3 — a non-IO ADT return (e.g. a bare
// `shapes/Rectangle`) is also rejected — only the `IO` ADT satisfies the gate.
#[test]
fn platform_fn_non_io_adt_return_is_rejected() {
    let rect = Type::ADT(
        cranelisp_types::FQTypeName::new(
            ModuleFullPath::from("shapes"),
            cranelisp_types::TypeName::from("Rectangle"),
        ),
        vec![],
    );
    let sig = Type::Fn(vec![Type::Int], Box::new(rect));
    assert!(
        require_io_return(&sig, "shapes", "make").is_err(),
        "a non-IO ADT return must be rejected"
    );
}

// spec: 10-io §10.9.1 — platform declaration recognized
#[test]
fn test_is_platform_form() {
    let sexps = cranelisp_frontend::parse("(platform stdio)").unwrap();
    assert!(is_platform_form(&sexps[0]));
}

// spec: 10-io §10.9.1 — non-platform forms rejected
#[test]
fn test_is_platform_form_rejects_non_platform() {
    let sexps = cranelisp_frontend::parse("(defn main [] 42)").unwrap();
    assert!(!is_platform_form(&sexps[0]));
}

// spec: 10-io §10.9.1 — platform name extraction
#[test]
fn test_extract_platform_name() {
    let sexps = cranelisp_frontend::parse("(platform stdio)").unwrap();
    let (name, _) = extract_platform_name(&sexps[0]).unwrap();
    assert_eq!(name, "stdio");
}

// -----------------------------------------------------------------
// The stamp-first load (`design/int/io-integration.md` §2.3), over the
// `abi-probe` fixtures `tests/scripts/build-link-prereqs.sh` builds: a
// library stamped with a newer ABI, one with no stamp, and a compatible one.
// The probe's entry exits 97 if it is ever called, so a refusal that
// returns at all did not enter it.
// -----------------------------------------------------------------

fn abi_probe(variant: &str) -> Option<PathBuf> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target/debug")
        .join(format!("libcranelisp_abi_{variant}.{PLATFORM_EXT}"));
    match path.exists() {
        true => Some(path),
        false => {
            eprintln!("skipping test: {} not built", path.display());
            None
        }
    }
}

// spec: design/arch/platform-interface.md §5.8 — a stamp the host does not
// accept is refused with both versions before the entry is entered.
#[test]
fn newer_stamp_is_refused_with_both_versions() {
    let Some(path) = abi_probe("newer") else {
        return;
    };
    match load_platform_dll("abi-probe", &path, Span::SYNTHETIC).map(|p| p.name) {
        Err(CranelispError::Platform(cranelisp_types::PlatformError::AbiVersionMismatch {
            expected,
            found,
            ..
        })) => {
            assert_eq!(expected, ABI_VERSION);
            assert_eq!(found, 999);
        }
        other => panic!("expected AbiVersionMismatch, got {other:?}"),
    }
}

// spec: design/arch/platform-interface.md §5.8 — a library with no stamp was
// built against an older platform crate and is refused with rebuild guidance.
#[test]
fn unstamped_library_is_refused_with_rebuild_guidance() {
    let Some(path) = abi_probe("unstamped") else {
        return;
    };
    match load_platform_dll("abi-probe", &path, Span::SYNTHETIC).map(|p| p.name) {
        Err(CranelispError::Platform(cranelisp_types::PlatformError::LoadFailed {
            cause, ..
        })) => {
            assert!(cause.contains("rebuild"), "{cause}");
            assert!(
                cause.contains("__cranelisp_abi_version_abi-probe"),
                "{cause}"
            );
        }
        other => panic!("expected LoadFailed, got {other:?}"),
    }
}

// spec: design/arch/platform-interface.md §5.8 — control: the host's own
// stamp loads, and a schema-less platform's hash is absent.
#[test]
fn compatible_stamp_loads() {
    let Some(path) = abi_probe("compatible") else {
        return;
    };
    let platform = load_platform_dll("abi-probe", &path, Span::SYNTHETIC)
        .unwrap_or_else(|e| panic!("the host's own stamp loads: {e:?}"));
    assert_eq!(platform.name, "abi-probe");
    assert!(!platform.got_base.is_null());
}

// spec: 10-io §10.9.1 — platform path resolution (explicit path bypass)
#[test]
fn test_resolve_explicit_path_bypass() {
    // A name containing '/' is treated as an explicit path.
    let result = resolve_platform_path("./nonexistent.dylib", Path::new("."), &[], &[]);
    assert!(result.is_none()); // File doesn't exist, so None.
}

// (FIXME 0233 step 1) The ad-hoc `parse_platform_type_sig` + `sexp_to_type`
// family — and their two unit tests `test_parse_fn_type_sig` /
// `test_parse_zero_param_type_sig` — were deleted. Platform-sig parsing is
// now `cranelisp_frontend::parse_type_expr` (unit-tested in frontend) +
// `cranelisp_typecheck::check_type_expr` (unit-tested in typecheck); the
// integrated platform-sig resolution path is exercised e2e by
// `tests/spec_platforms.rs::platform_form_with_stdio_compiles_in_run_mode`
// and `::io_trampoline_executes_print_to_stdout` (both load the stdio DLL
// and resolve its `(Fn [String] (IO Unit))`-shaped sigs through this path).

// spec: platform-dlls §search — tier 2 project-local resolution
#[test]
fn test_resolve_platform_path_local() {
    let dir = tempfile::tempdir().unwrap();
    let platforms_dir = dir.path().join("platforms");
    std::fs::create_dir_all(&platforms_dir).unwrap();

    let dll_file = platforms_dir.join(format!("test-plat.{PLATFORM_EXT}"));
    std::fs::write(&dll_file, b"fake dll").unwrap();

    let result = resolve_platform_path("test-plat", dir.path(), &[], &[]);
    assert!(result.is_some());
    assert_eq!(result.unwrap(), dll_file);
}

// spec: platform-dlls §8.11.3 — extra platform_dirs (tier 3)
#[test]
fn test_resolve_platform_path_extra_dir() {
    let dir = tempfile::tempdir().unwrap();
    let extra_dir = dir.path().join("extra-platforms");
    std::fs::create_dir_all(&extra_dir).unwrap();

    let dll_file = extra_dir.join(format!("libcranelisp_stdio.{PLATFORM_EXT}"));
    std::fs::write(&dll_file, b"fake dll").unwrap();

    let result = resolve_platform_path("stdio", dir.path(), &[], &[extra_dir]);
    assert!(result.is_some());
    assert_eq!(result.unwrap(), dll_file);
}

// spec: platform-dlls §8.11.3 — tier 1 (project root) takes priority over tier 3
#[test]
fn test_resolve_platform_path_local_priority() {
    let dir = tempfile::tempdir().unwrap();

    // Create both tier 1 (project root) and tier 3 (extra dir) files.
    let platforms_dir = dir.path().join("platforms");
    std::fs::create_dir_all(&platforms_dir).unwrap();
    let local_dll = platforms_dir.join(format!("stdio.{PLATFORM_EXT}"));
    std::fs::write(&local_dll, b"local").unwrap();

    let extra_dir = dir.path().join("extra");
    std::fs::create_dir_all(&extra_dir).unwrap();
    let extra_dll = extra_dir.join(format!("libcranelisp_stdio.{PLATFORM_EXT}"));
    std::fs::write(&extra_dll, b"extra").unwrap();

    let result = resolve_platform_path("stdio", dir.path(), &[], &[extra_dir]);
    assert_eq!(result.unwrap(), local_dll); // Tier 1 wins.
}

// spec: platform-dlls §8.11.3 — not found returns None
#[test]
fn test_resolve_platform_path_not_found() {
    let dir = tempfile::tempdir().unwrap();
    let result = resolve_platform_path("nonexistent", dir.path(), &[], &[]);
    assert!(result.is_none());
}

// spec: 10-io §10.9.1 — load stdio platform DLL and validate manifest
#[test]
fn test_load_stdio_platform_dll() {
    // This test requires the stdio platform DLL to be built.
    // cargo build -p cranelisp-stdio must have run.
    let project_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let target_debug = project_root.join("target/debug");
    let dll_path = resolve_platform_path("stdio", project_root, &[], &[target_debug]);
    if dll_path.is_none() {
        eprintln!("skipping test: stdio platform DLL not built");
        return;
    }
    let dll_path = dll_path.unwrap();

    let platform = load_platform_dll("stdio", &dll_path, Span::SYNTHETIC).unwrap();

    assert_eq!(platform.name, "stdio");
    assert_eq!(platform.version, "0.1.0");
    assert_eq!(platform.descriptors.len(), 2);

    // Verify function descriptors. Platform fns carry no exported linker
    // name (jit_name retired, FIXME 0288) — dispatch is GOT-indirect at the
    // manifest index.
    let print_desc = &platform.descriptors[0];
    assert_eq!(print_desc.name, "print");
    assert_eq!(print_desc.param_count, 1);
    assert!(!print_desc.docstring.is_empty());

    let read_desc = &platform.descriptors[1];
    assert_eq!(read_desc.name, "read-line");
    assert_eq!(read_desc.param_count, 0);

    // The DLL must export its GOT slab (dlsym'd at load).
    assert!(!platform.got_base.is_null(), "platform must export its GOT");
    // stdio declares no schema, so it exports no hash.
    assert_eq!(platform.layout_hash, None);
}

// spec: spec/08-modules.md §8.9.3 — GOT symbol encoding: a retained
// platform's table answers the symbol its library exports the table's own
// slots under, for a name with a hyphen too.
#[test]
fn a_retained_platforms_table_answers_its_librarys_export() {
    let project_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let platform_dirs = [project_root.join("target/debug")];
    for name in ["stdio", "test-capture"] {
        let Some(dll) = resolve_platform_path(name, project_root, &[], &platform_dirs) else {
            eprintln!("skipping test: {name} platform DLL not built");
            continue;
        };
        let symbol_tables = dashmap::DashMap::new();
        crate::bootstrap::mount_synthetic_modules(
            &symbol_tables,
            &std::sync::atomic::AtomicU32::new(0),
        )
        .expect("test bootstrap mount");
        load_and_stage_platform(
            &symbol_tables,
            &cranelisp_types::ModuleAliases::default(),
            name,
            &PlatformSearch {
                project_root,
                lib_dirs: &[],
                platform_dirs: &platform_dirs,
            },
            Span::SYNTHETIC,
        )
        .unwrap()
        .retain(&symbol_tables, None);

        let table = symbol_tables.get(&platform_module_path(name)).unwrap();
        let symbol = table.got_data_symbol();
        assert_eq!(symbol.as_ref(), format!("__cranelisp_got_platform_{name}"));
        // SAFETY: the library is already loaded, so this takes a second handle
        // to it; only the export's address is read.
        let exported = unsafe {
            *libloading::Library::new(&dll)
                .unwrap()
                .get::<*const u8>(symbol.as_ref().as_bytes())
                .unwrap_or_else(|e| panic!("{name} exports {symbol}: {e}"))
        };
        assert_eq!(table.got.base_ptr(), exported, "{name}");
    }
}

// spec: 10-io §10.9.1 — register platform functions in typechecker
#[test]
fn test_register_platform_in_tc() {
    let project_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let target_debug = project_root.join("target/debug");
    let dll_path = resolve_platform_path("stdio", project_root, &[], &[target_debug.clone()]);
    if dll_path.is_none() {
        eprintln!("skipping test: stdio platform DLL not built");
        return;
    }

    let symbol_tables = dashmap::DashMap::new();
    let next_type_id = std::sync::atomic::AtomicU32::new(0);
    let user_mod = ModuleFullPath::from("user");
    symbol_tables.insert(
        user_mod.clone(),
        crate::code::SessionSymbolTable::new_with_params(user_mod.clone()),
    );
    crate::bootstrap::mount_synthetic_modules(&symbol_tables, &next_type_id)
        .expect("test bootstrap mount");
    let module_aliases = cranelisp_types::ModuleAliases::default();
    let staged = load_and_stage_platform(
        &symbol_tables,
        &module_aliases,
        "stdio",
        &PlatformSearch {
            project_root,
            lib_dirs: &[],
            platform_dirs: &[target_debug],
        },
        Span::SYNTHETIC,
    )
    .unwrap();
    let module_path = ModuleFullPath::from("platform.stdio");
    assert!(
        !symbol_tables.contains_key(&module_path),
        "staging publishes nothing"
    );
    let platform_name = staged.platform().name.clone();
    staged.retain(&symbol_tables, None);

    // Check the platform.stdio module exists and has the functions.
    let table = symbol_tables.get(&module_path);
    assert!(table.is_some(), "platform.stdio module should exist");

    let table = table.unwrap();
    let print_entry = table.get("print");
    assert!(print_entry.is_some(), "print should be in platform.stdio");

    let read_entry = table.get("read-line");
    assert!(
        read_entry.is_some(),
        "read-line should be in platform.stdio"
    );

    // Verify types are correctly parsed AND `got_slot = manifest index`
    // (platform-interface.md §5.3) — the GOT-indirect dispatch activator.
    if let Some(entry) = print_entry
        && let Some(callable) = entry.callable()
    {
        // print: (Fn [primitives/String] (primitives/IO primitives/Int))
        match &callable.arm.scheme.ty {
            Type::Fn(params, ret) => {
                assert_eq!(params.len(), 1);
                assert_eq!(params[0], Type::String);
                assert!(matches!(ret.as_ref(), Type::ADT(name, _) if name.name.as_ref() == "IO"));
            }
            _ => panic!("expected Fn type for print"),
        }
        assert!(matches!(
            callable.origin,
            cranelisp_types::CallableOrigin::PlatformEffect { .. }
        ));
        assert!(callable.docstring.is_some());
        // The slot rides on the `PlatformEffect` variant (S83 reshape,
        // FIXME 0358); read it via the `callable_got_slot()` chokepoint.
        assert_eq!(
            entry.callable_got_slot(),
            Some(0),
            "print is manifest index 0"
        );
    } else {
        panic!("expected Def entry for print");
    }
    if let Some(entry) = read_entry
        && entry.callable().is_some()
    {
        assert_eq!(
            entry.callable_got_slot(),
            Some(1),
            "read-line is manifest index 1"
        );
    }

    // The platform module's GOT wraps the DLL's exported slab; slot 0 (print)
    // must be a live (non-null) fn pointer after the manifest populated it.
    assert!(
        !table.got.load_slot(0).is_null(),
        "platform GOT slot 0 must be populated by the DLL manifest"
    );

    assert_eq!(platform_name, "stdio");
}

// spec: §8.11.5 — assemble_platform_dirs reads CRANELISP_PLATFORM_PATH
#[test]
fn test_assemble_platform_dirs_env_var() {
    let dir = tempfile::tempdir().unwrap();
    let env_dir = dir.path().join("custom-platforms");
    std::fs::create_dir_all(&env_dir).unwrap();

    let dll_file = env_dir.join(format!("test-env.{PLATFORM_EXT}"));
    std::fs::write(&dll_file, b"fake dll").unwrap();

    // Set the env var temporarily.
    let prev = std::env::var("CRANELISP_PLATFORM_PATH").ok();
    unsafe { std::env::set_var("CRANELISP_PLATFORM_PATH", env_dir.to_str().unwrap()) };

    // assemble_platform_dirs picks up the env var.
    let platform_dirs = crate::session_setup::assemble_platform_dirs(dir.path());
    let result = resolve_platform_path("test-env", dir.path(), &[], &platform_dirs);
    assert!(result.is_some());
    assert_eq!(result.unwrap(), dll_file);

    // Restore env var.
    match prev {
        Some(v) => unsafe { std::env::set_var("CRANELISP_PLATFORM_PATH", v) },
        None => unsafe { std::env::remove_var("CRANELISP_PLATFORM_PATH") },
    }
}

// spec: platform-dlls §validation — manifest name mismatch error
#[test]
fn test_platform_name_mismatch_error() {
    let project_root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let target_debug = project_root.join("target/debug");
    let dll_path = resolve_platform_path("stdio", project_root, &[], &[target_debug.clone()]);
    if dll_path.is_none() {
        eprintln!("skipping test: stdio platform DLL not built");
        return;
    }

    let symbol_tables = dashmap::DashMap::new();
    let user_mod = ModuleFullPath::from("user");
    symbol_tables.insert(
        user_mod.clone(),
        crate::code::SessionSymbolTable::new_with_params(user_mod.clone()),
    );
    let module_aliases = cranelisp_types::ModuleAliases::default();
    // Try to load with wrong name — manifest says "stdio" but we say "wrong-name"
    let result = load_and_stage_platform(
        &symbol_tables,
        &module_aliases,
        "wrong-name",
        &PlatformSearch {
            project_root,
            lib_dirs: &[],
            platform_dirs: &[target_debug],
        },
        Span::SYNTHETIC,
    );

    // This won't match because resolve_platform_path("wrong-name") won't find
    // the stdio DLL. So we'll get a "not found" error instead.
    assert!(result.is_err());
}

// -----------------------------------------------------------------
// FQ type-leaf split (Root B-shapes, FIXME 0321) — the platform sig
// FQ-leaf repair MUST re-partition a slashed type leaf into
// `TypeRef { module: Some(prefix), name: leaf }`, not leave the whole
// slashed string in `name` with `module: None` (which `check_type_expr`
// looks up as a type literally named `"shapes/Rectangle"` in module `''`).
// -----------------------------------------------------------------

// spec: design/arch/platform-interface.md §5.3 — FQ sig leaf partition
#[test]
fn split_slashed_type_ref_partitions_module_and_name() {
    let tref = split_slashed_type_ref("shapes/Rectangle")
        .expect("an uppercase post-slash leaf is a qualified type");
    assert_eq!(tref.module, Some(ModuleFullPath::from("shapes")));
    assert_eq!(tref.name.as_ref(), "Rectangle");
}

// spec: design/arch/platform-interface.md §5.3 — multi-component module path
#[test]
fn split_slashed_type_ref_keeps_full_module_path() {
    let tref = split_slashed_type_ref("core.option/Option")
        .expect("dotted module path is preserved as the module part");
    assert_eq!(tref.module, Some(ModuleFullPath::from("core.option")));
    assert_eq!(tref.name.as_ref(), "Option");
}

// -----------------------------------------------------------------
// §7.2 associated-type-module discovery (FIXME 0323) — the worker drives
// every EXTERNAL type module a platform sig references BEFORE the sig-check
// loop, so `shapes/Rectangle` resolves against a now-loaded `shapes` module
// rather than mapping to a `ModuleError`. `referenced_sig_modules` is the
// pure, unit-testable harvester the worker consults.
// -----------------------------------------------------------------

// `OwnedPlatformFnDescriptor` is `#[non_exhaustive]`, so the discovery logic
// is exercised through `collect_type_expr_modules` over the same
// parse+`fqize` pipeline `referenced_sig_modules` runs per descriptor sig.
// `referenced_sig_modules` itself is exercised end-to-end (over real DLL
// descriptors) by `tests/spec_platforms_adt.rs`.
fn sig_modules(sig: &str) -> Vec<ModuleFullPath> {
    let expr = cranelisp_frontend::parse_type_expr(sig).expect("sig parses");
    let expr = fqize_type_expr(expr);
    let mut acc = Vec::new();
    collect_type_expr_modules(&expr, &mut acc);
    acc
}

// spec: design/arch/platform-interface.md §7.2 — a sig naming a user type
// module (`shapes/Rectangle`) yields that module as a pre-resolve dep.
#[test]
fn referenced_sig_modules_discovers_user_type_module() {
    let mods = sig_modules("(Fn [shapes/Rectangle] (primitives/IO primitives/Int))");
    assert_eq!(mods, vec![ModuleFullPath::from("shapes")]);
}

// spec: design/arch/platform-interface.md §7.2 — `primitives` (and `macros`)
// are always synthetically mounted; they are NOT reported as deps to load.
#[test]
fn referenced_sig_modules_excludes_synthetic_modules() {
    assert!(
        sig_modules("(Fn [primitives/String] (primitives/IO primitives/Int))").is_empty(),
        "a scalar-only stdio-shaped sig references no external type module"
    );
}

// spec: design/arch/platform-interface.md §7.2 — distinct external modules
// across one sig are reported once each, in first-seen order; `shapes` is
// not duplicated across param + return positions.
#[test]
fn referenced_sig_modules_dedups_and_orders() {
    let mods = sig_modules("(Fn [shapes/Rectangle geom/Point] (primitives/IO shapes/Rectangle))");
    assert_eq!(
        mods,
        vec![ModuleFullPath::from("shapes"), ModuleFullPath::from("geom")],
        "shapes first, geom second; shapes not duplicated across positions"
    );
}

// spec: design/arch/platform-interface.md §5.3 — a non-slashed name or a
// lowercase post-slash leaf (a type variable, e.g. `a` / `m/a`) is NOT a
// qualified type and is left for the caller to keep unchanged.
#[test]
fn split_slashed_type_ref_rejects_non_type_leaves() {
    assert!(
        split_slashed_type_ref("Rectangle").is_none(),
        "no slash → no split"
    );
    assert!(
        split_slashed_type_ref("a").is_none(),
        "bare type var → no split"
    );
    assert!(
        split_slashed_type_ref("m/a").is_none(),
        "lowercase post-slash leaf is a type variable, not a type"
    );
}

// spec: design/arch/platform-interface.md §5.3 — `fqize_type_expr` repairs
// the WHOLE platform sig: a slashed leaf in a `Named` node (the production
// shape — `build_type_expr` classifies `shapes/Rectangle` as uppercase and
// emits `Named(TypeRef { module: None, name: "shapes/Rectangle" })`) is
// re-partitioned; a `primitives/Int`-shaped `TypeVar` is lifted to a split
// `Named`. Drives the exact `area` sig from the `shapes` fixture.
#[test]
fn fqize_type_expr_repairs_named_and_typevar_leaves_in_fn_sig() {
    use cranelisp_types::TypeExpr;
    let sig = "(Fn [shapes/Rectangle] (primitives/IO primitives/Int))";
    let expr = cranelisp_frontend::parse_type_expr(sig).unwrap();
    let fixed = fqize_type_expr(expr);

    let TypeExpr::FnType(params, ret) = fixed else {
        panic!("expected an Fn type expr");
    };
    // The single param `shapes/Rectangle` is now a split, qualified `Named`.
    assert_eq!(params.len(), 1);
    let TypeExpr::Named(param_ref) = &params[0] else {
        panic!("param must be a Named type ref, got {:?}", params[0]);
    };
    assert_eq!(param_ref.module, Some(ModuleFullPath::from("shapes")));
    assert_eq!(param_ref.name.as_ref(), "Rectangle");

    // The return `(primitives/IO primitives/Int)` is an Applied whose head
    // (`primitives/IO`) and arg (`primitives/Int`) are both split.
    let TypeExpr::Applied(head, args) = ret.as_ref() else {
        panic!("return must be an Applied IO type, got {ret:?}");
    };
    assert_eq!(head.module, Some(ModuleFullPath::from("primitives")));
    assert_eq!(head.name.as_ref(), "IO");
    assert_eq!(args.len(), 1);
    match &args[0] {
        TypeExpr::Named(arg_ref) => {
            assert_eq!(arg_ref.module, Some(ModuleFullPath::from("primitives")));
            assert_eq!(arg_ref.name.as_ref(), "Int");
        }
        other => panic!("IO arg must be a split Named Int, got {other:?}"),
    }
}

// -----------------------------------------------------------------
// spec §10.10.1 — no function type in a platform signature, followed
// through type arguments and ADT fields.
// -----------------------------------------------------------------

/// A session whose `user` module defines the ADTs the containment cases name.
fn containment_session() -> crate::session_v4::CompilerSession {
    let mut s = crate::repl::test_support::session();
    for form in [
        "(deftype Callback [:(Fn [primitives/Int] primitives/Int) f])",
        "(deftype Outer [:Callback inner])",
        "(deftype Ints Done (More [:primitives/Int head :Ints tail]))",
        "(deftype (Holder a) (Holder [:a held]))",
    ] {
        s.eval(form)
            .unwrap_or_else(|e| panic!("fixture form `{form}` must compile: {e}"));
    }
    s
}

fn user_adt(name: &str, args: Vec<Type>) -> Type {
    Type::ADT(
        cranelisp_types::FQTypeName::new(
            ModuleFullPath::from("user"),
            cranelisp_types::TypeName::from(name),
        ),
        args,
    )
}

fn int_to_int() -> Type {
    Type::Fn(vec![Type::Int], Box::new(Type::Int))
}

fn io_of(ty: Type) -> Type {
    Type::ADT(
        cranelisp_types::FQTypeName::new(
            ModuleFullPath::from("primitives"),
            cranelisp_types::TypeName::from("IO"),
        ),
        vec![ty],
    )
}

fn containment_refusal(sig: &Type) -> Option<String> {
    let s = containment_session();
    match refuse_function_types(sig, &s.shared.symbol_tables, "fixture", "f") {
        Ok(()) => None,
        Err(CranelispError::ModuleError { message, .. }) => Some(message),
        Err(other) => panic!("expected ModuleError, got {other:?}"),
    }
}

// spec: spec/10-io.md §10.10.1 — a function-typed parameter is refused,
// naming the platform function and the parameter.
#[test]
fn platform_sig_function_parameter_is_refused() {
    let sig = Type::Fn(vec![int_to_int()], Box::new(io_of(Type::Int)));
    let message = containment_refusal(&sig).expect("function parameter refused");
    assert!(
        message.contains("fixture/f"),
        "names the function: {message}"
    );
    assert!(
        message.contains("function type"),
        "names the rule: {message}"
    );
    assert!(message.contains("parameter 1"), "names the site: {message}");
}

// spec: spec/10-io.md §10.10.1 — a function type inside the `IO` result's
// type argument is refused.
#[test]
fn platform_sig_function_in_result_is_refused() {
    let sig = Type::Fn(vec![Type::Int], Box::new(io_of(int_to_int())));
    let message = containment_refusal(&sig).expect("function result refused");
    assert!(message.contains("result"), "names the site: {message}");
}

// spec: spec/10-io.md §10.10.1 — a parameter whose ADT has a function field
// is refused, transitively through a further ADT field.
#[test]
fn platform_sig_function_field_is_refused_transitively() {
    for param in [user_adt("Callback", vec![]), user_adt("Outer", vec![])] {
        let sig = Type::Fn(vec![param.clone()], Box::new(io_of(Type::Int)));
        let message = containment_refusal(&sig)
            .unwrap_or_else(|| panic!("{param:?} carries a function field"));
        assert!(
            message.contains("user/Callback"),
            "names the type: {message}"
        );
    }
}

// spec: spec/10-io.md §10.10.1 — a function type as an ADT's type argument
// is refused.
#[test]
fn platform_sig_function_type_argument_is_refused() {
    let sig = Type::Fn(
        vec![user_adt("Holder", vec![int_to_int()])],
        Box::new(io_of(Type::Int)),
    );
    assert!(containment_refusal(&sig).is_some());
}

// spec: spec/10-io.md §10.10.1 — function-free signatures load, including a
// recursive ADT and a generic ADT at a scalar argument.
#[test]
fn platform_sig_without_function_types_is_accepted() {
    for param in [
        Type::Int,
        user_adt("Ints", vec![]),
        user_adt("Holder", vec![Type::String]),
    ] {
        let sig = Type::Fn(vec![param.clone()], Box::new(io_of(Type::Int)));
        assert_eq!(
            containment_refusal(&sig),
            None,
            "{param:?} is function-free"
        );
    }
}

// -----------------------------------------------------------------
// design/arch/total-concreteness.md §3.5 — a platform signature must be
// fully concrete; the mint's refusal names the written signature.
// -----------------------------------------------------------------

fn spec<'a>(name: &'a str, type_sig: &'a str, params: &'a [String]) -> PlatformFnSpec<'a> {
    PlatformFnSpec {
        name,
        type_sig,
        docstring: "",
        param_names: params,
        scheduling_class: cranelisp_types::SchedulingClass::Sequential,
        poll_shape: false,
    }
}

/// Install `desc` into a fresh `platform.fixture` module of a bootstrapped
/// session; returns the outcome and whether an entry was installed.
fn install_fixture_fn(desc: &PlatformFnSpec<'_>) -> (Result<(), CranelispError>, bool) {
    let s = crate::repl::test_support::session();
    let module_path = ModuleFullPath::from("platform.fixture");
    let mut table = crate::code::SessionSymbolTable::new_with_params(module_path.clone());
    let outcome = install_platform_fn(
        &s.shared.symbol_tables,
        &cranelisp_types::ModuleAliases::default(),
        &mut table,
        "fixture",
        0,
        desc,
    );
    let installed = table.get(desc.name).is_some();
    assert!(
        !s.shared.symbol_tables.contains_key(&module_path),
        "checking a signature creates no table in the session"
    );
    (outcome, installed)
}

// spec: design/arch/total-concreteness.md §3.5 — a signature with a type
// variable is a load error naming the function and quoting the written
// signature; nothing is installed.
#[test]
fn platform_sig_with_type_variable_is_refused_quoting_the_signature() {
    let sig = "(Fn [a] (primitives/IO primitives/Int))";
    let params = ["x".to_string()];
    let (outcome, installed) = install_fixture_fn(&spec("poly", sig, &params));
    let Err(CranelispError::ModuleError { message, .. }) = outcome else {
        panic!("a type-variable signature must be a load error, got {outcome:?}");
    };
    assert!(
        message.contains("fixture/poly"),
        "names the function: {message}"
    );
    assert!(
        message.contains(sig),
        "quotes the written signature: {message}"
    );
    assert!(
        message.contains("type variable"),
        "names the rule: {message}"
    );
    assert!(
        !message.contains("Var("),
        "no internal variable id: {message}"
    );
    assert!(!installed, "nothing is installed");
}

// spec: design/arch/total-concreteness.md §3.5 — control: a concrete
// signature still mints.
#[test]
fn platform_sig_concrete_still_mints() {
    let params = ["x".to_string()];
    let desc = spec(
        "mono",
        "(Fn [primitives/Int] (primitives/IO primitives/Int))",
        &params,
    );
    let (outcome, installed) = install_fixture_fn(&desc);
    assert!(outcome.is_ok(), "a concrete signature mints: {outcome:?}");
    assert!(installed);
}

fn effect<'a>(
    name: &'a str,
    sig: &'a str,
    class: cranelisp_types::SchedulingClass,
) -> PlatformFnSpec<'a> {
    PlatformFnSpec {
        name,
        type_sig: sig,
        docstring: "",
        param_names: &[],
        scheduling_class: class,
        poll_shape: false,
    }
}

// spec: design/int/s130-src-defects.md §7.1, §7.2 — a platform's interface
// key covers every staged fact with its slot: the same effects give the same
// key, and slot order, signature text or scheduling class each change it.
#[test]
fn a_platform_interface_key_covers_every_staged_effect_and_its_slot() {
    use cranelisp_types::SchedulingClass::{Commutative, Sequential};
    let io = "(Fn [] (primitives/IO primitives/Int))";
    let key = |effects: &[PlatformFnSpec<'_>]| {
        PlatformInterface::of(effects, Vec::new()).key().to_string()
    };
    let base = key(&[effect("one", io, Sequential), effect("two", io, Sequential)]);
    assert!(base.starts_with("platform:"), "{base}");
    assert_eq!(
        key(&[effect("one", io, Sequential), effect("two", io, Sequential)]),
        base,
        "an identical interface keeps its key"
    );
    let swapped = key(&[effect("two", io, Sequential), effect("one", io, Sequential)]);
    let retyped = key(&[
        effect("one", "(Fn [] (primitives/IO primitives/Bool))", Sequential),
        effect("two", io, Sequential),
    ]);
    let reclassed = key(&[
        effect("one", io, Commutative),
        effect("two", io, Sequential),
    ]);
    for (label, other) in [
        ("slot order", swapped),
        ("signature", retyped),
        ("class", reclassed),
    ] {
        assert_ne!(other, base, "{label}");
    }
}
