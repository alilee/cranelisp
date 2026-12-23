use super::*;
use crate::cache::linker::Linker;
use cranelisp_types::{ModuleFullPath, SymbolTable};

/// Helper: write a fresh-build SymbolTable to the cache path using the
/// authoritative API (`write_meta` + `CACHE_SCHEMA_VERSION`). Replaces
/// the pre-§14 `make_test_metadata` + `write_cached_metadata` pattern
/// inside this test module.
fn write_test_table(meta_path: &std::path::Path, module_path: &str) {
    let mp = ModuleFullPath::from(module_path);
    let table = SymbolTable::new(mp);
    serialize::write_meta(meta_path, &table, CACHE_SCHEMA_VERSION).unwrap();
}

// spec: design/backend/module-caching.md §8 — cache load returns metadata
#[test]
fn test_try_load_cached_module_success() {
    let dir = tempfile::tempdir().unwrap();
    let mp = ModuleFullPath::from("user");

    // Write a fresh-build SymbolTable to the expected path.
    let (meta_path, _) = module_cache_path(dir.path(), &mp);
    write_test_table(&meta_path, "user");

    // Load it back via the back-compat wrapper.
    let result = try_load_cached_module(dir.path(), &mp).unwrap();
    assert!(result.is_some());
    let cached = result.unwrap();
    assert_eq!(cached.symbol_table().path, mp);
    assert!(!cached.has_object); // No .o file written
}

// spec: design/backend/module-caching.md §8 — missing .meta.json returns None
#[test]
fn test_try_load_cached_module_missing() {
    let dir = tempfile::tempdir().unwrap();
    let mp = ModuleFullPath::from("nonexistent");
    let result = try_load_cached_module(dir.path(), &mp).unwrap();
    assert!(result.is_none());
}

// spec: design/backend/module-caching.md §8 — corrupt .meta.json returns None
#[test]
fn test_try_load_cached_module_corrupt() {
    let dir = tempfile::tempdir().unwrap();
    let mp = ModuleFullPath::from("user");
    let (meta_path, _) = module_cache_path(dir.path(), &mp);
    atomic_write(&meta_path, b"not valid json").unwrap();

    let result = try_load_cached_module(dir.path(), &mp).unwrap();
    assert!(result.is_none());
}

// spec: design/backend/module-caching.md §8 — module path mismatch returns None
#[test]
fn test_try_load_cached_module_path_mismatch() {
    let dir = tempfile::tempdir().unwrap();
    // Write a SymbolTable with module path "other" at the cache slot
    // expected by module path "user" — defence against file mix-ups.
    let mp_user = ModuleFullPath::from("user");
    let (meta_path, _) = module_cache_path(dir.path(), &mp_user);
    write_test_table(&meta_path, "other");

    let result = try_load_cached_module(dir.path(), &mp_user).unwrap();
    assert!(result.is_none());
}

// spec: design/backend/module-caching.md §8 — nested module cache load
#[test]
fn test_try_load_cached_module_nested() {
    let dir = tempfile::tempdir().unwrap();
    let mp = ModuleFullPath::from("core.numerics");

    let (meta_path, _) = module_cache_path(dir.path(), &mp);
    write_test_table(&meta_path, "core.numerics");

    let result = try_load_cached_module(dir.path(), &mp).unwrap();
    assert!(result.is_some());
    let cached = result.unwrap();
    assert_eq!(cached.symbol_table().path, mp);
}

// spec: design/backend/module-caching.md §8 — has_object detects real .o file
#[test]
fn test_try_load_cached_module_with_object() {
    let dir = tempfile::tempdir().unwrap();
    let mp = ModuleFullPath::from("user");

    let (meta_path, object_path) = module_cache_path(dir.path(), &mp);
    write_test_table(&meta_path, "user");
    // Write a non-empty .o file
    atomic_write(&object_path, b"fake object data").unwrap();

    let result = try_load_cached_module(dir.path(), &mp).unwrap();
    assert!(result.is_some());
    let cached = result.unwrap();
    assert!(cached.has_object);
}

// spec: design/arch/s122-overload-reorder-publication.md — schema-28 caches
// carry the retired substitution-suffix executable identity. Refuse their
// sidecar before admitting the paired object; a current sidecar admits the same
// non-empty object as a warm cache pair.
#[test]
fn identity_schema_v28_pair_is_rejected_before_current_pair_loads() {
    let dir = tempfile::tempdir().unwrap();
    let mp = ModuleFullPath::from("user");
    let (meta_path, object_path) = module_cache_path(dir.path(), &mp);
    let table = SymbolTable::new(mp.clone());

    serialize::write_meta(&meta_path, &table, 28).unwrap();
    atomic_write(&object_path, b"current-object-placeholder").unwrap();
    assert!(
        try_load_cached_module(dir.path(), &mp).unwrap().is_none(),
        "schema-28 metadata must reject the cache pair before its object is admitted"
    );

    serialize::write_meta(&meta_path, &table, CACHE_SCHEMA_VERSION).unwrap();
    let current = try_load_cached_module(dir.path(), &mp)
        .unwrap()
        .expect("current metadata should admit the warm cache pair");
    assert!(current.has_object);
    assert_eq!(current.object_path, object_path);
}

// spec: design/backend/module-caching.md §8 — empty .o file treated as no object
#[test]
fn test_try_load_cached_module_empty_object() {
    let dir = tempfile::tempdir().unwrap();
    let mp = ModuleFullPath::from("user");

    let (meta_path, object_path) = module_cache_path(dir.path(), &mp);
    write_test_table(&meta_path, "user");
    // Write empty .o
    atomic_write(&object_path, b"").unwrap();

    let result = try_load_cached_module(dir.path(), &mp).unwrap();
    assert!(result.is_some());
    let cached = result.unwrap();
    assert!(!cached.has_object); // Empty .o is not valid
}

// spec: spec/08-modules.md — module path to filesystem mapping
#[test]
fn test_module_dir_and_stem_simple() {
    let mp = ModuleFullPath::from("user");
    let (dir, stem) = module_dir_and_stem(&mp);
    assert_eq!(dir, "");
    assert_eq!(stem, "user");
}

// spec: spec/08-modules.md — nested module path to filesystem mapping
#[test]
fn test_module_dir_and_stem_nested() {
    let mp = ModuleFullPath::from("core.numerics");
    let (dir, stem) = module_dir_and_stem(&mp);
    assert_eq!(dir, "core");
    assert_eq!(stem, "numerics");
}

// spec: spec/08-modules.md — deeply nested module path
#[test]
fn test_module_dir_and_stem_deep() {
    let mp = ModuleFullPath::from("core.collections.list");
    let (dir, stem) = module_dir_and_stem(&mp);
    assert_eq!(dir, "core/collections");
    assert_eq!(stem, "list");
}

// spec: spec/08-modules.md — root/entry module
#[test]
fn test_module_dir_and_stem_root() {
    let mp = ModuleFullPath::from("_root");
    let (dir, stem) = module_dir_and_stem(&mp);
    assert_eq!(dir, "");
    assert_eq!(stem, "_entry");
}

// spec: design/backend/module-caching.md §10 — cache path generation
#[test]
fn test_module_cache_path() {
    let cache_dir = std::path::Path::new("/tmp/.cranelisp-cache");
    let mp = ModuleFullPath::from("core.numerics");
    let (meta, obj) = module_cache_path(cache_dir, &mp);
    assert_eq!(
        meta,
        std::path::PathBuf::from("/tmp/.cranelisp-cache/core/numerics.meta.json")
    );
    assert_eq!(
        obj,
        std::path::PathBuf::from("/tmp/.cranelisp-cache/core/numerics.o")
    );
}

// spec: design/backend/module-caching.md §10 — atomic write correctness
#[test]
fn test_atomic_write() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("test.txt");
    atomic_write(&path, b"hello").unwrap();
    assert_eq!(std::fs::read_to_string(&path).unwrap(), "hello");
    // Overwrite
    atomic_write(&path, b"world").unwrap();
    assert_eq!(std::fs::read_to_string(&path).unwrap(), "world");
}

// spec: design/backend/module-caching.md §10 — atomic write creates parent dirs
#[test]
fn test_atomic_write_creates_parents() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("a/b/c/test.txt");
    atomic_write(&path, b"nested").unwrap();
    assert_eq!(std::fs::read_to_string(&path).unwrap(), "nested");
}

// spec: design/backend/module-caching.md §7 — a writer's temporary is its
//       own: a temporary another writer (here, another process) has beside
//       the target is neither truncated nor renamed away by this write.
#[test]
fn atomic_write_leaves_another_writers_temporary_alone() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("user.meta");
    let others = path.with_extension("tmp");
    std::fs::write(&others, b"another writer, mid-write").unwrap();

    atomic_write(&path, b"mine").unwrap();

    assert_eq!(std::fs::read(&path).unwrap(), b"mine");
    assert_eq!(
        std::fs::read(&others).ok().as_deref(),
        Some(&b"another writer, mid-write"[..]),
        "the other writer's temporary is untouched"
    );
}

// spec: design/backend/module-caching.md §7 — concurrent writes of one
//       target each publish a whole file: the target ends as one writer's
//       bytes, every write succeeds and no temporary is left behind.
#[test]
fn atomic_write_concurrent_writers_each_publish_whole() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("manifest.json");
    let contents: Vec<Vec<u8>> = (0..8u8).map(|i| vec![b'a' + i; 64 * 1024]).collect();

    std::thread::scope(|scope| {
        for bytes in &contents {
            let path = &path;
            scope.spawn(move || {
                for _ in 0..16 {
                    atomic_write(path, bytes).expect("every concurrent write succeeds");
                }
            });
        }
    });

    let published = std::fs::read(&path).unwrap();
    assert!(
        contents.contains(&published),
        "the target is one writer's whole bytes"
    );
    let entries: Vec<_> = std::fs::read_dir(dir.path())
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect();
    assert_eq!(entries, vec![std::ffi::OsString::from("manifest.json")]);
}

// spec: design/backend/module-caching.md §13 — end-to-end: compile .o, load via linker, execute
#[test]
fn test_compile_load_and_execute_cached_module() {
    use cranelift_module::default_libcall_names;
    use cranelift_object::{ObjectBuilder, ObjectModule};
    use cranelisp_types::{
        Defn, DefnVariant, Expr, ModuleFullPath, Span, Symbol, SymbolTable, Type, Visibility,
    };

    // Step 1: Create a minimal module with (defn answer [] 42)
    let defn = Defn {
        name: Symbol::from("answer"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::IntLit {
                value: 42,
                span: Span::new(10, 12),
                inferred_type: Some(Box::new(Type::Int)),
            },
            span: Span::new(0, 20),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 20),
    };

    // Wave 0 contract: backend reads the AST from the symbol table.
    let module = ModuleFullPath::from("user");
    let tables = dashmap::DashMap::new();
    let mut st = SymbolTable::new(module.clone());
    crate::test_support::install_def_entry(&mut st, defn.clone());
    tables.insert(module.clone(), st);

    // Step 2: Compile to .o bytes via compile_to_module<ObjectModule>
    let isa = super::object::build_isa(true).unwrap();
    let obj_builder = ObjectBuilder::new(isa, "test", default_libcall_names()).unwrap();
    let mut obj_module = ObjectModule::new(obj_builder);

    crate::compile_to_module(
        module.clone(),
        &crate::test_support::targets_covering(
            std::slice::from_ref(&crate::test_support::binding_target(&module, &defn.name)),
            &std::collections::BTreeSet::new(),
        ),
        &tables,
        &mut obj_module,
        false,
    )
    .unwrap();

    let product = obj_module.finish();
    let obj_bytes = product.emit().unwrap();
    assert!(!obj_bytes.is_empty());

    // Step 3: Load via linker
    let mut linker = Linker::new().unwrap();
    let object = linker.load_object("test", &obj_bytes).unwrap();

    // Step 4: Get function pointer and execute it
    let answer_ptr = object
        .get(&crate::compiler::local_function_name(
            crate::compiler::LocalFunction::Target("answer"),
        ))
        .expect("should find 'answer' symbol");
    let func: extern "C" fn() -> i64 = unsafe { std::mem::transmute(answer_ptr) };
    let result = func();
    assert_eq!(result, 42, "cached function should return 42");
}

// spec: design/backend/module-caching.md §8 — imported_modules extracts dep paths
#[test]
fn test_imported_modules_extracts_deps() {
    use cranelisp_types::{FQSymbol, Symbol};

    let dir = tempfile::tempdir().unwrap();
    let mp = ModuleFullPath::from("main.mid");
    let mut table = SymbolTable::new(mp.clone());

    // Add an Import entry from main.mid.leaf
    table
        .expose_candidate(
            Symbol::from("base-val"),
            FQSymbol {
                module: ModuleFullPath::from("main.mid.leaf"),
                symbol: Symbol::from("base-val"),
            },
            cranelisp_types::Visibility::Private,
        )
        .expect("expose imported fixture");

    // Add a Def entry (should NOT appear in imported_modules)
    crate::test_support::insert_user_fn_stub(&mut table, "relay", 0);

    // Add an Import from primitives (should be excluded)
    table
        .expose_candidate(
            Symbol::from("add-i64"),
            FQSymbol {
                module: ModuleFullPath::from("primitives"),
                symbol: Symbol::from("add-i64"),
            },
            cranelisp_types::Visibility::Private,
        )
        .expect("expose primitive import fixture");

    let cached = CachedModule {
        symbol_table: table,
        meta_path: dir.path().join("test.meta.json"),
        object_path: dir.path().join("test.o"),
        has_object: false,
    };

    let imported = cached.imported_modules();
    assert_eq!(imported.len(), 1);
    assert!(imported.contains(&ModuleFullPath::from("main.mid.leaf")));
}

/// Compile `compiled` (each `(name, value)` a zero-argument function returning
/// `value`) in `user` to an object, then install `extra` in the table the
/// object is restored against.
fn restore(
    compiled: &[(&str, i64)],
    extra: &[(&str, i64)],
) -> (
    Linker,
    std::collections::HashMap<cranelisp_types::CallableTarget, *const u8>,
) {
    use crate::test_support::{
        compile_names_to_module, install_def_entry, make_int_defn, make_object_module,
    };
    use cranelisp_types::Symbol;

    let user = ModuleFullPath::from("user");
    let tables = dashmap::DashMap::new();
    let mut st = SymbolTable::new(user.clone());
    for (name, value) in compiled {
        install_def_entry(&mut st, make_int_defn(name, *value));
    }
    tables.insert(user.clone(), st);
    let mut obj = make_object_module();
    let names: Vec<Symbol> = compiled.iter().map(|(n, _)| Symbol::from(*n)).collect();
    compile_names_to_module(user.clone(), &names, &tables, &mut obj, false).expect("compile");
    let bytes = obj.finish().emit().expect("emit");

    let (_, mut table) = tables.remove(&user).expect("user table");
    for (name, value) in extra {
        install_def_entry(&mut table, make_int_defn(name, *value));
    }
    let dir = tempfile::tempdir().expect("tempdir");
    let object_path = dir.path().join("user.o");
    std::fs::write(&object_path, &bytes).expect("write the object");
    let (got_symbol, got) = (table.got_data_symbol(), table.got.clone());
    let cached = CachedModule {
        symbol_table: table,
        meta_path: dir.path().join("user.meta.json"),
        object_path,
        has_object: true,
    };
    let mut linker = Linker::new().expect("linker");
    for entry in cranelisp_intrinsics::intrinsics_table() {
        linker.register_symbol(entry.name, entry.ptr);
    }
    linker.register_symbol(got_symbol.as_ref(), got.base_ptr());
    let addrs = super::load_cached_object(&mut linker, &cached).expect("the object restores");
    (linker, addrs)
}

fn user_target(name: &str) -> cranelisp_types::CallableTarget {
    crate::test_support::binding_target(
        &cranelisp_types::ModuleFullPath::from("user"),
        &cranelisp_types::Symbol::from(name),
    )
}

// spec: design/backend/compile-to-module.md §19.5 (cache restore), §7 —
// every target of a unit compiled to an object is restored, and runs, under
// the reserved spelling; no function symbol is left under its bare label,
// including a label spelled like a catalog intrinsic.
#[test]
fn cache_restore_publishes_every_target_under_the_reserved_spelling() {
    let compiled = [("answer", 42), ("vec-push-grow", 7)];
    let (linker, addrs) = restore(&compiled, &[]);
    for (name, value) in compiled {
        let ptr = *addrs
            .get(&user_target(name))
            .unwrap_or_else(|| panic!("'{name}' is restored"));
        let run: extern "C" fn() -> i64 = unsafe { std::mem::transmute(ptr) };
        assert_eq!(run(), value, "'{name}' runs its own body");
    }
    assert!(
        linker.get_symbol("answer").is_err(),
        "no function symbol is defined under the bare label"
    );
    assert!(
        linker
            .get_symbol(&crate::compiler::local_function_name(
                crate::compiler::LocalFunction::Target("answer"),
            ))
            .is_err(),
        "the reserved spelling is local to its object, never in the shared map"
    );
}

// spec: design/backend/module-caching.md §8 — a target the object does not
// define is absent from the restored map (int turns the absence into a load
// error); the targets it does define are present.
#[test]
fn cache_restore_omits_a_target_the_object_does_not_define() {
    let (_, addrs) = restore(&[("answer", 42)], &[("missing", 1)]);
    assert!(
        addrs.contains_key(&user_target("answer")),
        "the defined target"
    );
    assert!(
        !addrs.contains_key(&user_target("missing")),
        "a target with no symbol in the object is absent"
    );
}
