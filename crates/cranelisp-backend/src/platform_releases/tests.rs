use std::collections::{BTreeSet, HashMap};

use cranelisp_intrinsics::alloc::{HeapAdt, alloc_with_rc, is_live};
use cranelisp_types::{
    ConcreteType, FQTypeName, HeapHeader, SchedulingClass, Scheme, Symbol, TypeName, Visibility,
    drop_glue_symbol_name,
};

use super::*;
use crate::jit::Jit;
use crate::test_support::{install_adt_fixture, make_object_module, raw_string};

fn type_at(module: &str, name: &str, args: Vec<Type>) -> Type {
    Type::ADT(
        FQTypeName::new(ModuleFullPath::from(module), TypeName::from(name)),
        args,
    )
}

fn label() -> Type {
    type_at("shapes", "Label", vec![])
}

fn point() -> Type {
    type_at("shapes", "Point", vec![])
}

fn bag() -> Type {
    type_at("shapes", "Bag", vec![])
}

fn color() -> Type {
    type_at("shapes", "Color", vec![])
}

fn option_of(arg: Type) -> Type {
    type_at("core", "Option", vec![arg])
}

fn box_of(arg: Type) -> Type {
    type_at("user", "Box", vec![arg])
}

fn concrete(ty: &Type) -> ConcreteType {
    ConcreteType::from_type(ty).expect("a concrete fixture type")
}

/// The fixture universe:
///
/// - `shapes/Label`: `MkLabel [String]`, owning, with a heap field;
/// - `shapes/Point`: `MkPoint [Int Int]`, owning, scalar fields;
/// - `shapes/Bag`: `MkBag [(Vec shapes/Item)]`, so `Item` is reached only
///   through a `Vec`;
/// - `shapes/Item`: `MkItem [Int]`;
/// - `shapes/Color`: `Red | Green`, every variant field-less;
/// - `core/Option a`: `None | Some a`;
/// - `user/Box a`: `MkBox a`.
fn universe() -> DashMap<ModuleFullPath, SymbolTable> {
    let tables = DashMap::new();
    let shapes = ModuleFullPath::from("shapes");
    let mut table = SymbolTable::new(shapes.clone());
    install_adt_fixture(
        &mut table,
        &shapes,
        "Label",
        &[],
        vec![("MkLabel", 0, vec![Type::String], vec![])],
    );
    install_adt_fixture(
        &mut table,
        &shapes,
        "Point",
        &[],
        vec![("MkPoint", 0, vec![Type::Int, Type::Int], vec![])],
    );
    install_adt_fixture(
        &mut table,
        &shapes,
        "Item",
        &[],
        vec![("MkItem", 0, vec![Type::Int], vec![])],
    );
    install_adt_fixture(
        &mut table,
        &shapes,
        "Bag",
        &[],
        vec![(
            "MkBag",
            0,
            vec![type_at(
                "primitives",
                "Vec",
                vec![type_at("shapes", "Item", vec![])],
            )],
            vec![],
        )],
    );
    install_adt_fixture(
        &mut table,
        &shapes,
        "Color",
        &[],
        vec![("Red", 0, vec![], vec![]), ("Green", 1, vec![], vec![])],
    );
    tables.insert(shapes, table);

    let core = ModuleFullPath::from("core");
    let mut table = SymbolTable::new(core.clone());
    install_adt_fixture(
        &mut table,
        &core,
        "Option",
        &["a"],
        vec![
            ("None", 0, vec![], vec![Type::Var(0)]),
            ("Some", 1, vec![Type::Var(0)], vec![Type::Var(0)]),
        ],
    );
    tables.insert(core, table);

    let user = ModuleFullPath::from("user");
    let mut table = SymbolTable::new(user.clone());
    install_adt_fixture(
        &mut table,
        &user,
        "Box",
        &["a"],
        vec![("MkBox", 0, vec![Type::Var(0)], vec![Type::Var(0)])],
    );
    tables.insert(user, table);
    tables
}

fn unit() -> ModuleFullPath {
    ModuleFullPath::from("platform.shapes")
}

/// A `shapes/Label` block holding a fresh String, at `count`, as the host
/// allocator builds it. Returns the block and the string.
fn label_block(count: i64) -> (i64, i64) {
    let text = raw_string("label");
    let block = alloc_with_rc(HeapAdt::payload_size(1));
    // SAFETY: `block` is a fresh allocation with room for a tag and one field.
    unsafe {
        *(block.add(HeapHeader::RC_OFFSET as usize) as *mut i64) = count;
        *(block.add(HeapAdt::TAG_OFFSET as usize) as *mut i64) = 0;
        *(block.add(HeapAdt::field_offset(0) as usize) as *mut i64) = text;
    }
    (block as i64, text)
}

fn release_at(artifact: &DropGlueArtifact) -> extern "C" fn(i64) {
    let address = artifact
        .jit_address
        .expect("a JIT module gives each release an address");
    // SAFETY: the artifact is canonical glue, declared `extern "C" fn(i64)`,
    // and the caller keeps its JIT alive while it calls.
    unsafe { std::mem::transmute::<usize, extern "C" fn(i64)>(address) }
}

/// Release a fresh Label block at a count of one through `release`: both the
/// block and its string are freed.
fn assert_frees_label(release: extern "C" fn(i64)) {
    let (block, text) = label_block(1);
    let before = cranelisp_intrinsics::dealloc_count();
    release(block);
    assert_eq!(
        cranelisp_intrinsics::dealloc_count() - before,
        2,
        "the release frees the block and its string"
    );
    assert!(!is_live(block as usize), "the block is freed");
    assert!(!is_live(text as usize), "the string is freed");
}

// spec: design/backend/platform-releases.md §7 cell 1 — each release key is a
//       key of the parsed schema artifact, byte-equal, for a bare ADT, an
//       applied instantiation, an instantiation with an applied argument and
//       a type reached only through a Vec. Control: the all-nullary type is in
//       the schema with no release, and every other entry has one.
#[test]
fn release_keys_are_the_parsed_schema_keys() {
    let tables = universe();
    let roots = [
        label(),
        option_of(point()),
        option_of(option_of(label())),
        bag(),
        color(),
    ];
    let mut module = make_object_module();
    let releases = compile_releases(&unit(), &roots, &tables, &mut module).expect("releases");

    let schema =
        cranelisp_platform::Schema::parse(&crate::schema::generate_schema(&tables, &roots))
            .expect("the generator's artifact parses");
    for key in releases.keys() {
        let shape = schema
            .lookup_type(key)
            .unwrap_or_else(|| panic!("release key {key} is not a schema key"));
        assert_eq!(&shape.key, key, "the parser's key is byte-equal");
    }

    assert!(schema.lookup_type("shapes/Color").is_some());
    let expected: BTreeSet<&str> = [
        "shapes/Label",
        "shapes/Point",
        "shapes/Bag",
        "shapes/Item",
        "(core/Option shapes/Point)",
        "(core/Option shapes/Label)",
        "(core/Option (core/Option shapes/Label))",
    ]
    .into_iter()
    .collect();
    assert_eq!(
        releases.keys().map(String::as_str).collect::<BTreeSet<_>>(),
        expected,
        "every owning entry has a release; the all-nullary type has none"
    );
    for key in &expected {
        assert!(schema.lookup_type(key).is_some(), "{key} is a schema entry");
    }
}

// spec: design/backend/platform-releases.md §7 cell 2 — a release entered at a
//       count of one frees the block and its String field. Control: at a count
//       of two it decrements to one and frees nothing.
#[test]
fn release_frees_transitively_entered_at_one() {
    let tables = universe();
    let mut jit = Jit::new(&tables).expect("jit");
    let releases =
        compile_releases(&unit(), &[label()], &tables, jit.jit_module()).expect("releases");
    let release = release_at(&releases["shapes/Label"]);

    assert_frees_label(release);

    let (block, text) = label_block(2);
    let before = cranelisp_intrinsics::dealloc_count();
    release(block);
    assert_eq!(
        cranelisp_intrinsics::dealloc_count(),
        before,
        "at a count of two nothing is freed"
    );
    assert!(is_live(block as usize) && is_live(text as usize));
    // SAFETY: `block` is live with a count of one.
    let count =
        unsafe { *((block as *const u8).add(HeapHeader::RC_OFFSET as usize) as *const i64) };
    assert_eq!(count, 1, "the release decremented the count");
    release(block);
    assert!(!is_live(block as usize) && !is_live(text as usize));
}

// spec: design/backend/platform-releases.md §7 cell 3 — the same roots on an
//       object module export each owning key's glue under
//       `drop_glue_symbol_name(unit, T)`, the set the JIT run returns, and
//       define no GOT data symbol.
#[test]
fn object_and_jit_units_agree_and_own_no_got() {
    use object::{Object, ObjectSymbol};

    let tables = universe();
    let roots = [label(), option_of(point())];
    let mut jit = Jit::new(&tables).expect("jit");
    let jit_releases =
        compile_releases(&unit(), &roots, &tables, jit.jit_module()).expect("jit releases");
    let mut module = make_object_module();
    let object_releases =
        compile_releases(&unit(), &roots, &tables, &mut module).expect("object releases");

    assert_eq!(
        jit_releases.keys().collect::<Vec<_>>(),
        object_releases.keys().collect::<Vec<_>>()
    );
    for (key, ty) in [
        ("shapes/Label", label()),
        ("shapes/Point", point()),
        ("(core/Option shapes/Point)", option_of(point())),
    ] {
        let symbol = drop_glue_symbol_name(&unit(), &concrete(&ty));
        assert_eq!(object_releases[key].symbol, symbol, "{key}");
        assert_eq!(jit_releases[key].symbol, symbol, "{key}");
        assert!(object_releases[key].jit_address.is_none());
        assert!(jit_releases[key].jit_address.is_some());
    }

    let bytes = module.finish().emit().expect("emit");
    let file = object::File::parse(&*bytes).expect("parse");
    for artifact in object_releases.values() {
        assert!(
            file.symbols()
                .any(|s| s.name().ok() == Some(artifact.symbol.as_ref())
                    && s.is_definition()
                    && s.is_global()),
            "{} is an exported definition",
            artifact.symbol
        );
    }
    let got: Vec<_> = file
        .symbols()
        .filter_map(|s| s.name().ok().map(str::to_owned))
        .filter(|name| name.contains("__cranelisp_got_"))
        .collect();
    assert!(got.is_empty(), "the unit owns no GOT, found {got:?}");
}

// spec: design/backend/platform-releases.md §7 cell 4 — a root whose
//       instantiation has a function-type argument renders the placeholder and
//       is refused naming its key. Control: the same type at a concrete ADT
//       argument compiles.
#[test]
fn placeholder_key_is_refused_naming_it() {
    let tables = universe();
    let with_fn = box_of(Type::Fn(vec![Type::Int], Box::new(Type::Int)));
    let mut module = make_object_module();
    let error = compile_releases(&unit(), &[with_fn], &tables, &mut module)
        .expect_err("a placeholder key is refused");
    assert!(
        error.to_string().contains("(user/Box _)"),
        "the refusal names the key: {error}"
    );

    let mut module = make_object_module();
    let releases = compile_releases(&unit(), &[box_of(label())], &tables, &mut module)
        .expect("a concrete argument compiles");
    assert!(releases.contains_key("(user/Box shapes/Label)"));
}

// spec: design/backend/platform-releases.md §7 cell 5 — roots that reach only
//       scalars and all-nullary types give an empty result without error.
#[test]
fn nothing_to_release_is_an_empty_result() {
    let tables = universe();
    let mut jit = Jit::new(&tables).expect("jit");
    let releases = compile_releases(
        &unit(),
        &[color(), Type::Int, option_of(color())],
        &tables,
        jit.jit_module(),
    )
    .expect("no error");
    assert_eq!(
        releases.keys().collect::<Vec<_>>(),
        vec!["(core/Option shapes/Color)"],
        "only the Option over Color owns a block"
    );

    let mut jit = Jit::new(&tables).expect("jit");
    let releases = compile_releases(&unit(), &[color(), Type::Int], &tables, jit.jit_module())
        .expect("no error");
    assert!(releases.is_empty());
}

// spec: design/backend/platform-releases.md §7 cell 6 and §3.1 — one unit path
//       compiled into two JIT modules: both finalise, their addresses differ,
//       each frees a block, and the second still frees after the first JIT is
//       dropped. Control: two definitions under one glue symbol in one module
//       are refused, so names do collide where a namespace is shared.
#[test]
fn one_unit_path_in_two_jit_modules_does_not_collide() {
    let tables = universe();
    let mut first = Jit::new(&tables).expect("jit");
    let mut second = Jit::new(&tables).expect("jit");
    let first_releases =
        compile_releases(&unit(), &[label()], &tables, first.jit_module()).expect("first");
    let second_releases =
        compile_releases(&unit(), &[label()], &tables, second.jit_module()).expect("second");
    assert_eq!(
        first_releases["shapes/Label"].symbol,
        second_releases["shapes/Label"].symbol
    );
    assert_ne!(
        first_releases["shapes/Label"].jit_address,
        second_releases["shapes/Label"].jit_address
    );

    assert_frees_label(release_at(&first_releases["shapes/Label"]));
    assert_frees_label(release_at(&second_releases["shapes/Label"]));
    drop(first);
    assert_frees_label(release_at(&second_releases["shapes/Label"]));

    let mut shared = Jit::new(&tables).expect("jit");
    compile_releases(&unit(), &[label()], &tables, shared.jit_module()).expect("first unit");
    let error = compile_releases(&unit(), &[label()], &tables, shared.jit_module())
        .expect_err("a second definition in one namespace is refused");
    assert!(
        error.to_string().contains("Duplicate definition"),
        "refused as a duplicate: {error}"
    );
}

fn install_effect(table: &mut SymbolTable, slot: usize, name: &str, ty: Type) {
    table
        .install_platform(
            Symbol::from(name),
            Scheme {
                type_vars: vec![],
                constraints: HashMap::new(),
                ty,
            },
            vec![Symbol::from("x")],
            None,
            0,
            SchedulingClass::Sequential,
            false,
            slot,
            Visibility::Public,
        )
        .expect("install platform-effect fixture");
}

// spec: design/arch/platform-interface.md §5.7 and design/backend/platform-releases.md
//       §2 — the public entry reads its roots from the platform's own table:
//       every ADT a platform effect names, and what they reach, has a release
//       under the platform's path.
#[test]
fn public_entry_takes_its_roots_from_the_platform_table() {
    let tables = universe();
    let platform = unit();
    let mut table = SymbolTable::new(platform.clone());
    install_effect(
        &mut table,
        0,
        "label-length",
        Type::Fn(vec![label()], Box::new(Type::Int)),
    );
    install_effect(
        &mut table,
        1,
        "maybe-point",
        Type::Fn(vec![Type::Int], Box::new(option_of(point()))),
    );
    tables.insert(platform.clone(), table);

    let mut module = make_object_module();
    let releases =
        crate::compile_platform_releases(&platform, &tables, &mut module).expect("releases");
    assert_eq!(
        releases.keys().map(String::as_str).collect::<Vec<_>>(),
        vec!["(core/Option shapes/Point)", "shapes/Label", "shapes/Point"]
    );
    assert_eq!(
        releases["shapes/Label"].symbol,
        drop_glue_symbol_name(&platform, &concrete(&label()))
    );
}

// spec: design/backend/platform-releases.md §5 — a refusal is
//       `CompilationError::ModuleFailed` naming the platform, its cause naming
//       the key; a platform with no table is refused the same way.
#[test]
fn public_entry_refuses_as_the_platform_module() {
    let tables = universe();
    let platform = unit();
    let mut table = SymbolTable::new(platform.clone());
    install_effect(
        &mut table,
        0,
        "box-fn",
        Type::Fn(
            vec![box_of(Type::Fn(vec![Type::Int], Box::new(Type::Int)))],
            Box::new(Type::Int),
        ),
    );
    tables.insert(platform.clone(), table);

    let mut module = make_object_module();
    match crate::compile_platform_releases(&platform, &tables, &mut module) {
        Err(crate::CompilationError::ModuleFailed { module, cause, .. }) => {
            assert_eq!(module, platform);
            assert!(cause.contains("(user/Box _)"), "names the key: {cause}");
        }
        other => panic!("expected ModuleFailed, got {other:?}"),
    }

    let absent = ModuleFullPath::from("platform.absent");
    let mut module = make_object_module();
    match crate::compile_platform_releases(&absent, &tables, &mut module) {
        Err(crate::CompilationError::ModuleFailed { module, .. }) => assert_eq!(module, absent),
        other => panic!("expected ModuleFailed, got {other:?}"),
    }
}
