use super::*;
use cranelisp_types::{FQTypeName, Scheme, Symbol, Type, TypeDefInfo, TypeName};

const TEST_MOD: &str = "test";

/// A constructor spec for test fixtures: name, tag, and field count.
struct CtorSpec {
    name: &'static str,
    tag: usize,
    field_count: usize,
}

/// Test helper: create an FQTypeName in a "test" module.
fn test_fqtn(name: &str) -> FQTypeName {
    FQTypeName::new(ModuleFullPath::from(TEST_MOD), TypeName::from(name))
}

/// Helper: nullary constructor spec (no fields).
fn nullary_ctor(name: &'static str, tag: usize) -> CtorSpec {
    CtorSpec {
        name,
        tag,
        field_count: 0,
    }
}

/// Helper: data constructor spec with the given field count.
fn data_ctor(name: &'static str, tag: usize, field_count: usize) -> CtorSpec {
    CtorSpec {
        name,
        tag,
        field_count,
    }
}

/// Build a constructor `Def` entry under the ctor-as-Def shape.
/// `type_def` is `Some(..)` for a single-ctor product type (the ctor IS
/// its own type — S79 Option 3a dual facet), `None` for sum/enum ctors.
fn install_ctor(
    table: &mut SymbolTable,
    type_fqtn: &FQTypeName,
    spec: &CtorSpec,
    type_def: Option<Box<TypeDefInfo>>,
) {
    let scheme = Scheme {
        type_vars: vec![],
        constraints: std::collections::HashMap::new(),
        ty: Type::ADT(type_fqtn.clone(), vec![]),
    };
    crate::test_support::install_ctor_fixture(
        table,
        Symbol::from(spec.name),
        scheme,
        (0..spec.field_count)
            .map(|i| Symbol::from(format!("f{i}")))
            .collect(),
        type_fqtn.clone(),
        spec.tag,
        spec.field_count,
        type_def,
        None,
        None,
    );
}

/// Build a DashMap with a single module, mirroring the production
/// registration shape (S79 Option 3a, `cranelisp-typecheck::adt`):
/// every constructor — sum, enum, OR product — is a got-slotted
/// `ModuleEntry::Def { kind: DefKind::Constructor { .. }, .. }`. For a
/// **product type** (single constructor whose name equals the type name)
/// that `Def` ALSO carries the type facet `type_def: Some(TypeDefInfo)`
/// and IS the `type_name` key — there is no separate `TypeDef` entry, and
/// the prior `constructor_scheme`-smuggling `TypeDef` is retired. For
/// sum/enum types each ctor `Def` is keyed distinctly and a separate
/// `ModuleEntry::TypeDef` is inserted under the type name.
fn tables_with_type(
    type_name: &str,
    type_params: &[&str],
    ctors: &[CtorSpec],
) -> dashmap::DashMap<ModuleFullPath, SymbolTable> {
    let tables: dashmap::DashMap<ModuleFullPath, SymbolTable> = dashmap::DashMap::new();
    let mut st = SymbolTable::new(ModuleFullPath::from(TEST_MOD));
    let fqtn = test_fqtn(type_name);

    let info = TypeDefInfo {
        name: fqtn.clone(),
        type_params: type_params.iter().map(|s| Symbol::from(*s)).collect(),
        constructors: ctors.iter().map(|c| Symbol::from(c.name)).collect(),
    };

    let is_product = ctors.len() == 1 && ctors[0].name == type_name;

    // Insert ctor Defs. The product ctor carries its type facet and IS the
    // type-name key; sum/enum ctors carry `type_def: None`.
    for spec in ctors {
        let type_def = if is_product {
            Some(Box::new(info.clone()))
        } else {
            None
        };
        install_ctor(&mut st, &fqtn, spec, type_def);
    }

    // Sum/enum: a separate `TypeDef` entry under the type name. A product
    // type needs NONE — its got-slotted ctor `Def` already answers as the
    // type via its `type_def` facet.
    if !is_product {
        crate::test_support::install_type_fixture(&mut st, Symbol::from(type_name), info);
    }
    tables.insert(ModuleFullPath::from(TEST_MOD), st);
    tables
}

/// Tables that record no module: every ADT outside the ABI-layout types is
/// refused against them.
fn no_tables() -> dashmap::DashMap<ModuleFullPath, SymbolTable> {
    dashmap::DashMap::new()
}

// --- Primitive types (no tables needed) ---

// Build a concrete ADT `ConcreteType` from a test type name + concrete args.
fn cadt(name: &str, args: Vec<ConcreteType>) -> ConcreteType {
    ConcreteType::ADT(test_fqtn(name), args)
}

#[test]
fn test_primitives_never_heap() {
    assert_eq!(
        HeapCategory::classify(&ConcreteType::Int, &no_tables()),
        Some(HeapCategory::NeverHeap)
    );
    assert_eq!(
        HeapCategory::classify(&ConcreteType::Bool, &no_tables()),
        Some(HeapCategory::NeverHeap)
    );
    assert_eq!(
        HeapCategory::classify(&ConcreteType::Float, &no_tables()),
        Some(HeapCategory::NeverHeap)
    );
}

#[test]
fn test_string_always_heap() {
    assert_eq!(
        HeapCategory::classify(&ConcreteType::String, &no_tables()),
        Some(HeapCategory::AlwaysHeap)
    );
}

#[test]
fn test_fn_always_heap() {
    let fn_ty = ConcreteType::Fn(vec![ConcreteType::Int], Box::new(ConcreteType::Int));
    assert_eq!(
        HeapCategory::classify(&fn_ty, &no_tables()),
        Some(HeapCategory::AlwaysHeap)
    );
}

// S84 Phase 3 (concrete-boundary-type.md §3.1, FIXME 0391). `classify` now
// takes a `ConcreteType` — there is NO `Var` and NO `TyConApp` variant, so
// the old `test_var_*` / `test_tyconapp_*` / `(Option Var)` / `(Vec Var)`
// backstop-deferred cases are **structurally inexpressible**: you cannot
// construct a `ConcreteType::Var` to hand to `classify` (the migration's
// whole proof — `cargo check` rejects `ConcreteType::Var(0)` at compile time).
// The four behavioural `Var`-guards collapsed to that one structural property;
// §3.11.1 ambiguity is caught upstream at typecheck + `MonoExpr::from_expr`,
// never at this seam.

// --- ADT with tables: enum-only (all nullary) ---

#[test]
fn test_enum_only_adt_never_heap() {
    // (deftype Color Red Green Blue)
    let tables = tables_with_type(
        "Color",
        &[],
        &[
            nullary_ctor("Red", 0),
            nullary_ctor("Green", 1),
            nullary_ctor("Blue", 2),
        ],
    );
    let color = cadt("Color", vec![]);
    assert_eq!(
        HeapCategory::classify(&color, &tables),
        Some(HeapCategory::NeverHeap),
    );
}

// --- ADT with tables: all data constructors ---

#[test]
fn test_data_only_adt_always_heap() {
    // (deftype Wrapper [:Int val]) — monomorphic product with data constructor
    // This is the F-2 bug case: was incorrectly NeverHeap
    let tables = tables_with_type("Wrapper", &[], &[data_ctor("Wrapper", 0, 1)]);
    let wrapper = cadt("Wrapper", vec![]);
    assert_eq!(
        HeapCategory::classify(&wrapper, &tables),
        Some(HeapCategory::AlwaysHeap),
    );
}

#[test]
fn test_product_type_always_heap() {
    // (deftype IPoint [:Int x :Int y]) — product type
    let tables = tables_with_type("IPoint", &[], &[data_ctor("IPoint", 0, 2)]);
    let point = cadt("IPoint", vec![]);
    assert_eq!(
        HeapCategory::classify(&point, &tables),
        Some(HeapCategory::AlwaysHeap),
    );
}

// --- ADT with tables: mixed constructors ---

// regression: KEPT path (FIXME 0375/0379). A type-KNOWN `Mixed` ADT with NO
// free var (`is_representation_undetermined()` is FALSE) still classifies as
// `Mixed` and keeps its sound `<1024` nullary-tag discrimination guard — it
// must NOT be swept into the widened panic. This is the `(true,true)` ctor
// shape → `Mixed` → `emit_rc_*_guarded` chain that must stay intact.
#[test]
fn test_mixed_adt_with_tables() {
    // (deftype (Option a) None (Some [:a val]))
    let tables = tables_with_type(
        "Option",
        &["a"],
        &[nullary_ctor("None", 0), data_ctor("Some", 1, 1)],
    );
    let option_int = cadt("Option", vec![ConcreteType::Int]);
    assert_eq!(
        HeapCategory::classify(&option_int, &tables),
        Some(HeapCategory::Mixed),
    );
}

// --- ADT with tables: parameterized but only nullary ---

#[test]
fn test_phantom_type_never_heap() {
    // (deftype (Phantom a) PhantomVal) — parameterized, but only nullary constructor
    // This was incorrectly Mixed with the old heuristic
    let tables = tables_with_type("Phantom", &["a"], &[nullary_ctor("PhantomVal", 0)]);
    let phantom = cadt("Phantom", vec![ConcreteType::Int]);
    assert_eq!(
        HeapCategory::classify(&phantom, &tables),
        Some(HeapCategory::NeverHeap),
    );
}

// --- ADT with tables: unknown type (not in tables) ---

// spec: design/backend/sum-representation.md §1, §3 (NEGATIVE) — a type its
// module's table does not record has no case, so it has no category: the
// classifier refuses rather than choosing one.
#[test]
fn test_unknown_adt_is_refused_neg() {
    let tables = no_tables();
    let unknown = cadt("Unknown", vec![]);
    assert_eq!(HeapCategory::classify(&unknown, &tables), None);
}

// --- Vec type (built-in, always heap) ---

#[test]
fn test_vec_always_heap_with_tables() {
    let tables: dashmap::DashMap<ModuleFullPath, SymbolTable> = dashmap::DashMap::new();
    let vec_str = ConcreteType::ADT(
        FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("Vec")),
        vec![ConcreteType::String],
    );
    assert_eq!(
        HeapCategory::classify(&vec_str, &tables),
        Some(HeapCategory::AlwaysHeap),
    );
}

// ---------------------------------------------------------------------------
// One-word single-constructor products are heap values.
//
// spec: design/backend/ownership-codegen.md §7 — after value flattening's
// retirement (packet row D4), a product that `cranelisp_types::value_layout`
// admits classifies like any other single-data-constructor ADT. These fixtures
// build faithful constructor schemes (`Type::Fn(field_types, ADT)`), the shape
// `value_layout` reads, so a classifier that still consulted the predicate would
// see each type as admitted.
// ---------------------------------------------------------------------------

/// Insert a single-constructor **product** type with a faithful `Type::Fn`
/// constructor scheme (field types → ADT). Multiple calls compose into one
/// table so nested value types resolve.
fn insert_product_typed(st: &mut SymbolTable, type_name: &str, field_types: Vec<Type>) {
    let fqtn = test_fqtn(type_name);
    let info = TypeDefInfo {
        name: fqtn.clone(),
        type_params: vec![],
        constructors: vec![Symbol::from(type_name)],
    };
    let field_count = field_types.len();
    // Faithful ctor scheme: `field_types -> ADT` (a nullary product's scheme is
    // the ADT directly, matching production / `value_layout`'s reader).
    let scheme_ty = if field_count == 0 {
        Type::ADT(fqtn.clone(), vec![])
    } else {
        Type::Fn(field_types, Box::new(Type::ADT(fqtn.clone(), vec![])))
    };
    crate::test_support::install_ctor_fixture(
        st,
        Symbol::from(type_name),
        Scheme {
            type_vars: vec![],
            constraints: std::collections::HashMap::new(),
            ty: scheme_ty,
        },
        (0..field_count)
            .map(|i| Symbol::from(format!("f{i}")))
            .collect(),
        fqtn,
        0,
        field_count,
        Some(Box::new(info)),
        None,
        None,
    );
}

fn product_tables(specs: &[(&str, Vec<Type>)]) -> dashmap::DashMap<ModuleFullPath, SymbolTable> {
    let tables: dashmap::DashMap<ModuleFullPath, SymbolTable> = dashmap::DashMap::new();
    let mut st = SymbolTable::new(ModuleFullPath::from(TEST_MOD));
    for (name, fts) in specs {
        insert_product_typed(&mut st, name, fts.clone());
    }
    tables.insert(ModuleFullPath::from(TEST_MOD), st);
    tables
}

// The `(Cell [:Int value])` shape `value_layout` admits is a heap object.
#[test]
fn test_one_word_scalar_wrapper_is_heap() {
    let tables = product_tables(&[("Cell", vec![Type::Int])]);
    let cell = cadt("Cell", vec![]);
    assert!(cranelisp_types::value_layout(&cell, Some(&tables)).is_some());
    assert_eq!(
        HeapCategory::classify(&cell, &tables),
        Some(HeapCategory::AlwaysHeap),
    );
}

// A single-field wrapper over another admitted wrapper is a heap object too.
#[test]
fn test_nested_one_word_wrapper_is_heap() {
    let tables = product_tables(&[
        ("Cell", vec![Type::Int]),
        ("Outer", vec![Type::ADT(test_fqtn("Cell"), vec![])]),
    ]);
    let outer = cadt("Outer", vec![]);
    assert!(cranelisp_types::value_layout(&outer, Some(&tables)).is_some());
    assert_eq!(
        HeapCategory::classify(&outer, &tables),
        Some(HeapCategory::AlwaysHeap),
    );
}

// Control: a heap-typed field (String) was never admitted and is a heap object.
#[test]
fn test_heap_field_wrapper_is_heap() {
    let tables = product_tables(&[("Boxed", vec![Type::String])]);
    assert_eq!(
        HeapCategory::classify(&cadt("Boxed", vec![]), &tables),
        Some(HeapCategory::AlwaysHeap),
    );
}

// Control: a two-word product was never admitted and is a heap object.
#[test]
fn test_two_word_product_is_heap() {
    let tables = product_tables(&[("Pair2", vec![Type::Int, Type::Int])]);
    assert_eq!(
        HeapCategory::classify(&cadt("Pair2", vec![]), &tables),
        Some(HeapCategory::AlwaysHeap),
    );
}

// Negative: a fieldless single-constructor product is a bare tag, not a heap
// object.
#[test]
fn test_zero_word_product_is_never_heap_neg() {
    let tables = product_tables(&[("UnitLike", vec![])]);
    assert_eq!(
        HeapCategory::classify(&cadt("UnitLike", vec![]), &tables),
        Some(HeapCategory::NeverHeap),
    );
}

// `(P [:U u])` with `U` nullary holds a field, so it is a heap object even
// though its payload carries no information.
#[test]
fn test_zero_word_field_product_is_heap() {
    let tables = product_tables(&[
        ("U", vec![]),
        ("P", vec![Type::ADT(test_fqtn("U"), vec![])]),
    ]);
    assert_eq!(
        HeapCategory::classify(&cadt("P", vec![]), &tables),
        Some(HeapCategory::AlwaysHeap),
    );
}

// `(M [:Int x :U u])`: two fields across one word is a heap object.
#[test]
fn test_multi_field_one_word_product_is_heap() {
    let tables = product_tables(&[
        ("U", vec![]),
        ("M", vec![Type::Int, Type::ADT(test_fqtn("U"), vec![])]),
    ]);
    assert_eq!(
        HeapCategory::classify(&cadt("M", vec![]), &tables),
        Some(HeapCategory::AlwaysHeap),
    );
}

// ---------------------------------------------------------------------------
// The category is the type's case (`design/backend/sum-representation.md` §3).
// ---------------------------------------------------------------------------

fn primitives_adt(name: &str, args: Vec<ConcreteType>) -> ConcreteType {
    ConcreteType::ADT(
        FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from(name)),
        args,
    )
}

// spec: design/backend/sum-representation.md §3 — a type with both kinds of
// constructor whose field-less tags reach the inline limit is held as blocks,
// so every value has a count: `AlwaysHeap`, not `Mixed`. The `TagOrBlock`
// control, one tag lower, stays `Mixed`.
#[test]
fn blocks_case_is_always_heap_and_tag_or_block_is_mixed() {
    let blocks = tables_with_type(
        "Wide",
        &[],
        &[data_ctor("Held", 0, 1), nullary_ctor("Far", 1024)],
    );
    assert_eq!(
        HeapCategory::classify(&cadt("Wide", vec![]), &blocks),
        Some(HeapCategory::AlwaysHeap),
        "a Blocks type"
    );
    let tag_or_block = tables_with_type(
        "Wide",
        &[],
        &[data_ctor("Held", 0, 1), nullary_ctor("Far", 1023)],
    );
    assert_eq!(
        HeapCategory::classify(&cadt("Wide", vec![]), &tag_or_block),
        Some(HeapCategory::Mixed),
        "control: a TagOrBlock type"
    );
}

// spec: design/backend/sum-representation.md §1, §6 — `primitives/IO` and
// `primitives/Vec` are ABI-layout types identified by full identity: every
// value is a block, so neither is `Mixed`, with no table entry consulted.
#[test]
fn io_and_vec_are_always_heap_by_identity() {
    let tables = no_tables();
    assert_eq!(
        HeapCategory::classify(&primitives_adt("IO", vec![ConcreteType::Int]), &tables),
        Some(HeapCategory::AlwaysHeap),
        "IO"
    );
    assert_eq!(
        HeapCategory::classify(&primitives_adt("Vec", vec![ConcreteType::String]), &tables),
        Some(HeapCategory::AlwaysHeap),
        "Vec"
    );
}

// spec: design/backend/sum-representation.md §1 (NEGATIVE) — a user type that
// happens to be named `Vec` is not the ABI-layout type: it takes its own case.
// An enum named `Vec` is a `Tags` type and owns no heap.
#[test]
fn user_type_named_vec_takes_its_own_case_neg() {
    let tables = tables_with_type("Vec", &[], &[nullary_ctor("Lo", 0), nullary_ctor("Hi", 1)]);
    assert_eq!(
        HeapCategory::classify(&cadt("Vec", vec![]), &tables),
        Some(HeapCategory::NeverHeap),
    );
}

// spec: design/backend/sum-representation.md §1 (NEGATIVE) — a type whose
// constructor is missing from its module's table is refused, where a
// classifier from field counts would have answered from the constructors it
// found. Control: the same type with every constructor recorded resolves.
#[test]
fn type_with_an_unrecorded_constructor_is_refused_neg() {
    let resolved = tables_with_type(
        "Shape",
        &[],
        &[nullary_ctor("Dot", 0), data_ctor("Line", 1, 1)],
    );
    assert_eq!(
        HeapCategory::classify(&cadt("Shape", vec![]), &resolved),
        Some(HeapCategory::Mixed),
        "control: every constructor recorded"
    );

    let fqtn = test_fqtn("Shape");
    let mut table = SymbolTable::new(ModuleFullPath::from(TEST_MOD));
    install_ctor(&mut table, &fqtn, &nullary_ctor("Dot", 0), None);
    install_ctor(&mut table, &fqtn, &data_ctor("Line", 1, 1), None);
    let info = TypeDefInfo {
        name: fqtn,
        type_params: vec![],
        constructors: vec![
            Symbol::from("Dot"),
            Symbol::from("Line"),
            Symbol::from("Gone"),
        ],
    };
    crate::test_support::install_type_fixture(&mut table, Symbol::from("Shape"), info);
    let refused = no_tables();
    refused.insert(ModuleFullPath::from(TEST_MOD), table);
    assert_eq!(
        HeapCategory::classify(&cadt("Shape", vec![]), &refused),
        None,
        "a constructor the table does not record"
    );
}
