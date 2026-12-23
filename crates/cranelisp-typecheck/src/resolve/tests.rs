use super::*;
use cranelisp_types::ReferenceScope;
use cranelisp_types::{
    Binding, CallableOrigin, Decl, Expr, FQSymbol, FQTraitName, FQTypeName, ModuleFullPath,
    Realization, Scheme, TraitMethodRecord, TraitName, TypeDefInfo, TypeName, TypeRecord,
    Visibility,
};
use std::collections::HashMap as StdHashMap;

/// Test entry type: the unit `CodeStore` marker used in the crate's
/// other unit tests for `Binding<()>`.
type Entry = Binding<()>;

fn test_fqtn(name: &str) -> FQTypeName {
    FQTypeName::new(ModuleFullPath::from("test"), TypeName::from(name))
}

fn prim_fqtn(name: &str) -> FQTypeName {
    FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from(name))
}

/// Build an `IntrinsicType` entry carrying `ty`.
fn intrinsic_entry(ty: Type) -> Entry {
    Binding::new(
        Decl::Type(TypeRecord::Intrinsic {
            ty,
            docstring: None,
        }),
        Visibility::Public,
    )
}

/// Build a `TypeDef` entry with the given arity (type-param count).
fn typedef_entry(name: &str, arity: usize) -> Entry {
    Binding::new(
        Decl::Type(TypeRecord::Defined {
            info: TypeDefInfo {
                name: test_fqtn(name),
                type_params: (0..arity).map(|i| Symbol::from(format!("t{i}"))).collect(),
                constructors: vec![],
            },
            docstring: None,
        }),
        Visibility::Public,
    )
}

/// Build a single-ctor **product** entry: a got-slotted ctor `Def`
/// carrying the type facet (`type_def: Some(..)`), per the S79 dual-facet
/// model. The entry answers as its own type via `type_def_view_of`.
fn product_ctor_entry(name: &str, arity: usize) -> Entry {
    let info = TypeDefInfo {
        name: test_fqtn(name),
        type_params: (0..arity).map(|i| Symbol::from(format!("t{i}"))).collect(),
        constructors: vec![],
    };
    let mut table = cranelisp_types::SymbolTable::<()>::new(ModuleFullPath::from("test"));
    let body = Expr::IntLit {
        value: 0,
        span: Span::SYNTHETIC,
        inferred_type: Some(Box::new(Type::Int)),
    };
    let view = cranelisp_types::MonoDefnVariant {
        name: Symbol::from(name),
        params: vec![],
        body: cranelisp_types::MonoExpr::from_expr(
            &body,
            &StdHashMap::new(),
            &StdHashMap::new(),
            &StdHashMap::new(),
        )
        .expect("a typed literal has a view"),
        span: Span::SYNTHETIC,
        mode_summary: None,
    };
    table
        .install_concrete(
            Symbol::from(name),
            Scheme {
                type_vars: vec![],
                constraints: StdHashMap::new(),
                ty: Type::ADT(test_fqtn(name), vec![]),
            },
            vec![],
            None,
            0,
            CallableOrigin::Ctor {
                type_name: test_fqtn(name),
                tag: 0,
                field_count: 0,
                type_def: Some(Box::new(info)),
            },
            Realization::Body { view, code: None },
            None,
            vec![],
            Visibility::Public,
        )
        .unwrap();
    table.get(name).unwrap().clone()
}

/// A resolver closure backed by a small fixture map keyed on bare name.
/// Mirrors the production chain-follow's terminal-entry result without
/// needing a full `TypeCheckEnv`.
fn resolver<'a>(
    map: &'a HashMap<&'static str, Entry>,
) -> impl Fn(&TypeRef) -> Result<Vec<(Entry, FQSymbol)>, ResolveError> + 'a {
    move |r: &TypeRef| {
        Ok(map
            .get(r.name.as_ref())
            .cloned()
            .into_iter()
            .map(|entry| {
                (
                    entry,
                    FQSymbol {
                        module: ModuleFullPath::from("test"),
                        symbol: Symbol::from(r.name.as_ref()),
                    },
                )
            })
            .collect())
    }
}

fn intrinsics_map() -> HashMap<&'static str, Entry> {
    let mut m = HashMap::new();
    m.insert("Int", intrinsic_entry(Type::Int));
    m.insert("Bool", intrinsic_entry(Type::Bool));
    m.insert("Float", intrinsic_entry(Type::Float));
    m.insert("String", intrinsic_entry(Type::String));
    m
}

fn named(name: &str) -> TypeExpr {
    TypeExpr::Named(TypeRef::new(
        None,
        TypeName::from(name),
        ReferenceScope::Enclosing,
    ))
}

fn trait_method_entry(name: &str) -> Entry {
    Binding::new(
        Decl::TraitMethod({
            let trait_name =
                FQTraitName::new(ModuleFullPath::from("traits"), TraitName::from(name));
            let receiver = 0;
            TraitMethodRecord::new(
                Scheme {
                    type_vars: vec![receiver],
                    constraints: StdHashMap::from([(
                        receiver,
                        vec![cranelisp_types::TraitBound {
                            trait_name: trait_name.clone(),
                            binding: None,
                        }],
                    )]),
                    ty: Type::Fn(vec![Type::Var(receiver)], Box::new(Type::Int)),
                },
                receiver,
                vec![Symbol::from("x")],
                None,
                trait_name,
            )
            .expect("the scheme quantifies and bounds its receiver")
        }),
        Visibility::Public,
    )
}

// spec: 03-types §3.9.3; design use-site-candidate-selection §3.2 — type
// syntax filters non-type declarations before applying candidate cardinality.
#[test]
fn named_type_ignores_same_spelling_trait_method_candidate() {
    let candidates = |_name: &TypeRef| {
        Ok(vec![
            (
                trait_method_entry("Named"),
                FQSymbol {
                    module: ModuleFullPath::from("traits"),
                    symbol: Symbol::from("Named"),
                },
            ),
            (
                typedef_entry("Named", 0),
                FQSymbol {
                    module: ModuleFullPath::from("types"),
                    symbol: Symbol::from("Named"),
                },
            ),
        ])
    };
    let ctx = TypeExprCtx {
        module: &ModuleFullPath::from("test"),
        qualified_home: &|_| None,
        resolve_candidates: &candidates,
        mint_free_var: None,
        self_type: None,
        self_params: &[],
        con_vars: ConVars::None,
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    };
    let got =
        resolve_type_expr(&named("Named"), &mut HashMap::new(), &ctx, Span::SYNTHETIC).unwrap();
    assert_eq!(got, Type::ADT(test_fqtn("Named"), vec![]));
}

// design use-site-candidate-selection §3.2 — cardinality remains ambiguous
// when multiple candidates survive the type-role filter.
#[test]
fn named_type_reports_all_same_spelling_type_candidates() {
    let candidates = |_name: &TypeRef| {
        Ok(vec![
            (
                typedef_entry("Named", 0),
                FQSymbol {
                    module: ModuleFullPath::from("a"),
                    symbol: Symbol::from("Named"),
                },
            ),
            (
                typedef_entry("Named", 0),
                FQSymbol {
                    module: ModuleFullPath::from("b"),
                    symbol: Symbol::from("Named"),
                },
            ),
        ])
    };
    let ctx = TypeExprCtx {
        module: &ModuleFullPath::from("test"),
        qualified_home: &|_| None,
        resolve_candidates: &candidates,
        mint_free_var: None,
        self_type: None,
        self_params: &[],
        con_vars: ConVars::None,
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    };
    let error = resolve_type_expr(&named("Named"), &mut HashMap::new(), &ctx, Span::SYNTHETIC)
        .unwrap_err()
        .expect_resolve();
    let ResolveError::Ambiguous { candidates, .. } = error else {
        panic!("expected filtered type ambiguity");
    };
    assert_eq!(
        candidates
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>(),
        ["a/Named", "b/Named"]
    );
}

/// FIXME 0590 compatibility shim: the former 5-arg `resolve_type_expr`
/// `(resolve_terminal, mint_free_var)` params collapsed into a
/// [`TypeExprCtx`]. These tests exercise the ctx-None regime (no `Self`, no
/// con-vars — the deftype/annotation/platform contexts); the sig-context
/// arms (`Self`, HKT con-vars, the tightening) are covered by the dedicated
/// tests at the end of this module.
fn resolve_via(
    texpr: &TypeExpr,
    var_map: &mut HashMap<Symbol, TypeId>,
    resolve_candidates: &dyn Fn(&TypeRef) -> Result<Vec<(Entry, FQSymbol)>, ResolveError>,
    mint_free_var: Option<&dyn Fn() -> TypeId>,
    span: Span,
) -> Result<Type, ResolveError> {
    let ctx = TypeExprCtx {
        module: &ModuleFullPath::from("test"),
        qualified_home: &|_| None,
        resolve_candidates,
        mint_free_var,
        self_type: None,
        self_params: &[],
        con_vars: ConVars::None,
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    };
    resolve_type_expr(texpr, var_map, &ctx, span).map_err(TypeExprError::expect_resolve)
}

// spec: 03-types §3.1 — resolve primitive type names to bare Type values
#[test]
fn test_resolve_primitives() {
    let mut var_map = HashMap::new();
    let map = intrinsics_map();
    let r = resolver(&map);
    let span = Span::SYNTHETIC;

    for (name, expected) in [
        ("Int", Type::Int),
        ("Bool", Type::Bool),
        ("Float", Type::Float),
        ("String", Type::String),
    ] {
        assert_eq!(
            resolve_via(&named(name), &mut var_map, &r, None, span).unwrap(),
            expected
        );
    }
}

// spec: 03-types §3.1 — intrinsic FQ identity does not leak into the bare
// resolved Type (regression: a prior `KnownTypeKind::Intrinsic.fqtn` field
// was dead — the resolved value is the bare variant, never an ADT wrap).
#[test]
fn test_intrinsic_resolves_to_bare_not_adt() {
    let mut var_map = HashMap::new();
    let mut map = intrinsics_map();
    // Even with an FQ home of `primitives`, resolution yields `Type::Int`.
    map.insert("Int", intrinsic_entry(Type::Int));
    let _ = prim_fqtn("Int"); // FQ identity is irrelevant to the result.
    let r = resolver(&map);

    let ty = resolve_via(&named("Int"), &mut var_map, &r, None, Span::SYNTHETIC).unwrap();
    assert_eq!(ty, Type::Int);
    assert!(!matches!(ty, Type::ADT(..)));
}

// spec: 03-types §3.9.3 — unknown type name produces error
#[test]
fn test_resolve_unknown_type() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);

    let err = resolve_via(&named("Foo"), &mut var_map, &r, None, Span::SYNTHETIC).unwrap_err();
    assert!(matches!(err, ResolveError::TypeNotFound { .. }));
}

// spec: 03-types §3.2.2 — resolve user-defined ADT name to ADT type
#[test]
fn test_resolve_user_defined_adt() {
    let mut var_map = HashMap::new();
    let mut map: HashMap<&'static str, Entry> = HashMap::new();
    map.insert("Color", typedef_entry("Color", 0));
    let r = resolver(&map);

    let ty = resolve_via(&named("Color"), &mut var_map, &r, None, Span::SYNTHETIC).unwrap();
    assert_eq!(ty, Type::ADT(test_fqtn("Color"), vec![]));
}

// spec: 03-types §3.2.1 — resolve function type expression
#[test]
fn test_resolve_fn_type() {
    let mut var_map = HashMap::new();
    let map = intrinsics_map();
    let r = resolver(&map);

    let fn_texpr = TypeExpr::FnType(vec![named("Int")], Box::new(named("Bool")));
    let ty = resolve_via(&fn_texpr, &mut var_map, &r, None, Span::SYNTHETIC).unwrap();
    assert_eq!(ty, Type::Fn(vec![Type::Int], Box::new(Type::Bool)));
}

// spec: 03-types §3.3 — resolve type variable to Var from var_map
#[test]
fn test_resolve_type_var() {
    let mut var_map = HashMap::new();
    var_map.insert(Symbol::from("a"), 42u32);
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);

    let ty = resolve_via(
        &TypeExpr::TypeVar(Symbol::from("a")),
        &mut var_map,
        &r,
        None,
        Span::SYNTHETIC,
    )
    .unwrap();
    assert_eq!(ty, Type::Var(42));
}

// spec: 03-types §3.3 — unresolved type variable produces error
#[test]
fn test_resolve_unknown_type_var() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);

    let err = resolve_via(
        &TypeExpr::TypeVar(Symbol::from("a")),
        &mut var_map,
        &r,
        None,
        Span::SYNTHETIC,
    )
    .unwrap_err();
    assert!(matches!(err, ResolveError::TypeNotFound { .. }));
}

// spec: 07-traits §7.1.1 — Self type outside trait context is error
#[test]
fn test_resolve_self_type_error() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);

    assert!(resolve_via(&TypeExpr::SelfType, &mut var_map, &r, None, Span::SYNTHETIC).is_err());
}

// spec: 03-types §3.2.2 — resolve applied type :(Option Int) to ADT
#[test]
fn test_resolve_applied_valid() {
    let mut var_map = HashMap::new();
    let mut map = intrinsics_map();
    map.insert("Option", typedef_entry("Option", 1));
    let r = resolver(&map);

    let texpr = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Option"), ReferenceScope::Enclosing),
        vec![named("Int")],
    );
    let ty = resolve_via(&texpr, &mut var_map, &r, None, Span::SYNTHETIC).unwrap();
    assert_eq!(ty, Type::ADT(test_fqtn("Option"), vec![Type::Int]));
}

// spec: 03-types §3.2.2 — applied type with wrong arity fails (both
// over- and under-application), flexing the arity gate.
#[test]
fn test_resolve_applied_arity_mismatch() {
    let mut var_map = HashMap::new();
    let mut map = intrinsics_map();
    map.insert("Option", typedef_entry("Option", 1));
    let r = resolver(&map);

    let too_many = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Option"), ReferenceScope::Enclosing),
        vec![named("Int"), named("Bool")],
    );
    assert!(matches!(
        resolve_via(&too_many, &mut var_map, &r, None, Span::SYNTHETIC).unwrap_err(),
        ResolveError::TypeNotFound { .. }
    ));

    let too_few = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Option"), ReferenceScope::Enclosing),
        vec![],
    );
    assert!(matches!(
        resolve_via(&too_few, &mut var_map, &r, None, Span::SYNTHETIC).unwrap_err(),
        ResolveError::TypeNotFound { .. }
    ));
}

// spec: 03-types §3.9.3 — applied unknown type name fails
#[test]
fn test_resolve_applied_unknown_type() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);

    let texpr = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Foo"), ReferenceScope::Enclosing),
        vec![named("Int")],
    );
    assert!(resolve_via(&texpr, &mut var_map, &r, None, Span::SYNTHETIC).is_err());
}

// spec: 03-types §3.3 — applied type with type variable argument
#[test]
fn test_resolve_applied_with_type_var() {
    let mut var_map = HashMap::new();
    var_map.insert(Symbol::from("a"), 5u32);
    let mut map = intrinsics_map();
    map.insert("Option", typedef_entry("Option", 1));
    let r = resolver(&map);

    let texpr = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Option"), ReferenceScope::Enclosing),
        vec![TypeExpr::TypeVar(Symbol::from("a"))],
    );
    let ty = resolve_via(&texpr, &mut var_map, &r, None, Span::SYNTHETIC).unwrap();
    assert_eq!(ty, Type::ADT(test_fqtn("Option"), vec![Type::Var(5)]));
}

// spec: 03-types §3.2.2 — applied type with multiple parameters validates
// arity 2 and threads both args positionally.
#[test]
fn test_resolve_applied_multi_param() {
    let mut var_map = HashMap::new();
    let mut map = intrinsics_map();
    map.insert("Either", typedef_entry("Either", 2));
    let r = resolver(&map);

    let texpr = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Either"), ReferenceScope::Enclosing),
        vec![named("Int"), named("String")],
    );
    let ty = resolve_via(&texpr, &mut var_map, &r, None, Span::SYNTHETIC).unwrap();
    assert_eq!(
        ty,
        Type::ADT(test_fqtn("Either"), vec![Type::Int, Type::String])
    );
}

// spec: 03-types §3.2.2 — a single-ctor PRODUCT type used in TYPE position
// resolves to its ADT. Its symbol-table entry is the got-slotted ctor `Def`
// carrying the type facet (S79 dual facet), NOT a `TypeDef`; resolution must
// route through `type_def_view_of` so the product type answers as a type.
#[test]
fn test_resolve_product_ctor_as_type() {
    let mut var_map = HashMap::new();
    let mut map: HashMap<&'static str, Entry> = HashMap::new();
    // `(deftype Box [:Int n])` — type-name == ctor-name == "Box".
    map.insert("Box", product_ctor_entry("Box", 0));
    let r = resolver(&map);

    let ty = resolve_via(&named("Box"), &mut var_map, &r, None, Span::SYNTHETIC).unwrap();
    assert_eq!(ty, Type::ADT(test_fqtn("Box"), vec![]));
}

// spec: 03-types §3.2.2 — applied form of a parametric single-ctor product
// type resolves with arity validation, again via the ctor `Def` type facet.
#[test]
fn test_resolve_applied_product_ctor_as_type() {
    let mut var_map = HashMap::new();
    let mut map = intrinsics_map();
    // `(deftype (Wrap a) (Wrap [:a inner]))` — product, arity 1.
    map.insert("Wrap", product_ctor_entry("Wrap", 1));
    let r = resolver(&map);

    let texpr = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Wrap"), ReferenceScope::Enclosing),
        vec![named("Int")],
    );
    let ty = resolve_via(&texpr, &mut var_map, &r, None, Span::SYNTHETIC).unwrap();
    assert_eq!(ty, Type::ADT(test_fqtn("Wrap"), vec![Type::Int]));

    // Wrong arity on a product type still fails the arity gate.
    let bad = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Wrap"), ReferenceScope::Enclosing),
        vec![named("Int"), named("Bool")],
    );
    assert!(matches!(
        resolve_via(&bad, &mut var_map, &r, None, Span::SYNTHETIC).unwrap_err(),
        ResolveError::TypeNotFound { .. }
    ));
}

/// Build the builtin `Vec` entry as it is seeded in production
/// (`src/bootstrap.rs`) and the test fixture (`builtins.rs`): a
/// `primitives/Vec` `TypeDef` declaring its one parameter, `(Vec a)`
/// (spec §3.2.7, ACT-1104).
fn builtin_vec_entry() -> Entry {
    vec_entry_with_params(vec![Symbol::from("a")])
}

/// A `primitives/Vec` `TypeDef` with the given declared parameters.
fn vec_entry_with_params(type_params: Vec<Symbol>) -> Entry {
    Binding::new(
        Decl::Type(TypeRecord::Defined {
            info: TypeDefInfo {
                name: prim_fqtn("Vec"),
                type_params,
                constructors: vec![],
            },
            docstring: Some("builtin vector type".to_string()),
        }),
        Visibility::Public,
    )
}

// spec: 03-types §3.11.1 / §3.2.7 — the builtin `Vec` resolves as an applied
// type constructor `:(Vec Int)` in annotation position by its declared
// arity, so `(id :(Vec Int) [])` (the §3.11.1 worked-example disambiguation)
// resolves.
#[test]
fn test_resolve_applied_builtin_vec_one_arg() {
    let mut var_map = HashMap::new();
    let mut map = intrinsics_map();
    map.insert("Vec", builtin_vec_entry());
    let r = resolver(&map);

    let texpr = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Vec"), ReferenceScope::Enclosing),
        vec![named("Int")],
    );
    let ty = resolve_via(&texpr, &mut var_map, &r, None, Span::SYNTHETIC).unwrap();
    assert_eq!(ty, Type::ADT(prim_fqtn("Vec"), vec![Type::Int]));
}

// spec: 03-types §3.2.7 — the builtin `Vec` requires exactly its one
// declared type argument. Zero or two args is rejected (`:Vec`/`(Vec Int Bool)`).
#[test]
fn test_resolve_applied_builtin_vec_wrong_arity() {
    let mut var_map = HashMap::new();
    let mut map = intrinsics_map();
    map.insert("Vec", builtin_vec_entry());
    let r = resolver(&map);

    let too_many = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Vec"), ReferenceScope::Enclosing),
        vec![named("Int"), named("Bool")],
    );
    assert!(matches!(
        resolve_via(&too_many, &mut var_map, &r, None, Span::SYNTHETIC).unwrap_err(),
        ResolveError::TypeNotFound { .. }
    ));

    let zero = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Vec"), ReferenceScope::Enclosing),
        vec![],
    );
    assert!(matches!(
        resolve_via(&zero, &mut var_map, &r, None, Span::SYNTHETIC).unwrap_err(),
        ResolveError::TypeNotFound { .. }
    ));
}

// spec: 03-types §3.2.7 (ACT-1104) — `primitives/Vec` takes no arity from its
// spelling: a declaration with no parameters is a nullary type like any
// other, so `:(Vec Int)` against it is refused.
#[test]
fn vec_arity_comes_from_its_declaration_not_its_name() {
    let mut var_map = HashMap::new();
    let mut map = intrinsics_map();
    map.insert("Vec", vec_entry_with_params(Vec::new()));
    let r = resolver(&map);
    let texpr = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Vec"), ReferenceScope::Enclosing),
        vec![named("Int")],
    );
    assert!(matches!(
        resolve_via(&texpr, &mut var_map, &r, None, Span::SYNTHETIC).unwrap_err(),
        ResolveError::TypeNotFound { .. }
    ));
}

// --- S109 §L.1 unit tier: written free type-var minting (spec §3.3) ---
//
// These pin the RESOLVE-layer mechanism: on a `var_map` miss in annotation
// context the resolver mints a fresh `Type::Var` and records it for
// co-reference. Whether that var is RIGID or flexible is the CALLER's
// decision (the checker; see the program-seam u1/u7 and the unify-seam u6
// cells) — the resolver only mints and records. A qualified name (`user/int`,
// contains `/`) never mints (u8).

/// A counter-backed fresh-`TypeId` allocator, standing in for the checker's
/// `fresh_var_id`. IDs start high (500) to keep them distinct from the
/// hand-picked ids used elsewhere in this module.
fn minter(start: u32) -> impl Fn() -> TypeId {
    let next = std::cell::Cell::new(start);
    move || {
        let id = next.get();
        next.set(id + 1);
        id
    }
}

// spec: 03-types §3.3 [S109] (u1 resolve-half) — a free lowercase type var
// that MISSES `var_map` mints a fresh variable when a `mint_free_var`
// allocator is supplied (annotation context), instead of erroring, and the
// minted id is recorded in `var_map`. (RIGIDITY of that var is asserted by
// the caller — see the program-seam `u1_written_param_var_is_rigid_*` cell.)
#[test]
fn u1_free_var_mints_fresh_when_allocator_present() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);
    let mint = minter(500);

    let ty = resolve_via(
        &TypeExpr::TypeVar(Symbol::from("a")),
        &mut var_map,
        &r,
        Some(&mint),
        Span::SYNTHETIC,
    )
    .unwrap();
    assert_eq!(ty, Type::Var(500));
    // The minted var is recorded for later co-reference.
    assert_eq!(var_map.get(&Symbol::from("a")).copied(), Some(500));
}

// spec: 03-types §3.3 [S109] (u2) — within ONE resolution scope (one shared
// `var_map`), the SAME identifier resolves to the SAME var (so `[:a x :a y]`
// unifies x and y), while a DISTINCT identifier gets a fresh var.
#[test]
fn u2_same_ident_same_var_distinct_ident_fresh() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);
    let mint = minter(500);

    let a1 = resolve_via(
        &TypeExpr::TypeVar(Symbol::from("a")),
        &mut var_map,
        &r,
        Some(&mint),
        Span::SYNTHETIC,
    )
    .unwrap();
    let a2 = resolve_via(
        &TypeExpr::TypeVar(Symbol::from("a")),
        &mut var_map,
        &r,
        Some(&mint),
        Span::SYNTHETIC,
    )
    .unwrap();
    let b = resolve_via(
        &TypeExpr::TypeVar(Symbol::from("b")),
        &mut var_map,
        &r,
        Some(&mint),
        Span::SYNTHETIC,
    )
    .unwrap();

    assert_eq!(a1, Type::Var(500));
    assert_eq!(a2, Type::Var(500), "repeated `a` must co-refer");
    assert_eq!(b, Type::Var(501), "`b` is a distinct, fresh var");
}

// spec: 03-types §3.3 [S109] × 05-definitions §5.1.2 (u3) — the var scope is
// the `var_map` INSTANCE. Two independent maps (as a fresh per-arity-clause
// signature receives — each clause routes through its own
// `register_defn_signature` call, which builds a fresh map) mint INDEPENDENT
// vars for the same identifier: `:a` in clause 1 is unrelated to `:a` in
// clause 2.
#[test]
fn u3_fresh_scope_per_map_instance() {
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);
    let mint = minter(500);

    let mut clause1 = HashMap::new();
    let c1 = resolve_via(
        &TypeExpr::TypeVar(Symbol::from("a")),
        &mut clause1,
        &r,
        Some(&mint),
        Span::SYNTHETIC,
    )
    .unwrap();

    let mut clause2 = HashMap::new();
    let c2 = resolve_via(
        &TypeExpr::TypeVar(Symbol::from("a")),
        &mut clause2,
        &r,
        Some(&mint),
        Span::SYNTHETIC,
    )
    .unwrap();

    assert_eq!(c1, Type::Var(500));
    assert_eq!(
        c2,
        Type::Var(501),
        "a fresh var scope mints an independent var for `a`"
    );
}

// spec: 03-types §3.3 [S109] / §3.9.3 (u4) — case discrimination. Minting is
// keyed on `TypeExpr::TypeVar` (a lowercase-leading identifier). An UNKNOWN
// uppercase-shaped name arrives as `TypeExpr::Named` and STILL errors
// `TypeNotFound` even when a `mint_free_var` allocator is present — the fix
// must not swallow genuine unknown-type errors (the over-broadening guard).
#[test]
fn u4_case_discrimination_lowercase_mints_uppercase_errors() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);
    let mint = minter(500);

    // Lowercase `TypeVar` mints.
    let mints = resolve_via(
        &TypeExpr::TypeVar(Symbol::from("a")),
        &mut var_map,
        &r,
        Some(&mint),
        Span::SYNTHETIC,
    );
    assert_eq!(mints.unwrap(), Type::Var(500));

    // Unknown uppercase `Named` still errors, mint allocator notwithstanding.
    let err = resolve_via(
        &named("Foo"),
        &mut var_map,
        &r,
        Some(&mint),
        Span::SYNTHETIC,
    )
    .unwrap_err();
    assert!(matches!(err, ResolveError::TypeNotFound { .. }));

    // …including nested inside an applied annotation `:(Option Foo)`.
    let mut m2 = intrinsics_map();
    m2.insert("Option", typedef_entry("Option", 1));
    let r2 = resolver(&m2);
    let nested = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Option"), ReferenceScope::Enclosing),
        vec![named("Foo")],
    );
    assert!(matches!(
        resolve_via(&nested, &mut var_map, &r2, Some(&mint), Span::SYNTHETIC).unwrap_err(),
        ResolveError::TypeNotFound { .. }
    ));
}

// spec: 03-types §3.3 [S109] — a free var nested in an applied annotation
// `:(Pair a a)` mints (the recursion threads the allocator + shared map), so
// both `a` positions co-refer. This is the nested-position facet of the
// single-seam fix (FV-4/FV-5).
#[test]
fn nested_applied_annotation_free_var_mints_and_corefers() {
    let mut var_map = HashMap::new();
    let mut map = intrinsics_map();
    map.insert("Pair", typedef_entry("Pair", 2));
    let r = resolver(&map);
    let mint = minter(500);

    let texpr = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("Pair"), ReferenceScope::Enclosing),
        vec![
            TypeExpr::TypeVar(Symbol::from("a")),
            TypeExpr::TypeVar(Symbol::from("a")),
        ],
    );
    let ty = resolve_via(&texpr, &mut var_map, &r, Some(&mint), Span::SYNTHETIC).unwrap();
    assert_eq!(
        ty,
        Type::ADT(test_fqtn("Pair"), vec![Type::Var(500), Type::Var(500)]),
        "both `a` positions co-refer to one minted var"
    );
}

// spec: 03-types §3.3 [S109] / §3.9.3 (u8) — a QUALIFIED lowercase name
// (`user/int`, contains `/`) is a module-qualified reference, NEVER a type
// variable (a var is a BARE lowercase identifier, §3.3). It MUST NOT mint
// even when a `mint_free_var` allocator is present — it falls to the
// `TypeNotFound` error naming the qualified string (F2/0589). Together with
// u4 (uppercase) this fences the minting rule to exactly bare-lowercase.
#[test]
fn u8_qualified_lowercase_name_does_not_mint() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);
    let mint = minter(500);

    // `:user/int` arrives (frontend-mis-tagged) as a `TypeVar` carrying the
    // full qualified string. With a mint allocator present it STILL errors.
    let err = resolve_via(
        &TypeExpr::TypeVar(Symbol::from("user/int")),
        &mut var_map,
        &r,
        Some(&mint),
        Span::SYNTHETIC,
    )
    .unwrap_err();
    assert!(matches!(err, ResolveError::TypeNotFound { .. }));
    // It was NOT minted into the scope.
    assert!(
        var_map.is_empty(),
        "a qualified name must not be recorded as a var"
    );

    // A BARE lowercase sibling in the same call DOES mint (control).
    let ok = resolve_via(
        &TypeExpr::TypeVar(Symbol::from("a")),
        &mut var_map,
        &r,
        Some(&mint),
        Span::SYNTHETIC,
    )
    .unwrap();
    assert_eq!(ok, Type::Var(500));
}

// =======================================================================
// FIXME 0590 — sig-context arms re-homed from the deleted mirror suite:
// Self substitution, HKT con-var interception, and the Named-fabrication
// deletion (the tightening). Cases mirror the former
// `traits/type_resolve/tests.rs::resolve_trait_type_expr` unit suite.
// =======================================================================

fn con_map(pairs: &[(&str, u32)]) -> HashMap<Symbol, TypeId> {
    pairs
        .iter()
        .map(|(n, id)| (Symbol::from(*n), *id))
        .collect()
}

// spec: 07-traits §7.1.1 — `Self` in a trait/impl-method sig substitutes the
// ctx `self_type` (a concrete ADT in the impl context here).
#[test]
fn ctx_self_type_substitutes() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);
    let self_ty = Type::Int;
    let ctx = TypeExprCtx {
        module: &ModuleFullPath::from("test"),
        qualified_home: &|_| None,
        resolve_candidates: &r,
        mint_free_var: None,
        self_type: Some(self_ty.clone()),
        self_params: &[],
        con_vars: ConVars::None,
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    };
    let got = resolve_type_expr(&TypeExpr::SelfType, &mut var_map, &ctx, Span::SYNTHETIC).unwrap();
    assert_eq!(got, Type::Int);
}

// spec: 03-types §3.9.3 — `Self` outside a sig context (self_type = None) is
// the existing `TypeNotFound("Self")` error (byte-identical to pre-0590).
#[test]
fn ctx_self_type_none_errors() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);
    let ctx = TypeExprCtx {
        module: &ModuleFullPath::from("test"),
        qualified_home: &|_| None,
        resolve_candidates: &r,
        mint_free_var: None,
        self_type: None,
        self_params: &[],
        con_vars: ConVars::None,
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    };
    let err = resolve_type_expr(&TypeExpr::SelfType, &mut var_map, &ctx, Span::SYNTHETIC)
        .unwrap_err()
        .expect_resolve();
    assert!(matches!(err, ResolveError::TypeNotFound { .. }));
}

// spec: 07-traits §7.1.4 — a trait type-parameter name (in `self_params`)
// aliases `Self`: `a` resolves to `self_type`, NOT a minted fresh var.
#[test]
fn ctx_trait_type_param_aliases_self() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);
    let mint = minter(700);
    let params = [Symbol::from("a")];
    let ctx = TypeExprCtx {
        module: &ModuleFullPath::from("test"),
        qualified_home: &|_| None,
        resolve_candidates: &r,
        mint_free_var: Some(&mint),
        self_type: Some(Type::Var(9)),
        self_params: &params,
        con_vars: ConVars::None,
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    };
    let got = resolve_type_expr(
        &TypeExpr::TypeVar(Symbol::from("a")),
        &mut var_map,
        &ctx,
        Span::SYNTHETIC,
    )
    .unwrap();
    assert_eq!(
        got,
        Type::Var(9),
        "trait param `a` must alias self_type, not mint"
    );
    assert!(
        var_map.is_empty(),
        "an aliased trait param must not be minted"
    );
}

// spec: 07-traits §7.1.4 — a free lowercase name in a sig mints on miss and
// co-references: two occurrences of `b` share one id, `c` gets a distinct id.
#[test]
fn ctx_sig_free_var_mints_and_corefers() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);
    let mint = minter(800);
    let ctx = TypeExprCtx {
        module: &ModuleFullPath::from("test"),
        qualified_home: &|_| None,
        resolve_candidates: &r,
        mint_free_var: Some(&mint),
        self_type: Some(Type::Var(1)),
        self_params: &[],
        con_vars: ConVars::None,
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    };
    // (Fn [b b] c): first b mints 800, second b co-refers, c mints 801.
    let sig = TypeExpr::FnType(
        vec![
            TypeExpr::TypeVar(Symbol::from("b")),
            TypeExpr::TypeVar(Symbol::from("b")),
        ],
        Box::new(TypeExpr::TypeVar(Symbol::from("c"))),
    );
    let got = resolve_type_expr(&sig, &mut var_map, &ctx, Span::SYNTHETIC).unwrap();
    assert_eq!(
        got,
        Type::Fn(
            vec![Type::Var(800), Type::Var(800)],
            Box::new(Type::Var(801))
        )
    );
}

// spec: 03-types §3.7 — HKT decl con-var: bare `f` → `Type::Var(con_id)`;
// applied `(f a)` → `Type::TyConApp(con_id, [args])`.
#[test]
fn ctx_hkt_decl_con_var_interception() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);
    let mint = minter(900);
    let cm = con_map(&[("f", 5)]);
    let ctx = TypeExprCtx {
        module: &ModuleFullPath::from("test"),
        qualified_home: &|_| None,
        resolve_candidates: &r,
        mint_free_var: Some(&mint),
        self_type: None,
        self_params: &[],
        con_vars: ConVars::Decl(&cm),
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    };
    // bare f
    let bare = resolve_type_expr(
        &TypeExpr::TypeVar(Symbol::from("f")),
        &mut var_map,
        &ctx,
        Span::SYNTHETIC,
    )
    .unwrap();
    assert_eq!(bare, Type::Var(5));
    // (f a)
    let applied = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("f"), ReferenceScope::Enclosing),
        vec![TypeExpr::TypeVar(Symbol::from("a"))],
    );
    let got = resolve_type_expr(&applied, &mut var_map, &ctx, Span::SYNTHETIC).unwrap();
    assert_eq!(got, Type::TyConApp(5, vec![Type::Var(900)]));
}

// spec: 07-traits §7.2 — HKT impl con-var: `(f a)` substitutes the impl
// target ADT → `Type::ADT(target, [args])`.
#[test]
fn ctx_hkt_impl_con_var_substitutes_target() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);
    let mint = minter(1000);
    let names = [Symbol::from("f")];
    let target = test_fqtn("Option");
    let ctx = TypeExprCtx {
        module: &ModuleFullPath::from("test"),
        qualified_home: &|_| None,
        resolve_candidates: &r,
        mint_free_var: Some(&mint),
        self_type: None,
        self_params: &[],
        con_vars: ConVars::Impl {
            names: &names,
            target: &target,
        },
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    };
    let applied = TypeExpr::Applied(
        TypeRef::new(None, TypeName::from("f"), ReferenceScope::Enclosing),
        vec![TypeExpr::TypeVar(Symbol::from("a"))],
    );
    let got = resolve_type_expr(&applied, &mut var_map, &ctx, Span::SYNTHETIC).unwrap();
    assert_eq!(got, Type::ADT(test_fqtn("Option"), vec![Type::Var(1000)]));
}

// spec: 07-traits §7.2 — resolver-level HKT-declaration representative:
// an unknown uppercase Named
// in an HKT *decl* sig now ERRORS (the never-error fabrication arm is
// deleted), instead of fabricating an empty-module ADT.
#[test]
fn ctx_hkt_decl_unknown_named_errors_neg() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new(); // Ghosttype not present
    let r = resolver(&map);
    let mint = minter(1100);
    let cm = con_map(&[("f", 5)]);
    let ctx = TypeExprCtx {
        module: &ModuleFullPath::from("test"),
        qualified_home: &|_| None,
        resolve_candidates: &r,
        mint_free_var: Some(&mint),
        self_type: None,
        self_params: &[],
        con_vars: ConVars::Decl(&cm),
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    };
    let err = resolve_type_expr(&named("Ghosttype"), &mut var_map, &ctx, Span::SYNTHETIC)
        .unwrap_err()
        .expect_resolve();
    match err {
        ResolveError::TypeNotFound { name, .. } => assert_eq!(name.as_ref(), "Ghosttype"),
        other => panic!("expected TypeNotFound(Ghosttype), got {other:?}"),
    }
}

// spec: 07-traits §7.2 — TX-6 unit obligation (i)/(iii): an unknown Named
// leaf in an HKT *impl* sig ERRORS and names the unknown type (the mirror-3
// target-module fabrication is deleted).
#[test]
fn ctx_hkt_impl_unknown_named_errors_neg() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);
    let mint = minter(1200);
    let names = [Symbol::from("f")];
    let target = test_fqtn("Option");
    let ctx = TypeExprCtx {
        module: &ModuleFullPath::from("test"),
        qualified_home: &|_| None,
        resolve_candidates: &r,
        mint_free_var: Some(&mint),
        self_type: None,
        self_params: &[],
        con_vars: ConVars::Impl {
            names: &names,
            target: &target,
        },
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    };
    let err = resolve_type_expr(&named("Ghosttype"), &mut var_map, &ctx, Span::SYNTHETIC)
        .unwrap_err()
        .expect_resolve();
    match err {
        ResolveError::TypeNotFound { name, .. } => assert_eq!(name.as_ref(), "Ghosttype"),
        other => panic!("expected TypeNotFound(Ghosttype), got {other:?}"),
    }
}

// spec: 07-traits §7.2 — TX-6 unit obligation (ii) positive control: a KNOWN
// in-scope Named in the same HKT-impl position RESOLVES (the error above is
// the unknown-ness, not the position).
#[test]
fn ctx_hkt_impl_known_named_resolves() {
    let mut var_map = HashMap::new();
    let mut map: HashMap<&'static str, Entry> = HashMap::new();
    map.insert("Color", typedef_entry("Color", 0));
    let r = resolver(&map);
    let mint = minter(1300);
    let names = [Symbol::from("f")];
    let target = test_fqtn("Option");
    let ctx = TypeExprCtx {
        module: &ModuleFullPath::from("test"),
        qualified_home: &|_| None,
        resolve_candidates: &r,
        mint_free_var: Some(&mint),
        self_type: None,
        self_params: &[],
        con_vars: ConVars::Impl {
            names: &names,
            target: &target,
        },
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    };
    let got = resolve_type_expr(&named("Color"), &mut var_map, &ctx, Span::SYNTHETIC).unwrap();
    assert_eq!(got, Type::ADT(test_fqtn("Color"), vec![]));
}

// spec: 03-types §3.1; spec/08-modules.md §8.9.1 (defect 1097) — no scalar is
// recognised by its spelling: in a sig context a bare `Int` the scope cannot
// reach is unknown, never `Type::Int`.
#[test]
fn ctx_bare_scalar_outside_the_scope_is_unknown_in_a_sig_context() {
    let mut var_map = HashMap::new();
    let map: HashMap<&'static str, Entry> = HashMap::new(); // deliberately empty
    let r = resolver(&map);
    let ctx = TypeExprCtx {
        module: &ModuleFullPath::from("test"),
        qualified_home: &|_| None,
        resolve_candidates: &r,
        mint_free_var: None,
        self_type: Some(Type::Var(1)),
        self_params: &[],
        con_vars: ConVars::None,
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    };
    for n in ["Int", "Bool", "Float", "String"] {
        assert!(
            resolve_type_expr(&named(n), &mut var_map, &ctx, Span::SYNTHETIC).is_err(),
            "`{n}` resolved by its spelling"
        );
    }
}

/// A fixture whose module `test` reaches `primitives` only by qualification.
fn tc_without_primitives_import() -> crate::checker::TestFixture {
    let mut tc = crate::checker::TestFixture::with_content(
        crate::builtins::FixtureBuilder::new()
            .with_builtin_type_names()
            .with_primitives()
            .with_macros_sexp()
            .with_io(),
    );
    tc.set_current_module(cranelisp_types::ModuleFullPath::from("test"));
    tc
}

fn check_in_fresh_module(src: &str) -> Result<(), cranelisp_types::CranelispError> {
    let mut tc = tc_without_primitives_import();
    let sexps = cranelisp_frontend::parse(src).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program).map(|_| ())
}

// spec: spec/03-types.md §3.1; spec/08-modules.md §8.9.1;
// design/typecheck/type-expr-resolver-convergence.md §3 (defect 1097) — no
// scalar is recognised by its spelling: a trait or higher-kinded signature
// resolves a bare scalar through the scope, so an unimported one is refused
// and a user type spelled `Float` is that type. Control: the qualified scalar.
#[test]
fn trait_signature_scalar_resolves_through_the_scope() {
    for (site, src) in [
        (
            "parameter",
            "(deftrait T (f [self :Int n] primitives/Bool))",
        ),
        (
            "higher-kinded argument",
            "(deftrait (F f) (cnt [:(f Int) x] primitives/Bool))",
        ),
    ] {
        let err = check_in_fresh_module(src)
            .expect_err(&format!("{site}: an unimported bare scalar is refused"));
        assert!(err.message().contains("Int"), "{site}: {err:?}");
    }
    check_in_fresh_module("(deftrait T (f [self :primitives/Int n] primitives/Bool))")
        .expect("the qualified scalar resolves");
    check_in_fresh_module(
        "(deftype Float (MkF [:primitives/Int v]))\n\
         (deftrait Tr (mk [self] Float))\n\
         (impl Tr primitives/Int (defn mk [x] (MkF x)))",
    )
    .expect("a user type spelled `Float` is that type in a trait signature");
}

type Candidates<'a> = dyn Fn(&TypeRef) -> Result<Vec<(Entry, FQSymbol)>, ResolveError> + 'a;

/// A context over an empty scope for the refusal-naming cells (Z1).
fn refusal_ctx<'a>(
    resolve_candidates: &'a Candidates<'a>,
    module: &'a ModuleFullPath,
) -> TypeExprCtx<'a, ()> {
    TypeExprCtx {
        resolve_candidates,
        module,
        qualified_home: &|_| None,
        mint_free_var: None,
        self_type: None,
        self_params: &[],
        con_vars: ConVars::None,
        bounds: crate::resolve::BoundPolicy::Refused(
            crate::resolve::RefusedBoundPosition::Unadmitted,
        ),
    }
}

fn refusal_names(texpr: &TypeExpr, module: &str) -> (String, String) {
    let map: HashMap<&'static str, Entry> = HashMap::new();
    let r = resolver(&map);
    let module = ModuleFullPath::from(module);
    let ctx = refusal_ctx(&r, &module);
    match resolve_type_expr(texpr, &mut HashMap::new(), &ctx, Span::SYNTHETIC)
        .unwrap_err()
        .expect_resolve()
    {
        ResolveError::TypeNotFound {
            name, from_module, ..
        } => (name.to_string(), from_module.to_string()),
        other => panic!("expected TypeNotFound, got {other:?}"),
    }
}

// spec: 02-grammar §2.4.3 — outside a trait or impl method signature `:self`
// (a `defn` parameter, a `deftype` field) is refused under the spelling
// written, in the module being checked; there is no `Self`.
#[test]
fn self_outside_a_signature_is_refused_by_its_written_name_in_the_context_module() {
    assert_eq!(
        refusal_names(&TypeExpr::SelfType, "user"),
        ("self".to_string(), "user".to_string())
    );
}

// spec: 03-types §3.9.3 — an unknown unqualified name (a `fn` parameter's
// `:Nope`) names the module whose scope was searched.
#[test]
fn unknown_unqualified_type_names_the_context_module() {
    assert_eq!(
        refusal_names(&named("Nope"), "user"),
        ("Nope".to_string(), "user".to_string())
    );
}

// spec: 03-types §3.9.3 — an unbound lowercase name where no variable can be
// minted names the context module.
#[test]
fn unbound_type_variable_names_the_context_module() {
    assert_eq!(
        refusal_names(&TypeExpr::TypeVar(Symbol::from("q")), "user"),
        ("q".to_string(), "user".to_string())
    );
}

// spec: 08-modules §8.6.1 — an unknown qualified name names its qualifier,
// not the module being checked.
#[test]
fn unknown_qualified_type_names_its_qualifier() {
    let texpr = TypeExpr::Named(TypeRef::new(
        Some(ModuleFullPath::from("lib")),
        TypeName::from("Nope"),
        ReferenceScope::Enclosing,
    ));
    assert_eq!(
        refusal_names(&texpr, "user"),
        ("Nope".to_string(), "lib".to_string())
    );
}
