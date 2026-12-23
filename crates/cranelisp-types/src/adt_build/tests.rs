use super::*;
use crate::{Decl, ModuleFullPath, SymbolTable, TypeName};

fn fq(name: &str) -> FQTypeName {
    FQTypeName::new(ModuleFullPath::from("m"), TypeName::from(name))
}

#[test]
fn sum_recipes_are_canonical_then_type_facet() {
    let entries = build_adt_entries::<()>(
        &fq("Maybe"),
        &[Symbol::from("a")],
        &[0],
        Some("maybe"),
        &[
            AdtCtorSpec::new(
                Symbol::from("Just"),
                vec![FieldInfo {
                    name: Symbol::from("value"),
                    ty: Type::Var(0),
                }],
                Some("just".into()),
            ),
            AdtCtorSpec::new(Symbol::from("Nothing"), Vec::new(), None),
        ],
        Visibility::Public,
    );

    assert_eq!(
        entries
            .iter()
            .map(|(key, _)| key.as_ref())
            .collect::<Vec<_>>(),
        vec!["Maybe.Just", "Maybe.Nothing", "Maybe"]
    );
    let AdtEntrySpec::Callable(just) = &entries[0].1 else {
        panic!("canonical constructor must be a callable recipe");
    };
    assert!(matches!(
        &just.origin,
        CallableOrigin::Ctor {
            type_name,
            tag: 0,
            field_count: 1,
            type_def: None,
            ..
        } if type_name == &fq("Maybe")
    ));
    assert!(matches!(
        &just.scheme.ty,
        Type::Fn(params, ret)
            if params == &vec![Type::Var(0)]
                && ret.as_ref() == &Type::ADT(fq("Maybe"), vec![Type::Var(0)])
    ));

    let AdtEntrySpec::Binding(type_binding) = &entries[2].1 else {
        panic!("sum must end with type facet");
    };
    assert!(matches!(
        &type_binding.declaration,
        Decl::Type(TypeRecord::Defined {
            info,
            docstring: Some(doc)
        }) if info.constructors == vec![Symbol::from("Just"), Symbol::from("Nothing")]
            && doc == "maybe"
    ));
}

#[test]
fn product_recipe_carries_dual_type_facet_and_doc_fallback() {
    let entries = build_adt_entries::<()>(
        &fq("Pair"),
        &[],
        &[],
        Some("pair docs"),
        &[AdtCtorSpec::new(
            Symbol::from("Pair"),
            vec![
                FieldInfo {
                    name: Symbol::from("left"),
                    ty: Type::Int,
                },
                FieldInfo {
                    name: Symbol::from("right"),
                    ty: Type::Bool,
                },
            ],
            None,
        )],
        Visibility::Private,
    );
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].0, Symbol::from("Pair"));
    let AdtEntrySpec::Callable(pair) = &entries[0].1 else {
        panic!("product must be one callable recipe");
    };
    assert_eq!(pair.docstring.as_deref(), Some("pair docs"));
    assert_eq!(
        pair.param_names,
        vec![Symbol::from("left"), Symbol::from("right")]
    );
    assert!(matches!(
        &pair.origin,
        CallableOrigin::Ctor {
            tag: 0,
            field_count: 2,
            type_def: Some(info),
            ..
        } if info.name == fq("Pair")
    ));
}

#[test]
fn generic_constructor_recipe_has_no_slot_or_lifecycle_state() {
    let entries = build_adt_entries::<()>(
        &fq("Box"),
        &[Symbol::from("a")],
        &[7],
        None,
        &[AdtCtorSpec::new(
            Symbol::from("Box"),
            vec![FieldInfo {
                name: Symbol::from("v"),
                ty: Type::Var(7),
            }],
            None,
        )],
        Visibility::Public,
    );
    let AdtEntrySpec::Callable(spec) = &entries[0].1 else {
        panic!("expected callable recipe");
    };
    assert_eq!(spec.scheme.type_vars, vec![7]);
    assert!(matches!(spec.scheme.ty, Type::Fn(_, _)));
    assert!(matches!(
        spec.synth.variant.body,
        Expr::ConstrADT {
            tag: 0,
            ref fields,
            ..
        } if fields.len() == 1
    ));
}

#[derive(Debug, Clone)]
struct TestCodeStore;

#[test]
fn non_unit_type_binding_recipe_installs_without_rewrapping() {
    let entries = build_adt_entries::<TestCodeStore>(
        &fq("Maybe"),
        &[],
        &[],
        None,
        &[
            AdtCtorSpec::new(Symbol::from("Just"), Vec::new(), None),
            AdtCtorSpec::new(Symbol::from("Nothing"), Vec::new(), None),
        ],
        Visibility::Public,
    );
    let mut table = SymbolTable::<TestCodeStore, ()>::new_with_params(ModuleFullPath::from("m"));

    for (key, recipe) in entries {
        if let AdtEntrySpec::Binding(binding) = recipe {
            table.install_binding(key, binding).unwrap();
        }
    }

    assert!(table.get("Just").is_none());
    assert!(matches!(
        &table.get("Maybe").unwrap().declaration,
        Decl::Type(_)
    ));
}

// --- Row R18-1: a synthesised constructor body carries its declaration's types ---

/// `qa`'s shared fixture (S130 evidence delta §7.2): a two-constructor type
/// whose fielded constructor holds two fields of different types, neither
/// the type itself.
fn shape_entries() -> Vec<(Symbol, AdtEntrySpec<()>)> {
    build_adt_entries::<()>(
        &fq("Shape"),
        &[],
        &[],
        None,
        &[
            AdtCtorSpec::new(
                Symbol::from("Labelled"),
                vec![
                    FieldInfo {
                        name: Symbol::from("size"),
                        ty: Type::Int,
                    },
                    FieldInfo {
                        name: Symbol::from("label"),
                        ty: Type::String,
                    },
                ],
                None,
            ),
            AdtCtorSpec::new(Symbol::from("Empty"), Vec::new(), None),
        ],
        Visibility::Public,
    )
}

fn constructor_body(entries: &[(Symbol, AdtEntrySpec<()>)], key: &str) -> Expr {
    let (_, AdtEntrySpec::Callable(spec)) = entries
        .iter()
        .find(|(entry_key, _)| entry_key.as_ref() == key)
        .expect("constructor entry")
    else {
        panic!("a constructor is a callable recipe");
    };
    spec.synth.variant.body.clone()
}

fn no_maps<V>() -> HashMap<Span, V> {
    HashMap::new()
}

fn strict_view(body: &Expr) -> Result<crate::MonoExpr, crate::ViewBuildError> {
    crate::MonoExpr::from_expr(body, &no_maps(), &no_maps(), &no_maps())
}

// Cell Y1.
#[test]
fn each_node_of_a_constructor_body_carries_its_schemes_type_for_that_position() {
    let entries = shape_entries();
    let shape = Type::ADT(fq("Shape"), vec![]);

    let Expr::ConstrADT {
        fields,
        inferred_type,
        ..
    } = constructor_body(&entries, "Shape.Labelled")
    else {
        panic!("a constructor body is a construction");
    };
    assert_eq!(inferred_type.as_deref(), Some(&shape));
    assert_eq!(
        fields
            .iter()
            .map(|field| field.inferred_type().cloned())
            .collect::<Vec<_>>(),
        vec![Some(Type::Int), Some(Type::String)]
    );

    let Expr::ConstrADT {
        fields,
        inferred_type,
        ..
    } = constructor_body(&entries, "Shape.Empty")
    else {
        panic!("a constructor body is a construction");
    };
    assert!(fields.is_empty());
    assert_eq!(inferred_type.as_deref(), Some(&shape));
}

// A generic declaration's body carries its scheme's own variables, which the
// instance site replaces; it is not a concrete body.
#[test]
fn a_generic_constructor_body_carries_its_schemes_variables() {
    let entries = build_adt_entries::<()>(
        &fq("Box"),
        &[Symbol::from("a")],
        &[4],
        None,
        &[AdtCtorSpec::new(
            Symbol::from("Box"),
            vec![FieldInfo {
                name: Symbol::from("value"),
                ty: Type::Var(4),
            }],
            None,
        )],
        Visibility::Public,
    );
    let Expr::ConstrADT {
        fields,
        inferred_type,
        ..
    } = constructor_body(&entries, "Box")
    else {
        panic!("a constructor body is a construction");
    };
    assert_eq!(
        inferred_type.as_deref(),
        Some(&Type::ADT(fq("Box"), vec![Type::Var(4)]))
    );
    assert_eq!(fields[0].inferred_type(), Some(&Type::Var(4)));
    assert!(!crate::is_strict_type_concrete(&constructor_body(
        &entries, "Box"
    )));
}

// Cell Y3, types side: the strict builder accepts the stamped body with empty
// resolution maps, and the view's node types are the stamps.
#[test]
fn the_strict_view_of_a_constructor_body_holds_the_stamped_types() {
    let entries = shape_entries();
    let shape = crate::ConcreteType::from_type(&Type::ADT(fq("Shape"), vec![])).unwrap();

    let crate::MonoExpr::ConstrADT { fields, ty, .. } =
        strict_view(&constructor_body(&entries, "Shape.Labelled")).unwrap()
    else {
        panic!("expected a construction");
    };
    assert_eq!(ty, shape);
    assert_eq!(
        fields
            .iter()
            .map(|field| field.ty().clone())
            .collect::<Vec<_>>(),
        vec![crate::ConcreteType::Int, crate::ConcreteType::String]
    );
    for (field, name) in fields.iter().zip(["size", "label"]) {
        assert!(matches!(
            field,
            crate::MonoExpr::Var {
                resolution: crate::VarRef::Local { binder, binding_span },
                ..
            } if binder.as_ref() == name && *binding_span == Span::SYNTHETIC
        ));
    }

    assert_eq!(
        strict_view(&constructor_body(&entries, "Shape.Empty"))
            .unwrap()
            .ty(),
        &shape
    );
}

// Cell Y4, types side: one node with an absent type, and one with a residual
// type, is refused as not concrete and does not panic. The fully stamped body
// is the control.
#[test]
fn a_constructor_body_with_an_absent_or_residual_node_type_is_refused() {
    let stamped = constructor_body(&shape_entries(), "Shape.Labelled");
    assert!(strict_view(&stamped).is_ok());

    for replacement in [None, Some(Box::new(Type::Var(9)))] {
        let mut on_a_field = stamped.clone();
        let Expr::ConstrADT { fields, .. } = &mut on_a_field else {
            unreachable!()
        };
        fields[1].set_inferred_type(replacement.clone());
        assert!(
            matches!(
                strict_view(&on_a_field),
                Err(crate::ViewBuildError::NotConcrete(_))
            ),
            "field typed {replacement:?}"
        );

        let mut on_the_root = stamped.clone();
        on_the_root.set_inferred_type(replacement.clone());
        assert!(
            matches!(
                strict_view(&on_the_root),
                Err(crate::ViewBuildError::NotConcrete(_))
            ),
            "construction typed {replacement:?}"
        );
    }
}
