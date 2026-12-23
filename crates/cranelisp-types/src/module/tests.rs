use super::*;
use crate::{
    Expr, MonoDefnVariant, MonoDemand, MonoExpr, ReferenceScope, SynthSpec, TraitRecord, Type,
    TypeRecord,
};
use std::collections::HashMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

fn scheme(ty: Type) -> Scheme {
    Scheme {
        type_vars: Vec::new(),
        constraints: HashMap::new(),
        ty,
    }
}

/// What a refused operation must leave unchanged: the table's persisted form
/// and its retirements, which that form does not hold (row TS-1).
fn refusal_snapshot<C: CodeStore, L: LinkerStore>(
    table: &SymbolTable<C, L>,
) -> (serde_json::Value, Vec<RetiredSlot>) {
    (
        serde_json::to_value(table).unwrap(),
        table.retired_slots().to_vec(),
    )
}

/// A trait-method record of type `(Fn [self] result)`, whose receiver is
/// variable 0, bounded by `trait_name`.
fn method_record(
    result: Type,
    param_names: Vec<Symbol>,
    docstring: Option<String>,
    trait_name: FQTraitName,
) -> TraitMethodRecord {
    let scheme = Scheme {
        type_vars: vec![0],
        constraints: HashMap::from([(
            0,
            vec![TraitBound {
                trait_name: trait_name.clone(),
                binding: None,
            }],
        )]),
        ty: Type::Fn(vec![Type::Var(0)], Box::new(result)),
    };
    TraitMethodRecord::new(scheme, 0, param_names, docstring, trait_name)
        .expect("the receiver is quantified and bounded by the record's trait")
}

fn concrete_scheme() -> Scheme {
    scheme(Type::Int)
}

fn template_scheme() -> Scheme {
    Scheme {
        type_vars: vec![0],
        constraints: HashMap::new(),
        ty: Type::Var(0),
    }
}

fn ast() -> DefnVariant {
    DefnVariant {
        params: Vec::new(),
        body: Expr::IntLit {
            value: 1,
            span: Span::SYNTHETIC,
            inferred_type: Some(Box::new(Type::Int)),
        },
        span: Span::SYNTHETIC,
    }
}

fn view() -> MonoDefnVariant {
    MonoDefnVariant {
        name: Symbol::from("f"),
        params: Vec::new(),
        body: MonoExpr::IntLit {
            value: 1,
            span: Span::SYNTHETIC,
            ty: ConcreteType::Int,
        },
        span: Span::SYNTHETIC,
        mode_summary: None,
    }
}

fn ownership_annotated_view() -> MonoDefnVariant {
    MonoDefnVariant {
        name: Symbol::from("f"),
        params: Vec::new(),
        body: MonoExpr::StringLit {
            value: "owned".into(),
            span: Span::SYNTHETIC,
            ty: ConcreteType::String,
            escapes: Some(false),
            confined: Some(true),
            unique_static: Some(true),
        },
        span: Span::SYNTHETIC,
        mode_summary: None,
    }
}

fn body() -> Realization<()> {
    Realization::Body {
        view: view(),
        code: None,
    }
}

fn non_callable_binding() -> Binding<()> {
    Binding::new(
        Decl::Type(TypeRecord::Intrinsic {
            ty: Type::Int,
            docstring: None,
        }),
        Visibility::Private,
    )
}

fn declare(table: &mut SymbolTable, name: &str, scheme: Scheme, origin: CallableOrigin) {
    table
        .declare(
            Symbol::from(name),
            scheme,
            Vec::new(),
            None,
            0,
            origin,
            Visibility::Public,
        )
        .unwrap();
}

fn binding_target(module: &str, name: &str) -> CallableTarget {
    CallableTarget::Binding(FQSymbol {
        module: ModuleFullPath::from(module),
        symbol: Symbol::from(name),
    })
}

fn overload_target(module: &str, name: &str, ordinal: usize) -> CallableTarget {
    CallableTarget::OverloadArm {
        owner: FQSymbol {
            module: ModuleFullPath::from(module),
            symbol: Symbol::from(name),
        },
        arm: CallableArmId::from_ordinal(ordinal).unwrap(),
    }
}

fn macro_target(module: &str, name: &str, ordinal: usize) -> CallableTarget {
    CallableTarget::MacroClause {
        owner: FQSymbol {
            module: ModuleFullPath::from(module),
            symbol: Symbol::from(name),
        },
        clause: CallableArmId::from_ordinal(ordinal).unwrap(),
    }
}

fn concrete_arm_draft(ty: Type, body_name: &str) -> CallableArmDraft {
    let mut body_view = view();
    body_view.name = Symbol::from(body_name);
    CallableArmDraft::concrete_body(scheme(ty), Vec::new(), ast(), body_view, Vec::new())
}

fn publish_string_owner(table: &mut SymbolTable<String, ()>, target: &CallableTarget, owner: &str) {
    match table.publish_compiled_owner(target, owner.to_owned()) {
        Ok(None) => {}
        Ok(Some(_)) => panic!("fresh family owner publication displaced an owner"),
        Err(rejection) => panic!("family owner publication refused: {}", rejection.reason()),
    }
}

#[test]
fn concrete_settlement_is_atomic_and_codegen_visible() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    let slot = table
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();

    assert_eq!(slot.index(), 0);
    assert_eq!(table.get("f").unwrap().callable_got_slot(), Some(0));
    assert_eq!(
        table
            .codegen_targets()
            .map(|(target, _)| target)
            .collect::<Vec<_>>(),
        vec![binding_target("m", "f")]
    );
    table.validate_lifecycle().unwrap();
}

#[test]
fn concrete_metadata_updates_use_table_funnels() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    table
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();

    let summary = ModeSummary::default();
    table
        .publish_body_ownership(&binding_target("m", "f"), summary.clone(), view())
        .unwrap();
    table.set_value_use(&Symbol::from("f"), true).unwrap();
    let binding = table.get("f").unwrap();
    assert_eq!(binding.mode_summary(), Some(&summary));
    assert!(binding.value_use());

    assert!(matches!(
        table.set_value_use(&Symbol::from("missing"), true),
        Err(LifecycleError::NotCallable { .. })
    ));
}

#[test]
fn family_install_mints_distinct_slots_and_one_authored_binding() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    table
        .install_overloaded(
            Symbol::from("f"),
            Some("overloaded".into()),
            7,
            vec![
                CallableArmDraft::concrete_body(
                    concrete_scheme(),
                    Vec::new(),
                    ast(),
                    view(),
                    Vec::new(),
                ),
                CallableArmDraft::concrete_body(
                    concrete_scheme(),
                    Vec::new(),
                    ast(),
                    {
                        let mut second = view();
                        second.name = Symbol::from("f$second");
                        second
                    },
                    Vec::new(),
                ),
            ],
            Visibility::Public,
        )
        .unwrap();

    assert_eq!(table.all_symbols().count(), 1);
    let binding = table.get("f").unwrap();
    let Decl::Overloaded(declaration) = &binding.declaration else {
        panic!("family installer must publish one overloaded declaration")
    };
    let slots = declaration
        .arms
        .iter()
        .map(|arm| arm.callable.life.claimed_slot().unwrap().index())
        .collect::<Vec<_>>();
    assert_eq!(slots, vec![0, 1]);
    assert_eq!(
        table
            .codegen_targets()
            .map(|(target, _)| target)
            .collect::<Vec<_>>(),
        vec![
            CallableTarget::OverloadArm {
                owner: FQSymbol {
                    module: ModuleFullPath::from("m"),
                    symbol: Symbol::from("f"),
                },
                arm: CallableArmId::from_ordinal(0).unwrap(),
            },
            CallableTarget::OverloadArm {
                owner: FQSymbol {
                    module: ModuleFullPath::from("m"),
                    symbol: Symbol::from("f"),
                },
                arm: CallableArmId::from_ordinal(1).unwrap(),
            },
        ]
    );
    table.validate_lifecycle().unwrap();
}

#[test]
fn failed_family_install_leaves_binding_revision_and_slot_claims_unchanged() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    table
        .install_concrete(
            Symbol::from("prior"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            body(),
            Some(ast()),
            Vec::new(),
            Visibility::Private,
        )
        .unwrap();

    let family = Symbol::from("f");
    assert!(matches!(
        table.install_overloaded(
            family.clone(),
            None,
            1,
            vec![
                CallableArmDraft::concrete_body(
                    concrete_scheme(),
                    Vec::new(),
                    ast(),
                    view(),
                    Vec::new(),
                ),
                CallableArmDraft::concrete_body(
                    template_scheme(),
                    Vec::new(),
                    ast(),
                    view(),
                    Vec::new(),
                ),
            ],
            Visibility::Private,
        ),
        Err(LifecycleError::SlotMint(SlotMintError::NotConcrete(_)))
    ));
    assert!(table.get("f").is_none());
    assert_eq!(table.symbol_revision(&family), 0);

    let next = table
        .install_concrete(
            Symbol::from("next"),
            concrete_scheme(),
            Vec::new(),
            None,
            2,
            CallableOrigin::Plain,
            body(),
            Some(ast()),
            Vec::new(),
            Visibility::Private,
        )
        .unwrap();
    assert_eq!(next.index(), 1);
}

#[test]
fn ownership_publication_targets_exact_family_arm() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    let mut second = view();
    second.name = Symbol::from("f$second");
    table
        .install_overloaded(
            Symbol::from("f"),
            None,
            0,
            vec![
                CallableArmDraft::concrete_body(
                    concrete_scheme(),
                    Vec::new(),
                    ast(),
                    view(),
                    Vec::new(),
                ),
                CallableArmDraft::concrete_body(
                    concrete_scheme(),
                    Vec::new(),
                    ast(),
                    second.clone(),
                    Vec::new(),
                ),
            ],
            Visibility::Private,
        )
        .unwrap();
    let target = CallableTarget::OverloadArm {
        owner: FQSymbol {
            module: ModuleFullPath::from("m"),
            symbol: Symbol::from("f"),
        },
        arm: CallableArmId::from_ordinal(1).unwrap(),
    };
    let summary = ModeSummary::default();
    table
        .publish_body_ownership(&target, summary.clone(), second)
        .unwrap();

    let Decl::Overloaded(declaration) = &table.get("f").unwrap().declaration else {
        panic!("expected overloaded declaration")
    };
    assert!(declaration.arms[0].callable.life.claimed_slot().is_some());
    assert!(matches!(
        &declaration.arms[0].callable.life,
        Life::Concrete {
            mode_summary: None,
            ..
        }
    ));
    assert!(matches!(
        &declaration.arms[1].callable.life,
        Life::Concrete {
            mode_summary: Some(found),
            ..
        } if found == &summary
    ));
}

#[test]
fn overload_preserve_pairs_reordered_arms_by_complete_scheme() {
    let mut live = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    live.install_overloaded(
        Symbol::from("f"),
        None,
        0,
        vec![
            concrete_arm_draft(Type::Int, "f$int"),
            concrete_arm_draft(Type::Bool, "f$bool"),
        ],
        Visibility::Public,
    )
    .unwrap();
    for (ordinal, owner) in [(0, "old-int"), (1, "old-bool")] {
        publish_string_owner(&mut live, &overload_target("m", "f", ordinal), owner);
    }
    let old_slots = [0, 1].map(|ordinal| {
        live.callable_target(&overload_target("m", "f", ordinal))
            .unwrap()
            .life
            .claimed_slot()
            .unwrap()
    });

    let mut staging = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    staging
        .install_overloaded(
            Symbol::from("f"),
            None,
            0,
            vec![
                concrete_arm_draft(Type::Bool, "f$bool"),
                concrete_arm_draft(Type::Int, "f$int"),
            ],
            Visibility::Public,
        )
        .unwrap();
    let records = live
        .publish_staged(
            staging,
            &[StagedPublicationDecision::PreserveAbi {
                symbol: Symbol::from("f"),
            }],
        )
        .unwrap();

    assert_eq!(records[0].bodies.len(), 2);
    assert_eq!(
        records[0].bodies[0].prior_target,
        Some(overload_target("m", "f", 0))
    );
    assert_eq!(
        records[0].bodies[0].published_target,
        Some(overload_target("m", "f", 1))
    );
    assert_eq!(records[0].bodies[0].published_slot, Some(old_slots[0]));
    assert_eq!(
        records[0].bodies[0].displaced_owner.as_deref(),
        Some("old-int")
    );
    assert_eq!(
        records[0].bodies[1].prior_target,
        Some(overload_target("m", "f", 1))
    );
    assert_eq!(
        records[0].bodies[1].published_target,
        Some(overload_target("m", "f", 0))
    );
    assert_eq!(records[0].bodies[1].published_slot, Some(old_slots[1]));
    assert_eq!(
        records[0].bodies[1].displaced_owner.as_deref(),
        Some("old-bool")
    );
    assert_eq!(
        live.callable_target(&overload_target("m", "f", 0))
            .unwrap()
            .life
            .claimed_slot(),
        Some(old_slots[1])
    );
}

#[test]
fn overload_change_abi_shrink_retires_whole_prior_family() {
    let mut live = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    live.install_overloaded(
        Symbol::from("f"),
        None,
        0,
        vec![
            concrete_arm_draft(Type::Int, "f$int"),
            concrete_arm_draft(Type::Bool, "f$bool"),
            concrete_arm_draft(Type::String, "f$string"),
        ],
        Visibility::Public,
    )
    .unwrap();
    let old_slots = [0, 1, 2].map(|ordinal| {
        publish_string_owner(
            &mut live,
            &overload_target("m", "f", ordinal),
            &format!("old-{ordinal}"),
        );
        live.callable_target(&overload_target("m", "f", ordinal))
            .unwrap()
            .life
            .claimed_slot()
            .unwrap()
    });
    let mut staging = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    staging
        .install_overloaded(
            Symbol::from("f"),
            None,
            0,
            vec![
                concrete_arm_draft(Type::Int, "f$int"),
                concrete_arm_draft(Type::Bool, "f$bool"),
            ],
            Visibility::Public,
        )
        .unwrap();

    let records = live
        .publish_staged(
            staging,
            &[StagedPublicationDecision::ChangeAbi {
                symbol: Symbol::from("f"),
            }],
        )
        .unwrap();
    assert_eq!(records[0].bodies.len(), 5);
    assert_eq!(
        records[0]
            .bodies
            .iter()
            .filter_map(|body| body.displaced_owner.as_deref())
            .collect::<Vec<_>>(),
        vec!["old-0", "old-1", "old-2"]
    );
    assert!(old_slots.into_iter().all(|slot| {
        live.retired_slots()
            .iter()
            .any(|retired| retired.slot == slot)
    }));
    let new_slots = [0, 1].map(|ordinal| {
        live.callable_target(&overload_target("m", "f", ordinal))
            .unwrap()
            .life
            .claimed_slot()
            .unwrap()
    });
    assert!(new_slots.into_iter().all(|slot| !old_slots.contains(&slot)));
}

#[test]
fn macro_preserve_pairs_only_equal_patterns_at_the_same_ordinal() {
    let macro_draft = |param: &str, body_name: &str| {
        MacroClauseDraft::new(
            vec![crate::MacroParam::Name(Symbol::from(param))],
            None,
            concrete_arm_draft(Type::Int, body_name),
        )
    };
    let mut live = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    live.install_macro(
        Symbol::from("mac"),
        None,
        0,
        Sexp::Symbol("mac".into(), Span::SYNTHETIC, ReferenceScope::Enclosing),
        vec![macro_draft("x", "mac$0"), macro_draft("y", "mac$1")],
        Visibility::Public,
    )
    .unwrap();
    for (ordinal, owner) in [(0, "old-x"), (1, "old-y")] {
        publish_string_owner(&mut live, &macro_target("m", "mac", ordinal), owner);
    }
    let old_slots = [0, 1].map(|ordinal| {
        live.callable_target(&macro_target("m", "mac", ordinal))
            .unwrap()
            .life
            .claimed_slot()
            .unwrap()
    });
    let mut staging = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    staging
        .install_macro(
            Symbol::from("mac"),
            None,
            0,
            Sexp::Symbol("mac".into(), Span::SYNTHETIC, ReferenceScope::Enclosing),
            vec![macro_draft("x", "mac$0"), macro_draft("z", "mac$1")],
            Visibility::Public,
        )
        .unwrap();

    let records = live
        .publish_staged(
            staging,
            &[StagedPublicationDecision::PreserveAbi {
                symbol: Symbol::from("mac"),
            }],
        )
        .unwrap();
    assert_eq!(records[0].bodies.len(), 3);
    assert_eq!(records[0].bodies[0].published_slot, Some(old_slots[0]));
    assert_eq!(records[0].bodies[1].prior_slot, Some(old_slots[1]));
    assert!(records[0].bodies[1].published_target.is_none());
    assert!(records[0].bodies[2].prior_target.is_none());
    assert_ne!(records[0].bodies[2].published_slot, Some(old_slots[1]));
    assert_eq!(
        records[0].bodies[0].displaced_owner.as_deref(),
        Some("old-x")
    );
    assert_eq!(
        records[0].bodies[1].displaced_owner.as_deref(),
        Some("old-y")
    );
}

fn bound(trait_name: &FQTraitName, binding: Option<Type>) -> TraitBound {
    TraitBound {
        trait_name: trait_name.clone(),
        binding,
    }
}

#[test]
fn complete_scheme_alpha_equivalence_includes_constraints_and_tycon_heads() {
    let trait_name = FQTraitName::new(ModuleFullPath::from("traits"), TraitName::from("Show"));
    let left = Scheme {
        type_vars: vec![7, 8],
        constraints: HashMap::from([(7, vec![bound(&trait_name, None)])]),
        ty: Type::Fn(
            vec![Type::TyConApp(8, vec![Type::Var(7)])],
            Box::new(Type::Var(7)),
        ),
    };
    let right = Scheme {
        type_vars: vec![40, 41],
        constraints: HashMap::from([(40, vec![bound(&trait_name, None)])]),
        ty: Type::Fn(
            vec![Type::TyConApp(41, vec![Type::Var(40)])],
            Box::new(Type::Var(40)),
        ),
    };
    assert!(schemes_alpha_equivalent(&left, &right));
}

fn assert_plain_docstring_update(
    table: &mut SymbolTable<String, ()>,
    name: &Symbol,
    docstring: &str,
) {
    let mut expected = table.get(name.as_ref()).unwrap().clone();
    expected.callable_mut().unwrap().docstring = Some(docstring.to_owned());
    let revision = table.symbol_revision(name);

    table
        .set_function_docstring(name, docstring.to_owned())
        .unwrap();

    assert_eq!(
        format!("{:?}", table.get(name.as_ref()).unwrap()),
        format!("{expected:?}")
    );
    assert_eq!(table.symbol_revision(name), revision.wrapping_add(1));
}

#[test]
fn plain_callable_docstring_accepts_every_legal_plain_lifecycle() {
    let name = Symbol::from("f");

    let mut declared = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("declared"));
    declared
        .declare(
            name.clone(),
            concrete_scheme(),
            vec![Symbol::from("arg")],
            Some("old".into()),
            3,
            CallableOrigin::Plain,
            Visibility::Private,
        )
        .unwrap();
    assert_plain_docstring_update(&mut declared, &name, "declared doc");

    let mut template = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("template"));
    template
        .install_template(
            name.clone(),
            template_scheme(),
            vec![Symbol::from("arg")],
            Some("old".into()),
            4,
            CallableOrigin::Plain,
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            vec![FQSymbol {
                module: ModuleFullPath::from("dep"),
                symbol: Symbol::from("callee"),
            }],
            Visibility::Private,
        )
        .unwrap();
    assert_plain_docstring_update(&mut template, &name, "template doc");

    let mut concrete = owner_table("concrete", Some("compiled"));
    assert_plain_docstring_update(&mut concrete, &name, "concrete doc");
}

#[test]
fn plain_callable_docstring_preserves_concrete_payload_candidates_got_and_tombstones() {
    let name = Symbol::from("f");
    let mut table = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    let slot = table
        .install_concrete(
            name.clone(),
            concrete_scheme(),
            vec![Symbol::from("arg")],
            Some("old".into()),
            17,
            CallableOrigin::Plain,
            owner_body(None),
            Some(ast()),
            vec![FQSymbol {
                module: ModuleFullPath::from("dep"),
                symbol: Symbol::from("callee"),
            }],
            Visibility::Private,
        )
        .unwrap();
    let summary = ModeSummary::default();
    table
        .publish_body_ownership(
            &binding_target("m", "f"),
            summary,
            ownership_annotated_view(),
        )
        .unwrap();
    table.set_value_use(&name, true).unwrap();
    match table.publish_compiled_owner(&binding_target("m", "f"), "compiled-owner".into()) {
        Ok(None) => {}
        Ok(Some(_)) | Err(_) => panic!("first compiled owner publication must succeed"),
    }
    let published = std::ptr::dangling::<u8>();
    table.got.store_slot(slot.index(), published);
    table
        .expose_candidate(
            name.clone(),
            FQSymbol {
                module: ModuleFullPath::from("dep"),
                symbol: Symbol::from("other-f"),
            },
            Visibility::Public,
        )
        .unwrap();

    table
        .install_concrete(
            Symbol::from("retired"),
            concrete_scheme(),
            Vec::new(),
            None,
            18,
            CallableOrigin::Plain,
            owner_body(None),
            None,
            Vec::new(),
            Visibility::Private,
        )
        .unwrap();
    table.retire_abi_changing(&Symbol::from("retired")).unwrap();

    let candidates = table.name_candidates(&name);
    let tombstones = table.retired_slots().to_vec();
    assert_plain_docstring_update(&mut table, &name, "replacement");

    assert_eq!(table.name_candidates(&name), candidates);
    assert_eq!(table.retired_slots(), tombstones);
    assert_eq!(table.got.load_slot(slot.index()), published);
}

#[test]
fn plain_callable_docstring_refusals_are_exact_and_atomic() {
    let mut table = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));

    let missing = Symbol::from("missing");
    assert_eq!(
        table.set_function_docstring(&missing, "new".into()),
        Err(LifecycleError::MissingBinding {
            symbol: missing.clone(),
        })
    );
    assert_eq!(table.symbol_revision(&missing), 0);
    assert!(table.name_candidates(&missing).is_empty());

    let candidate_only = Symbol::from("imported");
    table
        .expose_candidate(
            candidate_only.clone(),
            FQSymbol {
                module: ModuleFullPath::from("dep"),
                symbol: Symbol::from("target"),
            },
            Visibility::Public,
        )
        .unwrap();
    let candidates = table.name_candidates(&candidate_only);
    let revision = table.symbol_revision(&candidate_only);
    assert_eq!(
        table.set_function_docstring(&candidate_only, "new".into()),
        Err(LifecycleError::MissingBinding {
            symbol: candidate_only.clone(),
        })
    );
    assert!(table.get(candidate_only.as_ref()).is_none());
    assert_eq!(table.name_candidates(&candidate_only), candidates);
    assert_eq!(table.symbol_revision(&candidate_only), revision);

    let non_callable = Symbol::from("a-type");
    table
        .install_binding(
            non_callable.clone(),
            Binding::new(
                Decl::Type(TypeRecord::Intrinsic {
                    ty: Type::Int,
                    docstring: Some("type doc".into()),
                }),
                Visibility::Private,
            ),
        )
        .unwrap();
    let binding = format!("{:?}", table.get(non_callable.as_ref()).unwrap());
    let revision = table.symbol_revision(&non_callable);
    assert_eq!(
        table.set_function_docstring(&non_callable, "new".into()),
        Err(LifecycleError::NotCallable {
            symbol: non_callable.clone(),
        })
    );
    assert_eq!(
        format!("{:?}", table.get(non_callable.as_ref()).unwrap()),
        binding
    );
    assert_eq!(table.symbol_revision(&non_callable), revision);

    let non_plain = Symbol::from("primitive");
    table
        .install_extern(
            non_plain.clone(),
            concrete_scheme(),
            vec![Symbol::from("arg")],
            Some("primitive doc".into()),
            9,
            Some(ModeSummary::default()),
            Visibility::Public,
        )
        .unwrap();
    let binding = format!("{:?}", table.get(non_plain.as_ref()).unwrap());
    let revision = table.symbol_revision(&non_plain);
    assert_eq!(
        table.set_function_docstring(&non_plain, "new".into()),
        Err(LifecycleError::WrongState {
            symbol: non_plain.clone(),
            expected: "written function",
        })
    );
    assert_eq!(
        format!("{:?}", table.get(non_plain.as_ref()).unwrap()),
        binding
    );
    assert_eq!(table.symbol_revision(&non_plain), revision);
}

#[test]
fn residual_scheme_cannot_settle_concrete() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "f", template_scheme(), CallableOrigin::Plain);
    assert!(matches!(
        table.settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new(),),
        Err(LifecycleError::SlotMint(SlotMintError::NotConcrete(_)))
    ));
    assert!(matches!(
        table.get("f").unwrap().callable().unwrap().arm.life,
        Life::Declared { prior: None }
    ));
}

#[test]
fn concrete_scheme_cannot_settle_as_template() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    assert!(matches!(
        table.settle_template(
            &Symbol::from("f"),
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            Vec::new(),
        ),
        Err(LifecycleError::ConcreteTemplate { .. })
    ));
}

#[test]
fn redeclaration_rebinds_the_same_slot() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    let first = table
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();
    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    let declared = table.get("f").unwrap();
    assert_eq!(
        declared.callable().unwrap().arm.life.claimed_slot(),
        Some(first)
    );
    assert_eq!(
        declared.callable_got_slot(),
        None,
        "Declared.prior is an allocation claim, not a dispatch capability"
    );
    let rebound = table
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();
    assert_eq!(rebound, first);
    assert!(table.retired_slots().is_empty());
}

#[test]
fn redeclaration_cannot_change_callable_origin() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    table
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();
    let old_slot = table.get("f").unwrap().callable_got_slot();

    assert!(matches!(
        table.declare(
            Symbol::from("f"),
            concrete_scheme(),
            Vec::new(),
            None,
            1,
            CallableOrigin::RustPrimitive,
            Visibility::Public,
        ),
        Err(LifecycleError::IllegalOriginState { .. })
    ));
    assert_eq!(table.get("f").unwrap().callable_got_slot(), old_slot);
}

#[test]
fn concrete_to_template_conserves_and_never_reissues_prior_slot() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    let old = table
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();

    declare(&mut table, "f", template_scheme(), CallableOrigin::Plain);
    table
        .settle_template(
            &Symbol::from("f"),
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            Vec::new(),
        )
        .unwrap();
    assert_eq!(table.retired_slots()[0].slot, old);
    assert!(matches!(
        table.retired_slots()[0].reason,
        RetireReason::TemplateFlip { .. }
    ));

    declare(&mut table, "g", concrete_scheme(), CallableOrigin::Plain);
    let next = table
        .settle_concrete(&Symbol::from("g"), body(), Some(ast()), Vec::new())
        .unwrap();
    assert_ne!(next, old);
}

#[test]
fn abi_retirement_tombstones_the_slot_and_is_atomic_on_refusal() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    table
        .install_binding(Symbol::from("x"), non_callable_binding())
        .unwrap();
    assert!(table.retire_abi_changing(&Symbol::from("x")).is_err());
    assert!(table.get("x").is_some());

    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    let old = table
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();
    table.retire_abi_changing(&Symbol::from("f")).unwrap();
    assert!(table.get("f").is_none());
    assert_eq!(table.retired_slots()[0].slot, old);

    declare(&mut table, "g", concrete_scheme(), CallableOrigin::Plain);
    let next = table
        .settle_concrete(&Symbol::from("g"), body(), Some(ast()), Vec::new())
        .unwrap();
    assert_ne!(next, old);
}

fn owner_body(owner: Option<&str>) -> Realization<String> {
    Realization::Body {
        view: view(),
        code: owner.map(str::to_owned),
    }
}

fn owner_table(path: &str, owner: Option<&str>) -> SymbolTable<String, ()> {
    let mut table = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from(path));
    table
        .install_concrete(
            Symbol::from("f"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            owner_body(owner),
            Some(ast()),
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    table
}

fn compiled_owner<'a>(table: &'a SymbolTable<String, ()>, name: &str) -> Option<&'a str> {
    let callable = table.get(name)?.callable()?;
    let Life::Concrete {
        realization: Realization::Body { code, .. },
        ..
    } = &callable.arm.life
    else {
        return None;
    };
    code.as_deref()
}

#[derive(Clone)]
struct DropSpy {
    label: &'static str,
    drops: Arc<AtomicUsize>,
}

impl Drop for DropSpy {
    fn drop(&mut self) {
        self.drops.fetch_add(1, Ordering::SeqCst);
    }
}

fn drop_spy(label: &'static str) -> (DropSpy, Arc<AtomicUsize>) {
    let drops = Arc::new(AtomicUsize::new(0));
    (
        DropSpy {
            label,
            drops: Arc::clone(&drops),
        },
        drops,
    )
}

fn slotted_rust_primitive_table() -> SymbolTable<String, ()> {
    let mut table = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    table
        .install_extern(
            Symbol::from("primitive"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            None,
            Visibility::Public,
        )
        .unwrap();
    table
}

#[test]
fn compiled_owner_publication_conserves_submitted_and_displaced_owners() {
    let mut table = owner_table("m", None);
    match table.publish_compiled_owner(&binding_target("m", "f"), "first".to_owned()) {
        Ok(None) => {}
        Ok(Some(_)) | Err(_) => panic!("first owner publication should displace nothing"),
    }
    match table.publish_compiled_owner(&binding_target("m", "f"), "second".to_owned()) {
        Ok(Some(displaced)) => assert_eq!(displaced, "first"),
        Ok(None) | Err(_) => panic!("replacement should return the first owner"),
    }

    let rejection =
        match table.publish_compiled_owner(&binding_target("m", "missing"), "kept".into()) {
            Err(rejection) => rejection,
            Ok(_) => panic!("missing binding must refuse the owner"),
        };
    assert!(matches!(
        rejection.reason(),
        LifecycleError::MissingBinding { symbol } if symbol.as_ref() == "missing"
    ));
    let (reason, owner) = rejection.into_parts();
    assert!(matches!(reason, LifecycleError::MissingBinding { .. }));
    assert_eq!(owner, "kept");

    table
        .install_binding(
            Symbol::from("non_callable"),
            Binding::new(
                Decl::Type(TypeRecord::Intrinsic {
                    ty: Type::Int,
                    docstring: None,
                }),
                Visibility::Private,
            ),
        )
        .unwrap();
    let rejection = match table.publish_compiled_owner(
        &binding_target("m", "non_callable"),
        "non-callable-owner".into(),
    ) {
        Err(rejection) => rejection,
        Ok(_) => panic!("non-callable binding must refuse the owner"),
    };
    let (reason, owner) = rejection.into_parts();
    assert!(matches!(reason, LifecycleError::NotCallable { .. }));
    assert_eq!(owner, "non-callable-owner");

    table
        .install_template(
            Symbol::from("template"),
            template_scheme(),
            Vec::new(),
            None,
            1,
            CallableOrigin::Plain,
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            Vec::new(),
            Visibility::Private,
        )
        .unwrap();
    let rejection = match table
        .publish_compiled_owner(&binding_target("m", "template"), "template-owner".into())
    {
        Err(rejection) => rejection,
        Ok(_) => panic!("slotless template must refuse the owner"),
    };
    let (reason, owner) = rejection.into_parts();
    assert!(matches!(reason, LifecycleError::WrongState { .. }));
    assert_eq!(owner, "template-owner");

    table
        .install_extern(
            Symbol::from("extern"),
            concrete_scheme(),
            Vec::new(),
            None,
            2,
            None,
            Visibility::Private,
        )
        .unwrap();
    let rejection =
        match table.publish_compiled_owner(&binding_target("m", "extern"), "extern-owner".into()) {
            Err(rejection) => rejection,
            Ok(_) => panic!("non-Body concrete callable must refuse the owner"),
        };
    let (reason, owner) = rejection.into_parts();
    assert!(matches!(reason, LifecycleError::WrongState { .. }));
    assert_eq!(owner, "extern-owner");
}

#[test]
fn staged_publication_preserves_or_changes_abi_and_returns_old_owner() {
    let mut live = owner_table("m", Some("generation-1"));
    let old_slot = live.get("f").unwrap().callable_got_slot().unwrap();
    let records = live
        .publish_staged(
            owner_table("m", None),
            &[StagedPublicationDecision::PreserveAbi {
                symbol: Symbol::from("f"),
            }],
        )
        .unwrap();
    assert_eq!(records.len(), 1);
    assert!(records[0].prior_was_callable);
    assert_eq!(
        records[0].bodies[0].prior_slot.map(|slot| slot.index()),
        Some(old_slot)
    );
    assert_eq!(
        records[0].bodies[0].published_slot.map(|slot| slot.index()),
        Some(old_slot)
    );
    assert_eq!(
        records[0].bodies[0].displaced_owner.as_deref(),
        Some("generation-1")
    );
    assert!(live.retired_slots().is_empty());

    match live.publish_compiled_owner(&binding_target("m", "f"), "generation-2".into()) {
        Ok(None) => {}
        Ok(Some(_)) | Err(_) => panic!("preserved publication should be ownerless before codegen"),
    }
    let records = live
        .publish_staged(
            owner_table("m", None),
            &[StagedPublicationDecision::ChangeAbi {
                symbol: Symbol::from("f"),
            }],
        )
        .unwrap();
    assert_eq!(records[0].bodies.len(), 2);
    let new_slot = records[0].bodies[1].published_slot.unwrap();
    assert_ne!(new_slot.index(), old_slot);
    assert_eq!(
        records[0].bodies[0].displaced_owner.as_deref(),
        Some("generation-2")
    );
    assert_eq!(live.retired_slots()[0].slot.index(), old_slot);
    assert!(matches!(
        live.retired_slots()[0].reason,
        RetireReason::AbiChanging { .. }
    ));
}

#[test]
fn staged_publication_change_abi_can_explicitly_retire_absent_bindings() {
    let mut live = owner_table("m", Some("old-f"));
    for (name, seq, owner) in [("g", 1, "old-g"), ("h", 2, "old-h")] {
        live.install_concrete(
            Symbol::from(name),
            concrete_scheme(),
            Vec::new(),
            None,
            seq,
            CallableOrigin::Plain,
            owner_body(Some(owner)),
            Some(ast()),
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    }
    live.expose_candidate(
        Symbol::from("g"),
        FQSymbol {
            module: ModuleFullPath::from("dep"),
            symbol: Symbol::from("g"),
        },
        Visibility::Private,
    )
    .unwrap();

    let old_slots = ["f", "g", "h"].map(|name| {
        live.get(name)
            .unwrap()
            .callable()
            .unwrap()
            .arm
            .life
            .claimed_slot()
            .unwrap()
    });
    let old_revisions = ["f", "g", "h"].map(|name| {
        let name = Symbol::from(name);
        (name.clone(), live.symbol_revision(&name))
    });
    let frozen = std::ptr::dangling::<u8>();
    live.got.store_slot(old_slots[1].index(), frozen);
    live.got.store_slot(old_slots[2].index(), frozen);

    let records = match live.publish_compiled_staged(
        owner_table("m", None),
        &[
            StagedPublicationDecision::ChangeAbi {
                symbol: Symbol::from("h"),
            },
            StagedPublicationDecision::PreserveAbi {
                symbol: Symbol::from("f"),
            },
            StagedPublicationDecision::ChangeAbi {
                symbol: Symbol::from("g"),
            },
        ],
        HashMap::from([(binding_target("m", "f"), "new-f".to_owned())]),
    ) {
        Ok(records) => records,
        Err(rejection) => panic!("explicit retirement refused: {}", rejection.reason()),
    };

    assert_eq!(
        records
            .iter()
            .map(|record| record.symbol.as_ref())
            .collect::<Vec<_>>(),
        vec!["f", "g", "h"]
    );
    for (name, owner, old_slot) in [("g", "old-g", old_slots[1]), ("h", "old-h", old_slots[2])] {
        let record = records
            .iter()
            .find(|record| record.symbol.as_ref() == name)
            .unwrap();
        assert!(record.prior_was_callable);
        assert_eq!(record.bodies[0].prior_slot, Some(old_slot));
        assert!(record.bodies[0].published_slot.is_none());
        assert_eq!(record.bodies[0].displaced_owner.as_deref(), Some(owner));
        assert!(live.get(name).is_none());
        assert_eq!(live.got.load_slot(old_slot.index()), frozen);
        assert!(live.retired_slots().iter().any(|retired| {
            retired.slot == old_slot
                && matches!(
                    &retired.reason,
                    RetireReason::AbiChanging { symbol } if symbol.as_ref() == name
                )
        }));
    }
    assert_eq!(live.retired_slots().len(), 2);
    assert_eq!(
        live.name_candidates(&Symbol::from("g")),
        vec![NameCandidate::new(
            FQSymbol {
                module: ModuleFullPath::from("dep"),
                symbol: Symbol::from("g"),
            },
            Visibility::Private,
        )]
    );
    assert!(live.symbols.contains_key(&Symbol::from("g")));
    assert!(!live.symbols.contains_key(&Symbol::from("h")));
    for (name, revision) in old_revisions {
        assert_eq!(live.symbol_revision(&name), revision.wrapping_add(1));
    }

    let mut growth = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    for (name, seq) in [("g", 1), ("h", 2)] {
        growth
            .install_concrete(
                Symbol::from(name),
                concrete_scheme(),
                Vec::new(),
                None,
                seq,
                CallableOrigin::Plain,
                owner_body(None),
                Some(ast()),
                Vec::new(),
                Visibility::Public,
            )
            .unwrap();
    }
    match live.publish_compiled_staged(
        growth,
        &[],
        HashMap::from([
            (binding_target("m", "g"), "new-g".to_owned()),
            (binding_target("m", "h"), "new-h".to_owned()),
        ]),
    ) {
        Ok(_) => {}
        Err(rejection) => panic!("later growth refused: {}", rejection.reason()),
    }
    for name in ["g", "h"] {
        let new_slot = live.get(name).unwrap().callable_got_slot().unwrap();
        assert!(!old_slots.iter().any(|old| old.index() == new_slot));
    }
}

#[test]
fn absent_retirement_returns_the_displaced_owner_in_its_record() {
    let retained = Arc::new(());
    let mut live = SymbolTable::<Arc<()>, ()>::new_with_params(ModuleFullPath::from("m"));
    live.install_concrete(
        Symbol::from("f"),
        concrete_scheme(),
        Vec::new(),
        None,
        0,
        CallableOrigin::Plain,
        Realization::Body {
            view: view(),
            code: Some(Arc::clone(&retained)),
        },
        Some(ast()),
        Vec::new(),
        Visibility::Public,
    )
    .unwrap();
    assert_eq!(Arc::strong_count(&retained), 2);

    let staging = SymbolTable::<Arc<()>, ()>::new_with_params(ModuleFullPath::from("m"));
    let mut records = live
        .publish_staged(
            staging,
            &[StagedPublicationDecision::ChangeAbi {
                symbol: Symbol::from("f"),
            }],
        )
        .unwrap();

    assert!(live.get("f").is_none());
    assert_eq!(Arc::strong_count(&retained), 2);
    assert!(Arc::ptr_eq(
        records[0].bodies[0].displaced_owner.as_ref().unwrap(),
        &retained
    ));
    records[0].bodies[0].displaced_owner.take();
    assert_eq!(Arc::strong_count(&retained), 1);
}

#[test]
fn staged_publication_omission_never_removes_live_bindings() {
    let mut live = owner_table("m", Some("old-f"));
    live.install_concrete(
        Symbol::from("g"),
        concrete_scheme(),
        Vec::new(),
        None,
        1,
        CallableOrigin::Plain,
        owner_body(Some("old-g")),
        Some(ast()),
        Vec::new(),
        Visibility::Public,
    )
    .unwrap();
    let old_g_slot = live.get("g").unwrap().callable_got_slot();
    let old_g_revision = live.symbol_revision(&Symbol::from("g"));

    match live.publish_compiled_staged(
        owner_table("m", None),
        &[StagedPublicationDecision::PreserveAbi {
            symbol: Symbol::from("f"),
        }],
        HashMap::from([(binding_target("m", "f"), "new-f".to_owned())]),
    ) {
        Ok(_) => {}
        Err(rejection) => panic!("ordinary replacement refused: {}", rejection.reason()),
    }

    assert_eq!(live.get("g").unwrap().callable_got_slot(), old_g_slot);
    assert_eq!(compiled_owner(&live, "g"), Some("old-g"));
    assert_eq!(live.symbol_revision(&Symbol::from("g")), old_g_revision);
}

#[test]
fn staged_publication_absent_decision_refusal_matrix_is_atomic() {
    #[derive(Clone, Copy)]
    enum ExpectedRefusal {
        Missing,
        NotCallable,
        WrongState,
    }

    fn retirement_live() -> SymbolTable<String, ()> {
        let mut live = owner_table("m", Some("old-f"));
        live.install_binding(
            Symbol::from("type"),
            Binding::new(
                Decl::Type(TypeRecord::Intrinsic {
                    ty: Type::Int,
                    docstring: None,
                }),
                Visibility::Private,
            ),
        )
        .unwrap();
        live.install_template(
            Symbol::from("template"),
            template_scheme(),
            Vec::new(),
            None,
            1,
            CallableOrigin::Plain,
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
        live.expose_candidate(
            Symbol::from("candidate"),
            FQSymbol {
                module: ModuleFullPath::from("dep"),
                symbol: Symbol::from("candidate"),
            },
            Visibility::Private,
        )
        .unwrap();
        live
    }

    fn retirement_staging() -> SymbolTable<String, ()> {
        let mut staging = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
        staging
            .install_concrete(
                Symbol::from("new"),
                concrete_scheme(),
                Vec::new(),
                None,
                2,
                CallableOrigin::Plain,
                owner_body(None),
                Some(ast()),
                Vec::new(),
                Visibility::Public,
            )
            .unwrap();
        staging
    }

    let cases = vec![
        (
            vec![StagedPublicationDecision::PreserveAbi {
                symbol: Symbol::from("f"),
            }],
            ExpectedRefusal::WrongState,
        ),
        (
            vec![StagedPublicationDecision::ChangeAbi {
                symbol: Symbol::from("missing"),
            }],
            ExpectedRefusal::Missing,
        ),
        (
            vec![StagedPublicationDecision::ChangeAbi {
                symbol: Symbol::from("type"),
            }],
            ExpectedRefusal::NotCallable,
        ),
        (
            vec![StagedPublicationDecision::ChangeAbi {
                symbol: Symbol::from("template"),
            }],
            ExpectedRefusal::WrongState,
        ),
        (
            vec![StagedPublicationDecision::ChangeAbi {
                symbol: Symbol::from("candidate"),
            }],
            ExpectedRefusal::WrongState,
        ),
        (
            vec![
                StagedPublicationDecision::ChangeAbi {
                    symbol: Symbol::from("f"),
                },
                StagedPublicationDecision::ChangeAbi {
                    symbol: Symbol::from("f"),
                },
            ],
            ExpectedRefusal::WrongState,
        ),
    ];

    for (decisions, expected) in cases {
        let mut live = retirement_live();
        let live_slot = live.get("f").unwrap().callable_got_slot().unwrap();
        let frozen = std::ptr::dangling::<u8>();
        live.got.store_slot(live_slot, frozen);
        let before = refusal_snapshot(&live);
        let revisions = ["f", "type", "template", "candidate"].map(|name| {
            let name = Symbol::from(name);
            (name.clone(), live.symbol_revision(&name))
        });
        let rejection = match live.publish_compiled_staged(
            retirement_staging(),
            &decisions,
            HashMap::from([(binding_target("m", "new"), "submitted".to_owned())]),
        ) {
            Err(rejection) => rejection,
            Ok(_) => panic!("invalid absent-key decision must refuse publication"),
        };
        assert!(matches!(
            (expected, rejection.reason()),
            (
                ExpectedRefusal::Missing,
                LifecycleError::MissingBinding { .. }
            ) | (
                ExpectedRefusal::NotCallable,
                LifecycleError::NotCallable { .. }
            ) | (
                ExpectedRefusal::WrongState,
                LifecycleError::WrongState { .. }
            )
        ));
        let (_, recovered) = rejection.into_parts();
        assert_eq!(recovered[&binding_target("m", "new")], "submitted");
        assert_eq!(refusal_snapshot(&live), before);
        assert_eq!(compiled_owner(&live, "f"), Some("old-f"));
        assert_eq!(live.got.load_slot(live_slot), frozen);
        for (name, revision) in revisions {
            assert_eq!(live.symbol_revision(&name), revision);
        }
    }
}

#[test]
fn absent_retirement_dangling_candidate_refusal_returns_all_submitted_owners() {
    let (old_f, _old_f_drops) = drop_spy("old-f");
    let mut live = SymbolTable::<DropSpy, ()>::new_with_params(ModuleFullPath::from("m"));
    live.install_concrete(
        Symbol::from("f"),
        concrete_scheme(),
        Vec::new(),
        None,
        0,
        CallableOrigin::Plain,
        Realization::Body {
            view: view(),
            code: Some(old_f),
        },
        Some(ast()),
        Vec::new(),
        Visibility::Public,
    )
    .unwrap();
    live.expose_candidate(
        Symbol::from("alias"),
        FQSymbol {
            module: ModuleFullPath::from("m"),
            symbol: Symbol::from("f"),
        },
        Visibility::Private,
    )
    .unwrap();
    let before = refusal_snapshot(&live);
    let f_revision = live.symbol_revision(&Symbol::from("f"));
    let g_revision = live.symbol_revision(&Symbol::from("g"));
    let h_revision = live.symbol_revision(&Symbol::from("h"));

    let mut staging = SymbolTable::<DropSpy, ()>::new_with_params(ModuleFullPath::from("m"));
    for (name, seq) in [("g", 1), ("h", 2)] {
        staging
            .install_concrete(
                Symbol::from(name),
                concrete_scheme(),
                Vec::new(),
                None,
                seq,
                CallableOrigin::Plain,
                Realization::Body {
                    view: view(),
                    code: None,
                },
                Some(ast()),
                Vec::new(),
                Visibility::Public,
            )
            .unwrap();
    }
    let (new_g, new_g_drops) = drop_spy("new-g");
    let (new_h, new_h_drops) = drop_spy("new-h");
    let rejection = match live.publish_compiled_staged(
        staging,
        &[StagedPublicationDecision::ChangeAbi {
            symbol: Symbol::from("f"),
        }],
        HashMap::from([
            (binding_target("m", "g"), new_g),
            (binding_target("m", "h"), new_h),
        ]),
    ) {
        Err(rejection) => rejection,
        Ok(_) => panic!("dangling local candidate must refuse the complete publication"),
    };

    assert!(matches!(
        rejection.reason(),
        LifecycleError::WrongState { .. }
    ));
    assert_eq!(refusal_snapshot(&live), before);
    assert_eq!(live.symbol_revision(&Symbol::from("f")), f_revision);
    assert_eq!(live.symbol_revision(&Symbol::from("g")), g_revision);
    assert_eq!(live.symbol_revision(&Symbol::from("h")), h_revision);
    assert_eq!(new_g_drops.load(Ordering::SeqCst), 0);
    assert_eq!(new_h_drops.load(Ordering::SeqCst), 0);
    let (_, recovered) = rejection.into_parts();
    assert_eq!(recovered.len(), 2);
    assert_eq!(recovered[&binding_target("m", "g")].label, "new-g");
    assert_eq!(recovered[&binding_target("m", "h")].label, "new-h");
    assert_eq!(new_g_drops.load(Ordering::SeqCst), 0);
    assert_eq!(new_h_drops.load(Ordering::SeqCst), 0);
    drop(recovered);
    assert_eq!(new_g_drops.load(Ordering::SeqCst), 1);
    assert_eq!(new_h_drops.load(Ordering::SeqCst), 1);
}

#[test]
fn staged_publication_refusals_are_atomic_and_owner_safe() {
    let mut live = owner_table("m", Some("live-owner"));
    let old_slot = live.get("f").unwrap().callable_got_slot().unwrap();

    assert!(matches!(
        live.publish_staged(owner_table("other", None), &[]),
        Err(LifecycleError::WrongModule { .. })
    ));
    assert!(matches!(
        live.publish_staged(owner_table("m", None), &[]),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(matches!(
        live.publish_staged(
            owner_table("m", None),
            &[
                StagedPublicationDecision::PreserveAbi {
                    symbol: Symbol::from("f"),
                },
                StagedPublicationDecision::ChangeAbi {
                    symbol: Symbol::from("f"),
                },
            ],
        ),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(matches!(
        live.publish_staged(
            owner_table("m", Some("staging-owner")),
            &[StagedPublicationDecision::PreserveAbi {
                symbol: Symbol::from("f"),
            }],
        ),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(matches!(
        live.publish_staged(
            owner_table("m", None),
            &[StagedPublicationDecision::PreserveAbi {
                symbol: Symbol::from("not_staged"),
            }],
        ),
        Err(LifecycleError::WrongState { .. })
    ));

    assert_eq!(live.get("f").unwrap().callable_got_slot(), Some(old_slot));
    let owner = match &live.get("f").unwrap().callable().unwrap().arm.life {
        Life::Concrete {
            realization: Realization::Body { code, .. },
            ..
        } => code.as_deref(),
        _ => None,
    };
    assert_eq!(owner, Some("live-owner"));
    assert!(live.retired_slots().is_empty());
}

#[test]
fn staged_publication_collision_and_late_validation_refusals_are_atomic() {
    let mut collision = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    collision
        .install_binding(
            Symbol::from("f"),
            Binding::new(
                Decl::Type(TypeRecord::Intrinsic {
                    ty: Type::Int,
                    docstring: None,
                }),
                Visibility::Private,
            ),
        )
        .unwrap();
    assert!(matches!(
        collision.publish_staged(owner_table("m", None), &[]),
        Err(LifecycleError::NotCallable { .. })
    ));
    assert!(matches!(
        collision.get("f").unwrap().declaration,
        Decl::Type(_)
    ));

    let mut invalid_live = owner_table("m", Some("retained"));
    let claimed = invalid_live
        .get("f")
        .unwrap()
        .callable()
        .unwrap()
        .arm
        .life
        .claimed_slot()
        .unwrap();
    invalid_live.retired_slots.push(RetiredSlot {
        slot: claimed,
        reason: RetireReason::AbiChanging {
            symbol: Symbol::from("prior"),
        },
    });
    let mut staging = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    staging
        .install_binding(
            Symbol::from("metadata"),
            Binding::new(
                Decl::Type(TypeRecord::Intrinsic {
                    ty: Type::String,
                    docstring: None,
                }),
                Visibility::Private,
            ),
        )
        .unwrap();
    assert!(matches!(
        invalid_live.publish_staged(staging, &[]),
        Err(LifecycleError::DuplicateSlot { .. })
    ));
    assert!(invalid_live.get("metadata").is_none());
    let retained = match &invalid_live.get("f").unwrap().callable().unwrap().arm.life {
        Life::Concrete {
            realization: Realization::Body { code, .. },
            ..
        } => code.as_deref(),
        _ => None,
    };
    assert_eq!(retained, Some("retained"));
}

#[test]
fn staged_publication_commits_a_deterministic_mixed_cluster() {
    let mut live = owner_table("m", Some("old-f"));
    live.install_concrete(
        Symbol::from("g"),
        concrete_scheme(),
        Vec::new(),
        None,
        1,
        CallableOrigin::Plain,
        Realization::Body {
            view: view(),
            code: Some("old-g".into()),
        },
        Some(ast()),
        Vec::new(),
        Visibility::Public,
    )
    .unwrap();

    let mut staging = owner_table("m", None);
    staging
        .install_template(
            Symbol::from("g"),
            template_scheme(),
            Vec::new(),
            None,
            1,
            CallableOrigin::Plain,
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    staging
        .install_concrete(
            Symbol::from("h"),
            concrete_scheme(),
            Vec::new(),
            None,
            2,
            CallableOrigin::Plain,
            owner_body(None),
            Some(ast()),
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    staging
        .install_binding(
            Symbol::from("metadata"),
            Binding::new(
                Decl::Type(TypeRecord::Intrinsic {
                    ty: Type::String,
                    docstring: None,
                }),
                Visibility::Private,
            ),
        )
        .unwrap();

    let records = live
        .publish_staged(
            staging,
            &[StagedPublicationDecision::PreserveAbi {
                symbol: Symbol::from("f"),
            }],
        )
        .unwrap();
    assert_eq!(
        records
            .iter()
            .map(|record| record.symbol.as_ref())
            .collect::<Vec<_>>(),
        vec!["f", "h", "g", "metadata"]
    );
    let displaced = records
        .iter()
        .flat_map(|record| &record.bodies)
        .filter_map(|body| body.displaced_owner.as_deref())
        .collect::<Vec<_>>();
    assert_eq!(displaced, vec!["old-f", "old-g"]);
    assert_eq!(live.get("f").unwrap().callable_got_slot(), Some(0));
    assert!(live.get("g").unwrap().callable_got_slot().is_none());
    assert_eq!(live.get("h").unwrap().callable_got_slot(), Some(2));
    assert!(matches!(
        live.get("metadata").unwrap().declaration,
        Decl::Type(_)
    ));
}

#[test]
fn compiled_staged_publication_commits_preserve_change_template_and_new_as_one_cluster() {
    let mut live = owner_table("m", Some("old-f"));
    live.install_concrete(
        Symbol::from("g"),
        concrete_scheme(),
        Vec::new(),
        None,
        1,
        CallableOrigin::Plain,
        owner_body(Some("old-g")),
        Some(ast()),
        Vec::new(),
        Visibility::Public,
    )
    .unwrap();
    live.install_concrete(
        Symbol::from("template"),
        concrete_scheme(),
        Vec::new(),
        None,
        2,
        CallableOrigin::Plain,
        owner_body(Some("old-template")),
        Some(ast()),
        Vec::new(),
        Visibility::Public,
    )
    .unwrap();
    live.expose_candidate(
        Symbol::from("f"),
        FQSymbol {
            module: ModuleFullPath::from("dep.one"),
            symbol: Symbol::from("f"),
        },
        Visibility::Private,
    )
    .unwrap();
    live.module_preamble = Some("live preamble".into());
    live.schema_version = 17;
    live.imports.push(ImportSpec {
        module: ModuleReference::Path(ModuleFullPath::from("dep.import")),
        alias: None,
        names: ImportNames::Glob,
        span: Span::SYNTHETIC,
    });
    live.exports.push(ExportSpec {
        module: ModuleReference::Path(ModuleFullPath::from("dep.export")),
        alias: None,
        names: ImportNames::Specific(vec![ImportEntry::Name {
            source: Symbol::from("x"),
            local: Symbol::from("x"),
        }]),
        span: Span::SYNTHETIC,
    });
    live.platforms.push(PlatformSpec {
        name: "io".into(),
        span: Span::SYNTHETIC,
    });
    live.submodules.push(ModDecl {
        name: ModuleName::from("child"),
        visibility: Visibility::Private,
        inline_body: None,
        span: Span::SYNTHETIC,
    });
    let live_written_impl = written_impl("m", "display");
    live.written_trait_impls.push(live_written_impl.clone());

    let old_f_slot = live.get("f").unwrap().callable_got_slot().unwrap();
    let old_g_slot = live.get("g").unwrap().callable_got_slot().unwrap();
    let old_template_slot = live.get("template").unwrap().callable_got_slot().unwrap();
    let revisions = ["f", "g", "template", "h", "metadata"].map(|name| {
        let name = Symbol::from(name);
        (name.clone(), live.symbol_revision(&name))
    });

    let mut staging = owner_table("m", None);
    staging
        .install_concrete(
            Symbol::from("g"),
            concrete_scheme(),
            Vec::new(),
            None,
            1,
            CallableOrigin::Plain,
            owner_body(None),
            Some(ast()),
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    staging
        .install_template(
            Symbol::from("template"),
            template_scheme(),
            Vec::new(),
            None,
            2,
            CallableOrigin::Plain,
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    staging
        .install_concrete(
            Symbol::from("h"),
            concrete_scheme(),
            Vec::new(),
            None,
            3,
            CallableOrigin::Plain,
            owner_body(None),
            Some(ast()),
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    staging
        .install_binding(
            Symbol::from("metadata"),
            Binding::new(
                Decl::Type(TypeRecord::Intrinsic {
                    ty: Type::String,
                    docstring: Some("metadata".into()),
                }),
                Visibility::Private,
            ),
        )
        .unwrap();
    staging
        .expose_candidate(
            Symbol::from("f"),
            FQSymbol {
                module: ModuleFullPath::from("dep.two"),
                symbol: Symbol::from("f"),
            },
            Visibility::Public,
        )
        .unwrap();
    let staged_written_impl = WrittenTraitImpl::new(
        FQTraitName::new(ModuleFullPath::from("traits"), TraitName::from("Eq")),
        FQTypeName::new(ModuleFullPath::from("types"), TypeName::from("Other")),
        ModuleFullPath::from("m"),
        vec![written_method("eq")],
        Visibility::Public,
        Symbol::from("Eq.Other"),
    );
    staging
        .written_trait_impls
        .push(staged_written_impl.clone());

    let owners = HashMap::from([
        (binding_target("m", "f"), "new-f".to_owned()),
        (binding_target("m", "g"), "new-g".to_owned()),
        (binding_target("m", "h"), "new-h".to_owned()),
    ]);
    let records = match live.publish_compiled_staged(
        staging,
        &[
            StagedPublicationDecision::PreserveAbi {
                symbol: Symbol::from("f"),
            },
            StagedPublicationDecision::ChangeAbi {
                symbol: Symbol::from("g"),
            },
        ],
        owners,
    ) {
        Ok(records) => records,
        Err(rejection) => panic!("compiled publication refused: {}", rejection.reason()),
    };

    assert_eq!(compiled_owner(&live, "f"), Some("new-f"));
    assert_eq!(compiled_owner(&live, "g"), Some("new-g"));
    assert_eq!(compiled_owner(&live, "h"), Some("new-h"));
    assert_eq!(live.get("f").unwrap().callable_got_slot(), Some(old_f_slot));
    assert_ne!(live.get("g").unwrap().callable_got_slot(), Some(old_g_slot));
    assert!(live.get("template").unwrap().callable_got_slot().is_none());
    assert_eq!(
        records
            .iter()
            .flat_map(|record| &record.bodies)
            .filter_map(|body| body.displaced_owner.as_deref())
            .collect::<Vec<_>>(),
        vec!["old-f", "old-g", "old-template"]
    );
    assert!(live.retired_slots().iter().any(|retired| {
        retired.slot.index() == old_g_slot
            && matches!(retired.reason, RetireReason::AbiChanging { .. })
    }));
    assert!(live.retired_slots().iter().any(|retired| {
        retired.slot.index() == old_template_slot
            && matches!(retired.reason, RetireReason::TemplateFlip { .. })
    }));
    let candidates = live.name_candidates(&Symbol::from("f"));
    assert!(
        candidates
            .iter()
            .any(|candidate| candidate.source.module.as_ref() == "dep.one")
    );
    assert!(
        candidates
            .iter()
            .any(|candidate| candidate.source.module.as_ref() == "dep.two")
    );
    assert_eq!(live.module_preamble.as_deref(), Some("live preamble"));
    assert_eq!(live.schema_version, 17);
    assert_eq!(live.imports.len(), 1);
    assert_eq!(
        live.imports[0].module,
        ModuleReference::Path(ModuleFullPath::from("dep.import"))
    );
    assert_eq!(live.exports.len(), 1);
    assert_eq!(
        live.exports[0].module,
        ModuleReference::Path(ModuleFullPath::from("dep.export"))
    );
    assert_eq!(live.platforms.len(), 1);
    assert_eq!(live.platforms[0].name, "io");
    assert_eq!(live.submodules.len(), 1);
    assert_eq!(live.submodules[0].name.as_ref(), "child");
    assert_eq!(
        live.written_trait_impls,
        vec![live_written_impl, staged_written_impl]
    );
    for (name, revision) in revisions {
        assert_eq!(live.symbol_revision(&name), revision.wrapping_add(1));
    }
    live.validate_lifecycle().unwrap();
}

fn owner_coverage_staging() -> SymbolTable<String, ()> {
    let mut staging = owner_table("m", None);
    staging
        .install_template(
            Symbol::from("template"),
            template_scheme(),
            Vec::new(),
            None,
            1,
            CallableOrigin::Plain,
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    staging
        .install_inline(
            Symbol::from("inline"),
            concrete_scheme(),
            Vec::new(),
            None,
            2,
            None,
            Visibility::Public,
        )
        .unwrap();
    staging
        .install_host_promised(
            Symbol::from("host"),
            concrete_scheme(),
            Vec::new(),
            None,
            3,
            Visibility::Public,
        )
        .unwrap();
    staging
        .install_extern(
            Symbol::from("extern"),
            concrete_scheme(),
            Vec::new(),
            None,
            4,
            None,
            Visibility::Public,
        )
        .unwrap();
    staging
        .install_overloaded(
            Symbol::from("group"),
            None,
            5,
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    staging
        .install_binding(
            Symbol::from("type"),
            Binding::new(
                Decl::Type(TypeRecord::Intrinsic {
                    ty: Type::Int,
                    docstring: None,
                }),
                Visibility::Private,
            ),
        )
        .unwrap();
    staging
        .install_trait_method(
            Symbol::from("method"),
            method_record(
                Type::Int,
                Vec::new(),
                None,
                FQTraitName::new(ModuleFullPath::from("m"), TraitName::from("Trait")),
            ),
            Visibility::Public,
        )
        .unwrap();
    staging
        .expose_candidate(
            Symbol::from("candidate"),
            FQSymbol {
                module: ModuleFullPath::from("dep"),
                symbol: Symbol::from("candidate"),
            },
            Visibility::Private,
        )
        .unwrap();
    staging
}

#[test]
fn compiled_staged_publication_requires_exact_concrete_body_owner_keys() {
    let staging = owner_coverage_staging();
    let mut live = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    let rejection = match live.publish_compiled_staged(staging.clone(), &[], HashMap::new()) {
        Err(rejection) => rejection,
        Ok(_) => panic!("missing concrete-body owner must refuse publication"),
    };
    assert!(matches!(
        rejection.reason(),
        LifecycleError::WrongState { symbol, .. } if symbol.as_ref() == "f"
    ));
    assert!(rejection.into_parts().1.is_empty());
    assert!(live.all_symbols().next().is_none());

    for extra in [
        "template",
        "inline",
        "host",
        "extern",
        "group",
        "type",
        "Trait.method",
        "candidate",
        "absent",
    ] {
        let owners = HashMap::from([
            (binding_target("m", "f"), "body-owner".to_owned()),
            (binding_target("m", extra), "extra-owner".to_owned()),
        ]);
        let rejection = match live.publish_compiled_staged(staging.clone(), &[], owners) {
            Err(rejection) => rejection,
            Ok(_) => panic!("owner for '{extra}' must refuse publication"),
        };
        assert!(matches!(
            rejection.reason(),
            LifecycleError::WrongState { symbol, .. } if symbol.as_ref() == extra
        ));
        let (_, recovered) = rejection.into_parts();
        assert_eq!(recovered.len(), 2);
        assert_eq!(
            recovered.get(&binding_target("m", "f")).map(String::as_str),
            Some("body-owner")
        );
        assert_eq!(
            recovered
                .get(&binding_target("m", extra))
                .map(String::as_str),
            Some("extra-owner")
        );
        assert!(live.all_symbols().next().is_none());
    }
}

#[test]
fn compiled_staged_publication_returns_all_owners_after_late_multi_row_refusal() {
    let (old_owner, _old_drops) = drop_spy("old-f");
    let mut live = SymbolTable::<DropSpy, ()>::new_with_params(ModuleFullPath::from("m"));
    live.install_concrete(
        Symbol::from("f"),
        concrete_scheme(),
        Vec::new(),
        None,
        0,
        CallableOrigin::Plain,
        Realization::Body {
            view: view(),
            code: Some(old_owner),
        },
        Some(ast()),
        Vec::new(),
        Visibility::Public,
    )
    .unwrap();
    live.expose_candidate(
        Symbol::from("f"),
        FQSymbol {
            module: ModuleFullPath::from("dep"),
            symbol: Symbol::from("f"),
        },
        Visibility::Private,
    )
    .unwrap();
    let claimed = live
        .get("f")
        .unwrap()
        .callable()
        .unwrap()
        .arm
        .life
        .claimed_slot()
        .unwrap();
    live.retired_slots.push(RetiredSlot {
        slot: claimed,
        reason: RetireReason::AbiChanging {
            symbol: Symbol::from("prior"),
        },
    });
    let f_revision = live.symbol_revision(&Symbol::from("f"));
    let g_revision = live.symbol_revision(&Symbol::from("g"));
    let candidates = live.name_candidates(&Symbol::from("f")).to_vec();
    let tombstones = live.retired_slots.clone();
    let live_written_impl = written_impl("m", "display");
    live.written_trait_impls.push(live_written_impl.clone());

    let mut staging = SymbolTable::<DropSpy, ()>::new_with_params(ModuleFullPath::from("m"));
    for (name, seq) in [("f", 0), ("g", 1)] {
        staging
            .install_concrete(
                Symbol::from(name),
                concrete_scheme(),
                Vec::new(),
                None,
                seq,
                CallableOrigin::Plain,
                Realization::Body {
                    view: view(),
                    code: None,
                },
                Some(ast()),
                Vec::new(),
                Visibility::Public,
            )
            .unwrap();
    }
    let (new_f, new_f_drops) = drop_spy("new-f");
    let (new_g, new_g_drops) = drop_spy("new-g");
    let owners = HashMap::from([
        (binding_target("m", "f"), new_f),
        (binding_target("m", "g"), new_g),
    ]);

    let rejection = match live.publish_compiled_staged(
        staging,
        &[StagedPublicationDecision::PreserveAbi {
            symbol: Symbol::from("f"),
        }],
        owners,
    ) {
        Err(rejection) => rejection,
        Ok(_) => panic!("duplicate live claim must refuse the complete cluster"),
    };
    assert!(matches!(
        rejection.reason(),
        LifecycleError::DuplicateSlot { .. }
    ));
    assert_eq!(new_f_drops.load(Ordering::SeqCst), 0);
    assert_eq!(new_g_drops.load(Ordering::SeqCst), 0);
    assert!(live.get("g").is_none());
    assert_eq!(live.symbol_revision(&Symbol::from("f")), f_revision);
    assert_eq!(live.symbol_revision(&Symbol::from("g")), g_revision);
    assert_eq!(live.name_candidates(&Symbol::from("f")), candidates);
    assert_eq!(live.retired_slots, tombstones);
    assert_eq!(live.written_trait_impls, vec![live_written_impl]);

    let (_, recovered) = rejection.into_parts();
    assert_eq!(recovered.len(), 2);
    assert_eq!(recovered[&binding_target("m", "f")].label, "new-f");
    assert_eq!(recovered[&binding_target("m", "g")].label, "new-g");
    assert_eq!(new_f_drops.load(Ordering::SeqCst), 0);
    assert_eq!(new_g_drops.load(Ordering::SeqCst), 0);
    drop(recovered);
    assert_eq!(new_f_drops.load(Ordering::SeqCst), 1);
    assert_eq!(new_g_drops.load(Ordering::SeqCst), 1);
}

#[test]
fn compiled_owner_attachment_recovers_earlier_rows_on_late_candidate_inconsistency() {
    let live = SymbolTable::<DropSpy, ()>::new_with_params(ModuleFullPath::from("m"));
    let mut staging = SymbolTable::<DropSpy, ()>::new_with_params(ModuleFullPath::from("m"));
    for (name, seq) in [("f", 0), ("g", 1)] {
        staging
            .install_concrete(
                Symbol::from(name),
                concrete_scheme(),
                Vec::new(),
                None,
                seq,
                CallableOrigin::Plain,
                Realization::Body {
                    view: view(),
                    code: None,
                },
                Some(ast()),
                Vec::new(),
                Visibility::Public,
            )
            .unwrap();
    }
    let mut plan = live.plan_staged_publication(staging, &[]).unwrap();
    plan.candidate.symbols.remove(&Symbol::from("g"));
    let (f_owner, f_drops) = drop_spy("f");
    let (g_owner, g_drops) = drop_spy("g");

    let (reason, recovered) = attach_compiled_publication_owners(
        &mut plan,
        HashMap::from([
            (binding_target("m", "f"), f_owner),
            (binding_target("m", "g"), g_owner),
        ]),
    )
    .unwrap_err();
    assert!(matches!(
        reason,
        LifecycleError::MissingBinding { symbol } if symbol.as_ref() == "g"
    ));
    assert_eq!(recovered.len(), 2);
    assert_eq!(recovered[&binding_target("m", "f")].label, "f");
    assert_eq!(recovered[&binding_target("m", "g")].label, "g");
    assert_eq!(f_drops.load(Ordering::SeqCst), 0);
    assert_eq!(g_drops.load(Ordering::SeqCst), 0);
}

#[test]
fn compiled_staged_publication_refusal_matrix_is_atomic_and_returns_submitted_owners() {
    let owners = || HashMap::from([(binding_target("m", "f"), "new-f".to_owned())]);

    let mut wrong_module = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    let rejection =
        match wrong_module.publish_compiled_staged(owner_table("other", None), &[], owners()) {
            Err(rejection) => rejection,
            Ok(_) => panic!("wrong-module staging must be refused"),
        };
    assert!(matches!(
        rejection.reason(),
        LifecycleError::WrongModule { .. }
    ));
    assert_eq!(rejection.into_parts().1[&binding_target("m", "f")], "new-f");
    assert!(wrong_module.all_symbols().next().is_none());

    let mut owner_bearing_staging = owner_table("m", Some("illegal-staging-owner"));
    let mut live = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    let rejection = match live.publish_compiled_staged(
        std::mem::replace(
            &mut owner_bearing_staging,
            SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("unused")),
        ),
        &[],
        owners(),
    ) {
        Err(rejection) => rejection,
        Ok(_) => panic!("owner-bearing staging must be refused"),
    };
    assert!(matches!(
        rejection.reason(),
        LifecycleError::WrongState { .. }
    ));
    assert_eq!(rejection.into_parts().1[&binding_target("m", "f")], "new-f");
    assert!(live.all_symbols().next().is_none());

    let mut collision = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    collision
        .install_binding(
            Symbol::from("f"),
            Binding::new(
                Decl::Type(TypeRecord::Intrinsic {
                    ty: Type::Int,
                    docstring: None,
                }),
                Visibility::Private,
            ),
        )
        .unwrap();
    let collision_revision = collision.symbol_revision(&Symbol::from("f"));
    let rejection = match collision.publish_compiled_staged(owner_table("m", None), &[], owners()) {
        Err(rejection) => rejection,
        Ok(_) => panic!("non-callable collision must be refused"),
    };
    assert!(matches!(
        rejection.reason(),
        LifecycleError::NotCallable { .. }
    ));
    assert_eq!(rejection.into_parts().1[&binding_target("m", "f")], "new-f");
    assert!(matches!(
        collision.get("f").unwrap().declaration,
        Decl::Type(_)
    ));
    assert_eq!(
        collision.symbol_revision(&Symbol::from("f")),
        collision_revision
    );

    let mut missing_decision = owner_table("m", Some("old-f"));
    let old_slot = missing_decision
        .get("f")
        .unwrap()
        .callable_got_slot()
        .unwrap();
    let decision_revision = missing_decision.symbol_revision(&Symbol::from("f"));
    let rejection =
        match missing_decision.publish_compiled_staged(owner_table("m", None), &[], owners()) {
            Err(rejection) => rejection,
            Ok(_) => panic!("missing ABI decision must be refused"),
        };
    assert!(matches!(
        rejection.reason(),
        LifecycleError::WrongState { .. }
    ));
    assert_eq!(rejection.into_parts().1[&binding_target("m", "f")], "new-f");
    assert_eq!(
        missing_decision.get("f").unwrap().callable_got_slot(),
        Some(old_slot)
    );
    assert_eq!(compiled_owner(&missing_decision, "f"), Some("old-f"));
    assert_eq!(
        missing_decision.symbol_revision(&Symbol::from("f")),
        decision_revision
    );
    assert!(missing_decision.retired_slots().is_empty());

    let mut exhausted = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    for index in 0..GOT_TABLE_SIZE {
        exhausted.retired_slots.push(RetiredSlot {
            slot: CallableSlot(index),
            reason: RetireReason::AbiChanging {
                symbol: Symbol::from("retired"),
            },
        });
    }
    let tombstones = exhausted.retired_slots.clone();
    let revision = exhausted.symbol_revision(&Symbol::from("f"));
    let rejection = match exhausted.publish_compiled_staged(owner_table("m", None), &[], owners()) {
        Err(rejection) => rejection,
        Ok(_) => panic!("full live GOT must refuse a fresh published slot"),
    };
    assert!(matches!(
        rejection.reason(),
        LifecycleError::SlotMint(SlotMintError::Exhausted(_))
    ));
    assert_eq!(rejection.into_parts().1[&binding_target("m", "f")], "new-f");
    assert!(exhausted.get("f").is_none());
    assert_eq!(exhausted.retired_slots, tombstones);
    assert_eq!(exhausted.symbol_revision(&Symbol::from("f")), revision);
}

fn live_table_with_publication_state() -> SymbolTable<String, ()> {
    let mut live = owner_table("m", Some("old-f"));
    live.expose_candidate(
        Symbol::from("f"),
        FQSymbol {
            module: ModuleFullPath::from("dep"),
            symbol: Symbol::from("f"),
        },
        Visibility::Private,
    )
    .unwrap();
    live.retired_slots.push(RetiredSlot {
        slot: CallableSlot(7),
        reason: RetireReason::AbiChanging {
            symbol: Symbol::from("retired"),
        },
    });
    live
}

#[test]
fn compiled_staged_publication_rejects_staging_tombstone_without_live_mutation() {
    let mut live = live_table_with_publication_state();
    let live_slot = live.get("f").unwrap().callable_got_slot();
    let live_revision = live.symbol_revision(&Symbol::from("f"));
    let live_tombstones = live.retired_slots.clone();
    let live_candidates = live.name_candidates(&Symbol::from("f")).to_vec();
    let live_symbols = live
        .all_symbols()
        .map(|(name, _)| name.clone())
        .collect::<Vec<_>>();

    let mut staging = owner_table("m", None);
    staging.retired_slots.push(RetiredSlot {
        slot: CallableSlot(8),
        reason: RetireReason::AbiChanging {
            symbol: Symbol::from("staged-retired"),
        },
    });
    let rejection = match live.publish_compiled_staged(
        staging,
        &[StagedPublicationDecision::PreserveAbi {
            symbol: Symbol::from("f"),
        }],
        HashMap::from([(binding_target("m", "f"), "new-f".to_owned())]),
    ) {
        Err(rejection) => rejection,
        Ok(_) => panic!("staging tombstone must refuse compiled publication"),
    };
    assert!(matches!(
        rejection.reason(),
        LifecycleError::WrongState { expected, .. }
            if *expected == "unpublished staging without retired slots"
    ));
    let (_, recovered) = rejection.into_parts();
    assert_eq!(recovered.len(), 1);
    assert_eq!(recovered[&binding_target("m", "f")], "new-f");
    assert_eq!(live.get("f").unwrap().callable_got_slot(), live_slot);
    assert_eq!(compiled_owner(&live, "f"), Some("old-f"));
    assert_eq!(live.symbol_revision(&Symbol::from("f")), live_revision);
    assert_eq!(live.retired_slots, live_tombstones);
    assert_eq!(live.name_candidates(&Symbol::from("f")), live_candidates);
    assert_eq!(
        live.all_symbols()
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>(),
        live_symbols
    );
}

#[test]
fn compiled_staged_publication_rejects_declared_life_without_live_mutation() {
    let mut live = live_table_with_publication_state();
    let live_slot = live.get("f").unwrap().callable_got_slot();
    let live_revision = live.symbol_revision(&Symbol::from("f"));
    let live_tombstones = live.retired_slots.clone();
    let live_candidates = live.name_candidates(&Symbol::from("f")).to_vec();
    let live_symbols = live
        .all_symbols()
        .map(|(name, _)| name.clone())
        .collect::<Vec<_>>();

    let mut staging = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    staging
        .declare(
            Symbol::from("f"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            Visibility::Public,
        )
        .unwrap();
    assert!(matches!(
        &staging.get("f").unwrap().callable().unwrap().arm.life,
        Life::Declared { .. }
    ));
    let rejection = match live.publish_compiled_staged(
        staging,
        &[],
        HashMap::from([(binding_target("m", "f"), "new-f".to_owned())]),
    ) {
        Err(rejection) => rejection,
        Ok(_) => panic!("Declared staging must refuse compiled publication"),
    };
    assert!(matches!(
        rejection.reason(),
        LifecycleError::WrongState { expected, .. }
            if *expected == "a settled staged callable"
    ));
    let (_, recovered) = rejection.into_parts();
    assert_eq!(recovered.len(), 1);
    assert_eq!(recovered[&binding_target("m", "f")], "new-f");
    assert_eq!(live.get("f").unwrap().callable_got_slot(), live_slot);
    assert_eq!(compiled_owner(&live, "f"), Some("old-f"));
    assert_eq!(live.symbol_revision(&Symbol::from("f")), live_revision);
    assert_eq!(live.retired_slots, live_tombstones);
    assert_eq!(live.name_candidates(&Symbol::from("f")), live_candidates);
    assert_eq!(
        live.all_symbols()
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>(),
        live_symbols
    );
}

#[test]
fn staged_slotless_replacement_retires_slot_and_keeps_unrelated_live_candidates() {
    let mut live = owner_table("m", Some("compiled"));
    let old_slot = live.get("f").unwrap().callable_got_slot().unwrap();
    live.expose_candidate(
        Symbol::from("f"),
        FQSymbol {
            module: ModuleFullPath::from("dependency"),
            symbol: Symbol::from("f"),
        },
        Visibility::Public,
    )
    .unwrap();

    let mut staging = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    staging
        .install_template(
            Symbol::from("f"),
            template_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    let records = live.publish_staged(staging, &[]).unwrap();
    assert_eq!(
        records[0].bodies[0].prior_slot.map(|slot| slot.index()),
        Some(old_slot)
    );
    assert!(records[0].bodies[0].published_slot.is_none());
    assert_eq!(
        records[0].bodies[0].displaced_owner.as_deref(),
        Some("compiled")
    );
    assert_eq!(live.retired_slots()[0].slot.index(), old_slot);
    assert_eq!(live.name_candidates(&Symbol::from("f")).len(), 2);
}

#[test]
fn staged_slotted_primitive_cannot_be_relabelled_inline_or_host_promised() {
    let mut live = slotted_rust_primitive_table();
    let slot = live.get("primitive").unwrap().callable_got_slot().unwrap();
    let mut inline = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    inline
        .install_inline(
            Symbol::from("primitive"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            None,
            Visibility::Public,
        )
        .unwrap();
    assert!(matches!(
        live.publish_staged(inline, &[]),
        Err(LifecycleError::WrongState { .. })
    ));
    assert_eq!(
        live.get("primitive").unwrap().callable_got_slot(),
        Some(slot)
    );
    assert!(live.retired_slots().is_empty());

    let mut host = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    host.install_host_promised(
        Symbol::from("primitive"),
        concrete_scheme(),
        Vec::new(),
        None,
        0,
        Visibility::Public,
    )
    .unwrap();
    assert!(matches!(
        live.publish_staged(host, &[]),
        Err(LifecycleError::WrongState { .. })
    ));
    assert_eq!(
        live.get("primitive").unwrap().callable_got_slot(),
        Some(slot)
    );
    assert!(live.retired_slots().is_empty());
}

fn raw_callable(scheme: Scheme, origin: CallableOrigin, life: Life<()>) -> Binding<()> {
    Binding::new(
        Decl::Callable(Callable {
            docstring: None,
            seq: 0,
            origin,
            arm: CallableArm::new(scheme, Vec::new(), life),
        }),
        Visibility::Public,
    )
}

#[test]
fn load_validation_rejects_duplicate_claims_and_claim_tombstone_collision() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    let slot = CallableSlot(2);
    table.replace_binding(
        Symbol::from("a"),
        raw_callable(
            concrete_scheme(),
            CallableOrigin::Plain,
            Life::Concrete {
                slot,
                realization: body(),
                minted_from: None,
                ast: Some(ast()),
                callees: Vec::new(),
                value_use: false,
                mode_summary: None,
            },
        ),
    );
    table.replace_binding(
        Symbol::from("b"),
        raw_callable(
            concrete_scheme(),
            CallableOrigin::Plain,
            Life::Declared { prior: Some(slot) },
        ),
    );
    assert_eq!(
        table.validate_lifecycle(),
        Err(LifecycleError::DuplicateSlot { slot: 2 })
    );

    table.symbols.remove("b");
    table.retired_slots.push(RetiredSlot {
        slot,
        reason: RetireReason::AbiChanging {
            symbol: Symbol::from("old"),
        },
    });
    assert_eq!(
        table.validate_lifecycle(),
        Err(LifecycleError::DuplicateSlot { slot: 2 })
    );
}

#[test]
fn load_validation_counts_declared_prior_and_duplicate_tombstones_as_claims() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    let slot = CallableSlot(3);
    table.replace_binding(
        Symbol::from("live"),
        raw_callable(
            concrete_scheme(),
            CallableOrigin::Plain,
            Life::Concrete {
                slot,
                realization: body(),
                minted_from: None,
                ast: Some(ast()),
                callees: Vec::new(),
                value_use: false,
                mode_summary: None,
            },
        ),
    );
    table.replace_binding(
        Symbol::from("pending"),
        raw_callable(
            concrete_scheme(),
            CallableOrigin::Plain,
            Life::Declared { prior: Some(slot) },
        ),
    );
    assert_eq!(
        table.validate_lifecycle(),
        Err(LifecycleError::DuplicateSlot { slot: 3 })
    );

    table.symbols.clear();
    table.replace_binding(
        Symbol::from("pending"),
        raw_callable(
            concrete_scheme(),
            CallableOrigin::Plain,
            Life::Declared {
                prior: Some(CallableSlot(GOT_TABLE_SIZE)),
            },
        ),
    );
    assert_eq!(
        table.validate_lifecycle(),
        Err(LifecycleError::SlotOutOfRange {
            slot: GOT_TABLE_SIZE
        })
    );

    table.symbols.clear();
    for symbol in ["old-a", "old-b"] {
        table.retired_slots.push(RetiredSlot {
            slot,
            reason: RetireReason::AbiChanging {
                symbol: Symbol::from(symbol),
            },
        });
    }
    assert_eq!(
        table.validate_lifecycle(),
        Err(LifecycleError::DuplicateSlot { slot: 3 })
    );
}

#[test]
fn load_validation_rejects_nonconcrete_and_out_of_range_claims() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    table.replace_binding(
        Symbol::from("bad"),
        raw_callable(
            template_scheme(),
            CallableOrigin::Plain,
            Life::Concrete {
                slot: CallableSlot(0),
                realization: body(),
                minted_from: None,
                ast: Some(ast()),
                callees: Vec::new(),
                value_use: false,
                mode_summary: None,
            },
        ),
    );
    assert!(matches!(
        table.validate_lifecycle(),
        Err(LifecycleError::NonConcreteSlot { .. })
    ));

    table.symbols.clear();
    table.retired_slots.push(RetiredSlot {
        slot: CallableSlot(GOT_TABLE_SIZE),
        reason: RetireReason::AbiChanging {
            symbol: Symbol::from("old"),
        },
    });
    assert_eq!(
        table.validate_lifecycle(),
        Err(LifecycleError::SlotOutOfRange {
            slot: GOT_TABLE_SIZE
        })
    );
}

fn fq_type() -> FQTypeName {
    FQTypeName::new(ModuleFullPath::from("m"), TypeName::from("T"))
}

fn origins() -> Vec<CallableOrigin> {
    vec![
        CallableOrigin::Plain,
        CallableOrigin::TraitMethod {
            shell: FQSymbol {
                module: ModuleFullPath::from("m"),
                symbol: Symbol::from("impl"),
            },
            trait_name: FQTraitName::new(ModuleFullPath::from("m"), TraitName::from("Show")),
            impl_type: fq_type(),
        },
        CallableOrigin::Ctor {
            type_name: fq_type(),
            tag: 0,
            field_count: 0,
            type_def: None,
        },
        CallableOrigin::Accessor {
            type_name: fq_type(),
            field: Symbol::from("v"),
        },
        CallableOrigin::RustPrimitive,
        CallableOrigin::PlatformEffect {
            scheduling_class: SchedulingClass::Sequential,
            poll_shape: false,
        },
    ]
}

#[derive(Debug, Clone, Copy)]
enum State {
    Declared,
    Template,
    Concrete,
    Inline,
    HostPromised,
}

fn life_for(origin: &CallableOrigin, state: State) -> Life<()> {
    match state {
        State::Declared => Life::Declared { prior: None },
        State::Template => {
            let body = match origin {
                CallableOrigin::RustPrimitive => TemplateBody::UniformRust {
                    abi_name: LinkerSymbol::from("shim"),
                },
                CallableOrigin::Ctor { .. } | CallableOrigin::Accessor { .. } => {
                    TemplateBody::Synth(SynthSpec { variant: ast() })
                }
                _ => TemplateBody::Ast(ast()),
            };
            Life::Template {
                body,
                kind: TemplateKind::Parametric,
                callees: Vec::new(),
            }
        }
        State::Concrete => {
            let realization = match origin {
                CallableOrigin::PlatformEffect { .. } => Realization::Dll,
                CallableOrigin::RustPrimitive => Realization::ExternShim,
                _ => body(),
            };
            Life::Concrete {
                slot: CallableSlot(0),
                realization,
                minted_from: None,
                ast: None,
                callees: Vec::new(),
                value_use: false,
                mode_summary: None,
            }
        }
        State::Inline => Life::Inline { mode_summary: None },
        State::HostPromised => Life::HostPromised,
    }
}

fn expected_legal(origin: &CallableOrigin, state: State) -> bool {
    match origin {
        CallableOrigin::PlatformEffect { .. } => matches!(state, State::Concrete),
        CallableOrigin::RustPrimitive => matches!(
            state,
            State::Template | State::Concrete | State::Inline | State::HostPromised
        ),
        CallableOrigin::Ctor { .. } | CallableOrigin::Accessor { .. } => {
            matches!(state, State::Template | State::Concrete)
        }
        _ => matches!(state, State::Declared | State::Template | State::Concrete),
    }
}

#[test]
fn load_validation_exercises_exhaustive_origin_life_matrix() {
    let states = [
        State::Declared,
        State::Template,
        State::Concrete,
        State::Inline,
        State::HostPromised,
    ];
    for origin in origins() {
        for state in states {
            let scheme = if matches!(state, State::Template) {
                template_scheme()
            } else {
                concrete_scheme()
            };
            let mut table = SymbolTable::new(ModuleFullPath::from("m"));
            table.replace_binding(
                Symbol::from("f"),
                raw_callable(scheme, origin.clone(), life_for(&origin, state)),
            );
            assert_eq!(
                table.validate_lifecycle().is_ok(),
                expected_legal(&origin, state),
                "origin={origin:?}, state={state:?}"
            );
        }
    }
}

#[test]
fn funnels_reject_incompatible_template_and_realization_payloads_atomically() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(
        &mut table,
        "template",
        template_scheme(),
        CallableOrigin::Plain,
    );
    assert!(matches!(
        table.settle_template(
            &Symbol::from("template"),
            TemplateBody::Synth(SynthSpec { variant: ast() }),
            TemplateKind::Parametric,
            Vec::new(),
        ),
        Err(LifecycleError::IllegalRealization { .. })
    ));
    assert!(matches!(
        table.get("template").unwrap().callable().unwrap().arm.life,
        Life::Declared { prior: None }
    ));

    assert!(matches!(
        table.install_concrete(
            Symbol::from("concrete"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            Realization::Dll,
            None,
            Vec::new(),
            Visibility::Public,
        ),
        Err(LifecycleError::IllegalRealization { .. })
    ));
    assert!(table.get("concrete").is_none());
}

#[test]
fn serde_and_clone_bypass_are_rejected_by_validation() {
    let mut valid = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut valid, "f", concrete_scheme(), CallableOrigin::Plain);
    let slot = valid
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();

    let mut cloned = valid.clone();
    cloned.replace_binding(
        Symbol::from("g"),
        raw_callable(
            concrete_scheme(),
            CallableOrigin::Plain,
            Life::Declared { prior: Some(slot) },
        ),
    );
    assert!(matches!(
        cloned.validate_lifecycle(),
        Err(LifecycleError::DuplicateSlot { .. })
    ));

    let json = serde_json::to_string(&cloned).unwrap();
    let restored: SymbolTable = serde_json::from_str(&json).unwrap();
    assert!(matches!(
        restored.validate_lifecycle(),
        Err(LifecycleError::DuplicateSlot { .. })
    ));
}

#[test]
fn platform_manifest_slot_and_fresh_mint_share_one_claim_space() {
    let mut table = SymbolTable::new(ModuleFullPath::from("platform"));
    let platform = table
        .install_platform(
            Symbol::from("effect"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            SchedulingClass::Sequential,
            false,
            0,
            Visibility::Public,
        )
        .unwrap();
    assert_eq!(platform.index(), 0);

    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    let fresh = table
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();
    assert_eq!(fresh.index(), 1);
}

#[test]
fn illegal_funnels_refuse_without_mutating_the_table() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    assert!(matches!(
        table.declare(
            Symbol::from("effect"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::PlatformEffect {
                scheduling_class: SchedulingClass::Sequential,
                poll_shape: false,
            },
            Visibility::Public,
        ),
        Err(LifecycleError::IllegalOriginState { .. })
    ));
    assert!(table.get("effect").is_none());

    table
        .install_platform(
            Symbol::from("effect"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            SchedulingClass::Sequential,
            false,
            0,
            Visibility::Public,
        )
        .unwrap();
    assert!(matches!(
        table.get("effect").unwrap().callable().unwrap().arm.life,
        Life::Concrete {
            realization: Realization::Dll,
            ..
        }
    ));
}

#[test]
fn install_instance_derives_key_preserves_backlink_and_mints_slot() {
    let mut table = SymbolTable::new(ModuleFullPath::from("consumer"));
    table
        .install_template(
            Symbol::from("generic"),
            template_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();

    let link = InstanceLink::from_type_args(
        CallableTarget::Binding(FQSymbol {
            module: ModuleFullPath::from("producer"),
            symbol: Symbol::from("generic"),
        }),
        vec![ConcreteType::Int],
    );
    let expected_key = crate::concrete_callable_key(
        &FQSymbol {
            module: "producer".into(),
            symbol: "generic".into(),
        },
        &ConcreteType::Fn(vec![ConcreteType::Int], Box::new(ConcreteType::Int)),
    )
    .unwrap();
    let (key, slot) = table
        .install_instance(
            link.clone(),
            scheme(Type::Fn(vec![Type::Int], Box::new(Type::Int))),
            Vec::new(),
            None,
            1,
            CallableOrigin::Plain,
            body(),
            Some(ast()),
            Vec::new(),
        )
        .unwrap();
    assert_eq!(key, expected_key);
    assert_eq!(slot.index(), 0);
    assert_eq!(
        table.get(key.as_ref()).unwrap().callable_got_slot(),
        Some(0)
    );
    let callable = table.get(key.as_ref()).unwrap().callable().unwrap();
    assert!(matches!(
        &callable.arm.life,
        Life::Concrete {
            minted_from: Some(found),
            ..
        } if found == &link
    ));
}

#[test]
fn template_owner_is_the_owning_declaration_for_an_instance_only() {
    let mut table = SymbolTable::new(ModuleFullPath::from("consumer"));
    table
        .install_template(
            Symbol::from("generic"),
            template_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    table
        .install_concrete(
            Symbol::from("authored"),
            concrete_scheme(),
            Vec::new(),
            None,
            1,
            CallableOrigin::Plain,
            body(),
            Some(ast()),
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    let mut instance_key = |template: CallableTarget, param: Type, concrete: ConcreteType| {
        table
            .install_instance(
                InstanceLink::from_type_args(template, vec![concrete]),
                scheme(Type::Fn(vec![param.clone()], Box::new(param))),
                Vec::new(),
                None,
                2,
                CallableOrigin::Plain,
                body(),
                Some(ast()),
                Vec::new(),
            )
            .unwrap()
            .0
    };
    let from_binding = instance_key(
        binding_target("producer", "generic"),
        Type::Int,
        ConcreteType::Int,
    );
    let from_arm = instance_key(
        overload_target("library", "family", 1),
        Type::Bool,
        ConcreteType::Bool,
    );

    let arm = |name: &str| table.get(name).unwrap().callable().unwrap().arm.clone();
    let fq = |module: &str, symbol: &str| FQSymbol {
        module: ModuleFullPath::from(module),
        symbol: Symbol::from(symbol),
    };
    // The instances live in `consumer`; each answers the declaration owning
    // its template: the template itself, or the overload family of an arm.
    assert_eq!(
        arm(from_binding.as_ref()).template_owner(),
        Some(&fq("producer", "generic"))
    );
    assert_eq!(
        arm(from_arm.as_ref()).template_owner(),
        Some(&fq("library", "family"))
    );
    assert_eq!(arm("authored").template_owner(), None);
    assert_eq!(arm("generic").template_owner(), None);
    for name in [
        from_binding.as_ref(),
        from_arm.as_ref(),
        "authored",
        "generic",
    ] {
        let arm = arm(name);
        assert_eq!(
            arm.template_module(),
            arm.template_owner().map(|owner| &owner.module),
            "{name}"
        );
    }
}

#[test]
fn mismatched_instance_candidate_is_rejected_before_mutation() {
    let mut table = SymbolTable::new(ModuleFullPath::from("consumer"));
    let link = InstanceLink::from_type_args(
        CallableTarget::Binding(FQSymbol {
            module: ModuleFullPath::from("producer"),
            symbol: Symbol::from("generic"),
        }),
        vec![ConcreteType::Int],
    );
    let expected = crate::concrete_callable_key(
        &FQSymbol {
            module: "producer".into(),
            symbol: "generic".into(),
        },
        &ConcreteType::Fn(vec![ConcreteType::Int], Box::new(ConcreteType::Int)),
    )
    .unwrap();
    let actual = Symbol::from("wrong-key");
    let slot = table
        .mint_callable_slot(
            &Symbol::from("f"),
            &scheme(Type::Fn(vec![Type::Int], Box::new(Type::Int))),
        )
        .unwrap();
    let candidate = Callable {
        docstring: None,
        seq: 0,
        origin: CallableOrigin::Plain,
        arm: CallableArm::new(
            scheme(Type::Fn(vec![Type::Int], Box::new(Type::Int))),
            Vec::new(),
            Life::Concrete {
                slot,
                realization: body(),
                minted_from: Some(link),
                ast: Some(ast()),
                callees: Vec::new(),
                value_use: false,
                mode_summary: None,
            },
        ),
    };

    assert_eq!(
        table.install_settled_callable(actual.clone(), candidate, Visibility::Private),
        Err(LifecycleError::InstanceKeyMismatch {
            symbol: actual.clone(),
            expected,
        })
    );
    assert!(table.get(actual.as_ref()).is_none());
    assert_eq!(table.all_symbols().count(), 0);
}

#[test]
fn restored_instance_with_tampered_storage_key_is_rejected_exactly() {
    let mut table = SymbolTable::new(ModuleFullPath::from("consumer"));
    let link = InstanceLink::from_type_args(
        CallableTarget::Binding(FQSymbol {
            module: ModuleFullPath::from("producer"),
            symbol: Symbol::from("generic"),
        }),
        vec![ConcreteType::Int],
    );
    let expected = crate::concrete_callable_key(
        &FQSymbol {
            module: "producer".into(),
            symbol: "generic".into(),
        },
        &ConcreteType::Fn(vec![ConcreteType::Int], Box::new(ConcreteType::Int)),
    )
    .unwrap();
    table
        .install_instance(
            link,
            scheme(Type::Fn(vec![Type::Int], Box::new(Type::Int))),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            body(),
            Some(ast()),
            Vec::new(),
        )
        .unwrap();

    let actual = Symbol::from("tampered-key");
    let mut serialized = serde_json::to_value(&table).unwrap();
    let symbols = serialized
        .get_mut("symbols")
        .and_then(serde_json::Value::as_object_mut)
        .expect("symbol table serializes its private binding map");
    let binding = symbols
        .remove(expected.as_ref())
        .expect("installed instance key is serialized");
    symbols.insert(actual.to_string(), binding);
    let restored: SymbolTable = serde_json::from_value(serialized).unwrap();

    assert_eq!(
        restored.validate_lifecycle(),
        Err(LifecycleError::InstanceKeyMismatch {
            symbol: actual,
            expected,
        })
    );
}

#[test]
fn typed_demand_and_link_share_one_lossless_instance_key() {
    let selected_scheme = key_template(vec![Type::Var(0), Type::Var(1)], Type::Int, vec![0, 1]);
    let template = FQSymbol {
        module: ModuleFullPath::from("producer"),
        symbol: Symbol::from("apply"),
    };
    let vec_name = FQTypeName::new(ModuleFullPath::from("collections"), TypeName::from("Vec"));
    let args = vec![
        ConcreteType::ADT(vec_name.clone(), vec![ConcreteType::Int]),
        ConcreteType::Fn(vec![ConcreteType::String], Box::new(ConcreteType::Bool)),
    ];
    let target = CallableTarget::Binding(template.clone());
    let demand = MonoDemand::from_type_args(target.clone(), args.clone(), Span::SYNTHETIC);
    let link = demand.instance_link();
    assert_eq!(link.template, target);
    assert_eq!(link.type_args, args);
    assert_eq!(
        demand.instance_key(&selected_scheme).unwrap(),
        link.instance_key(&selected_scheme).unwrap()
    );

    let other_home = InstanceLink::from_type_args(
        CallableTarget::Binding(FQSymbol {
            module: ModuleFullPath::from("other"),
            symbol: Symbol::from("apply"),
        }),
        link.type_args.clone(),
    );
    assert_ne!(
        link.instance_key(&selected_scheme).unwrap(),
        other_home.instance_key(&selected_scheme).unwrap()
    );
    let other_adt_arg = InstanceLink::from_type_args(
        link.template.clone(),
        vec![
            ConcreteType::ADT(vec_name, vec![ConcreteType::String]),
            ConcreteType::Fn(vec![ConcreteType::String], Box::new(ConcreteType::Bool)),
        ],
    );
    assert_ne!(
        link.instance_key(&selected_scheme).unwrap(),
        other_adt_arg.instance_key(&selected_scheme).unwrap()
    );
}

fn trait_name() -> FQTraitName {
    FQTraitName::new(ModuleFullPath::from("traits"), TraitName::from("Display"))
}

fn impl_type() -> FQTypeName {
    FQTypeName::new(ModuleFullPath::from("types"), TypeName::from("Thing"))
}

fn written_method(name: &str) -> ImplMethod {
    ImplMethod {
        name: Symbol::from(name),
        source: ImplMethodSource::Written,
    }
}

fn inherited_method(name: &str) -> ImplMethod {
    ImplMethod {
        name: Symbol::from(name),
        source: ImplMethodSource::Inherited,
    }
}

fn written_impl(writer: &str, method: &str) -> WrittenTraitImpl {
    labelled_written_impl(writer, method, "Display.Thing")
}

fn labelled_written_impl(writer: &str, method: &str, label: &str) -> WrittenTraitImpl {
    WrittenTraitImpl::new(
        trait_name(),
        impl_type(),
        ModuleFullPath::from(writer),
        vec![written_method(method)],
        Visibility::Public,
        Symbol::from(label),
    )
}

#[test]
fn trait_method_install_is_idempotent_and_conflict_checked() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let method = method_record(
        Type::Int,
        vec![Symbol::from("self")],
        Some("display".into()),
        trait_name(),
    );
    table
        .install_trait_method(Symbol::from("display"), method.clone(), Visibility::Public)
        .unwrap();
    table
        .install_trait_method(Symbol::from("display"), method, Visibility::Public)
        .unwrap();
    assert_eq!(table.name_candidates(&Symbol::from("display")).len(), 1);
    let divergent = method_record(Type::Bool, vec![Symbol::from("self")], None, trait_name());
    assert!(matches!(
        table.install_trait_method(Symbol::from("display"), divergent, Visibility::Public),
        Err(LifecycleError::WrongState { .. })
    ));
    assert_eq!(table.name_candidates(&Symbol::from("display")).len(), 1);
    assert_eq!(table.all_symbols().count(), 1);
    table
        .install_binding(
            crate::member_key("Display", "occupied"),
            non_callable_binding(),
        )
        .unwrap();
    assert!(matches!(
        table.install_trait_method(
            Symbol::from("occupied"),
            method_record(Type::Int, Vec::new(), None, trait_name()),
            Visibility::Private,
        ),
        Err(LifecycleError::WrongState { .. })
    ));
}

#[test]
fn trait_method_dedicated_funnel_cannot_be_bypassed_or_removed() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let name = Symbol::from("display");
    let canonical = crate::member_key("Display", "display");
    let method = method_record(
        Type::Int,
        vec![Symbol::from("self")],
        Some("original".into()),
        trait_name(),
    );
    let direct = Binding::new(Decl::TraitMethod(method.clone()), Visibility::Public);
    assert!(matches!(
        table.install_binding(name.clone(), direct),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(table.get(name.as_ref()).is_none());

    table
        .install_trait_method(name.clone(), method, Visibility::Public)
        .unwrap();
    let divergent = Binding::new(
        Decl::TraitMethod(method_record(
            Type::Bool,
            Vec::new(),
            Some("divergent".into()),
            trait_name(),
        )),
        Visibility::Private,
    );
    assert!(matches!(
        table.install_binding(canonical.clone(), divergent),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(matches!(
        table.remove_non_callable(&canonical),
        Err(LifecycleError::WrongState { .. })
    ));
    assert_eq!(
        table
            .get(canonical.as_ref())
            .unwrap()
            .trait_method()
            .unwrap()
            .docstring
            .as_deref(),
        Some("original")
    );
}

#[test]
fn trait_method_is_dispatchable_but_never_defined() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    table
        .install_trait_method(
            Symbol::from("display"),
            method_record(Type::Int, vec![Symbol::from("self")], None, trait_name()),
            Visibility::Public,
        )
        .unwrap();

    let binding = table.get("Display.display").unwrap();
    assert!(binding.trait_method().is_some());
    assert!(binding.is_callable_target());
    assert!(table.get("display").is_none());
    assert_eq!(table.name_candidates(&Symbol::from("display")).len(), 1);
    assert_eq!(table.codegen_targets().count(), 0);
}

#[test]
fn trait_method_uses_qualified_storage_and_bare_projection() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let method = Symbol::from("display");
    table
        .install_trait_method(
            method.clone(),
            method_record(Type::Int, vec![Symbol::from("self")], None, trait_name()),
            Visibility::Public,
        )
        .unwrap();

    let canonical = crate::member_key("Display", "display");
    assert!(table.get(method.as_ref()).is_none());
    assert!(
        table
            .get(canonical.as_ref())
            .unwrap()
            .trait_method()
            .is_some()
    );
    assert_eq!(
        table.name_candidates(&method),
        vec![NameCandidate::new(
            FQSymbol {
                module: ModuleFullPath::from("traits"),
                symbol: canonical,
            },
            Visibility::Public,
        )]
    );
    table.validate_lifecycle().unwrap();
}

#[test]
fn trait_method_funnels_refuse_wrong_home_and_source_atomically() {
    let mut table = SymbolTable::new(ModuleFullPath::from("consumer"));
    assert!(matches!(
        table.install_trait_method(
            Symbol::from("display"),
            method_record(Type::Int, Vec::new(), None, trait_name()),
            Visibility::Public,
        ),
        Err(LifecycleError::WrongState { .. })
    ));
    assert_eq!(table.all_symbols().count(), 0);
    assert!(table.name_candidates(&Symbol::from("display")).is_empty());

    assert!(matches!(
        table.expose_candidate(
            Symbol::from("display"),
            FQSymbol {
                module: ModuleFullPath::from("consumer"),
                symbol: Symbol::from("display"),
            },
            Visibility::Public,
        ),
        Err(LifecycleError::MissingBinding { .. })
    ));
    assert!(table.name_candidates(&Symbol::from("display")).is_empty());
}

#[test]
fn accessor_and_trait_method_candidates_coexist() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let method = Symbol::from("display");
    let accessor = FQSymbol {
        module: ModuleFullPath::from("types"),
        symbol: Symbol::from("Box.display"),
    };
    table
        .expose_candidate(method.clone(), accessor.clone(), Visibility::Public)
        .unwrap();
    table
        .install_trait_method(
            method.clone(),
            method_record(Type::Int, Vec::new(), None, trait_name()),
            Visibility::Public,
        )
        .unwrap();

    assert!(table.get(method.as_ref()).is_none());
    let candidates = table.name_candidates(&method);
    assert_eq!(candidates.len(), 2);
    assert!(
        candidates
            .iter()
            .any(|candidate| candidate.source == accessor)
    );
}

#[test]
fn name_candidate_same_source_dedups_and_public_wins() {
    let mut table = SymbolTable::new(ModuleFullPath::from("consumer"));
    let local = Symbol::from("display");
    let source = FQSymbol {
        module: ModuleFullPath::from("traits"),
        symbol: crate::member_key("Display", "display"),
    };
    table
        .expose_candidate(local.clone(), source.clone(), Visibility::Private)
        .unwrap();
    table
        .expose_candidate(local.clone(), source.clone(), Visibility::Public)
        .unwrap();
    table
        .expose_candidate(local.clone(), source.clone(), Visibility::Private)
        .unwrap();

    assert_eq!(
        table.name_candidates(&local),
        vec![NameCandidate::new(source, Visibility::Public)]
    );
}

#[test]
fn all_name_candidates_includes_private_while_public_projection_filters() {
    let mut table = SymbolTable::new(ModuleFullPath::from("consumer"));
    table
        .expose_candidate(
            Symbol::from("value"),
            FQSymbol {
                module: ModuleFullPath::from("private-source"),
                symbol: Symbol::from("hidden"),
            },
            Visibility::Private,
        )
        .unwrap();
    table
        .expose_candidate(
            Symbol::from("value"),
            FQSymbol {
                module: ModuleFullPath::from("public-source"),
                symbol: Symbol::from("visible"),
            },
            Visibility::Public,
        )
        .unwrap();

    let all = table.all_name_candidates().collect::<Vec<_>>();
    assert_eq!(all.len(), 2);
    assert!(
        all.iter()
            .any(|(_, candidate)| candidate.visibility == Visibility::Private)
    );
    let public = table.public_name_candidates().collect::<Vec<_>>();
    assert_eq!(public.len(), 1);
    assert_eq!(
        public[0].1.source.module,
        ModuleFullPath::from("public-source")
    );
}

#[test]
fn inline_and_extern_installers_preserve_declared_mode_summary() {
    let summary = ModeSummary {
        result_unique: true,
        ..ModeSummary::default()
    };
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    table
        .install_inline(
            Symbol::from("inline"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            Some(summary.clone()),
            Visibility::Public,
        )
        .unwrap();
    table
        .install_extern(
            Symbol::from("extern"),
            concrete_scheme(),
            Vec::new(),
            None,
            1,
            Some(summary.clone()),
            Visibility::Public,
        )
        .unwrap();

    assert_eq!(table.get("inline").unwrap().mode_summary(), Some(&summary));
    assert_eq!(table.get("extern").unwrap().mode_summary(), Some(&summary));
}

#[test]
fn distinct_name_candidate_sources_remain_candidates() {
    let mut table = SymbolTable::new(ModuleFullPath::from("consumer"));
    let local = Symbol::from("show");
    for (module, parent) in [("alpha", "Display"), ("beta", "Render")] {
        table
            .expose_candidate(
                local.clone(),
                FQSymbol {
                    module: ModuleFullPath::from(module),
                    symbol: crate::member_key(parent, "show"),
                },
                Visibility::Public,
            )
            .unwrap();
    }
    let candidates = table.name_candidates(&local);
    assert_eq!(candidates.len(), 2);
    assert_eq!(candidates[0].source.module, ModuleFullPath::from("alpha"));
    assert_eq!(candidates[1].source.module, ModuleFullPath::from("beta"));
}

#[test]
fn name_candidate_load_validation_rejects_dangling_sources() {
    let method = Symbol::from("display");
    let mut dangling = SymbolTable::new(ModuleFullPath::from("consumer"));
    dangling
        .expose_candidate(
            method,
            FQSymbol {
                module: ModuleFullPath::from("missing"),
                symbol: crate::member_key("Display", "display"),
            },
            Visibility::Public,
        )
        .unwrap();
    let tables = SymbolTables::new();
    assert!(matches!(
        dangling.validate_name_candidates(&tables),
        Err(LifecycleError::MissingBinding { .. })
    ));

    let mut wrong_home = SymbolTable::new(ModuleFullPath::from("traits"));
    let canonical = crate::member_key("Display", "display");
    wrong_home.replace_binding(
        canonical.clone(),
        Binding::new(
            Decl::TraitMethod(method_record(
                Type::Int,
                Vec::new(),
                None,
                FQTraitName::new(ModuleFullPath::from("other"), TraitName::from("Display")),
            )),
            Visibility::Public,
        ),
    );
    assert!(matches!(
        wrong_home.validate_lifecycle(),
        Err(LifecycleError::WrongState { .. })
    ));
}

#[test]
fn cross_table_candidate_validation_direct_probes_terminal() {
    let mut home = SymbolTable::new(ModuleFullPath::from("traits"));
    home.install_trait_method(
        Symbol::from("display"),
        method_record(Type::Int, Vec::new(), None, trait_name()),
        Visibility::Public,
    )
    .unwrap();
    let source = FQSymbol {
        module: home.path.clone(),
        symbol: crate::member_key("Display", "display"),
    };
    let mut consumer = SymbolTable::new(ModuleFullPath::from("consumer"));
    consumer
        .expose_candidate(Symbol::from("show"), source.clone(), Visibility::Public)
        .unwrap();
    let tables = SymbolTables::new();
    tables.insert(home.path.clone(), home);
    consumer.validate_name_candidates(&tables).unwrap();

    tables
        .get_mut(&source.module)
        .unwrap()
        .remove_binding(&source.symbol);
    assert!(matches!(
        consumer.validate_name_candidates(&tables),
        Err(LifecycleError::WrongState { .. })
    ));
}

#[test]
fn module_replacement_drops_name_candidates_with_the_table() {
    let path = ModuleFullPath::from("traits");
    let mut old = SymbolTable::new(path.clone());
    old.install_trait_method(
        Symbol::from("display"),
        method_record(Type::Int, Vec::new(), None, trait_name()),
        Visibility::Public,
    )
    .unwrap();
    let tables = SymbolTables::new();
    tables.insert(path.clone(), old);
    let replacement = SymbolTable::new(path.clone());
    let displaced = tables.insert(path.clone(), replacement).unwrap();

    assert_eq!(displaced.name_candidates(&Symbol::from("display")).len(), 1);
    let current = tables.get(&path).unwrap();
    assert!(current.name_candidates(&Symbol::from("display")).is_empty());
    assert!(current.get("Display.display").is_none());
}

#[test]
fn remove_non_callable_refuses_trait_and_trait_method_terminals() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let trait_key = Symbol::from("Display");
    table
        .install_binding(
            trait_key.clone(),
            Binding::new(
                Decl::Trait(TraitRecord::new(
                    TraitDeclInfo {
                        name: TraitName::from("Display"),
                        head: crate::TraitHead::Plain,
                        methods: Vec::new(),
                    },
                    None,
                )),
                Visibility::Public,
            ),
        )
        .unwrap();
    table
        .install_trait_method(
            Symbol::from("display"),
            method_record(Type::Int, Vec::new(), None, trait_name()),
            Visibility::Public,
        )
        .unwrap();
    let canonical = crate::member_key("Display", "display");

    assert!(matches!(
        table.remove_non_callable(&trait_key),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(matches!(
        table.remove_non_callable(&canonical),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(matches!(
        table.install_binding(trait_key.clone(), non_callable_binding()),
        Err(LifecycleError::WrongState { .. })
    ));
}

#[test]
fn checked_resettlement_is_atomic_and_moves_slots_once() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "f", template_scheme(), CallableOrigin::Plain);
    table
        .settle_checked_template(
            &Symbol::from("f"),
            template_scheme(),
            ast(),
            TemplateKind::Parametric,
            Vec::new(),
        )
        .unwrap();
    let first = table
        .settle_checked_concrete(
            &Symbol::from("f"),
            concrete_scheme(),
            ast(),
            view(),
            Vec::new(),
        )
        .unwrap();
    table
        .settle_checked_template(
            &Symbol::from("f"),
            template_scheme(),
            ast(),
            TemplateKind::Parametric,
            Vec::new(),
        )
        .unwrap();
    assert_eq!(table.retired_slots().len(), 1);
    assert_eq!(table.retired_slots()[0].slot, first);
    let second = table
        .settle_checked_concrete(
            &Symbol::from("f"),
            concrete_scheme(),
            ast(),
            view(),
            Vec::new(),
        )
        .unwrap();
    assert_ne!(first, second);

    let tombstones = table.retired_slots().to_vec();
    assert!(matches!(
        table.settle_checked_template(
            &Symbol::from("f"),
            concrete_scheme(),
            ast(),
            TemplateKind::Parametric,
            Vec::new(),
        ),
        Err(LifecycleError::ConcreteTemplate { .. })
    ));
    assert_eq!(
        table.get("f").unwrap().callable_got_slot(),
        Some(second.index())
    );
    assert_eq!(table.retired_slots(), tombstones);
    table.validate_lifecycle().unwrap();
}

#[test]
fn checked_view_identity_refuses_without_mutation() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    let name = Symbol::from("f");
    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    let mut wrong = view();
    wrong.name = Symbol::from("other");
    assert!(matches!(
        table.settle_checked_concrete(&name, concrete_scheme(), ast(), wrong.clone(), Vec::new(),),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(matches!(
        table.get("f").unwrap().callable().unwrap().arm.life,
        Life::Declared { prior: None }
    ));
    assert!(table.retired_slots().is_empty());

    table
        .settle_checked_concrete(&name, concrete_scheme(), ast(), view(), Vec::new())
        .unwrap();
    assert!(matches!(
        table.publish_body_ownership(&binding_target("m", "f"), ModeSummary::default(), wrong),
        Err(LifecycleError::WrongState { .. })
    ));
    let binding = table.get("f").unwrap();
    assert!(binding.mode_summary().is_none());
    assert_eq!(binding.codegen_view().unwrap().name, name);
    assert!(matches!(
        binding.codegen_view().unwrap().body,
        MonoExpr::IntLit { .. }
    ));
}

#[test]
fn checked_body_rejects_synth_uniform_instance_and_foreign_realizations() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    table
        .install_template(
            Symbol::from("synth"),
            template_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Ctor {
                type_name: FQTypeName::new(ModuleFullPath::from("m"), TypeName::from("Synth")),
                tag: 0,
                field_count: 0,
                type_def: None,
            },
            TemplateBody::Synth(SynthSpec::new(ast())),
            TemplateKind::Parametric,
            Vec::new(),
            Visibility::Private,
        )
        .unwrap();
    assert!(matches!(
        table.settle_checked_concrete(
            &Symbol::from("synth"),
            concrete_scheme(),
            ast(),
            view(),
            Vec::new(),
        ),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(matches!(
        table.get("synth").unwrap().callable().unwrap().arm.life,
        Life::Template {
            body: TemplateBody::Synth(_),
            ..
        }
    ));

    table
        .install_template(
            Symbol::from("uniform"),
            template_scheme(),
            Vec::new(),
            None,
            1,
            CallableOrigin::RustPrimitive,
            TemplateBody::UniformRust {
                abi_name: LinkerSymbol::from("uniform_shim"),
            },
            TemplateKind::Parametric,
            Vec::new(),
            Visibility::Private,
        )
        .unwrap();
    assert!(matches!(
        table.settle_checked_concrete(
            &Symbol::from("uniform"),
            concrete_scheme(),
            ast(),
            view(),
            Vec::new(),
        ),
        Err(LifecycleError::WrongState { .. })
    ));

    let link = InstanceLink::from_type_args(
        CallableTarget::Binding(FQSymbol {
            module: ModuleFullPath::from("producer"),
            symbol: Symbol::from("generic"),
        }),
        vec![ConcreteType::Int],
    );
    let (instance, _) = table
        .install_instance(
            link,
            scheme(Type::Fn(vec![Type::Int], Box::new(Type::Int))),
            Vec::new(),
            None,
            1,
            CallableOrigin::Plain,
            body(),
            Some(ast()),
            Vec::new(),
        )
        .unwrap();
    assert!(matches!(
        table.settle_checked_concrete(&instance, concrete_scheme(), ast(), view(), Vec::new(),),
        Err(LifecycleError::WrongState { .. })
    ));

    table
        .install_concrete(
            Symbol::from("foreign"),
            concrete_scheme(),
            Vec::new(),
            None,
            2,
            CallableOrigin::PlatformEffect {
                scheduling_class: SchedulingClass::Sequential,
                poll_shape: false,
            },
            Realization::Dll,
            None,
            Vec::new(),
            Visibility::Private,
        )
        .unwrap();
    assert!(matches!(
        table.settle_checked_concrete(
            &Symbol::from("foreign"),
            concrete_scheme(),
            ast(),
            view(),
            Vec::new(),
        ),
        Err(LifecycleError::WrongState { .. })
    ));
}

#[test]
fn declared_scheme_update_preserves_prior() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    let slot = table
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();
    declare(&mut table, "f", template_scheme(), CallableOrigin::Plain);

    table
        .update_declared_scheme(&Symbol::from("f"), concrete_scheme())
        .unwrap();
    let callable = table.get("f").unwrap().callable().unwrap();
    assert_eq!(callable.arm.scheme.ty, Type::Int);
    assert!(matches!(callable.arm.life, Life::Declared { prior: Some(found) } if found == slot));
}

#[test]
fn checked_settlement_uses_final_scheme() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "f", template_scheme(), CallableOrigin::Plain);
    table
        .update_declared_scheme(&Symbol::from("f"), concrete_scheme())
        .unwrap();
    table
        .settle_checked_concrete(
            &Symbol::from("f"),
            concrete_scheme(),
            ast(),
            view(),
            Vec::new(),
        )
        .unwrap();
    table.set_value_use(&Symbol::from("f"), true).unwrap();
    table
        .publish_body_ownership(&binding_target("m", "f"), ModeSummary::default(), view())
        .unwrap();
    table
        .settle_checked_concrete(
            &Symbol::from("f"),
            concrete_scheme(),
            ast(),
            view(),
            Vec::new(),
        )
        .unwrap();
    let binding = table.get("f").unwrap();
    assert_eq!(binding.callable().unwrap().arm.scheme.ty, Type::Int);
    assert!(!binding.value_use());
    assert!(binding.mode_summary().is_none());
    assert!(binding.codegen_view().unwrap().mode_summary.is_none());
    assert!(matches!(
        table.update_declared_scheme(&Symbol::from("f"), concrete_scheme()),
        Err(LifecycleError::WrongState { .. })
    ));
}

#[test]
fn replace_callees_canonicalizes_both_settled_states() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    table
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();
    let b = FQSymbol {
        module: ModuleFullPath::from("z"),
        symbol: Symbol::from("b"),
    };
    let a = FQSymbol {
        module: ModuleFullPath::from("a"),
        symbol: Symbol::from("a"),
    };
    table
        .replace_callees(&Symbol::from("f"), vec![b.clone(), a.clone(), b])
        .unwrap();
    assert_eq!(
        table.get("f").unwrap().callees(),
        &[
            a,
            FQSymbol {
                module: ModuleFullPath::from("z"),
                symbol: Symbol::from("b"),
            }
        ]
    );

    declare(
        &mut table,
        "template",
        template_scheme(),
        CallableOrigin::Plain,
    );
    table
        .settle_template(
            &Symbol::from("template"),
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            Vec::new(),
        )
        .unwrap();
    table
        .replace_callees(
            &Symbol::from("template"),
            vec![
                FQSymbol {
                    module: ModuleFullPath::from("z"),
                    symbol: Symbol::from("b"),
                },
                FQSymbol {
                    module: ModuleFullPath::from("a"),
                    symbol: Symbol::from("a"),
                },
                FQSymbol {
                    module: ModuleFullPath::from("z"),
                    symbol: Symbol::from("b"),
                },
            ],
        )
        .unwrap();
    assert_eq!(table.get("template").unwrap().callees().len(), 2);
}

#[test]
fn ownership_publication_keeps_summary_twins_equal() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    table
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();
    let summary = ModeSummary::default();
    let mut replacement = ownership_annotated_view();
    replacement.mode_summary = None;
    table
        .publish_body_ownership(&binding_target("m", "f"), summary.clone(), replacement)
        .unwrap();
    let binding = table.get("f").unwrap();
    assert_eq!(binding.mode_summary(), Some(&summary));
    assert_eq!(
        binding.codegen_view().unwrap().mode_summary.as_ref(),
        Some(&summary)
    );
    assert!(matches!(
        &binding.codegen_view().unwrap().body,
        MonoExpr::StringLit {
            escapes: Some(false),
            confined: Some(true),
            unique_static: Some(true),
            ..
        }
    ));
}

#[test]
fn ownership_and_value_use_refuse_wrong_or_published_states() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(
        &mut table,
        "declared",
        concrete_scheme(),
        CallableOrigin::Plain,
    );
    assert!(matches!(
        table.set_value_use(&Symbol::from("declared"), true),
        Err(LifecycleError::WrongState { .. })
    ));

    table
        .install_concrete(
            Symbol::from("published"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            Realization::Body {
                view: view(),
                code: Some(()),
            },
            Some(ast()),
            Vec::new(),
            Visibility::Private,
        )
        .unwrap();
    assert!(matches!(
        table.publish_body_ownership(
            &binding_target("m", "published"),
            ModeSummary::default(),
            view(),
        ),
        Err(LifecycleError::WrongState { .. })
    ));
}

#[test]
fn non_callable_remove_and_prior_free_declared_discard_are_narrow() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    table
        .install_binding(Symbol::from("alias"), non_callable_binding())
        .unwrap();
    assert!(
        table
            .remove_non_callable(&Symbol::from("alias"))
            .unwrap()
            .is_some()
    );

    declare(
        &mut table,
        "fresh",
        concrete_scheme(),
        CallableOrigin::Plain,
    );
    table.discard_declared(&Symbol::from("fresh")).unwrap();
    assert!(table.get("fresh").is_none());

    declare(&mut table, "live", concrete_scheme(), CallableOrigin::Plain);
    table
        .settle_concrete(&Symbol::from("live"), body(), Some(ast()), Vec::new())
        .unwrap();
    assert!(matches!(
        table.remove_non_callable(&Symbol::from("live")),
        Err(LifecycleError::WrongState { .. })
    ));
    declare(&mut table, "live", concrete_scheme(), CallableOrigin::Plain);
    assert!(matches!(
        table.discard_declared(&Symbol::from("live")),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(matches!(
        table.get("live").unwrap().callable().unwrap().arm.life,
        Life::Declared {
            prior: Some(slot)
        } if slot.index() == 0
    ));
    assert!(table.retired_slots().is_empty());
}

#[test]
fn retained_callables_roll_back_first_write_and_reimpl() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    table
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();
    let retained = table
        .retain_callables(&[Symbol::from("f"), Symbol::from("g")])
        .unwrap();
    declare(&mut table, "f", template_scheme(), CallableOrigin::Plain);
    table
        .settle_template(
            &Symbol::from("f"),
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            Vec::new(),
        )
        .unwrap();
    declare(&mut table, "g", concrete_scheme(), CallableOrigin::Plain);
    table
        .settle_concrete(&Symbol::from("g"), body(), Some(ast()), Vec::new())
        .unwrap();
    assert_eq!(table.retired_slots().len(), 1);

    table.rollback_callables(retained).unwrap();
    assert_eq!(table.get("f").unwrap().callable_got_slot(), Some(0));
    assert!(table.get("g").is_none());
    assert!(table.retired_slots().is_empty());
    table.validate_lifecycle().unwrap();
}

#[test]
fn retained_callable_batch_commit_and_overlap_are_explicit() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    let retained = table.retain_callables(&[Symbol::from("f")]).unwrap();
    assert!(matches!(
        table.retain_callables(&[Symbol::from("f")]),
        Err(LifecycleError::WrongState { .. })
    ));
    declare(&mut table, "f", concrete_scheme(), CallableOrigin::Plain);
    table
        .settle_concrete(&Symbol::from("f"), body(), Some(ast()), Vec::new())
        .unwrap();
    retained.commit();
    assert_eq!(table.get("f").unwrap().callable_got_slot(), Some(0));
    table
        .retain_callables(&[Symbol::from("f")])
        .unwrap()
        .commit();
}

#[test]
fn retained_callables_refuse_published_fresh_slot() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    let retained = table.retain_callables(&[Symbol::from("f")]).unwrap();
    let slot = table
        .install_concrete(
            Symbol::from("f"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            body(),
            Some(ast()),
            Vec::new(),
            Visibility::Private,
        )
        .unwrap();
    table
        .got
        .store_slot(slot.index(), std::ptr::dangling::<u8>());
    assert!(matches!(
        table.rollback_callables(retained),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(table.get("f").is_some());

    let mut code_table = SymbolTable::new(ModuleFullPath::from("code"));
    let retained = code_table
        .retain_callables(&[Symbol::from("compiled")])
        .unwrap();
    code_table
        .install_concrete(
            Symbol::from("compiled"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            Realization::Body {
                view: view(),
                code: Some(()),
            },
            Some(ast()),
            Vec::new(),
            Visibility::Private,
        )
        .unwrap();
    assert!(matches!(
        code_table.rollback_callables(retained),
        Err(LifecycleError::WrongState { .. })
    ));
}

#[test]
fn rollback_callables_refuses_published_template_hidden_slot() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    let name = Symbol::from("f");
    let retained = table.retain_callables(std::slice::from_ref(&name)).unwrap();
    let slot = table
        .install_concrete(
            name.clone(),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            body(),
            Some(ast()),
            Vec::new(),
            Visibility::Private,
        )
        .unwrap();
    table
        .settle_checked_template(
            &name,
            template_scheme(),
            ast(),
            TemplateKind::Parametric,
            Vec::new(),
        )
        .unwrap();
    table
        .got
        .store_slot(slot.index(), std::ptr::dangling::<u8>());

    assert!(matches!(
        table.rollback_callables(retained),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(matches!(
        table.get("f").unwrap().callable().unwrap().arm.life,
        Life::Template { .. }
    ));
    assert_eq!(table.retired_slots()[0].slot, slot);
}

#[test]
fn rollback_callables_refuses_published_removed_binding_slot() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    let name = Symbol::from("f");
    let retained = table.retain_callables(std::slice::from_ref(&name)).unwrap();
    let slot = table
        .install_concrete(
            name.clone(),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            body(),
            Some(ast()),
            Vec::new(),
            Visibility::Private,
        )
        .unwrap();
    table.retire_abi_changing(&name).unwrap();
    table
        .got
        .store_slot(slot.index(), std::ptr::dangling::<u8>());

    assert!(matches!(
        table.rollback_callables(retained),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(table.get("f").is_none());
    assert_eq!(table.retired_slots()[0].slot, slot);
}

#[test]
fn staged_impl_shell_rolls_back_absent_and_prior() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let first = written_impl("writer", "first");
    let staged = table.stage_trait_impl_shell(&first).unwrap();
    let key = crate::trait_impl_key(&first.impl_type, &first.trait_name);
    assert!(table.get(key.as_ref()).is_some());
    table.rollback_trait_impl_shell(staged).unwrap();
    assert!(table.get(key.as_ref()).is_none());

    table.stage_trait_impl_shell(&first).unwrap().commit();
    let replacement = written_impl("writer", "replacement");
    let staged = table.stage_trait_impl_shell(&replacement).unwrap();
    table.rollback_trait_impl_shell(staged).unwrap();
    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &first
    ));

    let staged = table.stage_trait_impl_shell(&replacement).unwrap();
    staged.commit();
    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &replacement
    ));

    table.replace_binding(Symbol::from("occupied"), non_callable_binding());
    let mut colliding = replacement.clone();
    colliding.impl_type =
        FQTypeName::new(ModuleFullPath::from("types"), TypeName::from("Occupied"));
    let occupied_key = crate::trait_impl_key(&colliding.impl_type, &colliding.trait_name);
    table.replace_binding(occupied_key, non_callable_binding());
    assert!(table.stage_trait_impl_shell(&colliding).is_err());
}

#[test]
fn staged_impl_shell_refuses_payload_identical_intervening_write() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let record = written_impl("writer", "staged");
    let staged = table.stage_trait_impl_shell(&record).unwrap();
    let key = crate::trait_impl_key(&record.impl_type, &record.trait_name);
    let identical = table.get(key.as_ref()).unwrap().clone();
    table.replace_binding(key.clone(), identical);
    table.note_symbol_mutation(&key);

    assert!(table.rollback_trait_impl_shell(staged).is_err());
    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &record
    ));
}

#[test]
fn stage_impl_shell_refuses_wrong_trait_home_without_mutation() {
    let mut table = SymbolTable::new(ModuleFullPath::from("wrong-home"));
    let record = written_impl("writer", "staged");

    assert!(table.stage_trait_impl_shell(&record).is_err());
    assert_eq!(table.all_symbols().count(), 0);
    assert!(
        table
            .transactions
            .0
            .lock()
            .unwrap()
            .staged_shells
            .is_empty()
    );
}

#[test]
fn staged_impl_shell_refuses_intervening_occupant() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let staged_record = written_impl("writer", "staged");
    let staged = table.stage_trait_impl_shell(&staged_record).unwrap();
    let key = crate::trait_impl_key(&staged_record.impl_type, &staged_record.trait_name);
    let intervening = written_impl("other-writer", "other");
    table.replace_binding(key.clone(), written_trait_impl_binding(&intervening));
    assert!(table.rollback_trait_impl_shell(staged).is_err());
    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &intervening
    ));
}

fn shell_key(record: &WrittenTraitImpl) -> Symbol {
    crate::trait_impl_key(&record.impl_type, &record.trait_name)
}

fn shell_reserved(table: &SymbolTable, key: &Symbol) -> bool {
    table
        .transactions
        .0
        .lock()
        .unwrap()
        .staged_shells
        .contains(key)
}

fn parked_count(table: &SymbolTable) -> usize {
    table.transactions.0.lock().unwrap().parked_shells.len()
}

// Row SH-2: a restage of a key whose rollback was deferred applies that
// rollback first, under its own guard, and reads the entry it restored.
#[test]
fn restage_after_defer_applies_the_parked_rollback_and_reads_the_prior() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let first = written_impl("writer", "first");
    let replacement = written_impl("writer", "replacement");
    let key = shell_key(&first);
    table.stage_trait_impl_shell(&first).unwrap().commit();

    table.stage_trait_impl_shell(&replacement).unwrap().defer();
    // Deferred, not applied: the shell is live and its key stays reserved.
    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &replacement
    ));
    assert!(shell_reserved(&table, &key));
    assert_eq!(parked_count(&table), 1);

    let restaged = table.stage_trait_impl_shell(&replacement).unwrap();
    assert_eq!(parked_count(&table), 0);
    // The new token's prior is `first`, so its rollback restores `first`.
    table.rollback_trait_impl_shell(restaged).unwrap();
    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &first
    ));
    assert!(!shell_reserved(&table, &key));
}

#[test]
fn enrol_after_defer_applies_the_parked_rollback_first() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let staged = written_impl("writer", "staged");
    let restored = written_impl("writer", "restored");
    let key = shell_key(&staged);
    table.stage_trait_impl_shell(&staged).unwrap().defer();

    assert_eq!(
        enrol_written_trait_impl(&mut table, &restored).unwrap(),
        EnrolOutcome::Enrolled
    );
    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &restored
    ));
    assert!(!shell_reserved(&table, &key));
    assert_eq!(parked_count(&table), 0);
}

#[test]
fn deferred_rollbacks_drain_exactly_and_refuse_a_changed_key() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let first = written_impl("writer", "first");
    let replacement = written_impl("writer", "replacement");
    let key = shell_key(&first);
    table.stage_trait_impl_shell(&first).unwrap().commit();
    let before = table.get(key.as_ref()).unwrap().clone();

    table.stage_trait_impl_shell(&replacement).unwrap().defer();
    assert!(table.roll_back_deferred_impl_shells().is_empty());
    let after = table.get(key.as_ref()).unwrap();
    assert!(binding_matches_written_trait_impl(after, &first));
    assert_eq!(format!("{after:?}"), format!("{before:?}"));
    assert!(!shell_reserved(&table, &key));
    assert_eq!(parked_count(&table), 0);
    // Nothing parked: a second drain does nothing.
    assert!(table.roll_back_deferred_impl_shells().is_empty());

    table.stage_trait_impl_shell(&replacement).unwrap().defer();
    let intervening = table.get(key.as_ref()).unwrap().clone();
    table.replace_binding(key.clone(), intervening);
    table.note_symbol_mutation(&key);
    let refusals = table.roll_back_deferred_impl_shells();
    assert_eq!(refusals.len(), 1);
    assert!(refusals[0].to_string().contains("changed before rollback"));
    // The refused shell stays live; its key is released.
    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &replacement
    ));
    assert!(!shell_reserved(&table, &key));
    assert_eq!(parked_count(&table), 0);
}

// Row SH-2: between parking and the token's drop, another thread may apply
// the rollback and stage a successor. The old token's drop must not release
// the successor's reservation.
#[test]
fn a_deferred_token_dropped_after_a_restage_keeps_the_successor_reserved() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let first = written_impl("writer", "first");
    let replacement = written_impl("writer", "replacement");
    let key = shell_key(&first);
    table.stage_trait_impl_shell(&first).unwrap().commit();

    let mut deferred = table.stage_trait_impl_shell(&replacement).unwrap();
    deferred.park();
    let successor = table.stage_trait_impl_shell(&replacement).unwrap();
    drop(deferred);

    assert!(shell_reserved(&table, &key));
    assert!(table.stage_trait_impl_shell(&replacement).is_err());
    table.rollback_trait_impl_shell(successor).unwrap();
    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &first
    ));
    assert!(!shell_reserved(&table, &key));
}

// Row SH-2: publication writes a shell key too, so it applies the key's
// parked rollback first.
#[test]
fn publication_over_a_parked_key_applies_the_rollback_first() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let first = written_impl("writer", "first");
    let replacement = written_impl("writer", "replacement");
    let published = written_impl("writer", "published");
    let key = shell_key(&first);
    table.stage_trait_impl_shell(&first).unwrap().commit();
    table.stage_trait_impl_shell(&replacement).unwrap().defer();

    let mut staging = SymbolTable::new(ModuleFullPath::from("traits"));
    enrol_written_trait_impl(&mut staging, &published).unwrap();
    table.publish_staged(staging, &[]).unwrap();

    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &published
    ));
    assert_eq!(parked_count(&table), 0);
    assert!(!shell_reserved(&table, &key));
    assert!(table.roll_back_deferred_impl_shells().is_empty());
}

#[test]
fn publication_over_a_parked_key_whose_rollback_is_refused_is_refused() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let replacement = written_impl("writer", "replacement");
    let published = written_impl("writer", "published");
    let key = shell_key(&published);
    table.stage_trait_impl_shell(&replacement).unwrap().defer();
    table.note_symbol_mutation(&key);

    let mut staging = SymbolTable::new(ModuleFullPath::from("traits"));
    enrol_written_trait_impl(&mut staging, &published).unwrap();
    assert!(matches!(
        table.publish_staged(staging, &[]),
        Err(LifecycleError::WrongState { symbol, .. }) if symbol == key
    ));
    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &replacement
    ));
    assert_eq!(parked_count(&table), 0);
    assert!(!shell_reserved(&table, &key));
}

#[test]
fn compiled_publication_over_a_parked_key_applies_the_rollback_first() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let replacement = written_impl("writer", "replacement");
    let published = written_impl("writer", "published");
    let key = shell_key(&published);
    table.stage_trait_impl_shell(&replacement).unwrap().defer();

    let mut staging = SymbolTable::new(ModuleFullPath::from("traits"));
    enrol_written_trait_impl(&mut staging, &published).unwrap();
    assert!(
        table
            .publish_compiled_staged(staging, &[], HashMap::new())
            .is_ok()
    );

    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &published
    ));
    assert_eq!(parked_count(&table), 0);
    assert!(!shell_reserved(&table, &key));
}

// Row SH-2: the generic writers apply a parked rollback of their key first,
// so none can invalidate it. `review`'s scenario: commit A, stage B and defer
// it, write the key generically; the write acts on A, and nothing is refused.
fn shell_with_parked_rollback() -> (SymbolTable, Symbol, WrittenTraitImpl) {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let first = written_impl("writer", "first");
    let key = shell_key(&first);
    table.stage_trait_impl_shell(&first).unwrap().commit();
    table
        .stage_trait_impl_shell(&written_impl("writer", "replacement"))
        .unwrap()
        .defer();
    (table, key, first)
}

#[test]
fn remove_non_callable_over_a_parked_key_removes_the_restored_shell() {
    let (mut table, key, first) = shell_with_parked_rollback();
    let removed = table.remove_non_callable(&key).unwrap().unwrap();
    assert!(binding_matches_written_trait_impl(&removed, &first));
    assert!(table.get(key.as_ref()).is_none());
    assert_eq!(parked_count(&table), 0);
    assert!(!shell_reserved(&table, &key));
    assert!(table.roll_back_deferred_impl_shells().is_empty());
}

#[test]
fn install_binding_over_a_parked_key_displaces_the_restored_shell() {
    let (mut table, key, first) = shell_with_parked_rollback();
    let previous = table
        .install_binding(key.clone(), non_callable_binding())
        .unwrap()
        .unwrap();
    assert!(binding_matches_written_trait_impl(&previous, &first));
    assert_eq!(parked_count(&table), 0);
    assert!(!shell_reserved(&table, &key));
    assert!(table.roll_back_deferred_impl_shells().is_empty());
}

#[test]
fn a_generic_write_over_a_parked_key_whose_rollback_is_refused_is_refused() {
    let (mut table, key, _) = shell_with_parked_rollback();
    table.note_symbol_mutation(&key);
    assert!(matches!(
        table.remove_non_callable(&key),
        Err(LifecycleError::WrongState { symbol, .. }) if symbol == key
    ));
    assert!(table.get(key.as_ref()).is_some());
    assert_eq!(parked_count(&table), 0);
}

#[test]
fn a_table_dropped_holding_a_parked_rollback_releases_its_registry() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    table
        .stage_trait_impl_shell(&written_impl("writer", "staged"))
        .unwrap()
        .defer();
    assert_eq!(parked_count(&table), 1);
    // The parked rollback holds no handle on its own registry.
    assert_eq!(Arc::strong_count(&table.transactions.0), 1);
    let registry = Arc::downgrade(&table.transactions.0);
    drop(table);
    assert!(registry.upgrade().is_none());
}

#[test]
fn transaction_tokens_refuse_wrong_table_identity() {
    let source = SymbolTable::new(ModuleFullPath::from("source"));
    let mut other = SymbolTable::new(ModuleFullPath::from("other"));
    let retained = source.retain_callables(&[Symbol::from("method")]).unwrap();
    assert!(matches!(
        other.rollback_callables(retained),
        Err(LifecycleError::WrongState { .. })
    ));
    source
        .retain_callables(&[Symbol::from("method")])
        .unwrap()
        .commit();

    let mut trait_home = SymbolTable::new(ModuleFullPath::from("traits"));
    let mut other_trait_home = SymbolTable::new(ModuleFullPath::from("traits"));
    let record = written_impl("writer", "staged");
    let staged = trait_home.stage_trait_impl_shell(&record).unwrap();
    assert!(other_trait_home.rollback_trait_impl_shell(staged).is_err());
    assert_eq!(trait_home.all_symbols().count(), 1);
    trait_home.stage_trait_impl_shell(&record).unwrap().commit();
}

fn written_impl_for(type_name: &str) -> WrittenTraitImpl {
    let mut record = written_impl("writer", "display");
    record.impl_type = FQTypeName::new(ModuleFullPath::from("types"), TypeName::from(type_name));
    record
}

// The trait home still refuses a second staging of the key while a token for
// it is outstanding: the shell is staged, not committed.
fn shell_is_uncommitted(trait_home: &mut SymbolTable, record: &WrittenTraitImpl) -> bool {
    trait_home.stage_trait_impl_shell(record).is_err()
}

#[test]
fn held_impl_shells_stay_uncommitted_and_take_returns_them_in_staging_order() {
    let mut trait_home = SymbolTable::new(ModuleFullPath::from("traits"));
    let mut staging = SymbolTable::new(ModuleFullPath::from("writer"));
    let first = written_impl_for("First");
    let second = written_impl_for("Second");
    let first_key = crate::trait_impl_key(&first.impl_type, &first.trait_name);
    let second_key = crate::trait_impl_key(&second.impl_type, &second.trait_name);

    staging.hold_staged_impl_shell(trait_home.stage_trait_impl_shell(&first).unwrap());
    staging.hold_staged_impl_shell(trait_home.stage_trait_impl_shell(&second).unwrap());

    assert!(shell_is_uncommitted(&mut trait_home, &first));
    assert!(shell_is_uncommitted(&mut trait_home, &second));

    let taken = staging.take_staged_impl_shells();
    let keys: Vec<_> = taken.iter().map(|shell| shell.key.clone()).collect();
    assert_eq!(keys, vec![first_key, second_key]);
    assert!(staging.take_staged_impl_shells().is_empty());

    for shell in taken {
        shell.commit();
    }
    assert!(!shell_is_uncommitted(&mut trait_home, &first));
}

#[test]
fn cloned_table_holds_no_impl_shells_and_original_keeps_them() {
    let mut trait_home = SymbolTable::new(ModuleFullPath::from("traits"));
    let mut staging = SymbolTable::new(ModuleFullPath::from("writer"));
    let record = written_impl_for("Thing");
    staging.hold_staged_impl_shell(trait_home.stage_trait_impl_shell(&record).unwrap());

    let mut copy = staging.clone();
    assert!(copy.take_staged_impl_shells().is_empty());
    assert!(shell_is_uncommitted(&mut trait_home, &record));

    let kept = staging.take_staged_impl_shells();
    assert_eq!(kept.len(), 1);
    for shell in kept {
        shell.commit();
    }
}

#[test]
fn taken_impl_shell_names_its_trait_home_and_still_rolls_back_there() {
    let mut trait_home = SymbolTable::new(ModuleFullPath::from("traits"));
    let mut staging = SymbolTable::new(ModuleFullPath::from("writer"));
    let record = written_impl_for("Thing");
    let key = crate::trait_impl_key(&record.impl_type, &record.trait_name);
    staging.hold_staged_impl_shell(trait_home.stage_trait_impl_shell(&record).unwrap());

    let mut taken = staging.take_staged_impl_shells();
    assert_eq!(taken.len(), 1);
    let shell = taken.pop().unwrap();
    assert_eq!(shell.trait_home(), &ModuleFullPath::from("traits"));
    assert_ne!(shell.trait_home(), &staging.path);
    assert!(trait_home.get(key.as_ref()).is_some());

    trait_home.rollback_trait_impl_shell(shell).unwrap();
    assert!(trait_home.get(key.as_ref()).is_none());
    assert!(!shell_is_uncommitted(&mut trait_home, &record));
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "dropped holding uncommitted impl-shell tokens")]
fn dropping_a_table_that_holds_impl_shells_fails_in_debug() {
    let mut trait_home = SymbolTable::new(ModuleFullPath::from("traits"));
    let mut staging = SymbolTable::new(ModuleFullPath::from("writer"));
    staging.hold_staged_impl_shell(
        trait_home
            .stage_trait_impl_shell(&written_impl_for("Thing"))
            .unwrap(),
    );
    drop(staging);
}

#[test]
fn dropping_an_emptied_clone_or_fresh_table_is_silent() {
    let mut trait_home = SymbolTable::new(ModuleFullPath::from("traits"));
    let mut staging = SymbolTable::new(ModuleFullPath::from("writer"));
    staging.hold_staged_impl_shell(
        trait_home
            .stage_trait_impl_shell(&written_impl_for("Thing"))
            .unwrap(),
    );
    drop(staging.clone());
    for shell in staging.take_staged_impl_shells() {
        trait_home.rollback_trait_impl_shell(shell).unwrap();
    }
    drop(staging);
    drop(SymbolTable::<(), ()>::new(ModuleFullPath::from("fresh")));
}

fn module_error_message<T>(result: Result<T, crate::CranelispError>) -> String {
    match result.err() {
        Some(crate::CranelispError::ModuleError { message, .. }) => message,
        Some(other) => panic!("expected a module error, got {other:?}"),
        None => panic!("expected a refusal"),
    }
}

fn reserved(table: &SymbolTable, key: &Symbol) -> bool {
    table
        .transactions
        .0
        .lock()
        .unwrap()
        .staged_shells
        .contains(key)
}

const COHERENCE_REFUSAL: &str = "conflicting implementations of `traits/Display` for `types/Thing` \
     in modules `alpha` and `beta`";

// spec: spec §7.3 — impl coherence and declaring module
#[test]
fn stage_refuses_a_pair_held_by_another_module_and_changes_nothing() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let alpha = written_impl("alpha", "display");
    let key = crate::trait_impl_key(&alpha.impl_type, &alpha.trait_name);
    table.stage_trait_impl_shell(&alpha).unwrap().commit();
    let revision = table.symbol_revision(&key);

    let message = module_error_message(table.stage_trait_impl_shell(&written_impl("beta", "show")));
    assert!(message.starts_with(COHERENCE_REFUSAL), "{message}");
    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &alpha
    ));
    assert_eq!(table.symbol_revision(&key), revision);
    assert!(!reserved(&table, &key));

    // A prior shell still staged keeps its reservation, and its token still
    // rolls back: the refusal precedes the reservation check.
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let held = table.stage_trait_impl_shell(&alpha).unwrap();
    let message = module_error_message(table.stage_trait_impl_shell(&written_impl("beta", "show")));
    assert!(message.starts_with(COHERENCE_REFUSAL), "{message}");
    assert!(reserved(&table, &key));
    table.rollback_trait_impl_shell(held).unwrap();
    assert!(table.get(key.as_ref()).is_none());
}

// spec: spec §7.3, §5.4.5 — the declaring module re-entering replaces its implementation
#[test]
fn stage_lets_the_declaring_module_replace_its_own_pair() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let first = written_impl("alpha", "display");
    let key = crate::trait_impl_key(&first.impl_type, &first.trait_name);
    table.stage_trait_impl_shell(&first).unwrap().commit();
    let replacement = written_impl("alpha", "show");
    table.stage_trait_impl_shell(&replacement).unwrap().commit();
    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &replacement
    ));
}

// spec: spec §7.3 — impl coherence and declaring module
#[test]
fn restore_refuses_another_module_and_keeps_the_stale_error_for_its_own() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let alpha = written_impl("alpha", "display");
    let key = crate::trait_impl_key(&alpha.impl_type, &alpha.trait_name);
    assert_eq!(
        enrol_written_trait_impl(&mut table, &alpha).unwrap(),
        EnrolOutcome::Enrolled
    );

    let message = module_error_message(enrol_written_trait_impl(
        &mut table,
        &written_impl("beta", "show"),
    ));
    assert!(message.starts_with(COHERENCE_REFUSAL), "{message}");
    assert!(!message.contains("recompile"), "{message}");
    assert!(binding_matches_written_trait_impl(
        table.get(key.as_ref()).unwrap(),
        &alpha
    ));

    let message = module_error_message(enrol_written_trait_impl(
        &mut table,
        &written_impl("alpha", "show"),
    ));
    assert!(
        message.contains("divergent trait-impl enrolment"),
        "{message}"
    );
    assert!(message.contains("recompile the writer module"), "{message}");
    assert!(
        !message.contains("conflicting implementations"),
        "{message}"
    );
    assert_eq!(
        enrol_written_trait_impl(&mut table, &alpha).unwrap(),
        EnrolOutcome::AlreadyEnrolled
    );
}

// spec: spec §7.3 — the refusal names both modules whichever enrolled first
#[test]
fn coherence_refusal_is_the_same_text_in_either_order_and_route() {
    let alpha = written_impl("alpha", "display");
    let beta = written_impl("beta", "show");
    let refusal = |first: &WrittenTraitImpl, second: &WrittenTraitImpl, restore: bool| {
        let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
        enrol_written_trait_impl(&mut table, first).unwrap();
        if restore {
            module_error_message(enrol_written_trait_impl(&mut table, second))
        } else {
            module_error_message(table.stage_trait_impl_shell(second))
        }
    };
    let texts = [
        refusal(&alpha, &beta, false),
        refusal(&beta, &alpha, false),
        refusal(&alpha, &beta, true),
        refusal(&beta, &alpha, true),
    ];
    assert!(texts[0].starts_with(COHERENCE_REFUSAL), "{}", texts[0]);
    assert!(texts.iter().all(|text| text == &texts[0]), "{texts:#?}");
}

fn trait_home_holding(record: &WrittenTraitImpl) -> SymbolTable {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    enrol_written_trait_impl(&mut table, record).unwrap();
    table
}

fn holds_shell(table: &SymbolTable, record: &WrittenTraitImpl) -> bool {
    let key = crate::trait_impl_key(&record.impl_type, &record.trait_name);
    table
        .get(key.as_ref())
        .is_some_and(|binding| binding_matches_written_trait_impl(binding, record))
}

// spec: spec §7.3 — a shell is written only through its funnels
#[test]
fn install_binding_refuses_an_impl_shell() {
    let alpha = written_impl("alpha", "display");
    let key = crate::trait_impl_key(&alpha.impl_type, &alpha.trait_name);
    let mut live = trait_home_holding(&alpha);
    let revision = live.symbol_revision(&key);

    let beta = written_impl("beta", "show");
    assert!(matches!(
        live.install_binding(key.clone(), written_trait_impl_binding(&beta)),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(holds_shell(&live, &alpha));
    assert_eq!(live.symbol_revision(&key), revision);

    // The refusal is of the shell, not of the module: the declaring module's
    // own record is refused too, and an ordinary binding is still admitted.
    let mut empty = SymbolTable::new(ModuleFullPath::from("traits"));
    assert!(
        empty
            .install_binding(key.clone(), written_trait_impl_binding(&alpha))
            .is_err()
    );
    assert!(empty.get(key.as_ref()).is_none());
    empty
        .install_binding(Symbol::from("x"), non_callable_binding())
        .unwrap();
}

// spec: spec §7.3 — impl coherence holds at publication
#[test]
fn publication_refuses_a_staged_shell_from_another_module() {
    let alpha = written_impl("alpha", "display");
    let mut live = trait_home_holding(&alpha);
    let staging = trait_home_holding(&written_impl("beta", "show"));

    assert!(matches!(
        live.publish_staged(staging, &[]),
        Err(LifecycleError::WrongState { .. })
    ));
    assert!(holds_shell(&live, &alpha));
}

// spec: spec §7.3, §5.4.5 — the declaring module's staged shell publishes
#[test]
fn publication_replaces_a_shell_from_the_declaring_module() {
    let mut live = trait_home_holding(&written_impl("alpha", "display"));
    let replacement = written_impl("alpha", "show");
    live.publish_staged(trait_home_holding(&replacement), &[])
        .unwrap();
    assert!(holds_shell(&live, &replacement));
}

// A shell is restored only by re-enrolment from its writer's record, so the
// persisted table carries none: neither another module's nor its own.
#[test]
fn persisted_table_omits_every_impl_shell_and_keeps_other_bindings() {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let foreign = written_impl_for("Foreign");
    let mut own = written_impl("traits", "display");
    own.impl_type = FQTypeName::new(ModuleFullPath::from("traits"), TypeName::from("Own"));
    enrol_written_trait_impl(&mut table, &foreign).unwrap();
    enrol_written_trait_impl(&mut table, &own).unwrap();
    table
        .install_binding(Symbol::from("x"), non_callable_binding())
        .unwrap();

    let json = serde_json::to_string(&table).unwrap();
    assert!(!json.contains("ImplShell"), "{json}");
    let restored: SymbolTable = serde_json::from_str(&json).unwrap();
    for record in [&foreign, &own] {
        let key = crate::trait_impl_key(&record.impl_type, &record.trait_name);
        assert!(restored.get(key.as_ref()).is_none());
    }
    assert!(restored.get("x").is_some());
    // The live table is unchanged by persisting it.
    assert!(holds_shell(&table, &foreign) && holds_shell(&table, &own));
}

#[test]
fn written_impl_upsert_is_one_per_key_and_writer_checked() {
    let mut table = SymbolTable::new(ModuleFullPath::from("writer"));
    let first = written_impl("writer", "first");
    table.upsert_written_trait_impl(first.clone()).unwrap();
    let replacement = written_impl("writer", "replacement");
    table
        .upsert_written_trait_impl(replacement.clone())
        .unwrap();
    assert_eq!(table.written_trait_impls, vec![replacement.clone()]);

    let mut other = written_impl("writer", "other");
    other.impl_type = FQTypeName::new(ModuleFullPath::from("types"), TypeName::from("Other"));
    table.upsert_written_trait_impl(other.clone()).unwrap();
    assert_eq!(table.written_trait_impls, vec![replacement, other.clone()]);

    // The label is not part of the key: a second head spelling of one
    // implementation replaces the record and its label.
    let respelled = labelled_written_impl("writer", "replacement", "fmt/Display.t/Thing");
    table.upsert_written_trait_impl(respelled.clone()).unwrap();
    assert_eq!(table.written_trait_impls, vec![respelled, other]);

    let before = table.written_trait_impls.clone();
    assert!(
        table
            .upsert_written_trait_impl(written_impl("wrong-writer", "bad"))
            .is_err()
    );
    assert_eq!(table.written_trait_impls, before);

    let empty = WrittenTraitImpl::new(
        trait_name(),
        impl_type(),
        ModuleFullPath::from("writer"),
        Vec::new(),
        Visibility::Public,
        Symbol::from("Display.Thing"),
    );
    assert!(table.upsert_written_trait_impl(empty).is_err());
    assert_eq!(table.written_trait_impls, before);

    table.written_trait_impls.push(first.clone());
    table.written_trait_impls.push(first);
    let duplicate_before = table.written_trait_impls.clone();
    assert!(
        table
            .upsert_written_trait_impl(written_impl("writer", "new"))
            .is_err()
    );
    assert_eq!(table.written_trait_impls, duplicate_before);
}

// spec: spec/03-types.md §3.6.3 — complete substitutions identify concrete instances
#[test]
fn result_only_substitutions_distinguish_instances_and_reuse_equal_vectors() {
    let selected_scheme = key_template(
        vec![],
        Type::Fn(vec![Type::Var(0)], Box::new(Type::Var(0))),
        vec![0],
    );
    let target = CallableTarget::Binding(FQSymbol {
        module: ModuleFullPath::from("producer"),
        symbol: Symbol::from("returned_closure"),
    });
    let int = MonoDemand::from_type_args(target.clone(), vec![ConcreteType::Int], Span::new(1, 4));
    let string = MonoDemand::from_type_args(
        target.clone(),
        vec![ConcreteType::String],
        Span::new(10, 14),
    );
    let int_again = MonoDemand::from_type_args(target, vec![ConcreteType::Int], Span::new(20, 24));

    assert_eq!(int.instance_link().type_args, vec![ConcreteType::Int]);
    assert_eq!(string.instance_link().type_args, vec![ConcreteType::String]);
    assert_ne!(
        int.instance_key(&selected_scheme).unwrap(),
        string.instance_key(&selected_scheme).unwrap()
    );
    assert_eq!(
        int.instance_key(&selected_scheme).unwrap(),
        int_again.instance_key(&selected_scheme).unwrap()
    );
    let mut instances = std::collections::HashSet::new();
    assert!(instances.insert(int.instance_link()));
    assert!(instances.insert(string.instance_link()));
    assert!(!instances.insert(int_again.instance_link()));
    assert_eq!(instances.len(), 2);
}

#[test]
fn demand_key_uses_storage_symbol_but_excludes_diagnostic_site() {
    let selected_scheme = key_template(vec![Type::Var(0)], Type::Var(0), vec![0]);
    let template = FQSymbol {
        module: ModuleFullPath::from("producer"),
        symbol: Symbol::from("written-alias"),
    };
    let args = vec![ConcreteType::Int];
    let target = CallableTarget::Binding(template.clone());
    let first = MonoDemand::from_type_args(target.clone(), args.clone(), Span::new(1, 4));
    let later_site = MonoDemand::from_type_args(target.clone(), args.clone(), Span::new(40, 80));
    assert_eq!(first.instance_link().template, target);
    assert_eq!(
        first.instance_key(&selected_scheme).unwrap(),
        later_site.instance_key(&selected_scheme).unwrap()
    );
    assert_eq!(
        first.instance_key(&selected_scheme).unwrap(),
        first
            .instance_link()
            .instance_key(&selected_scheme)
            .unwrap()
    );

    let other_storage_symbol = MonoDemand::from_type_args(
        CallableTarget::Binding(FQSymbol {
            module: ModuleFullPath::from("producer"),
            symbol: Symbol::from("terminal-storage-key"),
        }),
        args,
        first.site,
    );
    assert_ne!(
        first.instance_key(&selected_scheme).unwrap(),
        other_storage_symbol.instance_key(&selected_scheme).unwrap()
    );
}

fn packet_a_accessor_origin(field: &str) -> CallableOrigin {
    CallableOrigin::Accessor {
        type_name: FQTypeName::new(ModuleFullPath::from("m"), TypeName::from("Box")),
        field: Symbol::from(field),
    }
}

fn packet_a_view(name: &str) -> MonoDefnVariant {
    MonoDefnVariant {
        name: Symbol::from(name),
        params: Vec::new(),
        body: MonoExpr::IntLit {
            value: 1,
            span: Span::SYNTHETIC,
            ty: ConcreteType::Int,
        },
        span: Span::SYNTHETIC,
        mode_summary: None,
    }
}

fn install_packet_a_accessor<C: CodeStore>(
    table: &mut SymbolTable<C>,
    name: &str,
    code: Option<C>,
) -> CallableSlot {
    table
        .install_concrete(
            Symbol::from(name),
            concrete_scheme(),
            Vec::new(),
            Some("old".into()),
            7,
            packet_a_accessor_origin("v"),
            Realization::Body {
                view: packet_a_view(name),
                code,
            },
            Some(ast()),
            Vec::new(),
            Visibility::Public,
        )
        .unwrap()
}

#[test]
fn unpublished_synthesized_template_replacement_preserves_complete_candidates() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    let name = Symbol::from("Box.v");
    let old_slot = install_packet_a_accessor(&mut table, name.as_ref(), None);
    table
        .install_binding(Symbol::from("Trait.v"), non_callable_binding())
        .unwrap();
    for (source, visibility) in [
        (name.clone(), Visibility::Public),
        (Symbol::from("Trait.v"), Visibility::Private),
    ] {
        table
            .expose_candidate(
                Symbol::from("v"),
                FQSymbol {
                    module: ModuleFullPath::from("m"),
                    symbol: source,
                },
                visibility,
            )
            .unwrap();
    }
    let candidates_before = table.name_candidates(&Symbol::from("v"));

    table
        .replace_unpublished_synthesized_template(
            name.clone(),
            template_scheme(),
            vec![Symbol::from("self")],
            Some("new".into()),
            packet_a_accessor_origin("v"),
            SynthSpec::new(ast()),
            Visibility::Private,
        )
        .unwrap();

    assert_eq!(table.name_candidates(&Symbol::from("v")), candidates_before);
    assert!(table.retired_slots().is_empty());
    let callable = table.get(name.as_ref()).unwrap().callable().unwrap();
    assert_eq!(callable.seq, 7);
    assert_eq!(callable.docstring.as_deref(), Some("new"));
    assert_eq!(
        table.get(name.as_ref()).unwrap().visibility,
        Visibility::Private
    );
    assert!(matches!(
        &callable.arm.life,
        Life::Template {
            body: TemplateBody::Synth(_),
            kind: TemplateKind::Parametric,
            callees,
        } if callees.is_empty()
    ));
    assert!(table.got.load_slot(old_slot.index()).is_null());
    table.validate_lifecycle().unwrap();
}

#[test]
fn unpublished_synthesized_concrete_replaces_concrete_and_returns_its_slot() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    let name = Symbol::from("Box.v");
    let old_slot = install_packet_a_accessor(&mut table, name.as_ref(), None);
    let returned = table
        .replace_unpublished_synthesized_concrete(
            name.clone(),
            concrete_scheme(),
            vec![Symbol::from("self")],
            Some("replacement".into()),
            packet_a_accessor_origin("v"),
            SynthSpec::new(ast()),
            packet_a_view(name.as_ref()),
            Visibility::Public,
        )
        .unwrap();

    assert_eq!(returned, old_slot);
    assert!(table.retired_slots().is_empty());
    assert!(matches!(
        &table.get(name.as_ref()).unwrap().callable().unwrap().arm.life,
        Life::Concrete {
            slot,
            realization: Realization::Body { code: None, view },
            minted_from: None,
            ast: Some(_),
            callees,
            value_use: false,
            mode_summary: None,
        } if *slot == old_slot && view.name == name && callees.is_empty()
    ));
    table.validate_lifecycle().unwrap();
}

#[test]
fn unpublished_synthesized_constructor_replacement_accepts_the_same_origin() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    let name = Symbol::from("Box");
    let type_name = FQTypeName::new(ModuleFullPath::from("m"), TypeName::from("Box"));
    let old_slot = table
        .install_concrete(
            name.clone(),
            concrete_scheme(),
            vec![Symbol::from("v")],
            None,
            0,
            CallableOrigin::Ctor {
                type_name: type_name.clone(),
                tag: 0,
                field_count: 1,
                type_def: None,
            },
            Realization::Body {
                view: packet_a_view(name.as_ref()),
                code: None,
            },
            Some(ast()),
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();

    let returned = table
        .replace_unpublished_synthesized_concrete(
            name.clone(),
            concrete_scheme(),
            vec![Symbol::from("v")],
            None,
            CallableOrigin::Ctor {
                type_name,
                tag: 0,
                field_count: 1,
                type_def: None,
            },
            SynthSpec::new(ast()),
            packet_a_view(name.as_ref()),
            Visibility::Public,
        )
        .unwrap();

    assert_eq!(returned, old_slot);
    assert!(matches!(
        &table.get(name.as_ref()).unwrap().callable().unwrap().origin,
        CallableOrigin::Ctor { field_count: 1, .. }
    ));
    assert!(table.retired_slots().is_empty());
}

#[test]
fn unpublished_synthesized_replacement_refuses_wrong_origin_and_shape_atomically() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    let name = Symbol::from("Box.v");
    install_packet_a_accessor(&mut table, name.as_ref(), None);
    let before = refusal_snapshot(&table);

    assert!(matches!(
        table.replace_unpublished_synthesized_template(
            name.clone(),
            concrete_scheme(),
            Vec::new(),
            None,
            packet_a_accessor_origin("v"),
            SynthSpec::new(ast()),
            Visibility::Public,
        ),
        Err(LifecycleError::ConcreteTemplate { .. })
    ));
    assert_eq!(refusal_snapshot(&table), before);

    assert!(matches!(
        table.replace_unpublished_synthesized_concrete(
            name.clone(),
            template_scheme(),
            Vec::new(),
            None,
            packet_a_accessor_origin("v"),
            SynthSpec::new(ast()),
            packet_a_view(name.as_ref()),
            Visibility::Public,
        ),
        Err(LifecycleError::SlotMint(SlotMintError::NotConcrete(_)))
    ));
    assert_eq!(refusal_snapshot(&table), before);

    assert!(matches!(
        table.replace_unpublished_synthesized_template(
            name.clone(),
            template_scheme(),
            Vec::new(),
            None,
            packet_a_accessor_origin("other"),
            SynthSpec::new(ast()),
            Visibility::Public,
        ),
        Err(LifecycleError::IllegalOriginState { .. })
    ));
    assert_eq!(refusal_snapshot(&table), before);

    assert!(matches!(
        table.replace_unpublished_synthesized_concrete(
            name.clone(),
            concrete_scheme(),
            Vec::new(),
            None,
            packet_a_accessor_origin("v"),
            SynthSpec::new(ast()),
            packet_a_view("wrong-name"),
            Visibility::Public,
        ),
        Err(LifecycleError::WrongState { .. })
    ));
    assert_eq!(refusal_snapshot(&table), before);
    assert!(table.retired_slots().is_empty());
}

#[test]
fn unpublished_synthesized_replacement_refuses_published_owner_without_mutation() {
    let mut table = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    let name = Symbol::from("Box.v");
    install_packet_a_accessor(&mut table, name.as_ref(), Some("compiled".into()));
    let before = refusal_snapshot(&table);

    assert!(matches!(
        table.replace_unpublished_synthesized_template(
            name.clone(),
            template_scheme(),
            Vec::new(),
            None,
            packet_a_accessor_origin("v"),
            SynthSpec::new(ast()),
            Visibility::Public,
        ),
        Err(LifecycleError::WrongState { .. })
    ));

    assert_eq!(refusal_snapshot(&table), before);
    assert!(matches!(
        &table.get(name.as_ref()).unwrap().callable().unwrap().arm.life,
        Life::Concrete {
            realization: Realization::Body {
                code: Some(owner), ..
            },
            ..
        } if owner == "compiled"
    ));
    assert!(table.retired_slots().is_empty());
}

#[test]
fn unpublished_synthesized_replacement_refuses_non_null_got_without_mutation() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    let name = Symbol::from("Box.v");
    let slot = install_packet_a_accessor(&mut table, name.as_ref(), None);
    let published = std::ptr::dangling::<u8>();
    table.got.store_slot(slot.index(), published);
    let before = refusal_snapshot(&table);

    assert!(matches!(
        table.replace_unpublished_synthesized_concrete(
            name.clone(),
            concrete_scheme(),
            Vec::new(),
            None,
            packet_a_accessor_origin("v"),
            SynthSpec::new(ast()),
            packet_a_view(name.as_ref()),
            Visibility::Public,
        ),
        Err(LifecycleError::WrongState { .. })
    ));

    assert_eq!(refusal_snapshot(&table), before);
    assert_eq!(table.got.load_slot(slot.index()), published);
    assert_eq!(
        table.get(name.as_ref()).unwrap().callable_got_slot(),
        Some(slot.index())
    );
    assert!(table.retired_slots().is_empty());
}

fn key_template(params: Vec<Type>, result: Type, variables: Vec<u32>) -> Scheme {
    Scheme {
        type_vars: variables,
        constraints: HashMap::new(),
        ty: Type::Fn(params, Box::new(result)),
    }
}

// spec: spec/03-types.md §3.6.3 — complete callable types distinguish realizations
#[test]
fn executable_keys_share_rendering_without_ordinals_or_substitution_collisions() {
    use crate::concrete_callable_key;
    let owner = FQSymbol {
        module: "user".into(),
        symbol: "f".into(),
    };
    let single = key_template(vec![Type::Var(8)], Type::Int, vec![99, 8]);
    let repeated = key_template(vec![Type::Var(2), Type::Var(2)], Type::Int, vec![2]);
    let target = CallableTarget::Binding(owner.clone());
    let demand = MonoDemand::from_type_args(target, vec![ConcreteType::Int], Span::SYNTHETIC);
    let single_key = demand.instance_key(&single).unwrap();
    assert_eq!(
        single_key.as_ref(),
        "(user/f [primitives/Int] primitives/Int)"
    );
    assert_eq!(
        demand.instance_key(&repeated).unwrap().as_ref(),
        "(user/f [primitives/Int primitives/Int] primitives/Int)"
    );
    assert_ne!(single_key, demand.instance_key(&repeated).unwrap());
    for ordinal in [0, 7] {
        let link = InstanceLink::from_type_args(
            CallableTarget::OverloadArm {
                owner: owner.clone(),
                arm: CallableArmId::from_ordinal(ordinal).unwrap(),
            },
            vec![ConcreteType::Int],
        );
        assert_eq!(link.instance_key(&single).unwrap(), single_key);
    }
    let concrete = ConcreteType::Fn(vec![ConcreteType::Int], Box::new(ConcreteType::Int));
    assert_eq!(
        concrete_callable_key(&owner, &concrete).unwrap(),
        single_key
    );
    let renamed = key_template(vec![Type::Var(51)], Type::Int, vec![51]);
    assert_eq!(demand.instance_key(&renamed).unwrap(), single_key);
    let params = vec![ConcreteType::Int, ConcreteType::String];
    assert_ne!(
        concrete_callable_key(
            &owner,
            &ConcreteType::Fn(params.clone(), Box::new(ConcreteType::Bool))
        )
        .unwrap(),
        concrete_callable_key(
            &owner,
            &ConcreteType::Fn(
                params.into_iter().rev().collect(),
                Box::new(ConcreteType::Bool)
            )
        )
        .unwrap()
    );
}

// spec: spec/03-types.md §3.6.3 — result context participates recursively in identity
#[test]
fn executable_key_result_context_and_nominal_structure_are_lossless() {
    use crate::concrete_callable_key;
    let owner = FQSymbol {
        module: "user".into(),
        symbol: "maker".into(),
    };
    let signature = |ty| {
        ConcreteType::Fn(
            vec![],
            Box::new(ConcreteType::Fn(vec![ty], Box::new(ConcreteType::Bool))),
        )
    };
    let int = concrete_callable_key(&owner, &signature(ConcreteType::Int)).unwrap();
    let string = concrete_callable_key(&owner, &signature(ConcreteType::String)).unwrap();
    assert_ne!(int, string);
    assert_eq!(
        int.as_ref(),
        "(user/maker [] (Fn [primitives/Int] primitives/Bool))"
    );
    let vec_name = FQTypeName::new("collections".into(), "Vec".into());
    let nominal = ConcreteType::ADT(vec_name.clone(), vec![ConcreteType::Float]);
    let key = concrete_callable_key(&owner, &signature(nominal)).unwrap();
    assert_eq!(
        key.as_ref(),
        "(user/maker [] (Fn [(collections/Vec primitives/Float)] primitives/Bool))"
    );
    let other = ConcreteType::ADT(
        FQTypeName::new("other".into(), "Vec".into()),
        vec![ConcreteType::Float],
    );
    assert_ne!(
        key,
        concrete_callable_key(&owner, &signature(other)).unwrap()
    );
    let higher = key_template(
        vec![Type::TyConApp(9, vec![Type::Var(3)])],
        Type::Bool,
        vec![3, 9],
    );
    let link = InstanceLink::from_type_args(
        CallableTarget::Binding(owner),
        vec![ConcreteType::ADT(vec_name, vec![]), ConcreteType::Float],
    );
    assert_eq!(
        link.instance_key(&higher).unwrap().as_ref(),
        "(user/maker [(collections/Vec primitives/Float)] primitives/Bool)"
    );
}

#[test]
fn executable_key_errors_refuse_incomplete_or_unsupported_inputs() {
    use crate::{InstanceKeyError as E, NotConcrete, concrete_callable_key};
    let owner = FQSymbol {
        module: "user".into(),
        symbol: "f".into(),
    };
    let link = InstanceLink::from_type_args(CallableTarget::Binding(owner.clone()), vec![]);
    assert_eq!(
        link.instance_key(&key_template(vec![Type::Var(0)], Type::Int, vec![0])),
        Err(E::ArgumentCount {
            expected: 1,
            actual: 0
        })
    );
    assert_eq!(
        link.instance_key(&key_template(vec![Type::Var(0)], Type::Int, vec![])),
        Err(E::NotConcrete(NotConcrete::Var(0)))
    );
    assert_eq!(
        link.instance_key(&key_template(
            vec![Type::TyConApp(0, vec![])],
            Type::Int,
            vec![]
        )),
        Err(E::NotConcrete(NotConcrete::HktHead(0)))
    );
    assert_eq!(link.instance_key(&scheme(Type::Int)), Err(E::NotFunction));
    assert_eq!(
        concrete_callable_key(&owner, &ConcreteType::Int),
        Err(E::NotFunction)
    );
    let macro_link = InstanceLink::from_type_args(
        CallableTarget::MacroClause {
            owner,
            clause: CallableArmId::from_ordinal(0).unwrap(),
        },
        vec![],
    );
    assert_eq!(
        macro_link.instance_key(&scheme(Type::Int)),
        Err(E::UnsupportedTemplate)
    );
}

// spec: repl/spec/18-redefinition.md §18.3 — signature removal/addition replaces the whole family
#[test]
fn cross_class_plain_overload_publication_conserves_slots_and_owners() {
    let overloaded = || {
        let mut table = SymbolTable::<String, ()>::new_with_params("m".into());
        table
            .install_overloaded(
                "f".into(),
                None,
                0,
                vec![
                    concrete_arm_draft(Type::Int, "int-arm"),
                    concrete_arm_draft(Type::Bool, "bool-arm"),
                ],
                Visibility::Public,
            )
            .unwrap();
        table
    };
    for overload_to_plain in [true, false] {
        let (mut live, staging, old_targets) = if overload_to_plain {
            (
                overloaded(),
                owner_table("m", None),
                vec![overload_target("m", "f", 0), overload_target("m", "f", 1)],
            )
        } else {
            (
                owner_table("m", None),
                overloaded(),
                vec![binding_target("m", "f")],
            )
        };
        let old_slots: Vec<_> = old_targets
            .iter()
            .enumerate()
            .map(|(i, target)| {
                publish_string_owner(&mut live, target, &format!("old-{i}"));
                live.callable_target(target)
                    .unwrap()
                    .life
                    .claimed_slot()
                    .unwrap()
            })
            .collect();
        let before = refusal_snapshot(&live);
        let preservation = live.publish_staged(
            staging.clone(),
            &[StagedPublicationDecision::PreserveAbi { symbol: "f".into() }],
        );
        assert!(preservation.is_err());
        assert_eq!(refusal_snapshot(&live), before);
        let records = live
            .publish_staged(
                staging,
                &[StagedPublicationDecision::ChangeAbi { symbol: "f".into() }],
            )
            .unwrap();
        assert!(matches!(
            preservation,
            Err(LifecycleError::WrongState { .. })
        ));
        let bodies = &records[0].bodies;
        assert_eq!(
            bodies
                .iter()
                .filter_map(|body| body.displaced_owner.clone())
                .collect::<Vec<_>>(),
            (0..old_targets.len())
                .map(|i| format!("old-{i}"))
                .collect::<Vec<_>>()
        );
        assert_eq!(
            bodies
                .iter()
                .filter_map(|body| body.prior_target.clone())
                .collect::<Vec<_>>(),
            old_targets
        );
        let new_slots: Vec<_> = bodies
            .iter()
            .filter_map(|body| body.published_slot)
            .collect();
        assert_eq!(new_slots.len(), if overload_to_plain { 1 } else { 2 });
        assert!(new_slots.iter().all(|slot| !old_slots.contains(slot)));
        assert_eq!(live.retired_slots().len(), old_slots.len());
        for old_slot in old_slots {
            assert!(
                live.retired_slots()
                    .iter()
                    .any(|retired| retired.slot == old_slot
                        && matches!(retired.reason, RetireReason::AbiChanging { .. }))
            );
        }
        assert!(
            matches!(live.get("f").unwrap().declaration, Decl::Callable(_)) == overload_to_plain
        );
        live.validate_lifecycle().unwrap();
    }
}

#[test]
fn cross_class_publication_does_not_admit_non_plain_origins() {
    for overload_to_primitive in [true, false] {
        let mut overloaded = SymbolTable::<String, ()>::new_with_params("m".into());
        overloaded
            .install_overloaded(
                "f".into(),
                None,
                0,
                vec![
                    concrete_arm_draft(Type::Int, "int-arm"),
                    concrete_arm_draft(Type::Bool, "bool-arm"),
                ],
                Visibility::Public,
            )
            .unwrap();
        let mut primitive = owner_table("m", None);
        primitive
            .symbols
            .get_mut(&Symbol::from("f"))
            .unwrap()
            .binding
            .as_mut()
            .unwrap()
            .callable_mut()
            .unwrap()
            .origin = CallableOrigin::RustPrimitive;
        let (live, staging) = if overload_to_primitive {
            (overloaded, primitive)
        } else {
            (primitive, overloaded)
        };
        let before = refusal_snapshot(&live);
        assert!(matches!(
            validate_publication_collision(
                &live,
                &Symbol::from("f"),
                live.get("f"),
                staging.get("f").unwrap()
            ),
            Err(LifecycleError::NotCallable { .. })
        ));
        assert_eq!(refusal_snapshot(&live), before);
    }
}

// --- Qualified lookup dependencies (tests/plan/s122-evidence-delta.md LD-T) ---

fn lookup_set<C: CodeStore, L: LinkerStore>(table: &SymbolTable<C, L>) -> Vec<&str> {
    table
        .lookup_dependencies()
        .map(|module| module.as_ref())
        .collect()
}

// spec: design/arch/interfaces.md §Qualified lookup dependencies — T1 recorder
#[test]
fn lookup_recorder_ignores_own_path_and_collapses_duplicates() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    table.record_lookup_dependency(ModuleFullPath::from("r"));
    table.record_lookup_dependency(ModuleFullPath::from("m"));
    table.record_lookup_dependency(ModuleFullPath::from("r"));
    table.record_lookup_dependency(ModuleFullPath::from("m.child"));

    assert_eq!(lookup_set(&table), vec!["m.child", "r"]);
}

// spec: design/arch/interfaces.md §Qualified lookup dependencies — T2 publish union
#[test]
fn both_publish_funnels_union_staged_lookup_dependencies_into_live() {
    let live_with = |members: &[&str]| {
        let mut live = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
        for member in members {
            live.record_lookup_dependency(ModuleFullPath::from(*member));
        }
        live
    };
    let staging = || {
        let mut staging = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
        staging.record_lookup_dependency(ModuleFullPath::from("new"));
        staging.record_lookup_dependency(ModuleFullPath::from("both"));
        staging
    };

    let mut plain = live_with(&["kept", "both"]);
    plain.publish_staged(staging(), &[]).unwrap();
    assert_eq!(lookup_set(&plain), vec!["both", "kept", "new"]);

    let mut compiled = live_with(&["kept", "both"]);
    if let Err(rejection) = compiled.publish_compiled_staged(staging(), &[], HashMap::new()) {
        panic!("empty compiled publication refused: {}", rejection.reason());
    }
    assert_eq!(lookup_set(&compiled), vec!["both", "kept", "new"]);
}

// spec: design/arch/interfaces.md §Qualified lookup dependencies — T3 conversions
#[test]
fn lookup_dependencies_survive_clone_and_concrete_conversion_and_start_empty() {
    let fresh = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    assert!(lookup_set(&fresh).is_empty());
    assert!(lookup_set(&SymbolTable::new(ModuleFullPath::from("m"))).is_empty());

    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    table.record_lookup_dependency(ModuleFullPath::from("r"));
    assert_eq!(lookup_set(&table.clone()), vec!["r"]);
    let concrete: SymbolTable<String, ()> = table.into_concrete();
    assert_eq!(lookup_set(&concrete), vec!["r"]);
}

fn box_type() -> Type {
    Type::ADT(
        FQTypeName::new(ModuleFullPath::from("m"), TypeName::from("Box")),
        Vec::new(),
    )
}

fn box_ctor_origin() -> CallableOrigin {
    CallableOrigin::Ctor {
        type_name: FQTypeName::new(ModuleFullPath::from("m"), TypeName::from("Box")),
        tag: 0,
        field_count: 1,
        type_def: None,
    }
}

/// A concrete one-field product `Box` whose field `v` has type `field`,
/// restricted to the synthesized members named in `members`.
fn concrete_box_members(field: Type, members: &[&str]) -> SymbolTable<String, ()> {
    let mut table = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    for &member in members {
        let (ty, origin) = match member {
            "Box" => (
                Type::Fn(vec![field.clone()], Box::new(box_type())),
                box_ctor_origin(),
            ),
            "Box.v" => (
                Type::Fn(vec![box_type()], Box::new(field.clone())),
                packet_a_accessor_origin("v"),
            ),
            other => panic!("no synthesized Box member {other}"),
        };
        table
            .install_concrete(
                Symbol::from(member),
                scheme(ty),
                vec![Symbol::from("v")],
                None,
                0,
                origin,
                Realization::Body {
                    view: packet_a_view(member),
                    code: None,
                },
                Some(ast()),
                Vec::new(),
                Visibility::Public,
            )
            .unwrap();
    }
    table
}

/// A generic `Box` constructor quantified over `var`, whose field has type
/// `field`.
fn generic_box_ctor(var: TypeId, field: Type) -> SymbolTable<String, ()> {
    let mut table = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    let result = Type::ADT(
        FQTypeName::new(ModuleFullPath::from("m"), TypeName::from("Box")),
        vec![Type::Var(var)],
    );
    table
        .install_template(
            Symbol::from("Box"),
            Scheme {
                type_vars: vec![var],
                constraints: HashMap::new(),
                ty: Type::Fn(vec![field], Box::new(result)),
            },
            vec![Symbol::from("v")],
            None,
            0,
            box_ctor_origin(),
            TemplateBody::Synth(SynthSpec::new(ast())),
            TemplateKind::Parametric,
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    table
}

// spec: repl/spec/18-redefinition.md §18.5 — an existing value is never
// reinterpreted under a changed layout; the types publication funnel refuses to
// republish a synthesized constructor or accessor under a different scheme.
#[test]
fn staged_publication_refuses_synthesized_member_with_changed_scheme_atomically() {
    for member in ["Box", "Box.v"] {
        let mut live = concrete_box_members(Type::Int, &["Box", "Box.v"]);
        let before = refusal_snapshot(&live);
        let refused = live
            .publish_staged(
                concrete_box_members(Type::String, &[member]),
                &[StagedPublicationDecision::ChangeAbi {
                    symbol: Symbol::from(member),
                }],
            )
            .err();
        assert!(
            matches!(
                &refused,
                Some(LifecycleError::WrongState { symbol, .. }) if symbol.as_ref() == member
            ),
            "{member} field-type change must be refused, got {refused:?}"
        );
        assert_eq!(refusal_snapshot(&live), before, "{member}");
    }

    let mut live = generic_box_ctor(0, Type::Var(0));
    let before = refusal_snapshot(&live);
    let refused = live
        .publish_staged(generic_box_ctor(0, Type::Int), &[])
        .err();
    assert!(
        matches!(
            &refused,
            Some(LifecycleError::WrongState { symbol, .. }) if symbol.as_ref() == "Box"
        ),
        "generic field-type change must be refused, got {refused:?}"
    );
    assert_eq!(refusal_snapshot(&live), before);
}

// spec: repl/spec/18-redefinition.md §18.5 — a structurally identical
// redeclaration republishes its synthesized members.
#[test]
fn staged_publication_admits_synthesized_members_with_alpha_equivalent_schemes() {
    let mut live = concrete_box_members(Type::Int, &["Box", "Box.v"]);
    let slot = live.get("Box").unwrap().callable_got_slot();
    let _ = live
        .publish_staged(
            concrete_box_members(Type::Int, &["Box", "Box.v"]),
            &[
                StagedPublicationDecision::PreserveAbi {
                    symbol: Symbol::from("Box"),
                },
                StagedPublicationDecision::PreserveAbi {
                    symbol: Symbol::from("Box.v"),
                },
            ],
        )
        .expect("an identical scheme republishes");
    assert_eq!(live.get("Box").unwrap().callable_got_slot(), slot);

    let mut live = generic_box_ctor(0, Type::Var(0));
    let _ = live
        .publish_staged(generic_box_ctor(7, Type::Var(7)), &[])
        .expect("an alpha-renamed scheme republishes");
    assert_eq!(
        live.get("Box")
            .unwrap()
            .callable()
            .unwrap()
            .arm
            .scheme
            .type_vars,
        vec![7]
    );
}

// spec: design/arch/interfaces.md §Qualified lookup dependencies — T4 schema fence
#[test]
fn lookup_dependencies_round_trip_and_absence_fails_to_decode() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    table.record_lookup_dependency(ModuleFullPath::from("r"));
    table.record_lookup_dependency(ModuleFullPath::from("q"));

    let serialized = serde_json::to_value(&table).unwrap();
    let restored: SymbolTable = serde_json::from_value(serialized.clone()).unwrap();
    assert_eq!(lookup_set(&restored), vec!["q", "r"]);

    let mut without = serialized;
    without
        .as_object_mut()
        .unwrap()
        .remove("lookup_dependencies")
        .expect("lookup dependencies serialize under their field name");
    assert!(
        serde_json::from_value::<SymbolTable>(without).is_err(),
        "a sidecar without lookup dependencies must not decode as an empty set"
    );
}

// --- Written origins (design/arch/interfaces.md §Each definition's written origin) ---

// spec: design/arch/interfaces.md §Each definition's written origin (row WO-1) — staged
// publication carries origins into the live table, a later record replaces an earlier one
#[test]
fn both_publish_funnels_carry_staged_written_origins_into_live() {
    let live = || {
        let mut live = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
        live.record_written_origin(Symbol::from("kept"), Span::new(0, 4));
        live.record_written_origin(Symbol::from("moved"), Span::new(5, 9));
        live
    };
    let staging = || {
        let mut staging = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
        staging.record_written_origin(Symbol::from("moved"), Span::new(20, 30));
        staging.record_written_origin(Symbol::from("new"), Span::new(40, 50));
        staging
    };
    let assert_published = |table: &SymbolTable<String, ()>| {
        assert_eq!(
            table.written_origin(&Symbol::from("kept")),
            Some(Span::new(0, 4))
        );
        assert_eq!(
            table.written_origin(&Symbol::from("moved")),
            Some(Span::new(20, 30))
        );
        assert_eq!(
            table.written_origin(&Symbol::from("new")),
            Some(Span::new(40, 50))
        );
        assert_eq!(table.written_origin(&Symbol::from("absent")), None);
    };

    let mut plain = live();
    plain.publish_staged(staging(), &[]).unwrap();
    assert_published(&plain);

    let mut compiled = live();
    if let Err(rejection) = compiled.publish_compiled_staged(staging(), &[], HashMap::new()) {
        panic!("empty compiled publication refused: {}", rejection.reason());
    }
    assert_published(&compiled);
}

// spec: design/arch/interfaces.md §Each definition's written origin (row WO-1) — the
// origins survive concrete conversion and the sidecar, and a sidecar without them fails
#[test]
fn written_origins_survive_conversion_and_absence_fails_to_decode() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    table.record_written_origin(Symbol::from("f"), Span::new(3, 7));

    let serialized = serde_json::to_value(&table).unwrap();
    let restored: SymbolTable = serde_json::from_value(serialized.clone()).unwrap();
    assert_eq!(
        restored.written_origin(&Symbol::from("f")),
        Some(Span::new(3, 7))
    );
    let concrete: SymbolTable<String, ()> = restored.into_concrete();
    assert_eq!(
        concrete.written_origin(&Symbol::from("f")),
        Some(Span::new(3, 7))
    );

    let mut without = serialized;
    without
        .as_object_mut()
        .unwrap()
        .remove("written_origins")
        .expect("written origins serialize under their field name");
    assert!(
        serde_json::from_value::<SymbolTable>(without).is_err(),
        "a sidecar without written origins must not decode as an empty map"
    );
}

// spec: design/arch/trait-impl-cache-carrier.md §2.1 — the label is serde-mandatory
#[test]
fn written_impl_record_without_its_authored_label_does_not_decode() {
    let record = labelled_written_impl("writer", "display", "fmt/Display.t/Thing");
    let mut json = serde_json::to_value(&record).unwrap();
    let decoded: WrittenTraitImpl = serde_json::from_value(json.clone()).unwrap();
    assert_eq!(decoded, record);
    assert_eq!(decoded.authored_label.as_ref(), "fmt/Display.t/Thing");

    // A record from before the carrier must fail, not decode with an empty
    // label that matches no form.
    assert!(
        json.as_object_mut()
            .unwrap()
            .remove("authored_label")
            .is_some()
    );
    assert!(serde_json::from_value::<WrittenTraitImpl>(json).is_err());
}

// spec: spec §8.3.11, §8.4.4 — mixed entry lists and the export mount persist
#[test]
fn import_entries_and_export_mount_round_trip_in_source_order() {
    let names = ImportNames::Specific(vec![
        ImportEntry::Name {
            source: Symbol::from("Box"),
            local: Symbol::from("B"),
        },
        ImportEntry::MemberGlob(Symbol::from("Shape")),
        ImportEntry::Name {
            source: Symbol::from("Shape.area"),
            local: Symbol::from("area"),
        },
    ]);
    let export = ExportSpec {
        module: ModuleReference::Path(ModuleFullPath::from("dep.shapes")),
        alias: Some(ModuleName::from("sh")),
        names: names.clone(),
        span: Span::SYNTHETIC,
    };

    let decoded: ExportSpec =
        serde_json::from_value(serde_json::to_value(&export).unwrap()).unwrap();
    assert_eq!(decoded.names, names);
    assert_eq!(decoded.alias, Some(ModuleName::from("sh")));

    // A rename is not its plain entry: `local` is part of the persisted entry.
    let plain = ImportNames::Specific(vec![ImportEntry::Name {
        source: Symbol::from("Box"),
        local: Symbol::from("Box"),
    }]);
    let renamed = ImportNames::Specific(vec![ImportEntry::Name {
        source: Symbol::from("Box"),
        local: Symbol::from("B"),
    }]);
    let decoded_renamed: ImportNames =
        serde_json::from_value(serde_json::to_value(&renamed).unwrap()).unwrap();
    assert_eq!(decoded_renamed, renamed);
    assert_ne!(decoded_renamed, plain);
}

// --- Row MC-1: an exhaustion names the key whose mint failed ---

fn full_table() -> SymbolTable<String, ()> {
    let mut table = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    for index in 0..GOT_TABLE_SIZE {
        table.retired_slots.push(RetiredSlot {
            slot: CallableSlot(index),
            reason: RetireReason::AbiChanging {
                symbol: Symbol::from("retired"),
            },
        });
    }
    table
}

fn exhausted_definition(error: &LifecycleError) -> &GotExhausted {
    match error {
        LifecycleError::SlotMint(SlotMintError::Exhausted(exhausted)) => exhausted,
        other => panic!("expected a slot exhaustion, got {other:?}"),
    }
}

#[test]
fn the_tables_mint_names_the_key_it_failed_for() {
    let mut table = full_table();
    let error = table
        .install_concrete(
            Symbol::from("late"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            owner_body(None),
            Some(ast()),
            Vec::new(),
            Visibility::Public,
        )
        .unwrap_err();
    let exhausted = exhausted_definition(&error);
    assert_eq!(exhausted.module, ModuleFullPath::from("m"));
    assert_eq!(exhausted.definition, Symbol::from("late"));

    // An overload arm's exhaustion names the owning declaration.
    let error = full_table()
        .install_overloaded(
            Symbol::from("family"),
            None,
            0,
            vec![CallableArmDraft::concrete_body(
                concrete_scheme(),
                Vec::new(),
                ast(),
                view(),
                Vec::new(),
            )],
            Visibility::Public,
        )
        .unwrap_err();
    assert_eq!(
        exhausted_definition(&error).definition,
        Symbol::from("family")
    );
}

#[test]
fn the_publication_mint_names_the_key_it_failed_for() {
    let mut live = full_table();
    let mut staged = SymbolTable::<String, ()>::new_with_params(ModuleFullPath::from("m"));
    staged
        .install_concrete(
            Symbol::from("published"),
            concrete_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            owner_body(None),
            Some(ast()),
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    let rejection = match live.publish_compiled_staged(
        staged,
        &[],
        HashMap::from([(binding_target("m", "published"), "code".to_string())]),
    ) {
        Err(rejection) => rejection,
        Ok(_) => panic!("a full table must refuse a fresh published slot"),
    };
    let exhausted = exhausted_definition(rejection.reason());
    assert_eq!(exhausted.module, ModuleFullPath::from("m"));
    assert_eq!(exhausted.definition, Symbol::from("published"));
}

#[test]
fn an_exhaustion_states_the_limit_in_slots_and_prints_no_key() {
    let exhausted = GotExhausted {
        module: ModuleFullPath::from("m"),
        definition: Symbol::from("impl$Display$Int$show"),
    };
    let text = exhausted.to_string();
    assert!(text.contains("'m'"), "{text}");
    assert!(text.contains(&format!("{GOT_TABLE_SIZE} slots")), "{text}");
    for absent in ["impl$", "definitions", "session"] {
        assert!(!text.contains(absent), "{absent:?} in {text}");
    }
}

// --- Row TS-1: a retired slot lasts for its table, not for its file ---

#[test]
fn a_decoded_table_holds_no_retirement_and_keeps_its_claims() {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    declare(&mut table, "gone", concrete_scheme(), CallableOrigin::Plain);
    let retired = table
        .settle_concrete(&Symbol::from("gone"), body(), Some(ast()), Vec::new())
        .unwrap();
    declare(&mut table, "kept", concrete_scheme(), CallableOrigin::Plain);
    let kept = table
        .settle_concrete(&Symbol::from("kept"), body(), Some(ast()), Vec::new())
        .unwrap();
    table.retire_abi_changing(&Symbol::from("gone")).unwrap();
    assert_eq!(table.retired_slots().len(), 1);

    let mut decoded: SymbolTable =
        serde_json::from_value(serde_json::to_value(&table).unwrap()).unwrap();
    assert!(decoded.retired_slots().is_empty());
    assert_eq!(
        decoded.get("kept").unwrap().callable_got_slot(),
        Some(kept.index())
    );
    decoded.validate_lifecycle().unwrap();

    declare(
        &mut decoded,
        "next",
        concrete_scheme(),
        CallableOrigin::Plain,
    );
    let reissued = decoded
        .settle_concrete(&Symbol::from("next"), body(), Some(ast()), Vec::new())
        .unwrap();
    assert_eq!(reissued, retired);

    // The live table, which holds the retirement, does not reissue the index.
    declare(&mut table, "next", concrete_scheme(), CallableOrigin::Plain);
    let fresh = table
        .settle_concrete(&Symbol::from("next"), body(), Some(ast()), Vec::new())
        .unwrap();
    assert_ne!(fresh, retired);
}

// --- Row MP-1c: a spec's module is a typed reference ---

#[test]
fn a_specs_module_round_trips_with_its_arm() {
    for module in [
        ModuleReference::Parent(ModuleFullPath::from("a")),
        ModuleReference::Path(ModuleFullPath::from("a")),
    ] {
        let import = ImportSpec {
            module: module.clone(),
            alias: None,
            names: ImportNames::Glob,
            span: Span::SYNTHETIC,
        };
        let decoded: ImportSpec =
            serde_json::from_value(serde_json::to_value(&import).unwrap()).unwrap();
        assert_eq!(decoded.module, module);

        let export = ExportSpec {
            module: module.clone(),
            alias: None,
            names: ImportNames::None,
            span: Span::SYNTHETIC,
        };
        let decoded: ExportSpec =
            serde_json::from_value(serde_json::to_value(&export).unwrap()).unwrap();
        assert_eq!(decoded.module, module);
    }
    // The two arms over one path are different references and different bytes.
    assert_ne!(
        serde_json::to_value(ModuleReference::Parent(ModuleFullPath::from("a"))).unwrap(),
        serde_json::to_value(ModuleReference::Path(ModuleFullPath::from("a"))).unwrap()
    );
}

// --- Row IV-1: the method record's receiver (S130 evidence delta §7.1) ---

fn fq_trait(module: &str, name: &str) -> FQTraitName {
    FQTraitName::new(ModuleFullPath::from(module), TraitName::from(name))
}

/// The shared fixture: trait `m/T` and a scheme of type `(Fn [a b] Int)` over
/// two variables, both bounded by `m/T`. A search of the bounds cannot tell
/// the two apart; only the receiver given to `new` does.
fn two_bounded_scheme(a: TypeId, b: TypeId) -> Scheme {
    let t = fq_trait("m", "T");
    Scheme {
        type_vars: vec![a, b],
        constraints: HashMap::from([(a, vec![bound(&t, None)]), (b, vec![bound(&t, None)])]),
        ty: Type::Fn(vec![Type::Var(a), Type::Var(b)], Box::new(Type::Int)),
    }
}

fn two_bounded_record(receiver: TypeId) -> TraitMethodRecord {
    TraitMethodRecord::new(
        two_bounded_scheme(0, 1),
        receiver,
        vec![Symbol::from("x"), Symbol::from("y")],
        None,
        fq_trait("m", "T"),
    )
    .expect("both variables are quantified and bounded by m/T")
}

// Cell R1.
#[test]
fn a_receiver_the_scheme_does_not_quantify_is_refused() {
    let mut scheme = two_bounded_scheme(0, 1);
    scheme
        .constraints
        .insert(5, vec![bound(&fq_trait("m", "T"), None)]);
    assert!(
        TraitMethodRecord::new(scheme, 5, Vec::new(), None, fq_trait("m", "T")).is_none(),
        "variable 5 is bounded by m/T and is not quantified"
    );
}

// Cell R2.
#[test]
fn a_quantified_receiver_not_bounded_by_the_records_trait_is_refused() {
    // (a) No bounds entry at all.
    let mut unbounded = two_bounded_scheme(0, 1);
    unbounded.type_vars.push(2);
    assert!(TraitMethodRecord::new(unbounded, 2, Vec::new(), None, fq_trait("m", "T")).is_none());

    // (b) Bounded only by a trait named `T` in another module, while another
    // variable is bounded by m/T.
    let mut foreign = two_bounded_scheme(0, 1);
    foreign.type_vars.push(2);
    foreign
        .constraints
        .insert(2, vec![bound(&fq_trait("other", "T"), None)]);
    assert!(TraitMethodRecord::new(foreign, 2, Vec::new(), None, fq_trait("m", "T")).is_none());
}

// Cell R3.
#[test]
fn the_receiver_given_is_kept_among_several_bounded_variables() {
    assert_eq!(two_bounded_record(0).receiver(), 0);
    assert_eq!(two_bounded_record(1).receiver(), 1);

    // The receiver's m/T bound carries a binding and stands second in its
    // list, after a bound of another trait.
    let mut scheme = two_bounded_scheme(0, 1);
    scheme.constraints.insert(
        1,
        vec![
            bound(&fq_trait("other", "Show"), None),
            bound(&fq_trait("m", "T"), Some(Type::Var(0))),
        ],
    );
    let record = TraitMethodRecord::new(scheme, 1, Vec::new(), None, fq_trait("m", "T"))
        .expect("the receiver is bounded by m/T, with a binding, second in its list");
    assert_eq!(record.receiver(), 1);
}

// Cells R4 and R5.
#[test]
fn a_decoded_record_keeps_its_receiver_and_a_foreign_receiver_fails_to_decode() {
    let record = two_bounded_record(1);
    let serialised = serde_json::to_value(&record).unwrap();
    let decoded: TraitMethodRecord = serde_json::from_value(serialised.clone()).unwrap();
    assert_eq!(decoded.receiver(), 1);

    // A holder of an owned record can assign its public scheme. The value
    // differs from the control only in the receiver's standing.
    let mut foreign = record;
    foreign.scheme.constraints.remove(&1);
    let foreign = serde_json::to_value(&foreign).unwrap();
    assert_ne!(foreign, serialised);
    let error = serde_json::from_value::<TraitMethodRecord>(foreign).unwrap_err();
    assert!(error.to_string().contains("receiver"), "{error}");

    // A record persisted without its receiver is refused, not defaulted.
    let mut without = serialised;
    without.as_object_mut().unwrap().remove("receiver").unwrap();
    assert!(serde_json::from_value::<TraitMethodRecord>(without).is_err());
}

fn table_m_with_method(record: TraitMethodRecord) -> SymbolTable {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    table
        .install_trait_method(Symbol::from("go"), record, Visibility::Public)
        .unwrap();
    table
}

// Cell R6.
#[test]
fn records_that_differ_only_in_the_receiver_are_different_records_to_the_table() {
    // The identical-install comparison.
    let mut table = table_m_with_method(two_bounded_record(0));
    assert!(matches!(
        table.install_trait_method(
            Symbol::from("go"),
            two_bounded_record(1),
            Visibility::Public
        ),
        Err(LifecycleError::WrongState { .. })
    ));
    table
        .install_trait_method(
            Symbol::from("go"),
            two_bounded_record(0),
            Visibility::Public,
        )
        .expect("control: equal receivers are the same record");

    // Publication (row RT-1).
    let mut live = table_m_with_method(two_bounded_record(0));
    let before = refusal_snapshot(&live);
    assert!(matches!(
        live.publish_staged(table_m_with_method(two_bounded_record(1)), &[]),
        Err(LifecycleError::WrongState { .. })
    ));
    assert_eq!(refusal_snapshot(&live), before);
    live.publish_staged(table_m_with_method(two_bounded_record(0)), &[])
        .expect("control: equal receivers are admitted");
    assert_eq!(
        live.get("T.go").unwrap().trait_method().unwrap().receiver(),
        0
    );
}

// --- Row IV-1: scheme equivalence compares bindings ---

#[test]
fn scheme_equivalence_compares_bindings_under_the_types_renaming() {
    let lookup = fq_trait("m", "Lookup");
    let scheme = |receiver: TypeId, element: TypeId, binding: Type| Scheme {
        type_vars: vec![receiver, element],
        constraints: HashMap::from([(receiver, vec![bound(&lookup, Some(binding))])]),
        ty: Type::Fn(
            vec![Type::Var(receiver), Type::Var(element)],
            Box::new(Type::Bool),
        ),
    };
    // The binding is the second parameter's variable on both sides.
    assert!(schemes_alpha_equivalent(
        &scheme(0, 1, Type::Var(1)),
        &scheme(7, 9, Type::Var(9))
    ));
    // A binding moved to another variable, a changed binding, and a binding
    // against none are each a different scheme.
    assert!(!schemes_alpha_equivalent(
        &scheme(0, 1, Type::Var(1)),
        &scheme(7, 9, Type::Var(7))
    ));
    assert!(!schemes_alpha_equivalent(
        &scheme(0, 1, Type::Int),
        &scheme(7, 9, Type::String)
    ));
    let mut unbound = scheme(7, 9, Type::Var(9));
    unbound.constraints.insert(7, vec![bound(&lookup, None)]);
    assert!(!schemes_alpha_equivalent(
        &scheme(0, 1, Type::Var(1)),
        &unbound
    ));
}

// --- Row IV-1: an impl's binding ---

#[test]
fn an_impl_binding_refuses_a_free_variable_and_numbers_from_its_target() {
    // `(Table k v)` binding the impl-fixed variable to `v`.
    let binding = ImplBinding::new(vec![Type::Var(40), Type::Var(12)], Type::Var(12)).unwrap();
    assert_eq!(binding.target_args(), &[Type::Var(0), Type::Var(1)]);
    assert_eq!(binding.binding(), &Type::Var(1));

    // Equal up to renaming is equal.
    let renamed = ImplBinding::new(vec![Type::Var(3), Type::Var(8)], Type::Var(8)).unwrap();
    assert_eq!(binding, renamed);
    // A binding to the other argument is a different binding.
    let other = ImplBinding::new(vec![Type::Var(3), Type::Var(8)], Type::Var(3)).unwrap();
    assert_ne!(binding, other);

    // A variable no target argument holds, bare or nested.
    assert!(ImplBinding::new(vec![Type::Var(0)], Type::Var(1)).is_none());
    assert!(
        ImplBinding::new(
            vec![Type::Var(0)],
            Type::Fn(vec![Type::Var(0)], Box::new(Type::Var(2)))
        )
        .is_none()
    );
    // A concrete binding over a concrete target holds no variable.
    let concrete = ImplBinding::new(Vec::new(), Type::Int).unwrap();
    assert!(concrete.target_args().is_empty());
    assert_eq!(concrete.binding(), &Type::Int);
}

#[test]
fn a_decoded_impl_binding_goes_through_its_constructor() {
    let binding = ImplBinding::new(vec![Type::Var(5)], Type::Var(5)).unwrap();
    let serialised = serde_json::to_value(&binding).unwrap();
    let decoded: ImplBinding = serde_json::from_value(serialised.clone()).unwrap();
    assert_eq!(decoded, binding);

    // The same value with its binding moved to a variable the target lacks.
    let mut foreign = serialised.clone();
    foreign["binding"] = serde_json::to_value(Type::Var(9)).unwrap();
    assert!(serde_json::from_value::<ImplBinding>(foreign).is_err());

    // A stored value under another numbering decodes to the record's own.
    let mut renumbered = serialised;
    renumbered["target_args"] = serde_json::to_value(vec![Type::Var(30)]).unwrap();
    renumbered["binding"] = serde_json::to_value(Type::Var(30)).unwrap();
    assert_eq!(
        serde_json::from_value::<ImplBinding>(renumbered).unwrap(),
        binding
    );
}

#[test]
fn the_keyed_read_of_a_writers_record_hits_and_misses() {
    let mut table = SymbolTable::new(ModuleFullPath::from("writer"));
    assert!(
        table
            .written_trait_impl(&impl_type(), &trait_name())
            .is_none()
    );

    let mut record = written_impl("writer", "show");
    assert!(record.binding.is_none(), "`new` leaves the binding unset");
    record.binding = ImplBinding::new(Vec::new(), Type::Int);
    table.upsert_written_trait_impl(record.clone()).unwrap();

    assert_eq!(
        table.written_trait_impl(&impl_type(), &trait_name()),
        Some(&record)
    );
    let other_type = FQTypeName::new(ModuleFullPath::from("types"), TypeName::from("Other"));
    assert!(
        table
            .written_trait_impl(&other_type, &trait_name())
            .is_none()
    );
    assert!(
        table
            .written_trait_impl(&impl_type(), &fq_trait("traits", "Other"))
            .is_none()
    );

    // The binding is persisted with the record.
    let decoded: WrittenTraitImpl =
        serde_json::from_value(serde_json::to_value(&record).unwrap()).unwrap();
    assert_eq!(decoded, record);
}

// --- Row RT-1: a re-established trait publishes ---

fn required_sig(name: &str, docstring: Option<&str>, params: &[&str]) -> crate::TraitMethodSig {
    crate::TraitMethodSig {
        name: Symbol::from(name),
        docstring: docstring.map(str::to_owned),
        params: params
            .iter()
            .map(|param| (Symbol::from(*param), crate::TypeExpr::SelfType))
            .collect(),
        kind: crate::TraitMethodKind::Required {
            ret_type: crate::TypeExpr::SelfType,
        },
        span: Span::SYNTHETIC,
        hkt_param_index: None,
    }
}

fn default_sig(name: &str, docstring: Option<&str>, value: i64) -> crate::TraitMethodSig {
    crate::TraitMethodSig {
        kind: crate::TraitMethodKind::Default {
            body: Expr::IntLit {
                value,
                span: Span::SYNTHETIC,
                inferred_type: None,
            },
            result_constraint: None,
        },
        ..required_sig(name, docstring, &["self"])
    }
}

/// A method record of trait `traits/Shape`, of type `(Fn [receiver other] Int)`
/// with only the receiver bounded.
fn shape_method(
    type_vars: [TypeId; 2],
    receiver: TypeId,
    other: TypeId,
    params: [&str; 2],
    docstring: Option<&str>,
) -> TraitMethodRecord {
    let shape = fq_trait("traits", "Shape");
    TraitMethodRecord::new(
        Scheme {
            type_vars: type_vars.to_vec(),
            constraints: HashMap::from([(receiver, vec![bound(&shape, None)])]),
            ty: Type::Fn(
                vec![Type::Var(receiver), Type::Var(other)],
                Box::new(Type::Int),
            ),
        },
        receiver,
        params.iter().map(|param| Symbol::from(*param)).collect(),
        docstring.map(str::to_owned),
        shape,
    )
    .unwrap()
}

/// A trait `traits/Shape` authored as a first declaration authors it: each
/// method through `install_trait_method`, then the trait record.
fn shape_trait_table(
    visibility: Visibility,
    docstring: Option<&str>,
    methods: Vec<(crate::TraitMethodSig, TraitMethodRecord, Visibility)>,
) -> SymbolTable {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    let mut signatures = Vec::new();
    for (signature, record, method_visibility) in methods {
        table
            .install_trait_method(signature.name.clone(), record, method_visibility)
            .unwrap();
        signatures.push(signature);
    }
    table
        .install_binding(
            Symbol::from("Shape"),
            Binding::new(
                Decl::Trait(TraitRecord::new(
                    TraitDeclInfo {
                        name: TraitName::from("Shape"),
                        head: crate::TraitHead::Plain,
                        methods: signatures,
                    },
                    docstring.map(str::to_owned),
                )),
                visibility,
            ),
        )
        .unwrap();
    table
}

fn live_shape_trait() -> SymbolTable {
    shape_trait_table(
        Visibility::Public,
        Some("old trait"),
        vec![
            (
                required_sig("holds", Some("old holds"), &["s", "other"]),
                shape_method([0, 1], 0, 1, ["s", "other"], Some("old holds")),
                Visibility::Public,
            ),
            (
                default_sig("sides", Some("old sides"), 3),
                shape_method([0, 1], 0, 1, ["self", "unused"], Some("old sides")),
                Visibility::Public,
            ),
        ],
    )
}

fn trait_record<'a>(table: &'a SymbolTable, name: &str) -> &'a TraitRecord {
    match &table.get(name).unwrap().declaration {
        Decl::Trait(record) => record,
        other => panic!("expected a trait record, got {other:?}"),
    }
}

// spec: repl/spec.md §18.6, spec §7.1.6 — an equivalent re-declaration
//   updates documentation and default bodies
#[test]
fn an_equivalent_staged_trait_replaces_the_live_one_whole() {
    let mut live = live_shape_trait();
    // Differs in docstrings, parameter names, variable numbers, quantifier
    // order and a default body; each method's language type is unchanged.
    let staged = shape_trait_table(
        Visibility::Public,
        Some("new trait"),
        vec![
            (
                required_sig("holds", Some("new holds"), &["shape", "thing"]),
                shape_method([31, 30], 30, 31, ["shape", "thing"], Some("new holds")),
                Visibility::Public,
            ),
            (
                default_sig("sides", Some("new sides"), 4),
                shape_method([41, 40], 40, 41, ["self", "ignored"], Some("new sides")),
                Visibility::Public,
            ),
        ],
    );

    live.publish_staged(staged, &[]).unwrap();

    let record = trait_record(&live, "Shape");
    assert_eq!(record.docstring.as_deref(), Some("new trait"));
    assert_eq!(
        record.info.methods[0].docstring.as_deref(),
        Some("new holds")
    );
    assert!(matches!(
        &record.info.methods[1].kind,
        crate::TraitMethodKind::Default {
            body: Expr::IntLit { value: 4, .. },
            ..
        }
    ));
    let holds = live.get("Shape.holds").unwrap().trait_method().unwrap();
    assert_eq!(holds.docstring.as_deref(), Some("new holds"));
    assert_eq!(
        holds.param_names,
        vec![Symbol::from("shape"), Symbol::from("thing")]
    );
    assert_eq!(holds.scheme.type_vars, vec![31, 30]);
    assert_eq!(holds.receiver(), 30);
    for method in ["holds", "sides"] {
        assert_eq!(
            live.name_candidates(&Symbol::from(method)).len(),
            1,
            "{method}"
        );
    }
    live.validate_lifecycle().unwrap();
}

#[test]
fn an_identical_staged_trait_publishes() {
    let mut live = live_shape_trait();
    let before = refusal_snapshot(&live);
    live.publish_staged(live_shape_trait(), &[]).unwrap();
    assert_eq!(refusal_snapshot(&live), before);
    live.validate_lifecycle().unwrap();
}

/// The live trait's `holds` method replaced by `record`, staged alone.
fn staged_holds(record: TraitMethodRecord, visibility: Visibility) -> SymbolTable {
    let mut staged = SymbolTable::new(ModuleFullPath::from("traits"));
    staged
        .install_trait_method(Symbol::from("holds"), record, visibility)
        .unwrap();
    staged
}

fn shape_method_of(scheme: Scheme, receiver: TypeId) -> TraitMethodRecord {
    TraitMethodRecord::new(
        scheme,
        receiver,
        vec![Symbol::from("s"), Symbol::from("other")],
        Some("old holds".into()),
        fq_trait("traits", "Shape"),
    )
    .unwrap()
}

// spec: repl/spec.md §18.6 — a published method's language type does not
//   change in place
#[test]
fn a_staged_method_of_another_language_type_is_refused_and_changes_nothing() {
    let shape = fq_trait("traits", "Shape");
    let base = || shape_method([0, 1], 0, 1, ["s", "other"], Some("old holds")).scheme;
    let mut changed_parameter = base();
    changed_parameter.ty = Type::Fn(vec![Type::Var(0), Type::Int], Box::new(Type::Int));
    let mut changed_result = base();
    changed_result.ty = Type::Fn(vec![Type::Var(0), Type::Var(1)], Box::new(Type::Bool));
    // Both variables bounded by the trait, so either may be the receiver.
    let mut both_bounded = base();
    both_bounded
        .constraints
        .insert(1, vec![bound(&shape, None)]);
    let mut added_bound = base();
    added_bound
        .constraints
        .insert(1, vec![bound(&fq_trait("traits", "Other"), None)]);
    let mut added_binding = base();
    added_binding
        .constraints
        .insert(0, vec![bound(&shape, Some(Type::Var(1)))]);

    let cases: Vec<(&str, TraitMethodRecord, Visibility)> = vec![
        (
            "a changed parameter type",
            shape_method_of(changed_parameter, 0),
            Visibility::Public,
        ),
        (
            "a changed result type",
            shape_method_of(changed_result, 0),
            Visibility::Public,
        ),
        (
            "a changed bound",
            shape_method_of(added_bound, 0),
            Visibility::Public,
        ),
        (
            "a changed binding",
            shape_method_of(added_binding, 0),
            Visibility::Public,
        ),
        (
            "a changed visibility",
            shape_method_of(base(), 0),
            Visibility::Private,
        ),
    ];
    for (case, record, visibility) in cases {
        let mut live = live_shape_trait();
        let before = refusal_snapshot(&live);
        assert!(
            matches!(
                live.publish_staged(staged_holds(record, visibility), &[]),
                Err(LifecycleError::WrongState { .. })
            ),
            "{case}"
        );
        assert_eq!(refusal_snapshot(&live), before, "{case}");
    }

    // A receiver moved to another variable: the live method bounds both, so
    // the two records differ in nothing but which variable is `self`.
    let mut live = SymbolTable::new(ModuleFullPath::from("traits"));
    live.install_trait_method(
        Symbol::from("holds"),
        shape_method_of(both_bounded.clone(), 0),
        Visibility::Public,
    )
    .unwrap();
    let before = refusal_snapshot(&live);
    assert!(matches!(
        live.publish_staged(
            staged_holds(shape_method_of(both_bounded.clone(), 1), Visibility::Public),
            &[]
        ),
        Err(LifecycleError::WrongState { .. })
    ));
    assert_eq!(refusal_snapshot(&live), before);
    // Control: the same receiver under other variable numbers is admitted.
    let mut renumbered = both_bounded;
    renumbered.type_vars = vec![9, 8];
    renumbered.ty = Type::Fn(vec![Type::Var(8), Type::Var(9)], Box::new(Type::Int));
    renumbered.constraints = HashMap::from([
        (8, vec![bound(&shape, None)]),
        (9, vec![bound(&shape, None)]),
    ]);
    live.publish_staged(
        staged_holds(shape_method_of(renumbered, 8), Visibility::Public),
        &[],
    )
    .unwrap();
}

#[test]
fn a_staged_trait_record_of_another_shape_is_refused_and_changes_nothing() {
    let holds = || {
        (
            required_sig("holds", Some("old holds"), &["s", "other"]),
            shape_method([0, 1], 0, 1, ["s", "other"], Some("old holds")),
            Visibility::Public,
        )
    };
    let sides = |name: &str| {
        (
            default_sig(name, Some("old sides"), 3),
            shape_method([0, 1], 0, 1, ["self", "unused"], Some("old sides")),
            Visibility::Public,
        )
    };
    let cases: Vec<(&str, SymbolTable)> = vec![
        (
            "a changed visibility on the trait",
            shape_trait_table(
                Visibility::Private,
                Some("old trait"),
                vec![holds(), sides("sides")],
            ),
        ),
        (
            "a method added",
            shape_trait_table(
                Visibility::Public,
                Some("old trait"),
                vec![holds(), sides("sides"), sides("corners")],
            ),
        ),
        (
            "a method removed",
            shape_trait_table(Visibility::Public, Some("old trait"), vec![holds()]),
        ),
        (
            "a method renamed",
            shape_trait_table(
                Visibility::Public,
                Some("old trait"),
                vec![holds(), sides("edges")],
            ),
        ),
    ];
    for (case, staged) in cases {
        let mut live = live_shape_trait();
        let before = refusal_snapshot(&live);
        assert!(
            matches!(
                live.publish_staged(staged, &[]),
                Err(LifecycleError::WrongState { .. })
            ),
            "{case}"
        );
        assert_eq!(refusal_snapshot(&live), before, "{case}");
    }

    // A trait record over a callable.
    let mut live = SymbolTable::new(ModuleFullPath::from("traits"));
    declare(&mut live, "Shape", concrete_scheme(), CallableOrigin::Plain);
    live.settle_concrete(&Symbol::from("Shape"), body(), Some(ast()), Vec::new())
        .unwrap();
    let before = refusal_snapshot(&live);
    assert!(
        live.publish_staged(shape_trait_table(Visibility::Public, None, Vec::new()), &[])
            .is_err()
    );
    assert_eq!(refusal_snapshot(&live), before);
}

// Row RT-1: a bounded variable reached only through another's binding, or
// through nothing, is compared under the same renaming.

/// `(Fn [receiver] Int)` with `receiver: (Lookup element)`, `element: Eq` and
/// `spare: Show`. The type reaches only the receiver; the receiver's binding
/// reaches `element`; nothing reaches `spare`.
fn binding_reached_method(
    receiver: TypeId,
    element: TypeId,
    spare: TypeId,
    element_bound: &str,
) -> TraitMethodRecord {
    let lookup = fq_trait("traits", "Lookup");
    TraitMethodRecord::new(
        Scheme {
            type_vars: vec![element, receiver, spare],
            constraints: HashMap::from([
                (receiver, vec![bound(&lookup, Some(Type::Var(element)))]),
                (
                    element,
                    vec![bound(&fq_trait("traits", element_bound), None)],
                ),
                (spare, vec![bound(&fq_trait("traits", "Show"), None)]),
            ]),
            ty: Type::Fn(vec![Type::Var(receiver)], Box::new(Type::Int)),
        },
        receiver,
        vec![Symbol::from("table")],
        None,
        lookup,
    )
    .unwrap()
}

fn lookup_table(record: TraitMethodRecord) -> SymbolTable {
    let mut table = SymbolTable::new(ModuleFullPath::from("traits"));
    table
        .install_trait_method(Symbol::from("find"), record, Visibility::Public)
        .unwrap();
    table
}

#[test]
fn a_variable_reached_only_through_a_binding_is_compared_under_the_renaming() {
    // The receiver is numbered above the variable its binding reaches, so a
    // comparison in key order meets the unreached variable first.
    let live = || lookup_table(binding_reached_method(1, 0, 2, "Eq"));

    // Control: the identical record.
    let mut table = live();
    table
        .publish_staged(live(), &[])
        .expect("an identical record publishes");

    // Control: the same type under other numbers, in both key orders.
    for (receiver, element, spare) in [(20, 30, 10), (30, 20, 40), (5, 9, 7)] {
        let mut table = live();
        table
            .publish_staged(
                lookup_table(binding_reached_method(receiver, element, spare, "Eq")),
                &[],
            )
            .unwrap_or_else(|error| {
                panic!("renumbered ({receiver}, {element}, {spare}): {error:?}")
            });
        let published = table.get("Lookup.find").unwrap().trait_method().unwrap();
        assert_eq!(published.receiver(), receiver);
    }

    // A changed bound on the variable the binding reaches is another type.
    let mut table = live();
    let before = refusal_snapshot(&table);
    assert!(matches!(
        table.publish_staged(lookup_table(binding_reached_method(1, 0, 2, "Ord")), &[]),
        Err(LifecycleError::WrongState { .. })
    ));
    assert_eq!(refusal_snapshot(&table), before);
}

fn two_signature_family(docstring: Option<&str>) -> SymbolTable<(), ()> {
    let mut table = SymbolTable::new(ModuleFullPath::from("m"));
    table
        .install_overloaded(
            Symbol::from("f"),
            docstring.map(str::to_owned),
            7,
            vec![
                CallableArmDraft::concrete_body(
                    concrete_scheme(),
                    Vec::new(),
                    ast(),
                    view(),
                    Vec::new(),
                ),
                CallableArmDraft::concrete_body(
                    concrete_scheme(),
                    Vec::new(),
                    ast(),
                    {
                        let mut second = view();
                        second.name = Symbol::from("f$second");
                        second
                    },
                    Vec::new(),
                ),
            ],
            Visibility::Public,
        )
        .unwrap();
    table
}

/// Row DS-1: the docstring of a function written with several signatures is
/// the declaration's, and replacing it changes nothing else.
#[test]
fn function_docstring_replaces_an_overloaded_declarations() {
    for prior in [Some("old"), None] {
        let mut table = two_signature_family(prior);
        let name = Symbol::from("f");
        let mut expected = table.get("f").unwrap().clone();
        let Decl::Overloaded(declaration) = &mut expected.declaration else {
            panic!("the fixture installs one overloaded declaration")
        };
        declaration.docstring = Some("new".to_owned());
        let revision = table.symbol_revision(&name);
        let candidates = table.name_candidates(&name);
        let tombstones = table.retired_slots().to_vec();

        table
            .set_function_docstring(&name, "new".to_owned())
            .unwrap();

        assert_eq!(
            format!("{:?}", table.get("f").unwrap()),
            format!("{expected:?}"),
            "prior docstring {prior:?}: only the declaration's docstring changes"
        );
        assert_eq!(table.symbol_revision(&name), revision.wrapping_add(1));
        assert_eq!(table.name_candidates(&name), candidates);
        assert_eq!(table.retired_slots(), tombstones);
        assert_eq!(table.all_symbols().count(), 1);
    }
}

/// Row DS-1: a trait method is no written function, and is refused with
/// nothing changed.
#[test]
fn function_docstring_refuses_a_trait_method() {
    let mut table = SymbolTable::<(), ()>::new(ModuleFullPath::from("traits"));
    let name = crate::member_key("Display", "display");
    table
        .install_trait_method(
            Symbol::from("display"),
            method_record(
                Type::Int,
                vec![Symbol::from("self")],
                Some("original".into()),
                trait_name(),
            ),
            Visibility::Public,
        )
        .unwrap();
    let binding = format!("{:?}", table.get(name.as_ref()).unwrap());
    let revision = table.symbol_revision(&name);

    assert_eq!(
        table.set_function_docstring(&name, "new".into()),
        Err(LifecycleError::NotCallable {
            symbol: name.clone(),
        })
    );
    assert_eq!(format!("{:?}", table.get(name.as_ref()).unwrap()), binding);
    assert_eq!(table.symbol_revision(&name), revision);
}

/// Row IN-1: an instance is private whatever its template is, so no wildcard
/// carries it.
#[test]
fn an_instance_of_a_public_template_is_private() {
    let mut table = SymbolTable::new(ModuleFullPath::from("consumer"));
    table
        .install_template(
            Symbol::from("generic"),
            template_scheme(),
            Vec::new(),
            None,
            0,
            CallableOrigin::Plain,
            TemplateBody::Ast(ast()),
            TemplateKind::Parametric,
            Vec::new(),
            Visibility::Public,
        )
        .unwrap();
    let link = InstanceLink::from_type_args(
        CallableTarget::Binding(FQSymbol {
            module: ModuleFullPath::from("consumer"),
            symbol: Symbol::from("generic"),
        }),
        vec![ConcreteType::Int],
    );
    let (key, _) = table
        .install_instance(
            link,
            scheme(Type::Fn(vec![Type::Int], Box::new(Type::Int))),
            Vec::new(),
            None,
            1,
            CallableOrigin::Plain,
            body(),
            Some(ast()),
            Vec::new(),
        )
        .unwrap();

    assert!(!table.get(key.as_ref()).unwrap().is_public());
    let public = table
        .public_symbols()
        .map(|(name, _)| name.clone())
        .collect::<Vec<_>>();
    assert_eq!(public, vec![Symbol::from("generic")]);
}

// spec: design/arch/interfaces.md row WI-1 — a record written before each
// method carried its source must not be read as "none inherited".
#[test]
fn written_impl_record_of_the_old_method_shape_does_not_decode() {
    let record = labelled_written_impl("writer", "display", "fmt/Display.t/Thing");
    let mut json = serde_json::to_value(&record).unwrap();
    json.as_object_mut()
        .unwrap()
        .insert("methods".into(), serde_json::json!(["display"]));
    assert!(serde_json::from_value::<WrittenTraitImpl>(json).is_err());
}

// spec: repl/spec/18-redefinition.md §18.6; design/arch/interfaces.md row WI-1
// — a restored record still says which methods it inherits.
#[test]
fn written_impl_record_keeps_each_methods_source_through_serialisation() {
    let mut record = labelled_written_impl("writer", "display", "Display.Thing");
    record.methods.push(inherited_method("describe"));
    let decoded: WrittenTraitImpl =
        serde_json::from_value(serde_json::to_value(&record).unwrap()).unwrap();
    assert_eq!(decoded, record);
    assert_eq!(
        decoded.methods,
        vec![written_method("display"), inherited_method("describe")]
    );
}

// spec: design/arch/interfaces.md row WI-1 — a method's source is part of
// the record and no part of its discovery shell.
#[test]
fn a_methods_source_distinguishes_records_and_not_their_shells() {
    let written = labelled_written_impl("writer", "display", "Display.Thing");
    let mut inherited = written.clone();
    inherited.methods[0].source = ImplMethodSource::Inherited;
    assert_ne!(written, inherited);

    let mut first = SymbolTable::<(), ()>::new(ModuleFullPath::from("traits"));
    let mut second = SymbolTable::<(), ()>::new(ModuleFullPath::from("traits"));
    assert_eq!(
        enrol_written_trait_impl(&mut first, &written).unwrap(),
        EnrolOutcome::Enrolled
    );
    assert_eq!(
        enrol_written_trait_impl(&mut second, &inherited).unwrap(),
        EnrolOutcome::Enrolled
    );
    let key = crate::trait_impl_key(&written.impl_type, &written.trait_name);
    assert_eq!(
        format!("{:?}", first.get(key.as_ref()).unwrap()),
        format!("{:?}", second.get(key.as_ref()).unwrap())
    );
    // The shell one record enrolled is the shell the other expects.
    assert_eq!(
        enrol_written_trait_impl(&mut first, &inherited).unwrap(),
        EnrolOutcome::AlreadyEnrolled
    );
}
