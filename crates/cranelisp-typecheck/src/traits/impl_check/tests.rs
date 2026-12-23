//! Per-submodule test module for `impl_check.rs` — impl recording +
//! method-body type-checking + default-method synthesis. Relocated verbatim
//! from the pooled `traits/tests.rs` (S102 FIXME 0497 de-pool), now a sibling
//! of the code it exercises, per METHOD §2.2 / Principle 23.

use cranelisp_types::ReferenceScope;
use cranelisp_types::{
    Binding, Defn, DefnVariant, Expr, Life, ModuleFullPath, Span, Symbol, TraitDecl, TraitImpl,
    TraitName, Type, TypeExpr, TypeName, Visibility,
};

use crate::traits::test_helpers::*;

/// Build a conventional `(deftrait <name> (<method> [lhs rhs] self))` decl —
/// bare head, empty `type_params`, both params + return `self` (S112 settled
/// kind-`*` model).
fn unary_trait_decl(name: &str, method: &str) -> TraitDecl {
    parse_trait_decl(&format!("(deftrait {name} ({method} [lhs rhs] self))"))
}

/// Build `(impl <trait> Int (defn <method> [lhs rhs] (add-i64 lhs rhs)))`.
fn int_op_impl(trait_name: &str, method: &str) -> TraitImpl {
    TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from(trait_name),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            Some(ModuleFullPath::from("primitives")),
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from(method),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("lhs"), None), (Symbol::from("rhs"), None)],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-i64"), Span::SYNTHETIC)),
                    args: vec![
                        Expr::var(Symbol::from("lhs"), Span::SYNTHETIC),
                        Expr::var(Symbol::from("rhs"), Span::SYNTHETIC),
                    ],
                    span: Span::SYNTHETIC,
                    resolved_call: None,
                    inferred_type: None,
                },
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    }
}

// spec: 07-traits §7.3 / §8.5 — an impl head is a reference, so a qualified
// spelling resolves to the declaration's canonical identity. The qualifier
// participates in lookup but never enters the method-symbol grammar.
#[test]
fn qualified_conventional_impl_uses_canonical_trait_identity_and_mangle() {
    let mut tc = tf_prims();
    let fmt = ModuleFullPath::from("fmt");
    let user = ModuleFullPath::from("user");

    tc.set_current_module(fmt.clone());
    tc.register_trait_decl_self(&disp_decl("Display")).unwrap();
    tc.set_current_module(user.clone());
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));

    let mut impl_ = disp_impl(
        "Display",
        TypeExpr::Named(cranelisp_types::TypeRef::new(
            Some(ModuleFullPath::from("primitives")),
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
    );
    impl_.trait_name = cranelisp_types::TraitRef::new(
        Some(fmt.clone()),
        TraitName::from("Display"),
        ReferenceScope::Enclosing,
    );

    tc.register_trait_impl_self(&impl_)
        .expect("qualified trait reference must resolve to fmt/Display");

    let writer = tc.modules.get(&user).unwrap();
    assert!(
        writer.get("Display.shw$primitives/Int$fmt").is_some(),
        "method uses the canonical bare trait component"
    );
    assert!(
        writer.get("fmt/Display.shw$primitives/Int$fmt").is_none(),
        "written qualifier must never become a mangle input"
    );
    drop(writer);

    let home = tc.modules.get(&fmt).unwrap();
    let home_keys: Vec<String> = home
        .all_symbols()
        .map(|(name, _)| name.to_string())
        .collect();
    assert!(
        home.get("impl$primitives/Int$fmt/Display").is_some(),
        "impl shell is keyed and placed by canonical FQ trait identity; keys={home_keys:?}"
    );
}

// spec: 07-traits §7.1.5 / §8.5 — synthesized defaults use the same
// canonical trait identity as explicit methods.
#[test]
fn qualified_impl_synthesized_default_uses_canonical_mangle() {
    let mut tc = tf_prims();
    let fmt = ModuleFullPath::from("fmt");
    let user = ModuleFullPath::from("user");

    tc.set_current_module(fmt.clone());
    tc.register_trait_decl_self(&parse_trait_decl(
        "(deftrait DisplayDefault (shw [self] 7))",
    ))
    .unwrap();
    tc.set_current_module(user.clone());
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));

    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            Some(fmt),
            TraitName::from("DisplayDefault"),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![],
        span: Span::SYNTHETIC,
    };
    let settled = tc.register_trait_impl_self(&impl_).unwrap();

    assert_eq!(settled.len(), 1);
    assert_eq!(
        settled[0].name.as_ref(),
        "DisplayDefault.shw$primitives/Int$fmt"
    );
    let writer = tc.modules.get(&user).unwrap();
    assert!(
        writer
            .get("DisplayDefault.shw$primitives/Int$fmt")
            .is_some()
    );
    assert!(
        writer
            .get("fmt/DisplayDefault.shw$primitives/Int$fmt")
            .is_none()
    );
}

// spec: 07-traits §7.3 — a failed qualified re-impl restores the complete
// canonical method grain and never leaves source-qualified residue.
#[test]
fn qualified_failed_reimpl_restores_canonical_entries_without_residue() {
    let mut tc = tf_prims();
    let fmt = ModuleFullPath::from("fmt");
    let user = ModuleFullPath::from("user");

    tc.set_current_module(fmt.clone());
    tc.register_trait_decl_self(&parse_trait_decl(
        "(deftrait PairOps (first [a b] self) (second [a b] self))",
    ))
    .unwrap();
    tc.set_current_module(user.clone());
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));

    let mut initial = int_op_impl("PairOps", "first");
    initial.trait_name = cranelisp_types::TraitRef::new(
        Some(fmt.clone()),
        TraitName::from("PairOps"),
        ReferenceScope::Enclosing,
    );
    let mut second = initial.methods[0].clone();
    second.name = Symbol::from("second");
    initial.methods.push(second);
    tc.register_trait_impl_self(&initial).unwrap();

    let mut replacement = initial.clone();
    replacement.methods[0].variants[0].body = Expr::IntLit {
        value: 99,
        span: Span::SYNTHETIC,
        inferred_type: None,
    };
    replacement.methods[1].variants[0].params.pop();
    tc.register_trait_impl_self(&replacement).unwrap_err();

    let writer = tc.modules.get(&user).unwrap();
    let Some(first) = writer
        .get("PairOps.first$primitives/Int$fmt")
        .and_then(Binding::callable)
        .and_then(|c| match &c.arm.life {
            Life::Concrete { ast: Some(ast), .. } => Some(ast),
            _ => None,
        })
    else {
        panic!("prior canonical method must remain enrolled");
    };
    assert!(
        matches!(first.body, Expr::Apply { .. }),
        "failed replacement must restore the prior body"
    );
    assert!(writer.get("PairOps.second$primitives/Int$fmt").is_some());
    assert!(writer.get("fmt/PairOps.first$primitives/Int$fmt").is_none());
    assert!(
        writer
            .get("fmt/PairOps.second$primitives/Int$fmt")
            .is_none()
    );
}

// spec: 07-traits §7.3 / §8.5 — a failed qualified lookup never retries the
// same bare spelling in the writer's scope.
#[test]
fn invalid_qualified_impl_trait_does_not_fall_back_to_same_bare_trait() {
    let mut tc = tf_prims();
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    tc.register_trait_decl_self(&disp_decl("Display")).unwrap();
    let mut impl_ = disp_impl(
        "Display",
        TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
    );
    impl_.trait_name = cranelisp_types::TraitRef::new(
        Some(ModuleFullPath::from("nosuch")),
        TraitName::from("Display"),
        ReferenceScope::Enclosing,
    );

    let err = tc.register_trait_impl_self(&impl_).unwrap_err();
    assert!(err.message().contains("nosuch/Display"), "{err:?}");
    assert!(!tc.has_impl(&TraitName::from("Display"), &TypeName::from("Int")));
    assert!(
        tc.symbol_table()
            .get("Display.shw$primitives/Int$fmt")
            .is_none()
    );
}

// spec: 08-modules §8.6.5 — an impl head whose spelling names two visible
// traits reports the resolver's ambiguity with both canonical candidates; a
// head naming no trait still reads `unknown trait`.
#[test]
fn ambiguous_impl_head_names_both_candidates_and_missing_head_is_unknown() {
    let mut tc = tf_prims();
    let tma = ModuleFullPath::from("tma");
    let tmb = ModuleFullPath::from("tmb");
    for module in [&tma, &tmb] {
        tc.set_current_module(module.clone());
        tc.register_trait_decl_self(&disp_decl("T")).unwrap();
    }
    tc.set_current_module(ModuleFullPath::from("user"));
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    seed_glob_import(&mut tc, &tma);
    seed_glob_import(&mut tc, &tmb);
    let int = || {
        TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        ))
    };

    let err = tc
        .register_trait_impl_self(&disp_impl("T", int()))
        .unwrap_err();
    let msg = err.message();
    assert!(
        msg.contains("ambiguous") && msg.contains("tma/T") && msg.contains("tmb/T"),
        "{msg}"
    );
    assert!(!msg.contains("unknown trait"), "{msg}");
    assert!(!tc.has_impl(&TraitName::from("T"), &TypeName::from("Int")));

    let missing = tc
        .register_trait_impl_self(&disp_impl("Absent", int()))
        .unwrap_err();
    assert!(
        missing.message().contains("unknown trait: Absent"),
        "{missing:?}"
    );
}

// spec: 07-traits §7.3 — impl methods must match the declaration's arity.
#[test]
fn impl_method_too_few_parameters_rejected_before_enrollment() {
    let mut tc = tf_prims();
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    tc.register_trait_decl_self(&unary_trait_decl("ArityLow", "op"))
        .unwrap();
    let mut impl_ = int_op_impl("ArityLow", "op");
    impl_.methods[0].variants[0].params.pop();

    let err = tc.register_trait_impl_self(&impl_).unwrap_err();
    assert!(err.message().contains("has 1 parameter"), "{err:?}");
    assert!(!tc.has_impl(&TraitName::from("ArityLow"), &TypeName::from("Int")));
}

// spec: 07-traits §7.3 — extra binders are never silently dropped.
#[test]
fn impl_method_too_many_parameters_rejected_before_enrollment() {
    let mut tc = tf_prims();
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    tc.register_trait_decl_self(&unary_trait_decl("ArityHigh", "op"))
        .unwrap();
    let mut impl_ = int_op_impl("ArityHigh", "op");
    impl_.methods[0].variants[0]
        .params
        .push((Symbol::from("extra"), None));

    let err = tc.register_trait_impl_self(&impl_).unwrap_err();
    assert!(err.message().contains("has 3 parameters"), "{err:?}");
    assert!(!tc.has_impl(&TraitName::from("ArityHigh"), &TypeName::from("Int")));
}

// spec: 07-traits §7.3 — a bad later sibling publishes neither the impl nor
// an earlier method definition; re-impl uses the same replacement transaction.
#[test]
fn multi_method_failure_rolls_back_earlier_method_write() {
    let mut tc = tf_prims();
    let decl = parse_trait_decl("(deftrait AtomicPair (first [a b] self) (second [a b] self))");
    tc.register_trait_decl_self(&decl).unwrap();

    let mut impl_ = int_op_impl("AtomicPair", "first");
    let mut second = impl_.methods[0].clone();
    second.name = Symbol::from("second");
    second.variants[0].params.pop();
    impl_.methods.push(second);

    tc.register_trait_impl_self(&impl_).unwrap_err();
    assert!(!tc.has_impl(&TraitName::from("AtomicPair"), &TypeName::from("Int")));
    assert!(
        tc.symbol_table()
            .get("AtomicPair.first$primitives/Int$user")
            .is_none(),
        "the earlier sibling method must be rolled back"
    );
}

// spec: 07-traits §7.3 — failed re-impl preserves the prior settled methods.
#[test]
fn failed_reimpl_restores_prior_method_definition() {
    let mut tc = tf_prims();
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    let decl = parse_trait_decl("(deftrait AtomicReplace (first [a b] self) (second [a b] self))");
    tc.register_trait_decl_self(&decl).unwrap();

    let mut initial = int_op_impl("AtomicReplace", "first");
    let mut initial_second = initial.methods[0].clone();
    initial_second.name = Symbol::from("second");
    initial.methods.push(initial_second);
    tc.register_trait_impl_self(&initial).unwrap();

    let mut replacement = initial.clone();
    replacement.methods[0].variants[0].body = Expr::IntLit {
        value: 99,
        span: Span::SYNTHETIC,
        inferred_type: None,
    };
    replacement.methods[1].variants[0].params.pop();
    tc.register_trait_impl_self(&replacement).unwrap_err();

    let table = tc.symbol_table();
    let entry = table
        .get("AtomicReplace.first$primitives/Int$user")
        .expect("the prior method remains enrolled");
    let defn = entry
        .callable()
        .and_then(|c| match &c.arm.life {
            Life::Concrete { ast: Some(ast), .. } => Some(ast),
            _ => None,
        })
        .expect("expected prior checked method definition");
    assert!(
        matches!(defn.body, Expr::Apply { .. }),
        "failed replacement must restore the prior body"
    );
}

// spec: 07-traits §7.1.5 — an omitted unannotated default infers per impl.
#[test]
fn omitted_inferred_default_is_checked_for_concrete_self() {
    let mut tc = tf_prims();
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    tc.register_trait_decl_self(&parse_trait_decl(
        "(deftrait IdentityDefault (identity [x] x))",
    ))
    .unwrap();
    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from("IdentityDefault"),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            Some(ModuleFullPath::from("primitives")),
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![],
        span: Span::SYNTHETIC,
    };

    tc.register_trait_impl_self(&impl_).unwrap();
    assert!(tc.has_impl(&TraitName::from("IdentityDefault"), &TypeName::from("Int")));
}

// spec: 07-traits §7.1.5 — an omitted default may dispatch through a required
// sibling while the impl is being enrolled; conformance checking must see the
// candidate impl without publishing it if a later check fails.
#[test]
fn omitted_default_can_dispatch_through_candidate_impl_sibling() {
    let mut tc = tf_prims();
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    tc.register_trait_decl_self(&parse_trait_decl(
        "(deftrait Sized (size [x] Int) (bump [x] (add-i64 (size x) 1)))",
    ))
    .unwrap();

    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from("Sized"),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            Some(ModuleFullPath::from("primitives")),
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("size"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("x"), None)],
                body: Expr::var(Symbol::from("x"), Span::SYNTHETIC),
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    };

    tc.register_trait_impl_self(&impl_)
        .expect("the candidate impl must be visible while checking its default sibling call");
    assert!(tc.has_impl(&TraitName::from("Sized"), &TypeName::from("Int")));
    let table = tc.symbol_table();
    let Some(callable) = table
        .get("Sized.bump$primitives/Int$user")
        .and_then(Binding::callable)
    else {
        panic!("the checked default method must be written under its concrete mangle");
    };
    let scheme = &callable.arm.scheme;
    assert_eq!(
        scheme.ty,
        Type::Fn(vec![Type::Int], Box::new(Type::Int)),
        "the inferred default result must be substitution-resolved before publication"
    );
    drop(table);

    let mut call = Expr::Apply {
        callee: Box::new(Expr::var(Symbol::from("bump"), Span::SYNTHETIC)),
        args: vec![Expr::IntLit {
            value: 6,
            span: Span::SYNTHETIC,
            inferred_type: None,
        }],
        span: Span::SYNTHETIC,
        resolved_call: None,
        inferred_type: None,
    };
    assert_eq!(
        tc.infer_expr_for_test(&mut call).unwrap(),
        Type::Int,
        "dispatch must use the selected concrete method's inferred result"
    );
}

// spec: 07-traits §7.1.5 — an omitted default specializes `self` to a user
// ADT, not to the type of its body result.
#[test]
fn omitted_default_for_user_adt_keeps_receiver_type() {
    let mut tc = tf_prims();
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    tc.register_type_def_self(
        &TypeName::from("Box"),
        &None,
        &[],
        &[cranelisp_types::ConstructorDef {
            name: Symbol::from("Bx"),
            docstring: None,
            fields: vec![cranelisp_types::FieldDef {
                name: Symbol::from("v"),
                type_expr: TypeExpr::Named(cranelisp_types::TypeRef::new(
                    None,
                    TypeName::from("Int"),
                    ReferenceScope::Enclosing,
                )),
                span: Span::SYNTHETIC,
            }],
            span: Span::SYNTHETIC,
        }],
        Visibility::Public,
        Span::SYNTHETIC,
    )
    .unwrap();
    tc.register_trait_decl_self(&parse_trait_decl(
        "(deftrait Sizeable (size [x] Int) (weight [x] 100))",
    ))
    .unwrap();

    tc.register_trait_impl_self(&parse_trait_impl("(impl Sizeable Box (defn size [x] 1))"))
        .unwrap();

    let table = tc.symbol_table();
    let dispatch_scheme = &table
        .get("Sizeable.weight")
        .and_then(Binding::trait_method)
        .expect("the trait method must be registered")
        .scheme;
    assert!(
        cranelisp_types::free_vars(&dispatch_scheme.ty)
            .iter()
            .all(|var| dispatch_scheme.type_vars.contains(var)),
        "every variable in the dispatch scheme must be fresh at each use: {dispatch_scheme:?}"
    );
    let scheme = &table
        .get("Sizeable.weight$user/Box$user")
        .and_then(Binding::callable)
        .expect("the omitted default must be settled")
        .arm
        .scheme;
    assert_eq!(
        scheme.ty,
        Type::Fn(
            vec![Type::ADT(
                cranelisp_types::FQTypeName::new(
                    ModuleFullPath::from("user"),
                    TypeName::from("Box"),
                ),
                vec![],
            )],
            Box::new(Type::Int),
        )
    );
}

// spec: 07-traits §7.1.5 — a body annotation constrains the inferred result.
#[test]
fn annotated_default_result_mismatch_rejects_without_enrollment() {
    let mut tc = tf_prims();
    crate::program::test_support::seed_glob_import(
        &mut tc,
        &cranelisp_types::ModuleFullPath::from("primitives"),
    );
    tc.register_trait_decl_self(&parse_trait_decl(
        "(deftrait ConstrainedDefault (flag [x] :Bool 1))",
    ))
    .unwrap();
    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from("ConstrainedDefault"),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            Some(ModuleFullPath::from("primitives")),
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![],
        span: Span::SYNTHETIC,
    };

    tc.register_trait_impl_self(&impl_).unwrap_err();
    assert!(!tc.has_impl(
        &TraitName::from("ConstrainedDefault"),
        &TypeName::from("Int")
    ));
}

// spec: 05-definitions §5.4 — impl conformance diagnostics identify the
// declaration as expected and the method body as supplied.
#[test]
fn impl_return_mismatch_reports_trait_method_and_declared_direction() {
    let mut tc = tf_prims();
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    tc.register_trait_decl_self(&parse_trait_decl("(deftrait D2 (dsc [self] String))"))
        .unwrap();
    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from("D2"),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            Some(ModuleFullPath::from("primitives")),
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("dsc"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("self"), None)],
                body: Expr::IntLit {
                    value: 42,
                    span: Span::SYNTHETIC,
                    inferred_type: None,
                },
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    };

    let err = tc.register_trait_impl_self(&impl_).unwrap_err();
    let message = err.message();
    assert!(
        message.contains("impl of trait `D2` for `primitives/Int`"),
        "{err:?}"
    );
    assert!(message.contains("method `dsc` does not conform"), "{err:?}");
    assert!(
        message.contains("expected primitives/String, got primitives/Int"),
        "{err:?}"
    );
}

// spec: 07-traits §7.3 + 08-modules §8.6.2 — an `(impl <trait> <type> …)` form
// resolves its bare `trait_name` in module scope WITH the implicit-prelude
// fallback hop: a PRELUDE-GLOBBED trait (reachable only via the implicit
// prelude glob, no `Import` edge) must be resolvable, exactly as a bare-name
// lookup already reaches prelude-provided names (S78 §2). This is the seam pin
// for E9 (S108) — the CHECK-path face of the E3/E8/0558 prelude-fallback-hop
// class; the e2e guard is
// `tests/repl_introspection.rs::impl_of_prelude_globbed_trait_resolves_trait_name`.
//
// It pins three facets in one fixture: (1) the prelude-globbed trait resolves +
// its impl registers via the hop; (2) the shared candidate resolver presents
// the same prelude terminal through the lookup projection; (3) a locally-defined
// trait impl and a genuinely-unknown trait behave exactly as before.
//
// defect: class=prelude-scope-miss locus=crates/cranelisp-typecheck/src/traits/impl_check.rs::register_trait_impl found=S108 owner=/dev
#[test]
fn impl_of_prelude_globbed_trait_resolves_via_outer_scope_hop() {
    let mut tc = tf_prims();

    let prelude = ModuleFullPath::from("prelude");
    let user = ModuleFullPath::from("user");

    // 1. Prelude declares trait `Display` (method `show`). The prelude exports
    //    primitives, as `(export [primitives [*]])` would, so the impl body
    //    (`add-i64`) and the bare type name `Int` resolve there and, from
    //    `user`, through the prelude fallback. An import would not reach
    //    `user`: it is local to the prelude (spec §8.7.3).
    tc.set_current_module(prelude.clone());
    let exported: Vec<_> = tc
        .modules
        .get(&ModuleFullPath::from("primitives"))
        .expect("primitives exists")
        .public_name_candidates()
        .map(|(name, candidate)| (name.clone(), candidate.source))
        .collect();
    for (name, source) in exported {
        tc.symbol_table_mut()
            .expose_candidate(name, source, Visibility::Public)
            .expect("export installs");
    }
    tc.register_trait_decl_self(&unary_trait_decl("Display", "show"))
        .unwrap();

    // 2. Switch to `user`. It does NOT import `Display`; the only path to the
    //    trait is the implicit-prelude fallback. With the bit OFF, prove the
    //    pre-fallback state: the impl-form lookup misses (the E9 bug).
    tc.set_current_module(user.clone());
    assert!(
        tc.resolve_trait_decl(&TraitName::from("Display")).is_none(),
        "bit OFF: a prelude-globbed trait must be invisible without the fallback"
    );

    // 3. Turn the prelude-fallback bit ON for `user` (what
    //    `inject_prelude_if_needed` does for an ordinary entry module).
    tc.prelude_fallback.insert(user.clone(), true);

    // Facet 1: the impl-form trait-name lookup now hops to the prelude
    // fallback and finds `Display` — and the whole `(impl Display Int …)`
    // registers without `unknown trait`.
    assert!(
        tc.resolve_trait_decl(&TraitName::from("Display")).is_some(),
        "bit ON: the prelude-globbed trait `Display` must resolve via the prelude-fallback hop"
    );
    tc.register_trait_impl_self(&int_op_impl("Display", "show"))
        .expect("`(impl Display Int …)` of a prelude-globbed trait must register via the hop");
    // Proof the impl actually landed (in the trait's home, prelude — Decision 45
    // Pattern B), discoverable through the same fallback dispatch uses.
    assert!(
        tc.has_impl(&TraitName::from("Display"), &TypeName::from("Int")),
        "the registered `impl Display Int` must be discoverable via the prelude fallback"
    );

    // Facet 2: Packet B routes this lookup projection through the shared
    // candidate resolver, whose approved bare-name rule unions the implicit
    // prelude candidates when the bit is on. It must therefore see the same
    // terminal as the impl-form lookup.
    assert!(
        tc.lookup_trait_decl(&TraitName::from("Display")).is_some(),
        "the candidate-backed lookup projection must see the public prelude trait"
    );

    // Facet 3a (unchanged, unknown): a genuinely-unknown trait still misses both
    // scopes and the impl form still raises `unknown trait`.
    let unknown_err = tc
        .register_trait_impl_self(&int_op_impl("Nonexistent", "show"))
        .expect_err("an impl of a genuinely-unknown trait must still be rejected");
    let msg = format!("{unknown_err}");
    assert!(
        msg.contains("unknown trait"),
        "unknown-trait rejection must be intact; got: {msg}"
    );

    // Facet 3b (unchanged, local): a LOCALLY-defined trait impl still resolves
    // through the current module, exactly as before.
    tc.register_trait_decl_self(&unary_trait_decl("LocalTr", "lop"))
        .unwrap();
    tc.register_trait_impl_self(&int_op_impl("LocalTr", "lop"))
        .expect("a locally-defined trait impl must register unchanged");
    assert!(
        tc.has_impl(&TraitName::from("LocalTr"), &TypeName::from("Int")),
        "the locally-defined trait impl must be discoverable"
    );
}

// spec: 07-traits §7.3.1 — register concrete trait implementation
#[test]
fn test_register_trait_impl() {
    let mut tc = tc_with_prims();
    let decl = make_test_trait_decl();
    tc.register_trait_decl_self(&decl).unwrap();

    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from("TestTrait"),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("test-op"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("lhs"), None), (Symbol::from("rhs"), None)],
                body: cranelisp_types::Expr::Apply {
                    callee: Box::new(cranelisp_types::Expr::var(
                        Symbol::from("add-i64"),
                        Span::SYNTHETIC,
                    )),
                    args: vec![
                        cranelisp_types::Expr::var(Symbol::from("lhs"), Span::SYNTHETIC),
                        cranelisp_types::Expr::var(Symbol::from("rhs"), Span::SYNTHETIC),
                    ],
                    span: Span::SYNTHETIC,
                    resolved_call: None,
                    inferred_type: None,
                },
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    };
    tc.register_trait_impl_self(&impl_).unwrap();

    assert!(tc.has_impl(&TraitName::from("TestTrait"), &TypeName::from("Int")));
    assert!(!tc.has_impl(&TraitName::from("TestTrait"), &TypeName::from("Bool")));
}

// spec: 07-traits §7.4.3 — has_impl tracks trait-type pairs via SymbolTable
#[test]
fn test_has_impl_via_symbol_table() {
    let mut tc = tc_with_prims();
    let decl = make_test_trait_decl();
    tc.register_trait_decl_self(&decl).unwrap();

    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from("TestTrait"),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("test-op"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("lhs"), None), (Symbol::from("rhs"), None)],
                body: cranelisp_types::Expr::Apply {
                    callee: Box::new(cranelisp_types::Expr::var(
                        Symbol::from("add-i64"),
                        Span::SYNTHETIC,
                    )),
                    args: vec![
                        cranelisp_types::Expr::var(Symbol::from("lhs"), Span::SYNTHETIC),
                        cranelisp_types::Expr::var(Symbol::from("rhs"), Span::SYNTHETIC),
                    ],
                    span: Span::SYNTHETIC,
                    resolved_call: None,
                    inferred_type: None,
                },
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    };
    tc.register_trait_impl_self(&impl_).unwrap();

    assert!(tc.has_impl(&TraitName::from("TestTrait"), &TypeName::from("Int")));
    assert!(!tc.has_impl(&TraitName::from("TestTrait"), &TypeName::from("Bool")));
}

// spec: 07-traits §7.1.5 — generate_default_methods synthesizes missing impl methods
#[test]
fn test_generate_default_methods_produces_real_bodies() {
    // Register Eq trait inline and create an impl with only "=" provided.
    // The "!=" default should be generated with a real body.
    let mut tc = tf_prims();

    // Register Eq trait inline (as prelude would)
    let eq_decl = parse_trait_decl("(deftrait Eq (= [x y] Bool) (!= [x y] (not (= x y))))");
    tc.register_trait_decl_self(&eq_decl).unwrap();

    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from("Eq"),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("="),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("lhs"), None), (Symbol::from("rhs"), None)],
                body: Expr::BoolLit {
                    value: true,
                    span: Span::SYNTHETIC,
                    inferred_type: None,
                },
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    };

    let decl = tc
        .lookup_trait_decl(&TraitName::from("Eq"))
        .expect("Eq trait should be registered");
    // S102 4th lossy-head cure: the default-method `$Type` suffix is now the FQ
    // home-qualified type head (`primitives/Int`), lock-step with the dispatch
    // mangle, so two same-bare-named types from different modules don't collide.
    let fq_int = cranelisp_types::FQTypeName::new(
        cranelisp_types::ModuleFullPath::from("primitives"),
        TypeName::from("Int"),
    );
    let defaults = tc.generate_default_methods(&decl, &impl_, &fq_int).unwrap();

    assert_eq!(defaults.len(), 1, "should generate 1 default method (!=)");
    let neq = &defaults[0];
    assert_eq!(neq.name.as_ref(), "Eq.!=$primitives/Int$user");
    assert_eq!(neq.params().len(), 2);

    // Body should be (not (= x y)), not IntLit 0
    assert_apply_callee(neq.body(), "not");
}

// ===========================================================================
// S112 §7.3.5 Case-3 kind-check seam — slot-1 echo (shape) and slot-2
// kind interpretation (`design/typecheck/hkt.md` §5.4). One
// deterministic path; the trait's DECLARATION is authoritative on its kind.
// ===========================================================================

use cranelisp_types::TraitRef;

/// `(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))`.
fn functor_decl() -> TraitDecl {
    parse_trait_decl("(deftrait (Functor f) (fmap [:(Fn [a] b) func :(f a) x] (f b)))")
}

/// Register `(deftype (Option a) None (Some [:a val]))` in the fixture's module.
fn register_option(tc: &mut crate::checker::TestFixture) {
    tc.register_type_def_self(
        &TypeName::from("Option"),
        &None,
        &[Symbol::from("a")],
        &[
            cranelisp_types::ConstructorDef {
                name: Symbol::from("None"),
                docstring: None,
                fields: vec![],
                span: Span::SYNTHETIC,
            },
            cranelisp_types::ConstructorDef {
                name: Symbol::from("Some"),
                docstring: None,
                fields: vec![cranelisp_types::FieldDef {
                    name: Symbol::from("val"),
                    type_expr: TypeExpr::TypeVar(Symbol::from("a")),
                    span: Span::SYNTHETIC,
                }],
                span: Span::SYNTHETIC,
            },
        ],
        Visibility::Public,
        Span::SYNTHETIC,
    )
    .unwrap();
}

/// Register `(deftype (Pair a b) MkPair)` — an arity-2 constructor.
fn register_pair(tc: &mut crate::checker::TestFixture) {
    tc.register_type_def_self(
        &TypeName::from("Pair"),
        &None,
        &[Symbol::from("a"), Symbol::from("b")],
        &[cranelisp_types::ConstructorDef {
            name: Symbol::from("MkPair"),
            docstring: None,
            fields: vec![],
            span: Span::SYNTHETIC,
        }],
        Visibility::Public,
        Span::SYNTHETIC,
    )
    .unwrap();
}

/// Build a `Functor` impl: `(impl (<head_con_var>?) <target> (defn fmap [func x] <body>))`.
fn functor_impl(head_con_var: Option<&str>, target: TypeExpr, body: Expr) -> TraitImpl {
    TraitImpl {
        head_con_var: head_con_var.map(Symbol::from),
        trait_name: TraitRef::new(None, TraitName::from("Functor"), ReferenceScope::Enclosing),
        target,
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("fmap"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("func"), None), (Symbol::from("x"), None)],
                body,
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    }
}

/// `(Trait Constructor)` pairing target — slot 2 of a higher-kinded impl.
fn pairing(trait_name: &str, con: &str) -> TypeExpr {
    TypeExpr::Applied(
        cranelisp_types::TypeRef::new(None, TypeName::from(trait_name), ReferenceScope::Enclosing),
        vec![TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from(con),
            ReferenceScope::Enclosing,
        ))],
    )
}

// spec: 07-traits §7.3.4/§7.3.5 Case 2 — POSITIVE. The correctly-echoed head
// `(Functor f)` + a well-kinded pairing `(Functor Option)` registers. The seam
// passes the shape check and the constructor's arity (1) matches `f`.
#[test]
fn hkt_impl_correct_echo_and_pairing_accepts() {
    let mut tc = tf_prims();
    register_option(&mut tc);
    tc.register_trait_decl_self(&functor_decl()).unwrap();

    // fmap body: `None` — has type `(Option b)`, satisfying the `(f b)` return.
    let impl_ = functor_impl(
        Some("f"),
        pairing("Functor", "Option"),
        Expr::var(Symbol::from("None"), Span::SYNTHETIC),
    );
    tc.register_trait_impl_self(&impl_)
        .expect("correct echo `(Functor f)` + well-kinded `(Functor Option)` must register");
    assert!(tc.has_impl(&TraitName::from("Functor"), &TypeName::from("Option")));
}

// spec: 07-traits §7.3 "Slot 1 is fixed" (hkt.md §5.4 step 3, shape bit) —
// NEGATIVE. A bare-head impl of a higher-kinded trait is rejected: slot 1 must
// echo `(Functor f)`.
#[test]
fn hkt_impl_bare_head_rejected() {
    let mut tc = tf_prims();
    register_option(&mut tc);
    tc.register_trait_decl_self(&functor_decl()).unwrap();

    let impl_ = functor_impl(
        None, // bare head — shape mismatch
        pairing("Functor", "Option"),
        Expr::var(Symbol::from("None"), Span::SYNTHETIC),
    );
    let err = tc
        .register_trait_impl_self(&impl_)
        .expect_err("a bare-head impl of an HK trait is rejected");
    let msg = err.message();
    assert!(
        msg.contains("higher-kinded"),
        "names the kind mismatch: {msg}"
    );
    assert!(
        msg.contains("echo"),
        "directs to echo the declared head: {msg}"
    );
}

// spec: 07-traits §7.3 "Slot 1 is fixed" (hkt.md §5.4 step 3, shape bit) —
// NEGATIVE. A parenthesized (echoed) head on a CONVENTIONAL (kind-`*`) trait is
// rejected: its impl head is the bare trait name.
#[test]
fn conventional_impl_parenthesized_head_rejected() {
    let mut tc = tf_prims();
    tc.register_trait_decl_self(&unary_trait_decl("Display", "show"))
        .unwrap();

    let impl_ = TraitImpl {
        head_con_var: Some(Symbol::from("f")), // parenthesized head on a conventional trait
        trait_name: TraitRef::new(None, TraitName::from("Display"), ReferenceScope::Enclosing),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("show"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("lhs"), None), (Symbol::from("rhs"), None)],
                body: Expr::var(Symbol::from("lhs"), Span::SYNTHETIC),
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    };
    let err = tc
        .register_trait_impl_self(&impl_)
        .expect_err("a parenthesized head on a conventional trait is rejected");
    let msg = err.message();
    assert!(msg.contains("conventional"), "names the kind: {msg}");
    assert!(
        msg.contains("bare name"),
        "directs to the bare name form: {msg}"
    );
}

// spec: 07-traits §7.2.3 / §7.3.5 Case 2 — NEGATIVE (the 0628 root). An HK trait
// impl'd on a PRIMITIVE is rejected "not a type constructor" — the clean §7.2
// diagnostic, NOT a backend `undefined function` leak.
#[test]
fn hkt_impl_on_primitive_rejected() {
    let mut tc = tf_prims();
    // `Int` is in scope by import: the head is classified by its intrinsic
    // declaration, not its spelling (T-0985).
    crate::program::test_support::seed_glob_import(
        &mut tc,
        &cranelisp_types::ModuleFullPath::from("primitives"),
    );
    tc.register_trait_decl_self(&functor_decl()).unwrap();

    let impl_ = functor_impl(
        Some("f"),
        pairing("Functor", "Int"),
        Expr::var(Symbol::from("None"), Span::SYNTHETIC),
    );
    let err = tc
        .register_trait_impl_self(&impl_)
        .expect_err("`(Functor Int)` — a primitive is not a type constructor");
    let msg = err.message();
    assert!(
        msg.contains("not a type constructor"),
        "clean §7.2 diagnostic: {msg}"
    );
    assert!(msg.contains("Int"), "names the offending type: {msg}");
}

// spec: 07-traits §7.3.5 Case 2 — NEGATIVE. A fully-applied type inside the
// pairing `(Functor (Option Int))` is a kind-mismatch: slot 2 names the BARE
// constructor, not an applied type.
#[test]
fn hkt_impl_applied_type_in_pairing_rejected() {
    let mut tc = tf_prims();
    register_option(&mut tc);
    tc.register_trait_decl_self(&functor_decl()).unwrap();

    // target = (Functor (Option Int))
    let target = TypeExpr::Applied(
        cranelisp_types::TypeRef::new(None, TypeName::from("Functor"), ReferenceScope::Enclosing),
        vec![TypeExpr::Applied(
            cranelisp_types::TypeRef::new(
                None,
                TypeName::from("Option"),
                ReferenceScope::Enclosing,
            ),
            vec![TypeExpr::Named(cranelisp_types::TypeRef::new(
                None,
                TypeName::from("Int"),
                ReferenceScope::Enclosing,
            ))],
        )],
    );
    let impl_ = functor_impl(
        Some("f"),
        target,
        Expr::var(Symbol::from("None"), Span::SYNTHETIC),
    );
    let err = tc
        .register_trait_impl_self(&impl_)
        .expect_err("`(Functor (Option Int))` — an applied type is not a bare constructor");
    let msg = err.message();
    assert!(
        msg.contains("kind-mismatch"),
        "names the kind-mismatch: {msg}"
    );
    assert!(
        msg.contains("bare constructor"),
        "directs to the bare constructor: {msg}"
    );
}

// spec: 07-traits §7.2.3 / §7.3.5 Case 2 — NEGATIVE. A wrong-arity constructor
// in the pairing `(Functor Pair)` (Pair : * -> * -> *) is rejected: the trait
// expects a constructor of arity 1.
#[test]
fn hkt_impl_wrong_arity_constructor_rejected() {
    let mut tc = tf_prims();
    register_pair(&mut tc);
    tc.register_trait_decl_self(&functor_decl()).unwrap();

    let impl_ = functor_impl(
        Some("f"),
        pairing("Functor", "Pair"),
        Expr::var(Symbol::from("MkPair"), Span::SYNTHETIC),
    );
    let err = tc
        .register_trait_impl_self(&impl_)
        .expect_err("`(Functor Pair)` — Pair has arity 2, Functor expects 1");
    let msg = err.message();
    assert!(msg.contains("Pair"), "names the constructor: {msg}");
    assert!(msg.contains('2'), "names Pair's arity: {msg}");
    assert!(msg.contains("Functor"), "names the trait: {msg}");
}

// spec: 07-traits §7.3.5 Case 1 — NEGATIVE. A conventional-trait target that is
// a bare / under-applied constructor `(impl Display Option)` is the sole Case-1
// rejection: `Option` is a constructor, not a type — apply it.
#[test]
fn conventional_impl_under_applied_constructor_rejected() {
    let mut tc = tf_prims();
    register_option(&mut tc);
    tc.register_trait_decl_self(&unary_trait_decl("Display", "show"))
        .unwrap();

    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: TraitRef::new(None, TraitName::from("Display"), ReferenceScope::Enclosing),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Option"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("show"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("lhs"), None), (Symbol::from("rhs"), None)],
                body: Expr::var(Symbol::from("lhs"), Span::SYNTHETIC),
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    };
    let err = tc
        .register_trait_impl_self(&impl_)
        .expect_err("`(impl Display Option)` — Option is under-applied");
    let msg = err.message();
    assert!(msg.contains("Option"), "names the constructor: {msg}");
    assert!(
        msg.contains("constructor, not a type"),
        "the §7.3.5 Case 1 diagnostic: {msg}"
    );
    // M2: the fix suggestion is arity-aware — one fresh var per declared param.
    // `Option : * -> *` → `(Option a)`.
    assert!(
        msg.contains("(Option a)"),
        "arity-aware fix suggestion (M2): {msg}"
    );
}

// ===========================================================================
// W5.1 remediation — B1 pairing-head mismatch (§7.3.5 Case-2 4th rejection)
// + I1 conventional over-applied (§7.3.5 Case 1) + M2 arity-aware suggestion.
// Unit twins of the e2e rows in `tests/spec_07_traits.rs`.
// ===========================================================================

/// Build a conventional `(deftrait <name> (shw [self] Int))` decl — bare head,
/// empty `type_params`; a kind-`*` trait whose impl target is a plain type.
fn disp_decl(name: &str) -> TraitDecl {
    parse_trait_decl(&format!("(deftrait {name} (shw [self] Int))"))
}

/// Build a conventional-trait impl `(impl <trait> <target> (defn shw [w] 5))`.
fn disp_impl(trait_name: &str, target: TypeExpr) -> TraitImpl {
    TraitImpl {
        head_con_var: None,
        trait_name: TraitRef::new(None, TraitName::from(trait_name), ReferenceScope::Enclosing),
        target,
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("shw"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("w"), None)],
                body: Expr::IntLit {
                    value: 5,
                    span: Span::SYNTHETIC,
                    inferred_type: None,
                },
                span: Span::SYNTHETIC,
            }],
            visibility: Visibility::Public,
            span: Span::SYNTHETIC,
        }],
        span: Span::SYNTHETIC,
    }
}

// spec: 07-traits §7.3.5 Case 2 — B1 NEGATIVE. A pairing head naming a
// NONEXISTENT trait `(NotFunctor Option)` is rejected FIRST (before the
// constructor kind-check): the head resolves to no trait, so its FQ ≠ slot-1's
// `Functor` FQ. The diagnostic names BOTH the written `(NotFunctor Option)` and
// the expected `(Functor Option)`; the impl MUST NOT register.
#[test]
fn hkt_impl_pairing_head_nonexistent_trait_rejected() {
    let mut tc = tf_prims();
    register_option(&mut tc);
    tc.register_trait_decl_self(&functor_decl()).unwrap();

    let impl_ = functor_impl(
        Some("f"),
        pairing("NotFunctor", "Option"),
        Expr::var(Symbol::from("None"), Span::SYNTHETIC),
    );
    let err = tc
        .register_trait_impl_self(&impl_)
        .expect_err("`(NotFunctor Option)` — the pairing head names no trait");
    let msg = err.message();
    assert!(
        msg.contains("(NotFunctor Option)"),
        "names the written pairing: {msg}"
    );
    assert!(
        msg.contains("(Functor Option)"),
        "names the expected pairing: {msg}"
    );
    assert!(!tc.has_impl(&TraitName::from("Functor"), &TypeName::from("Option")));
}

// spec: 07-traits §7.3.5 Case 2 — B1 NEGATIVE, the DIFFERENT-real-trait variant.
// A pairing head naming a second GENUINE trait `(Mappy Option)` is rejected: it
// resolves to a trait, but its FQ ≠ slot-1's `Functor` FQ (resolved-identity
// compare, not spelling). Names both pairings; MUST NOT register under Functor.
#[test]
fn hkt_impl_pairing_head_different_real_trait_rejected() {
    let mut tc = tf_prims();
    register_option(&mut tc);
    tc.register_trait_decl_self(&functor_decl()).unwrap();
    // A second genuine HK trait, whose name is the wrong pairing head.
    let mut mappy = functor_decl();
    mappy.name = TraitName::from("Mappy");
    mappy.methods[0].name = Symbol::from("mapp");
    tc.register_trait_decl_self(&mappy).unwrap();

    let impl_ = functor_impl(
        Some("f"),
        pairing("Mappy", "Option"),
        Expr::var(Symbol::from("None"), Span::SYNTHETIC),
    );
    let err = tc
        .register_trait_impl_self(&impl_)
        .expect_err("`(Mappy Option)` — a different real trait as the pairing head");
    let msg = err.message();
    assert!(
        msg.contains("(Mappy Option)"),
        "names the written pairing: {msg}"
    );
    assert!(
        msg.contains("(Functor Option)"),
        "names the expected pairing: {msg}"
    );
    assert!(!tc.has_impl(&TraitName::from("Functor"), &TypeName::from("Option")));
}

// spec: 07-traits §7.3.5 Case 2 — B1 POSITIVE. The matching pairing head
// `(Functor Option)` on a correctly-echoed `(Functor f)` head registers — the
// FQ-identity compare passes (this is the twin the two rejections flank).
// (Same as `hkt_impl_correct_echo_and_pairing_accepts`; kept as the explicit
// B1-axis positive.)
#[test]
fn hkt_impl_pairing_head_matches_slot1_accepts() {
    let mut tc = tf_prims();
    register_option(&mut tc);
    tc.register_trait_decl_self(&functor_decl()).unwrap();

    let impl_ = functor_impl(
        Some("f"),
        pairing("Functor", "Option"),
        Expr::var(Symbol::from("None"), Span::SYNTHETIC),
    );
    tc.register_trait_impl_self(&impl_)
        .expect("matching pairing head `(Functor Option)` must register");
    assert!(tc.has_impl(&TraitName::from("Functor"), &TypeName::from("Option")));
}

// ===========================================================================
// S112 R-1 (TB-25) — the pairing head's WRITTEN QUALIFIER participates in the
// resolve. `(Trait Constructor)`'s head is a §8.5 trait reference; the B1
// FQ-identity compare is against the head resolved WITH its `pairing_head.module`,
// never the bare name. Resolved identity, not spelling, governs (§7.3.5
// *Pairing-head identity*, spec scribed 2026-07-18). Three cells:
//   (a) qualified head with a BAD module   → unresolvable → reject;
//   (b) qualified head resolving to slot-1's trait (differing spelling) → ACCEPT;
//   (c) qualified head to a DIFFERENT same-named trait in another module → reject.
// ===========================================================================

/// `(module/Trait Constructor)` — a QUALIFIED pairing head (slot 2 of an HK
/// impl), carrying `pairing_head.module = Some(module)`.
fn pairing_qualified(module: &str, trait_name: &str, con: &str) -> TypeExpr {
    TypeExpr::Applied(
        cranelisp_types::TypeRef::new(
            Some(ModuleFullPath::from(module)),
            TypeName::from(trait_name),
            ReferenceScope::Enclosing,
        ),
        vec![TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from(con),
            ReferenceScope::Enclosing,
        ))],
    )
}

// spec: 07-traits §7.3.5 Case 2 / *Pairing-head identity* — R-1 NEGATIVE (a).
// A qualified pairing head naming a NONEXISTENT module `(nosuchmod/Functor
// Option)` resolves — with its written qualifier — to no trait: FQ ≠ slot-1's
// `Functor` FQ. Pre-R-1 the qualifier was DROPPED and bare `Functor` resolved,
// silently ACCEPTING. Now it is a clean located reject naming the written
// qualified spelling and the expected pairing; the impl MUST NOT register.
#[test]
fn hkt_impl_pairing_head_qualified_bad_module_rejected() {
    let mut tc = tf_prims();
    register_option(&mut tc);
    tc.register_trait_decl_self(&functor_decl()).unwrap();

    let impl_ = functor_impl(
        Some("f"),
        pairing_qualified("nosuchmod", "Functor", "Option"),
        Expr::var(Symbol::from("None"), Span::SYNTHETIC),
    );
    let err = tc
        .register_trait_impl_self(&impl_)
        .expect_err("`(nosuchmod/Functor Option)` — the qualified head resolves to no trait");
    let msg = err.message();
    assert!(
        msg.contains("(nosuchmod/Functor Option)"),
        "names the written QUALIFIED pairing (qualifier participates): {msg}"
    );
    assert!(
        msg.contains("(Functor Option)"),
        "names the expected pairing: {msg}"
    );
    assert!(!tc.has_impl(&TraitName::from("Functor"), &TypeName::from("Option")));
}

// spec: 07-traits §7.3.5 *Pairing-head identity* — R-1 POSITIVE (b). Slot 1 is
// bare `Functor` IMPORTED from module `fmt`; the pairing head is the QUALIFIED
// `fmt/Functor`. The two spellings differ but resolve to the SAME trait
// (`fmt/Functor`), so the resolved-identity compare ACCEPTS (TB-25 — valid
// references to the same thing are the same thing, whatever the syntax). This is
// the cell the qualifier-drop bug would still pass (bare `Functor` also resolves
// to `fmt/Functor` via the import) — kept as the explicit qualified-spelling
// positive so the resolve honours `Some(module)` rather than ignoring it.
#[test]
fn hkt_impl_pairing_head_qualified_resolves_to_slot1_accepts() {
    let mut tc = tf_prims();
    let fmt = ModuleFullPath::from("fmt");
    let user = ModuleFullPath::from("user");

    // `Functor` lives in `fmt`; `user` (the writer) imports it bare.
    tc.set_current_module(fmt.clone());
    tc.register_trait_decl_self(&functor_decl()).unwrap();
    tc.set_current_module(user.clone());
    seed_glob_import(&mut tc, &fmt);
    register_option(&mut tc);

    // Slot 1 bare `Functor` (→ fmt/Functor via import); pairing head qualified
    // `fmt/Functor` (module: Some("fmt")). Both resolve to fmt/Functor.
    let impl_ = functor_impl(
        Some("f"),
        pairing_qualified("fmt", "Functor", "Option"),
        Expr::var(Symbol::from("None"), Span::SYNTHETIC),
    );
    tc.register_trait_impl_self(&impl_)
        .expect("qualified `fmt/Functor` resolves to slot-1's imported `Functor` — must register");
    assert!(tc.has_impl(&TraitName::from("Functor"), &TypeName::from("Option")));
}

// spec: 07-traits §7.3.5 *Pairing-head identity* — R-1 NEGATIVE (c), the cell
// the qualifier fix is LOAD-BEARING for. Slot 1 resolves to `user/Functor`; a
// SECOND, same-named `Functor` trait lives in module `other`. The pairing head
// is qualified `other/Functor`. Same bare spelling as slot 1, but the qualifier
// routes to `other/Functor` — a DIFFERENT FQ. Pre-R-1 the qualifier was dropped,
// bare `Functor` resolved to `user/Functor`, and the impl silently ACCEPTED
// under the wrong trait; now the qualified resolve makes FQ ≠ slot-1's: reject.
#[test]
fn hkt_impl_pairing_head_qualified_different_module_trait_rejected() {
    let mut tc = tf_prims();
    let other = ModuleFullPath::from("other");
    let user = ModuleFullPath::from("user");

    register_option(&mut tc);
    tc.register_trait_decl_self(&functor_decl()).unwrap(); // user/Functor (slot 1)

    // A DIFFERENT, same-named `Functor` in `other`.
    tc.set_current_module(other.clone());
    tc.register_trait_decl_self(&functor_decl()).unwrap(); // other/Functor
    tc.set_current_module(user.clone());

    let impl_ = functor_impl(
        Some("f"),
        pairing_qualified("other", "Functor", "Option"),
        Expr::var(Symbol::from("None"), Span::SYNTHETIC),
    );
    let err = tc
        .register_trait_impl_self(&impl_)
        .expect_err("`(other/Functor Option)` — a different-module same-named trait");
    let msg = err.message();
    assert!(
        msg.contains("(other/Functor Option)"),
        "names the written QUALIFIED pairing (qualifier routes to `other`): {msg}"
    );
    assert!(
        msg.contains("(Functor Option)"),
        "names the expected pairing: {msg}"
    );
    assert!(!tc.has_impl(&TraitName::from("Functor"), &TypeName::from("Option")));
}

// spec: 07-traits §7.3.5 Case 1 — I1 NEGATIVE. An OVER-applied conventional
// target `(Disp (Option Int Int))` applies `Option` (arity 1) to 2 args. The
// `!=` arity guard rejects with "takes 1 type parameter but is applied to 2";
// the fix suggestion is arity-aware (M2, `(Option a)`). MUST NOT register.
#[test]
fn conventional_impl_over_applied_target_rejected() {
    let mut tc = tf_prims();
    register_option(&mut tc);
    tc.register_trait_decl_self(&disp_decl("Disp")).unwrap();

    let target = TypeExpr::Applied(
        cranelisp_types::TypeRef::new(None, TypeName::from("Option"), ReferenceScope::Enclosing),
        vec![
            TypeExpr::Named(cranelisp_types::TypeRef::new(
                None,
                TypeName::from("Int"),
                ReferenceScope::Enclosing,
            )),
            TypeExpr::Named(cranelisp_types::TypeRef::new(
                None,
                TypeName::from("Int"),
                ReferenceScope::Enclosing,
            )),
        ],
    );
    let err = tc
        .register_trait_impl_self(&disp_impl("Disp", target))
        .expect_err("`(Option Int Int)` over-applies Option (arity 1)");
    let msg = err.message();
    assert!(
        msg.contains("1 type parameter"),
        "names the declared arity: {msg}"
    );
    assert!(
        msg.contains("applied to 2"),
        "names the arity surplus: {msg}"
    );
    assert!(
        msg.contains("(Option a)"),
        "arity-aware fix suggestion (M2): {msg}"
    );
    assert!(!tc.has_impl(&TraitName::from("Disp"), &TypeName::from("Option")));
}

// spec: 07-traits §7.3.5 Case 1 — I1 POSITIVE (the exactly-arity fence). A
// target applied to EXACTLY its arity `(Disp (Option Int))` registers and stays
// green when `>` generalises to `!=` (`provided == arity == 1`, so `!=` never
// fires) — the guard-generalisation hazard fence.
#[test]
fn conventional_impl_exactly_arity_target_accepts() {
    let mut tc = tf_prims();
    // This impl ACCEPTS and proceeds to method-body checking, whose return type
    // is `Int` — glob primitives into the current module so `Int` (and the
    // target arg `Int`) resolve.
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    register_option(&mut tc);
    tc.register_trait_decl_self(&disp_decl("Disp")).unwrap();

    let target = TypeExpr::Applied(
        cranelisp_types::TypeRef::new(None, TypeName::from("Option"), ReferenceScope::Enclosing),
        vec![TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        ))],
    );
    tc.register_trait_impl_self(&disp_impl("Disp", target))
        .expect("`(Option Int)` applies Option to exactly its arity — must register");
    assert!(tc.has_impl(&TraitName::from("Disp"), &TypeName::from("Option")));
}

// spec: hkt.md §5.4 M2 — the arity-aware fix-suggestion template. One fresh
// type-var per declared parameter, in `a, b, c, …` order.
#[test]
fn arity_var_suggestion_is_arity_aware() {
    use super::arity_var_suggestion;
    assert_eq!(arity_var_suggestion("Option", 1), "(Option a)");
    assert_eq!(arity_var_suggestion("Pair", 2), "(Pair a b)");
    assert_eq!(arity_var_suggestion("Tri", 3), "(Tri a b c)");
}

/// Check one cluster from source in a fresh `test` module with primitives.
fn check_cluster(src: &str) -> Result<crate::result::CheckResult, cranelisp_types::CranelispError> {
    let mut tc = tc_with_prims();
    let sexps = cranelisp_frontend::parse(src).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program)
}

const SIZE_OPT_HEADER: &str = "(deftype (Opt a) Nope (Yep [:a v]))\n\
                               (deftrait Size (size [self] Int))\n";

// spec: 05-definitions §5.13.1 — every implementation in a cluster is
// registered before any implementation body is checked, so a body may dispatch
// to an implementation declared later (ACT-0985), in either order.
#[test]
fn impl_body_dispatches_to_impl_declared_later_in_either_order() {
    let opt = "(impl Size (Opt a) (defn size [o] (match o [Nope 0 (Yep x) (size 42)])))\n";
    let int = "(impl Size Int (defn size [n] n))\n";
    for (order, src) in [
        ("Int first", format!("{SIZE_OPT_HEADER}{int}{opt}")),
        ("Opt first", format!("{SIZE_OPT_HEADER}{opt}{int}")),
    ] {
        check_cluster(&src).unwrap_or_else(|e| panic!("{order}: {e}"));
    }
}

// spec: 05-definitions §5.13.1 — an implementation body may call a definition
// declared later in its cluster, in either order.
#[test]
fn impl_body_calls_definition_declared_later_in_either_order() {
    let helper = "(defn helper [n] (add-i64 n 1))\n";
    let int = "(impl Size Int (defn size [n] (helper n)))\n";
    for (order, src) in [
        ("defn first", format!("{SIZE_OPT_HEADER}{helper}{int}")),
        ("impl first", format!("{SIZE_OPT_HEADER}{int}{helper}")),
    ] {
        check_cluster(&src).unwrap_or_else(|e| panic!("{order}: {e}"));
    }
}

// spec: 05-definitions §5.13.1 — the sweep does not weaken conformance: a body
// that dispatches at a type with no implementation anywhere in the cluster is
// still refused, and the refused implementation is not left visible.
#[test]
fn impl_body_dispatch_with_no_impl_in_cluster_is_still_refused() {
    let src = format!(
        "{SIZE_OPT_HEADER}(impl Size (Opt a) (defn size [o] (match o [Nope 0 (Yep x) (size true)])))\n"
    );
    let mut tc = tc_with_prims();
    let sexps = cranelisp_frontend::parse(&src).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    let err = tc
        .check_program_self(&program)
        .expect_err("no `Size Bool` exists in the cluster");
    assert!(err.message().contains("no impl of trait"), "{err:?}");
    assert!(
        !tc.has_impl(&TraitName::from("Size"), &TypeName::from("Opt")),
        "the refused implementation's shell is left registered"
    );
}

// spec: 03-types §3.10 — a dispatch from an implementation's body to the same
// implementation at another instantiation is an ordinary dispatch; template
// check runs no recursion judgment (monomorphisation.md §3.10.5 row 8). Each
// re-entry shape checks and the implementation registers; with no caller, the
// growing shape finalizes without error. `Int` writes its own `deep`: an
// inherited copy there would be a concrete caller of `size` at `(Opt Int)`
// (traits.md §4.2 gives each copy its own identity).
#[test]
fn reentry_shapes_check_at_template_time_without_a_caller() {
    let header = "(deftype (Opt a) Nope (Yep [:a v]))\n\
                  (deftrait Size (size [self] Int) (scale [self :Int k] Int) (deep [x] (size (Yep x))))\n\
                  (defn ap [f v] (f v))\n\
                  (impl Size Int (defn size [n] n) (defn scale [n k] k) (defn deep [x] 0))\n";
    for (shape, body) in [
        ("growing", "(size (Yep o))"),
        ("constant", "(size (Yep 0))"),
        ("value", "(ap size (Yep 0))"),
        ("partial application", "(ap (scale (Yep 0)) 2)"),
        ("sibling at a nested type", "(scale (Yep o) 1)"),
        ("default method", "(deep o)"),
    ] {
        let mut tc = tc_with_prims();
        let src = format!(
            "{header}(impl Size (Opt :Size a)\n\
               (defn size [o] (match o [Nope 0 (Yep x) {body}]))\n\
               (defn scale [o k] k))\n"
        );
        let sexps = cranelisp_frontend::parse(&src).expect("parse");
        let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
        tc.check_program_self(&program)
            .unwrap_or_else(|e| panic!("{shape}: {e}"));
        assert!(
            tc.has_impl(&TraitName::from("Size"), &TypeName::from("Opt")),
            "{shape}"
        );
    }
}

// ---- The writer record's authored label (typecheck.md §12 T7; traits.md §3.0.1) ----

/// Register the public nullary type `Box` (constructor `MkBox`) in `module`.
fn register_box_in(tc: &mut crate::checker::TestFixture, module: &ModuleFullPath) {
    tc.set_current_module(module.clone());
    tc.register_type_def_self(
        &TypeName::from("Box"),
        &None,
        &[],
        &[cranelisp_types::ConstructorDef {
            name: Symbol::from("MkBox"),
            docstring: None,
            fields: vec![],
            span: Span::SYNTHETIC,
        }],
        Visibility::Public,
        Span::SYNTHETIC,
    )
    .unwrap();
}

/// A `user` module that sees `primitives` and declares `Display`.
fn user_with_display(tc: &mut crate::checker::TestFixture) -> ModuleFullPath {
    let user = ModuleFullPath::from("user");
    tc.set_current_module(user.clone());
    seed_glob_import(tc, &ModuleFullPath::from("primitives"));
    tc.register_trait_decl_self(&disp_decl("Display")).unwrap();
    user
}

fn type_ref_expr(module: Option<&str>, name: &str) -> TypeExpr {
    TypeExpr::Named(cranelisp_types::TypeRef::new(
        module.map(ModuleFullPath::from),
        TypeName::from(name),
        ReferenceScope::Enclosing,
    ))
}

/// The writer's records as `(label, settled impl type)`, in registration order.
fn written_labels(
    tc: &crate::checker::TestFixture,
    writer: &ModuleFullPath,
) -> Vec<(String, String)> {
    tc.modules
        .get(writer)
        .unwrap()
        .written_trait_impls
        .iter()
        .map(|record| {
            (
                record.authored_label.to_string(),
                record.impl_type.to_string(),
            )
        })
        .collect()
}

// spec: spec/08-modules.md §8.3.5; spec/07-traits.md §7.3 — a head written
// through a renamed type import records its spelling, beside the settled pair.
#[test]
fn written_record_labels_a_renamed_type_head_as_spelled() {
    let mut tc = tf_prims();
    let lib = ModuleFullPath::from("lib");
    register_box_in(&mut tc, &lib);
    let user = user_with_display(&mut tc);
    tc.symbol_table_mut()
        .expose_candidate(
            Symbol::from("B"),
            cranelisp_types::FQSymbol {
                module: lib,
                symbol: Symbol::from("Box"),
            },
            Visibility::Private,
        )
        .unwrap();

    tc.register_trait_impl_self(&disp_impl("Display", type_ref_expr(None, "B")))
        .expect("`B` is `lib/Box`");

    assert_eq!(
        written_labels(&tc, &user),
        vec![("Display.B".to_string(), "lib/Box".to_string())]
    );
}

// spec: spec/08-modules.md §8.5; spec/07-traits.md §7.3 — a qualified trait
// keeps its written qualifier in the label; identity stays canonical.
#[test]
fn written_record_labels_a_qualified_trait_with_its_qualifier() {
    let mut tc = tf_prims();
    let fmt = ModuleFullPath::from("fmt");
    tc.set_current_module(fmt.clone());
    tc.register_trait_decl_self(&disp_decl("Display")).unwrap();
    let user = ModuleFullPath::from("user");
    tc.set_current_module(user.clone());
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));

    let mut impl_ = disp_impl("Display", type_ref_expr(None, "Int"));
    impl_.trait_name = cranelisp_types::TraitRef::new(
        Some(fmt.clone()),
        TraitName::from("Display"),
        ReferenceScope::Enclosing,
    );
    tc.register_trait_impl_self(&impl_).unwrap();

    let writer = tc.modules.get(&user).unwrap();
    let [record] = writer.written_trait_impls.as_slice() else {
        panic!("one record: {:?}", writer.written_trait_impls);
    };
    assert_eq!(record.authored_label.as_ref(), "fmt/Display.Int");
    assert_eq!(record.trait_name.to_string(), "fmt/Display");
    assert_eq!(record.impl_type.to_string(), "primitives/Int");
}

// spec: spec/07-traits.md §7.3.5 Case 2 — a higher-kinded impl records the
// pairing's constructor, the label of the form as received.
#[test]
fn written_record_labels_a_higher_kinded_impl_by_its_constructor() {
    let mut tc = tf_prims();
    register_option(&mut tc);
    tc.register_trait_decl_self(&functor_decl()).unwrap();
    let writer = tc.state.current_module.clone();
    let impl_ = functor_impl(
        Some("f"),
        pairing("Functor", "Option"),
        Expr::var(Symbol::from("None"), Span::SYNTHETIC),
    );
    tc.register_trait_impl_self(&impl_).unwrap();

    let labels = written_labels(&tc, &writer);
    assert_eq!(labels.len(), 1, "{labels:?}");
    assert_eq!(labels[0].0, "Functor.Option");
    assert_eq!(labels[0].0, impl_.authored_label().to_string());
}

// spec: spec/08-modules.md §8.5; spec/07-traits.md §7.3 — two impls in one
// writer whose heads differ only by qualifier record distinct labels.
#[test]
fn written_records_of_heads_differing_by_qualifier_have_distinct_labels() {
    let mut tc = tf_prims();
    register_box_in(&mut tc, &ModuleFullPath::from("a"));
    register_box_in(&mut tc, &ModuleFullPath::from("b"));
    let user = user_with_display(&mut tc);

    for module in ["a", "b"] {
        tc.register_trait_impl_self(&disp_impl("Display", type_ref_expr(Some(module), "Box")))
            .unwrap_or_else(|e| panic!("{module}/Box: {e}"));
    }

    assert_eq!(
        written_labels(&tc, &user),
        vec![
            ("Display.a/Box".to_string(), "a/Box".to_string()),
            ("Display.b/Box".to_string(), "b/Box".to_string()),
        ]
    );
}

// --- Row SH-1: cleanup attempts every staged shell (review finding, S127) ---

/// A fixture holding `(deftrait Tr ...)` and types `T`, `U` and `V` in module
/// `test`, with nothing implemented.
fn shell_cleanup_fixture() -> crate::checker::TestFixture {
    let mut tc = tc_with_prims();
    let program = {
        let sexps = cranelisp_frontend::parse(
            "(deftrait Tr (tr [x] self)) (deftype T C) (deftype U D) (deftype V E)",
        )
        .expect("parse");
        cranelisp_frontend::build_forms(&sexps).expect("build_forms")
    };
    tc.check_program_self(&program)
        .expect("the declarations check");
    tc
}

fn tr_key(ty: &str) -> Symbol {
    cranelisp_types::trait_impl_key(
        &cranelisp_types::FQTypeName::new(ModuleFullPath::from("test"), TypeName::from(ty)),
        &cranelisp_types::FQTraitName::new(ModuleFullPath::from("test"), TraitName::from("Tr")),
    )
}

fn tr_impl(ty: &str) -> TraitImpl {
    parse_trait_impl(&format!("(impl Tr {ty} (defn tr [x] x))"))
}

/// Replace the shell at `ty`'s key with another binding, so a rollback of
/// the shell staged there is refused (the key changed meanwhile). A shell is
/// installed only through the types crate's impl-shell funnels (IC-1), so the
/// replacement is a non-shell binding: the type `ty`'s own declaration.
fn touch_shell(tc: &crate::checker::TestFixture, ty: &str) {
    let mut table = tc
        .modules
        .get_mut(&ModuleFullPath::from("test"))
        .expect("module test");
    let key = tr_key(ty);
    assert!(table.get(key.as_ref()).is_some(), "a staged shell");
    let other = table.get(ty).expect("the type's binding").clone();
    table
        .install_binding(key, other)
        .expect("replace the shell");
}

fn holds_shell(tc: &crate::checker::TestFixture, ty: &str) -> bool {
    tc.modules
        .get(&ModuleFullPath::from("test"))
        .expect("module test")
        .get(tr_key(ty).as_ref())
        .is_some()
}

// spec: design/arch/interfaces.md row SH-1 ("a rollback refused because the
// key changed meanwhile is reported; it is not dropped"); traits.md §3 step 8
// — when one pending shell's rollback is refused, every other staged shell,
// pending or held, is still rolled back, and the first refusal is the one
// reported.
#[test]
fn refused_rollback_does_not_stop_cleanup_and_first_refusal_is_reported() {
    let mut tc = shell_cleanup_fixture();
    let env = crate::checker::TypeCheckEnv::new(
        &tc.modules,
        &tc.next_id,
        &tc.module_aliases,
        &tc.prelude_fallback,
    );
    let mut frame = crate::traits::ImplShellFrame::default();
    let mut checked = Vec::new();

    // `V` checks, so its shell is held by the frame.
    let mut held = crate::traits::PendingTraitImpls::default();
    env.stage_pending_trait_impl(&mut tc.state, &tr_impl("V"), &mut held)
        .expect("stage V");
    let constraints = tc.state.active_constraints.clone();
    env.check_pending_trait_impls(&mut tc.state, held, &constraints, &mut checked, &mut frame)
        .expect("V checks");

    // `T` then `U` are pending when the cluster fails.
    let mut pending = crate::traits::PendingTraitImpls::default();
    for ty in ["T", "U"] {
        env.stage_pending_trait_impl(&mut tc.state, &tr_impl(ty), &mut pending)
            .expect("stage");
    }
    // The latest pending shell and the held one both refuse rollback.
    touch_shell(&tc, "U");
    touch_shell(&tc, "V");

    env.abandon_pending_trait_impls(pending, &mut frame);
    let closed = env.close_impl_shell_frame(&mut tc.state, frame, false);

    assert!(!holds_shell(&tc, "T"), "T is rolled back after U's refusal");
    let refusal = closed.expect_err("a refusal is reported");
    assert!(
        refusal.to_string().contains(tr_key("U").as_ref()),
        "the first refusal, U's, is reported: {refusal}"
    );
}

// spec: design/arch/interfaces.md row SH-1 — a refusal recorded by an
// earlier cleanup is reported on the failing exit in place of the cluster's
// own error (review finding: a per-form failure returned before the frame
// closed). The same exit, on success with no refusal, returns the outcome.
#[test]
fn failing_exit_reports_the_recorded_refusal_in_place_of_its_error() {
    let mut tc = shell_cleanup_fixture();
    let env = crate::checker::TypeCheckEnv::new(
        &tc.modules,
        &tc.next_id,
        &tc.module_aliases,
        &tc.prelude_fallback,
    );
    let mut frame = crate::traits::ImplShellFrame::default();
    let mut pending = crate::traits::PendingTraitImpls::default();
    env.stage_pending_trait_impl(&mut tc.state, &tr_impl("T"), &mut pending)
        .expect("stage T");
    touch_shell(&tc, "T");
    env.abandon_pending_trait_impls(pending, &mut frame);

    let own = cranelisp_types::CranelispError::TypeError {
        message: "the cluster's own error".to_string(),
        location: cranelisp_types::ErrorLocation::from_span(Span::SYNTHETIC),
    };
    let reported = env
        .close_impl_shell_frame_with(&mut tc.state, frame, Err::<(), _>(own))
        .expect_err("the exit fails");
    assert!(
        reported.to_string().contains(tr_key("T").as_ref()),
        "the recorded refusal is reported: {reported}"
    );

    let clean = crate::traits::ImplShellFrame::default();
    assert_eq!(
        env.close_impl_shell_frame_with(&mut tc.state, clean, Ok(7))
            .ok(),
        Some(7)
    );
}

fn check_forms_of(
    tc: &mut crate::checker::TestFixture,
    source: &str,
) -> (
    Vec<cranelisp_types::TopLevel>,
    Result<(), cranelisp_types::CranelispError>,
) {
    let sexps = cranelisp_frontend::parse(source).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    let result = tc.check_program_self(&program).map(|_| ());
    (program, result)
}

// spec: spec/05-definitions.md §5.4.5; design/typecheck/traits.md §3 step 7
// (ACT-0985 item 1) — two forms of one `(trait, type)` pair in a cluster
// refuse it with a located error at the later form that says `duplicate`
// and names the trait and the type; no shell of either remains. Control:
// two pairs that differ by type are accepted.
#[test]
fn duplicate_impl_pair_in_one_cluster_is_refused_at_the_later_form() {
    let mut tc = shell_cleanup_fixture();
    let (program, result) = check_forms_of(
        &mut tc,
        "(impl Tr T (defn tr [x] x)) (impl Tr T (defn tr [x] x))",
    );
    let error = result.expect_err("a duplicate pair refuses the cluster");
    let message = error.to_string();
    for needle in ["duplicate", "test/Tr", "test/T"] {
        assert!(message.contains(needle), "missing {needle}: {message}");
    }
    for absent in ["staging token", "impl$", "ModuleError"] {
        assert!(
            !message.contains(absent),
            "internal text {absent}: {message}"
        );
    }
    let cranelisp_types::TopLevel::TraitImpl(second) = &program[1] else {
        panic!("an impl")
    };
    assert_eq!(error.span(), second.span, "located at the later form");
    assert!(!holds_shell(&tc, "T"), "no shell of either form remains");

    let mut control = shell_cleanup_fixture();
    check_forms_of(
        &mut control,
        "(impl Tr T (defn tr [x] x)) (impl Tr U (defn tr [x] x))",
    )
    .1
    .expect("distinct pairs are accepted");
}

// spec: 05-definitions §5.13.1; design/typecheck/traits.md §3 step 8 (defect
// 1074) — an implementation body may call a same-cluster multi-signature
// function, in either order: its overload work joins the cluster's drain,
// after every family has settled. Control: a free definition doing the same.
#[test]
fn impl_body_calls_a_same_cluster_multi_signature_function_in_either_order() {
    let helper = "(defn h3 ([x] 1) ([x k] 2))\n";
    let size = "(impl Size (Opt a) (defn size [o] (match o [Nope 0 (Yep x) (h3 x)])))\n";
    let free = "(defn g [o] (match o [Nope 0 (Yep x) (h3 x)]))\n";
    for (order, src) in [
        ("helper first", format!("{SIZE_OPT_HEADER}{helper}{size}")),
        ("impl first", format!("{SIZE_OPT_HEADER}{size}{helper}")),
        ("free control", format!("{SIZE_OPT_HEADER}{free}{helper}")),
    ] {
        check_cluster(&src).unwrap_or_else(|e| panic!("{order}: {e}"));
    }
}

// spec: spec/07-traits.md §7.2.3; design/typecheck/traits.md §3 step 2
// (T-0985) — the impl-target head is classified by its declaration, never its
// spelling: a user type named `Float` is a constructor, bare or qualified, and
// the intrinsic `primitives/Int` is not a type constructor.
#[test]
fn impl_target_head_is_classified_by_declaration_not_spelling() {
    let header = "(deftype (Float a) (Wrap [:a v]))\n\
                  (deftrait (Fun f) (get [:(f primitives/Int) x] primitives/Int))\n";
    // As the e2e program: `primitives` is reached by qualification only.
    let check = |src: String| {
        let mut tc = tf_prims();
        tc.set_current_module(ModuleFullPath::from("test"));
        let sexps = cranelisp_frontend::parse(&src).expect("parse");
        let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
        tc.check_program_self(&program).map(|_| ())
    };
    for written in ["Float", "test/Float"] {
        check(format!(
            "{header}(impl (Fun f) (Fun {written}) (defn get [x] (match x [(Wrap v) v])))"
        ))
        .unwrap_or_else(|e| panic!("`{written}` is the user's constructor: {e}"));
    }
    let err = check(format!(
        "{header}(impl (Fun f) (Fun primitives/Int) (defn get [x] 0))"
    ))
    .expect_err("an intrinsic is not a type constructor");
    assert!(err.message().contains("not a type constructor"), "{err:?}");
}

// spec: spec/07-traits.md §7.2; spec/08-modules.md §8.9.1 (defect 1097) — an
// implementation's method signature is the trait's, so its names resolve in
// the trait's home: an implementing module that never imports `Bool` may
// implement a trait whose signature names it, conventional or higher-kinded.
#[test]
fn impl_method_signature_resolves_in_the_trait_home() {
    use crate::program::test_support::{check_src, seed_glob_import, seed_specific_import};
    let mut tc = tf_prims();
    let home = ModuleFullPath::from("home");
    tc.set_current_module(home.clone());
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    check_src(
        &mut tc,
        "(deftrait Same (same? [a b] Bool))\n\
         (deftrait (Probe f) (probe [:(f Int) x] Bool))",
    );
    tc.state = crate::checker::CheckState::new(ModuleFullPath::from("user"));
    tc.set_current_module(ModuleFullPath::from("user"));
    seed_specific_import(&mut tc, &home, &["Same", "same?", "Probe", "probe"]);
    check_src(
        &mut tc,
        "(deftype Unit [])\n\
         (deftype (Box a) (Box [:a v]))\n\
         (impl Same Unit (defn same? [a b] (primitives/eq-i64 0 0)))\n\
         (impl (Probe f) (Probe Box) (defn probe [x] (primitives/eq-i64 0 0)))",
    );
}

// spec: 05-definitions §5.13.1; design/typecheck/traits.md §3 step 8 (defect
// 1074, part B review finding 1) — a concrete implementation's method view is
// built from settled state: its call to a same-cluster multi-signature
// function written later dispatches through the cluster's drain.
#[test]
fn concrete_impl_body_calls_a_later_multi_signature_function() {
    for (shape, src) in [
        // Selection settles only in the drain: `k` is checked after the sweep.
        (
            "deferred",
            "(deftrait T (f [x] primitives/Int))\n\
             (impl T primitives/Int (defn f [x] (h (k x))))\n\
             (defn h ([:primitives/Int x] 1) ([:primitives/String x] 2))\n\
             (defn k [y] y)",
        ),
        // Control: selection by arity, settled at the call.
        (
            "arity",
            "(deftrait T (f [x] primitives/Int))\n\
             (impl T primitives/Int (defn f [x] (h x)))\n\
             (defn h ([x] 1) ([x y] 2))",
        ),
    ] {
        check_cluster(src)
            .unwrap_or_else(|e| panic!("{shape}: the concrete method's view waits: {e}"));
    }
}

// spec: spec/07-traits.md §7.2.3; spec/08-modules.md §8.6.5 rule 2;
// design/typecheck/traits.md §3 step 2 (T-0985, part B review finding 2) —
// the implementation target is the type the kind gate selected, carried
// through: a constructor `Other.Target` spelled like the type is not a rival.
#[test]
fn impl_target_selected_once_beside_a_same_named_constructor() {
    check_cluster(
        "(deftype Target A)\n\
         (deftype Other Target)\n\
         (deftrait T (f [x] self))\n\
         (impl T Target (defn f [x] x))",
    )
    .unwrap_or_else(|e| panic!("`Target` is the type the gate selected: {e}"));
}

/// Check a trait home `th` (`pick` plus the trait `HomeDefault`, whose
/// `choose` default calls `pick`), then an implementing module `user` that
/// imports the trait — and `pick` too when `import_pick` — and implements it
/// for `Int`. Returns the user module's check result.
fn inherited_default_calling_home(
    tc: &mut crate::checker::test_support::TestFixture,
    pick: &str,
    import_pick: bool,
) -> Result<crate::result::CheckResult, cranelisp_types::CranelispError> {
    let home = ModuleFullPath::from("th");
    tc.set_current_module(home.clone());
    let home_src = format!(
        "{pick}\n(deftrait HomeDefault (req [self] self) (choose [x] :primitives/Int (pick x)))"
    );
    let home_program =
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(&home_src).expect("parse th"))
            .expect("build th");
    tc.check_program_self(&home_program).expect("th checks");
    tc.set_current_module(ModuleFullPath::from("user"));
    let mut names = vec!["HomeDefault", "req", "choose"];
    if import_pick {
        names.push("pick");
    }
    crate::program::test_support::seed_specific_import(tc, &home, &names);
    let user_program = cranelisp_frontend::build_forms(
        &cranelisp_frontend::parse("(impl HomeDefault primitives/Int (defn req [x] x))")
            .expect("parse user"),
    )
    .expect("build user");
    tc.state = crate::checker::CheckState::new(ModuleFullPath::from("user"));
    tc.check_program_self(&user_program)
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 (S127 default-body
// defect, overloaded face) — an inherited default resolves its names in the
// trait's home: an overloaded `pick` of that home is the overload the body
// calls, whether or not the implementing module also imports it.
#[test]
fn inherited_default_calls_an_overloaded_definition_of_the_trait_home() {
    for import_pick in [false, true] {
        let mut tc = tc_with_prims();
        inherited_default_calling_home(
            &mut tc,
            "(defn pick ([:primitives/Int x] x) ([:primitives/String x] 0))",
            import_pick,
        )
        .unwrap_or_else(|e| panic!("import_pick={import_pick}: the home overload is found: {e}"));
    }
}

// spec: spec/07-traits.md §7.1.5; spec/08-modules.md §8.6 (S127 default-body
// defect, generic face) — an inherited default's call to a generic definition
// of the trait's home demands its instance in the implementing module, as any
// body's call does: `choose$Int` calls a minted `th/pick` at `Int`.
#[test]
fn inherited_default_calling_a_generic_home_definition_mints_its_instance() {
    for import_pick in [false, true] {
        let mut tc = tc_with_prims();
        inherited_default_calling_home(&mut tc, "(defn pick [x] x)", import_pick)
            .unwrap_or_else(|e| panic!("import_pick={import_pick}: checks: {e}"));
        let user = tc.modules.get(&ModuleFullPath::from("user")).unwrap();
        let minted: Vec<String> = user
            .all_symbols()
            .map(|(name, _)| name.as_ref().to_string())
            .filter(|name| name.contains("(th/pick ["))
            .collect();
        assert_eq!(
            minted.len(),
            1,
            "import_pick={import_pick}: one `th/pick` instance in `user`, got {minted:?}"
        );
    }
}

// spec: spec/08-modules.md §8.6; spec/07-traits.md §7.1.5 (S127 default-body
// fix, review finding) — the trait home's overload an inherited default calls
// is keyed by its canonical identity, so it never captures the implementing
// module's own same-named `pick`: `(pick 1)` there is the writer's definition.
#[test]
fn inherited_default_overload_does_not_capture_the_writers_same_named_definition() {
    let mut tc = tc_with_prims();
    let home = ModuleFullPath::from("th");
    tc.set_current_module(home.clone());
    let home_program = cranelisp_frontend::build_forms(
        &cranelisp_frontend::parse(
            "(defn pick ([:primitives/Int x] x) ([:primitives/String x] 0))\n\
             (deftrait HomeDefault (req [self] self) (choose [x] :primitives/Int (pick x)))",
        )
        .expect("parse th"),
    )
    .expect("build th");
    tc.check_program_self(&home_program).expect("th checks");
    let user = ModuleFullPath::from("user");
    tc.set_current_module(user.clone());
    crate::program::test_support::seed_specific_import(
        &mut tc,
        &home,
        &["HomeDefault", "req", "choose"],
    );
    let user_src = "(impl HomeDefault primitives/Int (defn req [x] x))\n\
                    (defn pick [:primitives/Int x] 73)\n\
                    (defn main [] (pick 1))";
    let user_program =
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(user_src).expect("parse"))
            .expect("build user");
    tc.state = crate::checker::CheckState::new(user.clone());
    tc.check_program_self(&user_program).expect("user checks");
    let callees = crate::program::test_support::callees_of(&tc, "user", "main");
    assert_eq!(
        callees,
        vec![cranelisp_types::FQSymbol {
            module: user,
            symbol: Symbol::from("pick"),
        }],
        "`(pick 1)` in `user` is the writer's `pick`, never `th/pick`'s overload"
    );
}

// spec: spec/07-traits.md §7.3 "Impl coherence and declaring module";
// design/typecheck/traits.md (typecheck adds only the location) — the
// refusal of a second module's implementation of a pair another module holds
// is reported at the refused `impl` form, its variant and message kept.
#[test]
fn a_pair_held_by_another_module_is_refused_at_the_impl_form() {
    let mut tc = crate::program::test_support::tc_with_prims();
    let home = ModuleFullPath::from("th");
    let build = |src: &str| {
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(src).expect("parse"))
            .expect("build")
    };
    tc.set_current_module(home.clone());
    tc.check_program_self(&build("(deftrait T (f [x] self))"))
        .expect("th checks");
    let mut refusal = None;
    for module in ["a", "b"] {
        tc.set_current_module(ModuleFullPath::from(module));
        crate::program::test_support::seed_specific_import(&mut tc, &home, &["T", "f"]);
        tc.state = crate::checker::CheckState::new(ModuleFullPath::from(module));
        let forms = build("(defn g [] 0)\n(impl T primitives/Int (defn f [x] x))");
        let cranelisp_types::TopLevel::TraitImpl(impl_) = &forms[1] else {
            unreachable!("the second form is the impl")
        };
        let span = impl_.span;
        match tc.check_program_self(&forms) {
            Ok(_) => assert_eq!(module, "a", "the first module's impl checks"),
            Err(error) => refusal = Some((module, span, error)),
        }
    }
    let (module, span, error) = refusal.expect("the second module's impl is refused");
    assert_eq!(module, "b");
    assert!(
        matches!(error, cranelisp_types::CranelispError::ModuleError { .. }),
        "the variant is kept: {error:?}"
    );
    assert_eq!(error.span(), span, "located at the refused `impl` form");
    assert!(
        error.message().contains("`a`") && error.message().contains("`b`"),
        "the message names both modules: {}",
        error.message()
    );
}

// spec: spec/07-traits.md §7.1.5, spec/05 §5.1.2; S127 evidence delta §19.49
// (regression of defect 1074's drain deferral) — a generated default whose
// body calls an overload family is registered with the result the cluster's
// overload drain selects for each impl, never generalised over the result
// variable that was waiting on that selection.
#[test]
fn generated_default_result_is_the_family_clause_the_drain_selects() {
    let mut tc = tc_with_prims();
    let source = "(defn pick ([:primitives/Int x] 41) ([:primitives/Bool x] true))\n\
                  (deftrait (T [r]) (req [self] self) (value [self] :r (pick self)))\n\
                  (impl T primitives/Int (defn req [x] x))\n\
                  (impl T primitives/Bool (defn req [x] x))";
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    tc.check_program_self(&forms).expect("the cluster checks");
    for (target, result) in [("Int", Type::Int), ("Bool", Type::Bool)] {
        let fq = cranelisp_types::FQTypeName::new(
            ModuleFullPath::from("primitives"),
            TypeName::from(target),
        );
        let key = crate::traits::mangle_trait_method(&test_fqtn_trait("T"), "value", &fq);
        let scheme = tc
            .modules
            .get(&tc.state.current_module)
            .expect("module")
            .get(key.as_str())
            .and_then(|binding| binding.callable().map(|c| c.arm.scheme.clone()))
            .unwrap_or_else(|| panic!("{key} is registered"));
        let param = if target == "Int" {
            Type::Int
        } else {
            Type::Bool
        };
        assert!(scheme.type_vars.is_empty(), "{key}: {scheme:?}");
        assert_eq!(scheme.ty, Type::Fn(vec![param], Box::new(result)), "{key}");
    }
}

// spec: spec/05-definitions.md §5.13.1 (defect 1074); traits.md (F2) — an
// implementation for a generic target whose body calls a family stays a
// template over its receiver's variable at writeback, so monomorphisation can
// mint its instances; only a result variable its parameters do not bind waits
// for the cluster's drain.
#[test]
fn generic_receiver_method_calling_a_family_stays_a_template() {
    let mut tc = tc_with_prims();
    let source = "(deftype (Opt a) Nope (Yep [:a v]))\n\
                  (deftrait Size (size [self] primitives/Int))\n\
                  (defn h3 ([x] 1) ([x k] 2))\n\
                  (impl Size (Opt a) (defn size [o] (match o [Nope 0 (Yep x) (h3 x)])))\n\
                  (defn main [] (size (Yep 3)))";
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    tc.check_program_self(&forms).expect("the cluster checks");
    let fq = cranelisp_types::FQTypeName::new(ModuleFullPath::from("test"), TypeName::from("Opt"));
    let key = crate::traits::mangle_trait_method(&test_fqtn_trait("Size"), "size", &fq);
    let table = tc.modules.get(&tc.state.current_module).expect("module");
    let callable = table
        .get(key.as_str())
        .and_then(|binding| binding.callable().cloned())
        .unwrap_or_else(|| panic!("{key} is registered"));
    assert!(
        matches!(callable.arm.life, Life::Template { .. }),
        "{key}: {:?}",
        callable.arm.scheme
    );
    assert_eq!(
        callable.arm.scheme.type_vars.len(),
        1,
        "{key}: {:?}",
        callable.arm.scheme
    );
    let instances: Vec<String> = table
        .all_symbols()
        .map(|(name, _)| name.to_string())
        .filter(|name| name.starts_with(&format!("(test/{key} ")))
        .collect();
    assert!(!instances.is_empty(), "the call mints an instance of {key}");
}

// spec: spec/07-traits.md §7.1.5, spec/03-types.md §3.11.3; S127 evidence
// delta §19.53 (review finding on the drain deferral) — pending family work
// that does not determine a result variable leaves that variable the
// template's own: a generic-receiver default with an independent pending call
// is a template within the monomorphisation window, and its same-cluster
// caller gets an instance. The control has nothing pending.
#[test]
fn independent_pending_work_leaves_a_generic_default_a_template_for_its_caller() {
    for body in [
        ":(primitives/Vec primitives/Int) (let [unused (pick 1)] [])",
        ":(primitives/Vec primitives/Int) []",
    ] {
        let mut tc = tc_with_prims();
        let source = format!(
            "(deftype (Opt a) None (Some [:a v]))\n\
             (defn pick ([:primitives/Int x] 41) ([:primitives/Bool x] 73))\n\
             (deftrait T (values [self] {body}))\n\
             (impl T (Opt a))\n\
             (defn int-use [] (let [v :(primitives/Vec primitives/Int) (values (Some 1))] \
             (primitives/vec-len v)))"
        );
        let forms =
            cranelisp_frontend::build_forms(&cranelisp_frontend::parse(&source).expect("parse"))
                .expect("build");
        tc.check_program_self(&forms)
            .unwrap_or_else(|e| panic!("{body}: {e:?}"));
        let fq =
            cranelisp_types::FQTypeName::new(ModuleFullPath::from("test"), TypeName::from("Opt"));
        let key = crate::traits::mangle_trait_method(&test_fqtn_trait("T"), "values", &fq);
        let table = tc.modules.get(&tc.state.current_module).expect("module");
        let instances = table
            .all_symbols()
            .filter(|(name, _)| name.as_ref().starts_with(&format!("(test/{key} ")))
            .count();
        assert_eq!(instances, 1, "{body}: the caller's instance of {key}");
    }
}

/// One cell of the deferral matrix (design/typecheck/traits.md §3 step 8):
/// a producer cluster in `test` declaring `T` with default `value` over
/// `body` and implementing it for `receiver`, and a consumer `use`
/// evaluating `consumer`, in the same cluster or in a later cluster of a
/// module importing `value`, `Some` and `None`. Returns the settled scheme of the
/// implementation method, the scheme of `use`, and how many instances of the
/// method were minted in either module.
fn deferral_cell(
    receiver: &str,
    body: &str,
    consumer: &str,
    later: bool,
) -> Result<(cranelisp_types::Scheme, cranelisp_types::Scheme, usize), String> {
    let mut tc = tc_with_prims();
    let home = tc.state.current_module.clone();
    let producer = format!(
        "(deftype (Opt a) None (Some [:a v]))\n\
         (defn pick ([:primitives/Int x] 41) ([:primitives/Bool x] 73))\n\
         (defn h ([x] x) ([x k] k))\n\
         (deftrait T (value [self] {body}))\n\
         (impl T {receiver})"
    );
    let consumer = format!("(defn use [] {consumer})");
    let build = |src: &str| {
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(src).expect("parse"))
            .expect("build")
    };
    let user = ModuleFullPath::from("user");
    if later {
        tc.check_program_self(&build(&producer))
            .map_err(|e| format!("producer: {e:?}"))?;
        tc.set_current_module(user.clone());
        crate::program::test_support::seed_specific_import(
            &mut tc,
            &home,
            &["value", "Some", "None"],
        );
        tc.state = crate::checker::CheckState::new(user.clone());
        tc.check_program_self(&build(&consumer))
            .map_err(|e| format!("consumer: {e:?}"))?;
    } else {
        tc.check_program_self(&build(&format!("{producer}\n{consumer}")))
            .map_err(|e| format!("cluster: {e:?}"))?;
    }
    let target = if receiver.starts_with('(') {
        cranelisp_types::FQTypeName::new(home.clone(), TypeName::from("Opt"))
    } else {
        cranelisp_types::FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("Int"))
    };
    let key = crate::traits::mangle_trait_method(
        &cranelisp_types::FQTraitName::new(home.clone(), TraitName::from("T")),
        "value",
        &target,
    );
    let scheme_of = |module: &ModuleFullPath, name: &str| {
        tc.modules
            .get(module)
            .and_then(|table| {
                table
                    .get(name)
                    .and_then(|binding| binding.callable().map(|c| c.arm.scheme.clone()))
            })
            .ok_or_else(|| format!("{module}/{name} is not registered"))
    };
    let prefix = format!("(test/{key} ");
    let instances = [&home, &user]
        .into_iter()
        .filter_map(|module| tc.modules.get(module))
        .map(|table| {
            table
                .all_symbols()
                .filter(|(name, _)| name.as_ref().starts_with(&prefix))
                .count()
        })
        .sum();
    let use_module = if later { &user } else { &home };
    Ok((
        scheme_of(&home, key.as_str())?,
        scheme_of(use_module, "use")?,
        instances,
    ))
}

const GENERIC: &str = "(Opt a)";
const CONCRETE: &str = "primitives/Int";
const INDEPENDENT: &str = ":(primitives/Vec primitives/Int) (let [unused (pick 1)] [])";
const INDEPENDENT_USE_GENERIC: &str =
    "(let [v :(primitives/Vec primitives/Int) (value (Some 1))] (primitives/vec-len v))";
const INDEPENDENT_USE_CONCRETE: &str =
    "(let [v :(primitives/Vec primitives/Int) (value 1)] (primitives/vec-len v))";
const INT_USE: Type = Type::Int;

fn int_fn() -> Type {
    Type::Fn(vec![], Box::new(INT_USE))
}

// spec: spec/07-traits.md §7.1.5, spec/03-types.md §3.5.2; design
// typecheck/traits.md §3 step 8 (matrix row 1) — a concrete receiver whose
// result is independent of its pending work: both consumers instantiate it.
#[test]
fn deferral_concrete_receiver_independent_result() {
    for later in [false, true] {
        let (method, use_, _) =
            deferral_cell(CONCRETE, INDEPENDENT, INDEPENDENT_USE_CONCRETE, later)
                .unwrap_or_else(|e| panic!("later={later}: {e}"));
        let Type::Fn(params, _) = &method.ty else {
            panic!("later={later}: {method:?}")
        };
        assert_eq!(params, &vec![Type::Int], "later={later}");
        assert_eq!(use_.ty, int_fn(), "later={later}");
    }
}

// spec: spec/07-traits.md §7.1.5, spec/05-definitions.md §5.1.2; traits.md §3
// step 8 (row 2) — a concrete receiver whose result a closed item decides
// settles concrete at the drain's clause.
#[test]
fn deferral_concrete_receiver_result_decided_by_a_closed_item() {
    for later in [false, true] {
        let (method, use_, _) = deferral_cell(CONCRETE, "(pick 1)", "(value 1)", later)
            .unwrap_or_else(|e| panic!("later={later}: {e}"));
        assert!(method.type_vars.is_empty(), "later={later}: {method:?}");
        assert_eq!(
            method.ty,
            Type::Fn(vec![Type::Int], Box::new(Type::Int)),
            "later={later}"
        );
        assert_eq!(use_.ty, int_fn(), "later={later}");
    }
}

// spec: spec/07-traits.md §7.1.5, spec/03-types.md §3.11.3; traits.md §3 step
// 8 (row 3) — a generic receiver with an independent result is a template
// before the harvest, so each consumer's instance is minted.
#[test]
fn deferral_generic_receiver_independent_result() {
    for later in [false, true] {
        let (method, use_, instances) =
            deferral_cell(GENERIC, INDEPENDENT, INDEPENDENT_USE_GENERIC, later)
                .unwrap_or_else(|e| panic!("later={later}: {e}"));
        assert_eq!(method.type_vars.len(), 1, "later={later}: {method:?}");
        assert_eq!(use_.ty, int_fn(), "later={later}");
        assert_eq!(instances, 1, "later={later}: the consumer's instance");
    }
}

// spec: spec/07-traits.md §7.1.5, spec/03-types.md §3.5.2; traits.md §3 step 8
// (row 4; S127 evidence delta §19.57) — a generic receiver whose result a
// closed item decides: the receiver stays quantified and the result is the
// drain's `Int`, so either consumer derives its instance.
#[test]
fn deferral_generic_receiver_result_decided_by_a_closed_item() {
    for later in [false, true] {
        let (method, use_, instances) =
            deferral_cell(GENERIC, "(pick 1)", "(value (Some 1))", later)
                .unwrap_or_else(|e| panic!("later={later}: {e}"));
        assert_eq!(method.type_vars.len(), 1, "later={later}: {method:?}");
        let Type::Fn(_, result) = &method.ty else {
            panic!("later={later}: {method:?}")
        };
        assert_eq!(**result, Type::Int, "later={later}: {method:?}");
        assert_eq!(use_.ty, int_fn(), "later={later}");
        assert_eq!(instances, 1, "later={later}: the consumer's instance");
    }
}

// spec: spec/07-traits.md §7.1.5, spec/03-types.md §3.5.2; traits.md §3 step 8
// (row 4 control) — the annotated result pins the clause without the drain.
#[test]
fn deferral_generic_receiver_annotated_result_control() {
    for later in [false, true] {
        let (method, use_, instances) = deferral_cell(
            GENERIC,
            ":primitives/Int (pick 1)",
            "(value (Some 1))",
            later,
        )
        .unwrap_or_else(|e| panic!("later={later}: {e}"));
        assert_eq!(method.type_vars.len(), 1, "later={later}: {method:?}");
        assert_eq!(use_.ty, int_fn(), "later={later}");
        assert_eq!(instances, 1, "later={later}: the consumer's instance");
    }
}

// spec: spec/07-traits.md §7.1.5, spec/03-types.md §3.11.3; traits.md §3 step
// 8 (row 5) — a generic receiver whose result an open item decides: the
// result is fresh per use and each instance's recheck decides it.
#[test]
fn deferral_generic_receiver_result_decided_by_an_open_item() {
    for later in [false, true] {
        let (method, use_, instances) = deferral_cell(
            GENERIC,
            "(h self)",
            "(match (value (Some 1)) [None 0 (Some n) (primitives/add-i64 n 1)])",
            later,
        )
        .unwrap_or_else(|e| panic!("later={later}: {e}"));
        assert!(!method.type_vars.is_empty(), "later={later}: {method:?}");
        assert_eq!(use_.ty, int_fn(), "later={later}");
        assert_eq!(instances, 1, "later={later}: the consumer's instance");
    }
}

/// Check `source` in `test` and return the refusal's message.
fn refusal_message(source: &str) -> String {
    let mut tc = tc_with_prims();
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    match tc.check_program_self(&forms) {
        Ok(_) => panic!("refused: {source}"),
        Err(error) => error.message().to_string(),
    }
}

const PICK_AND_OPT: &str = "(deftype (Opt a) None (Some [:a v]))\n\
     (defn pick ([:primitives/Int x] 41) ([:primitives/Bool x] 73))\n";

// spec: spec/07-traits.md §7.1.5 (an overload that cannot be selected at a
// generic implementation's target type is refused at the implementation); S127
// evidence delta §19.60 — the cluster drain's refusal inside a held method's
// body names the trait, the method and the implementing type, for an
// inherited default and for a written method alike.
#[test]
fn a_drain_refusal_in_an_impl_body_names_the_impl_and_method() {
    let mut failures = Vec::new();
    for (form, source) in [
        (
            "inherited",
            "(deftrait T (req [self] self) (value [self] (match self [None 0 (Some x) (pick x)])))\n\
             (impl T (Opt a) (defn req [x] x))",
        ),
        (
            "written",
            "(deftrait T (value [self] primitives/Int))\n\
             (impl T (Opt a) (defn value [o] (match o [None 0 (Some x) (pick x)])))",
        ),
    ] {
        let message = refusal_message(&format!("{PICK_AND_OPT}{source}"));
        if !message.starts_with(
            "impl of trait `T` for `test/Opt`: method `value` does not conform: \
             ambiguous call to 'pick'",
        ) {
            failures.push(format!("{form}: {message}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// spec: spec/07-traits.md §7.1.5; S127 evidence delta §19.60 (negative leg) —
// a drain refusal outside every implementation body keeps its own message,
// even beside a held method.
#[test]
fn a_drain_refusal_outside_impl_bodies_is_not_attributed_to_an_impl() {
    let message = refusal_message(&format!(
        "{PICK_AND_OPT}(deftrait T (value [self] (pick 1)))\n\
         (impl T (Opt a))\n\
         (defn f [x] (pick x))"
    ));
    assert!(message.starts_with("ambiguous call to 'pick'"), "{message}");
}

// spec: spec/07-traits.md §7.1.5; S127 evidence delta §19.62 — with two
// implementations held in one cluster, a drain refusal in the second one's
// body names the second's trait, type and method, never the first's.
#[test]
fn a_drain_refusal_names_the_held_method_whose_body_it_is_in() {
    let message = refusal_message(&format!(
        "{PICK_AND_OPT}(deftrait S (size [self] (pick 1)))\n\
         (impl S primitives/Int)\n\
         (deftrait T (req [self] self) (value [self] (match self [None 0 (Some x) (pick x)])))\n\
         (impl T (Opt a) (defn req [x] x))"
    ));
    assert!(
        message.starts_with(
            "impl of trait `T` for `test/Opt`: method `value` does not conform: \
             ambiguous call to 'pick'"
        ),
        "{message}"
    );
}

/// The published body of `name` in `test`, with every node's annotations.
fn published_body(tc: &crate::checker::test_support::TestFixture, name: &str) -> DefnVariant {
    let table = tc
        .modules
        .get(&ModuleFullPath::from("test"))
        .expect("module");
    let callable = table
        .get(name)
        .and_then(|binding| binding.callable().cloned())
        .unwrap_or_else(|| panic!("{name} is registered"));
    match callable.arm.life {
        Life::Concrete { ast: Some(ast), .. } => ast,
        Life::Template {
            body: cranelisp_types::TemplateBody::Ast(ast),
            ..
        } => ast,
        other => panic!("{name} has no checked body: {other:?}"),
    }
}

/// Every span in `expr`, nodes and patterns and arms alike.
fn every_span(expr: &Expr, spans: &mut Vec<Span>) {
    spans.push(expr.span());
    if let Expr::Match { arms, .. } = expr {
        for arm in arms {
            spans.push(arm.span);
            spans.push(match &arm.pattern {
                cranelisp_types::Pattern::Constructor { span, .. }
                | cranelisp_types::Pattern::Wildcard { span }
                | cranelisp_types::Pattern::Var { span, .. } => *span,
            });
        }
    }
    crate::program::for_each_child_expr(expr, |child| every_span(child, spans));
}

/// The callee each `eq2` call in `expr` was resolved to.
fn eq2_callees(expr: &Expr, callees: &mut Vec<String>) {
    if let Expr::Apply {
        callee,
        resolved_call,
        ..
    } = expr
        && matches!(callee.as_ref(), Expr::Var { name, .. } if name.as_ref() == "eq2")
    {
        callees.push(format!("{resolved_call:?}"));
    }
    crate::program::for_each_child_expr(expr, |child| eq2_callees(child, callees));
}

const EQ2: &str = "(deftrait E (eq2 [a b] primitives/Bool) \
                   (ne2 [a b] :primitives/Bool (if (eq2 a b) false true)))\n";

// spec: spec/07-traits.md §7.1.5; design typecheck/traits.md §4.2; S127
// evidence delta §19.68 — two concrete implementations inheriting one default
// in one cluster each get a copy with its own node identity: each copy's call
// is resolved to its own implementation's sibling, and the copies share no
// span.
#[test]
fn inherited_copies_in_one_cluster_call_their_own_siblings() {
    let mut tc = tc_with_prims();
    let source = format!(
        "{EQ2}(impl E primitives/Bool (defn eq2 [a b] true))\n\
         (impl E primitives/Int (defn eq2 [a b] false))"
    );
    let forms =
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(&source).expect("parse"))
            .expect("build");
    tc.check_program_self(&forms).expect("the cluster checks");
    let mut spans = Vec::new();
    for target in ["Bool", "Int"] {
        let body = published_body(&tc, &format!("E.ne2$primitives/{target}$test"));
        let mut callees = Vec::new();
        eq2_callees(&body.body, &mut callees);
        assert_eq!(callees.len(), 1, "{target}: {callees:?}");
        assert!(
            callees[0].contains(&format!("E.eq2$primitives/{target}$test")),
            "{target}'s copy calls its own `eq2`: {}",
            callees[0]
        );
        let mut own = Vec::new();
        every_span(&body.body, &mut own);
        spans.push(own);
    }
    let first: std::collections::HashSet<Span> = spans[0].iter().copied().collect();
    let shared: Vec<&Span> = spans[1]
        .iter()
        .filter(|span| first.contains(span))
        .collect();
    assert!(shared.is_empty(), "the copies share spans: {shared:?}");
}

// spec: spec/07-traits.md §7.1.5; traits.md §4.2; S127 evidence delta §19.69
// item 3 — each copy's recorded expression types are its own: a default's
// local is `Int` in the `Int` copy and `String` in the `String` copy.
#[test]
fn inherited_copies_in_one_cluster_record_their_own_types() {
    let mut tc = tc_with_prims();
    let source = "(deftrait E (eq2 [a b] primitives/Bool) \
                  (ne2 [a b] :primitives/Bool (let [y a] (eq2 y b))))\n\
                  (impl E primitives/Int (defn eq2 [a b] true))\n\
                  (impl E primitives/String (defn eq2 [a b] true))";
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    tc.check_program_self(&forms).expect("the cluster checks");
    for (target, expected) in [("Int", Type::Int), ("String", Type::String)] {
        let body = published_body(&tc, &format!("E.ne2$primitives/{target}$test"));
        let mut binding = None;
        fn find_let(expr: &Expr, out: &mut Option<Option<Type>>) {
            if let Expr::Let { bindings, .. } = expr {
                *out = Some(bindings[0].1.inferred_type().cloned());
            }
            crate::program::for_each_child_expr(expr, |child| find_let(child, out));
        }
        find_let(&body.body, &mut binding);
        assert_eq!(
            binding.flatten(),
            Some(expected),
            "{target}: the local `y` has its own copy's type"
        );
    }
}

// spec: spec/07-traits.md §7.1.5; traits.md §4.2 — a type error inside an
// inherited copy is reported where the default is written, not at the copy's
// synthetic position, with the implementation and method named.
#[test]
fn an_error_in_an_inherited_copy_is_located_at_the_template() {
    let mut tc = tc_with_prims();
    let trait_src = "(deftrait E (eq2 [a b] primitives/Bool) \
                     (ne2 [a b] :primitives/Bool (primitives/add-i64 a true)))";
    let source = format!("{trait_src}\n(impl E primitives/Int (defn eq2 [a b] true))");
    let forms =
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(&source).expect("parse"))
            .expect("build");
    let error = tc
        .check_program_self(&forms)
        .expect_err("the inherited copy does not conform");
    let span = error.span();
    let default_start = trait_src.find("(primitives/add-i64").expect("default body") as u32;
    assert!(
        span.start >= default_start && span.end <= trait_src.len() as u32,
        "located in the written default ({default_start}..{}): {span:?} {}",
        trait_src.len(),
        error.message()
    );
    assert!(
        error.message().contains("`E`") && error.message().contains("`ne2`"),
        "{}",
        error.message()
    );
}
