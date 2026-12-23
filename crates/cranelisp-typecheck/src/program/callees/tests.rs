//! Per-submodule tests for `program/callees.rs` — the S101 `Def.callees`
//! completeness contract (`crates/cranelisp-typecheck/AGENTS.md`, FIXME
//! 0470/0472): every statically-resolved user-fn reference, call- AND
//! value-position, at every body-check seam. Split from the pooled
//! `program/tests.rs` (FIXME 0722).

use super::*;
use cranelisp_types::ReferenceScope;

use crate::program::test_support::*;

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 1(a) — a plain
//   fully-applied direct call to a single-sig concrete user fn records the
//   caller→callee edge (the 0470 headline gap: this was EMPTY before).
#[test]
fn callees_records_direct_call_to_user_fn() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn callee [:primitives/Int x] :primitives/Int x)\n\
         (defn c [:primitives/Int x] :primitives/Int (callee x))",
    );
    assert!(
        callees_of(&tc, "test", "c").contains(&fq_sym("test", "callee")),
        "direct call must record the callee edge; got {:?}",
        callees_of(&tc, "test", "c"),
    );
}

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 1(b) — a user fn
//   passed as a HOF argument (value position) records the edge; the HOF
//   call itself also records its (call-position) edge.
#[test]
fn callees_records_fn_as_value_hof_argument() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn callee [:primitives/Int x] :primitives/Int x)\n\
         (defn hof [f :primitives/Int x] :primitives/Int (f x))\n\
         (defn c [:primitives/Int x] :primitives/Int (hof callee x))",
    );
    let edges = callees_of(&tc, "test", "c");
    assert!(
        edges.contains(&fq_sym("test", "callee")),
        "fn-as-value HOF argument must record the callee edge; got {edges:?}",
    );
    assert!(
        edges.contains(&fq_sym("test", "hof")),
        "the HOF call itself must record a call-position edge; got {edges:?}",
    );
}

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 1(c) — a user fn
//   returned as a bare value records the edge.
#[test]
fn callees_records_fn_as_value_returned() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn callee [:primitives/Int x] :primitives/Int x)\n\
         (defn c [] callee)",
    );
    assert!(
        callees_of(&tc, "test", "c").contains(&fq_sym("test", "callee")),
        "returned fn-as-value must record the callee edge; got {:?}",
        callees_of(&tc, "test", "c"),
    );
}

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 1(d) — a user fn
//   stored in a container literal records the edge.
#[test]
fn callees_records_fn_as_value_stored_in_container() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn callee [:primitives/Int x] :primitives/Int x)\n\
         (defn c [] [callee])",
    );
    assert!(
        callees_of(&tc, "test", "c").contains(&fq_sym("test", "callee")),
        "container-stored fn-as-value must record the callee edge; got {:?}",
        callees_of(&tc, "test", "c"),
    );
}

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 1(e) — a curried
//   partial application records the edge to the curried target.
#[test]
fn callees_records_curried_partial_application() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn callee2 [:primitives/Int a :primitives/Int b] :primitives/Int (add-i64 a b))\n\
         (defn c [:primitives/Int x] :primitives/Int ((callee2 x) x))",
    );
    assert!(
        callees_of(&tc, "test", "c").contains(&fq_sym("test", "callee2")),
        "curried partial application must record the target edge; got {:?}",
        callees_of(&tc, "test", "c"),
    );
}

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 1(f) — a reference
//   inside a nested lambda attributes the edge to the ENCLOSING defn (the
//   L-R2 carrier shape).
#[test]
fn callees_records_reference_inside_nested_lambda() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn callee [:primitives/Int x] :primitives/Int x)\n\
         (defn c [] (fn [x] (callee x)))",
    );
    assert!(
        callees_of(&tc, "test", "c").contains(&fq_sym("test", "callee")),
        "a nested-lambda reference must attribute the edge to the enclosing \
         defn; got {:?}",
        callees_of(&tc, "test", "c"),
    );
}

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 1(g) — a
//   qualified cross-module reference records the edge with the DEFINING
//   module's FQ identity.
#[test]
fn callees_records_qualified_cross_module_reference() {
    let mut tc = tc_with_prims();
    let util = ModuleFullPath::from("util");
    tc.set_current_module(util.clone());
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    check_src(
        &mut tc,
        "(defn ucallee [:primitives/Int x] :primitives/Int x)",
    );
    tc.set_current_module(ModuleFullPath::from("test"));
    check_src(
        &mut tc,
        "(defn c [:primitives/Int x] :primitives/Int (util/ucallee x))",
    );
    assert!(
        callees_of(&tc, "test", "c").contains(&fq_sym("util", "ucallee")),
        "qualified cross-module call must record the (util, ucallee) edge; \
         got {:?}",
        callees_of(&tc, "test", "c"),
    );
}

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 1(g) (companion) —
//   an IMPORTED bare-name reference chain-follows to the defining module:
//   the edge is (util, ucallee), NOT (test, ucallee).
#[test]
fn callees_records_imported_bare_name_at_home_module() {
    let mut tc = tc_with_prims();
    let util = ModuleFullPath::from("util");
    tc.set_current_module(util.clone());
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    check_src(
        &mut tc,
        "(defn ucallee [:primitives/Int x] :primitives/Int x)",
    );
    tc.set_current_module(ModuleFullPath::from("test"));
    seed_specific_import(&mut tc, &util, &["ucallee"]);
    check_src(
        &mut tc,
        "(defn c [:primitives/Int x] :primitives/Int (ucallee x))",
    );
    let edges = callees_of(&tc, "test", "c");
    assert!(
        edges.contains(&fq_sym("util", "ucallee")),
        "imported bare-name call must chain-follow to the HOME module; \
         got {edges:?}",
    );
    assert!(
        !edges.contains(&fq_sym("test", "ucallee")),
        "the edge must NOT be recorded against the importing module; \
         got {edges:?}",
    );
}

// spec: design/typecheck/ownership-inference.md §15.5 (FIXME 0621) — a
//   RENAMED import `[lib [foo as bar]]` records the callees edge under the
//   SOURCE storage key `lib/foo` (`resolved.storage_fq()`), NOT the written
//   alias `lib/bar` (`resolved.fq`, composed from the alias spelling — no
//   such entry exists). Same storage-key discipline the `var_refs`
//   (S114 carrier flip — was `resolved_targets`) carrier already uses; both
//   feeds now agree by the schema-20 flip.
#[test]
fn callees_records_renamed_import_by_storage_key() {
    let mut tc = tc_with_prims();
    // `foo` (0-arg user fn) lives in module `lib`.
    tc.set_current_module(ModuleFullPath::from("lib"));
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    check_src(&mut tc, "(defn foo [] 0)");
    // Back in `test`: import `foo` RENAMED to `bar`, then call `(bar)`.
    tc.set_current_module(ModuleFullPath::from("test"));
    tc.symbol_table_mut()
        .expose_candidate(
            Symbol::from("bar"),
            FQSymbol {
                module: ModuleFullPath::from("lib"),
                symbol: Symbol::from("foo"),
            },
            Visibility::Public,
        )
        .unwrap();
    check_src(&mut tc, "(defn use-bar [] (bar))");
    let edges = callees_of(&tc, "test", "use-bar");
    assert!(
        edges.contains(&fq_sym("lib", "foo")),
        "renamed-import call must record the SOURCE storage key lib/foo; got {edges:?}",
    );
    assert!(
        !edges.contains(&fq_sym("lib", "bar")) && !edges.contains(&fq_sym("test", "bar")),
        "the callees edge must NOT be the written alias `bar`; got {edges:?}",
    );
}

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 2(a) — a SHADOWED
//   name (fn param, let binding) records NO edge to the same-named
//   module-level fn.
#[test]
fn callees_neg_shadowed_name_records_no_edge() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn callee [:primitives/Int x] :primitives/Int x)\n\
         (defn c [callee :primitives/Int x] :primitives/Int (callee x))\n\
         (defn c2 [:primitives/Int x] :primitives/Int\n\
           (let [callee (fn [y] (add-i64 y 0))] (callee x)))",
    );
    assert!(
        !callees_of(&tc, "test", "c").contains(&fq_sym("test", "callee")),
        "a param-shadowed name must record no module edge; got {:?}",
        callees_of(&tc, "test", "c"),
    );
    assert!(
        !callees_of(&tc, "test", "c2").contains(&fq_sym("test", "callee")),
        "a let-shadowed name must record no module edge; got {:?}",
        callees_of(&tc, "test", "c2"),
    );
}

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 2(b) — primitives
//   and special forms record NO user-fn edge (BuiltinFn deliberately
//   skipped: always available, no codegen dependency).
#[test]
fn callees_neg_primitives_and_special_forms_record_no_edge() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn c [:primitives/Int x] :primitives/Int\n\
           (if (lt-i64 x 1) (add-i64 x x) x))",
    );
    assert!(
        callees_of(&tc, "test", "c").is_empty(),
        "primitive calls + special forms must record no edges; got {:?}",
        callees_of(&tc, "test", "c"),
    );
}

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 2(b)/(c) — a
//   non-UserFn `Def` kind records no edge. Probed with a Constructor (the
//   constructible case); the same `DefKind::UserFn` gate excludes
//   `DefKind::Macro` entries — macro USES never reach typecheck (expanded
//   upstream), so macro edges ride their own channel (save.rs macro
//   partition), and a macro name can never enter `callees` here.
#[test]
fn callees_neg_constructor_reference_records_no_edge() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(deftype Box [:primitives/Int v])\n\
         (defn c [] (Box 1))",
    );
    assert!(
        !callees_of(&tc, "test", "c")
            .iter()
            .any(|e| e.symbol.as_ref() == "Box"),
        "a constructor reference must record no user-fn edge; got {:?}",
        callees_of(&tc, "test", "c"),
    );
}

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 2(d) — unrelated
//   fns sharing a module record no edge to each other (the L-R3(b)
//   exactness negative at the unit grain).
#[test]
fn callees_neg_unrelated_siblings_record_no_edges() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn a [:primitives/Int x] :primitives/Int x)\n\
         (defn b [:primitives/Int x] :primitives/Int (add-i64 x 1))",
    );
    assert!(
        callees_of(&tc, "test", "a").is_empty(),
        "unrelated `a` must have no edges; got {:?}",
        callees_of(&tc, "test", "a"),
    );
    assert!(
        callees_of(&tc, "test", "b").is_empty(),
        "unrelated `b` must have no edges; got {:?}",
        callees_of(&tc, "test", "b"),
    );
}

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 3 — uniformity:
//   call-position and value-position references record the SAME
//   `Vec<FQSymbol>` carrier; consumers cannot distinguish them
//   (design/int/session-transaction.md §3.2 — sound at stage M because
//   every ABI change is a type change, which breaks value uses too).
#[test]
fn callees_uniform_carrier_for_call_and_value_position() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn callee [:primitives/Int x] :primitives/Int x)\n\
         (defn call-pos [:primitives/Int x] :primitives/Int (callee x))\n\
         (defn value-pos [] callee)",
    );
    assert_eq!(
        callees_of(&tc, "test", "call-pos"),
        callees_of(&tc, "test", "value-pos"),
        "call-position and value-position edges must be indistinguishable \
         in the carrier",
    );
    assert_eq!(
        callees_of(&tc, "test", "call-pos"),
        vec![fq_sym("test", "callee")],
    );
}

// spec: design/typecheck/checked-body-publication.md §7.1 — a late
// fn-value mono rewrite refines the exact checked body's callee vector before
// its single publication window.
#[test]
fn callees_records_late_fn_value_mono_instance() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn iden [x] x)\n\
         (defn call1 [f x] (f x))\n\
         (defn use1 [] (call1 iden 5))",
    );
    let edges = callees_of(&tc, "test", "use1");
    assert!(
        edges.contains(&fq_sym(
            "test",
            "(test/iden [primitives/Int] primitives/Int)",
        )),
        "the final callee set must include the fn-value's minted instance; got {edges:?}",
    );
}

// spec: design/arch/fixmes/0472 + tests/plan/s101-coverage-postmortem.md
//   §2.1 (impl-method-caller row) — a trait-impl method body checked at the
//   Pass-1 seam (`check_impl_method`, outside the Pass-2 per-form delta)
//   must STILL record its statically-resolved user-fn references on the
//   mangled entry. Before the cure: `Sizey.bump$Int/Def.callees = []`
//   (the recorder fired but every Pass-2 snapshot preceded its spans).
//   tests/plan/s121-test-plan.md §3.8 CA-1.
#[test]
fn callees_records_impl_method_body_reference() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn helper [:primitives/Int x] :primitives/Int x)",
    );

    // (deftrait Sizey [a] (defn bump [self] Int))
    let decl = crate::traits::test_helpers::parse_trait_decl("(deftrait Sizey (bump [self] Int))");
    tc.register_trait_decl_self(&decl).unwrap();

    // (impl Sizey Int (defn bump [a] (helper a))) — the body calls the
    // module-level user fn `helper`. Distinct spans: the recorder is
    // span-keyed, so synthetic-span collisions would mask the reference.
    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from("Sizey"),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("bump"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("a"), None)],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("helper"), Span::new(900, 906))),
                    args: vec![Expr::var(Symbol::from("a"), Span::new(907, 908))],
                    span: Span::new(899, 909),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: Span::new(890, 910),
            }],
            visibility: Visibility::Public,
            span: Span::new(890, 910),
        }],
        span: Span::new(880, 911),
    };
    tc.register_trait_impl_self(&impl_).unwrap();

    assert_eq!(
        callees_of(&tc, "test", "Sizey.bump$primitives/Int$test"),
        vec![fq_sym("test", "helper")],
        "the impl body and its exact canonical callees publish atomically",
    );
}

// spec: design/arch/fixmes/0472 — the DEFAULT-method seam shares the
//   impl-method writeback; a synthesized default body (checked under the
//   trait's DEFINING module, D1/S86) records its user-fn references on
//   the mangled entry, with the FQ resolved in the trait-home context.
//   tests/plan/s121-test-plan.md §3.8 CA-1.
#[test]
fn callees_records_default_method_body_reference() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn dhelper [:primitives/Int x] :primitives/Int x)",
    );

    // (deftrait Doubly [a]
    //   (defn req [self] Self)
    //   (defn dbl [a] Int (dhelper a)))   ; default body calls dhelper
    let decl = crate::traits::test_helpers::parse_trait_decl(
        "(deftrait Doubly (req [self] self) (dbl [a] :Int (dhelper a)))",
    );
    tc.register_trait_decl_self(&decl).unwrap();

    // (impl Doubly Int (defn req [a] a)) — omits `dbl`, forcing default
    // synthesis + body check through the same writeback seam.
    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from("Doubly"),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("req"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("a"), None)],
                body: Expr::var(Symbol::from("a"), Span::new(940, 941)),
                span: Span::new(935, 942),
            }],
            visibility: Visibility::Public,
            span: Span::new(935, 942),
        }],
        span: Span::new(930, 943),
    };
    tc.register_trait_impl_self(&impl_).unwrap();

    assert_eq!(
        callees_of(&tc, "test", "Doubly.dbl$primitives/Int$test"),
        vec![fq_sym("test", "dhelper")],
        "the default body and its exact canonical callees publish atomically",
    );
}

// spec: design/typecheck/checked-body-publication.md §5;
//   tests/plan/s121-test-plan.md §3.8 CA-1.
#[test]
fn callees_records_hkt_impl_method_body_reference() {
    let mut tc = tc_with_prims();
    check_src(&mut tc, "(defn hhelper [:Int x] :Int x)");
    tc.register_type_def_self(
        &TypeName::from("HOption"),
        &None,
        &[Symbol::from("a")],
        &[cranelisp_types::ConstructorDef {
            name: Symbol::from("HNone"),
            docstring: None,
            fields: vec![],
            span: Span::SYNTHETIC,
        }],
        Visibility::Public,
        Span::SYNTHETIC,
    )
    .unwrap();
    let decl = crate::traits::test_helpers::parse_trait_decl(
        "(deftrait (HCall f) (hcall [:(f a) x] Int))",
    );
    tc.register_trait_decl_self(&decl).unwrap();
    let impl_ = TraitImpl {
        head_con_var: Some(Symbol::from("f")),
        trait_name: cranelisp_types::TraitRef::new(
            None,
            TraitName::from("HCall"),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Applied(
            cranelisp_types::TypeRef::new(None, TypeName::from("HCall"), ReferenceScope::Enclosing),
            vec![TypeExpr::Named(cranelisp_types::TypeRef::new(
                None,
                TypeName::from("HOption"),
                ReferenceScope::Enclosing,
            ))],
        ),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("hcall"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("x"), None)],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("hhelper"), Span::new(970, 977))),
                    args: vec![Expr::IntLit {
                        value: 1,
                        span: Span::new(978, 979),
                        inferred_type: None,
                    }],
                    span: Span::new(969, 980),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: Span::new(960, 981),
            }],
            visibility: Visibility::Public,
            span: Span::new(960, 981),
        }],
        span: Span::new(950, 982),
    };
    tc.register_trait_impl_self(&impl_).unwrap();
    assert_eq!(
        callees_of(&tc, "test", "HCall.hcall$test/HOption$test"),
        vec![fq_sym("test", "hhelper")],
        "the HKT body and its exact canonical callees publish atomically",
    );
}

// spec: design/typecheck/checked-body-publication.md §5;
//   tests/plan/s121-test-plan.md §3.8 CA-2.
#[test]
fn default_sig_dispatch_callee_keeps_trait_home_module() {
    let mut tc = tc_with_prims();
    let trait_home = ModuleFullPath::from("traits-home");
    tc.set_current_module(trait_home.clone());
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    check_src(&mut tc, "(defn pick ([:Int x] x) ([:String x] x))");
    let decl = crate::traits::test_helpers::parse_trait_decl(
        "(deftrait HomeDefault (req [self] self) (choose [x] :Int (pick x)))",
    );
    tc.register_trait_decl_self(&decl).unwrap();

    tc.set_current_module(ModuleFullPath::from("test"));
    let impl_ = TraitImpl {
        head_con_var: None,
        trait_name: cranelisp_types::TraitRef::new(
            Some(trait_home.clone()),
            TraitName::from("HomeDefault"),
            ReferenceScope::Enclosing,
        ),
        target: TypeExpr::Named(cranelisp_types::TypeRef::new(
            None,
            TypeName::from("Int"),
            ReferenceScope::Enclosing,
        )),
        type_constraints: vec![],
        methods: vec![Defn {
            name: Symbol::from("req"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("x"), None)],
                body: Expr::var(Symbol::from("x"), Span::new(990, 991)),
                span: Span::new(985, 992),
            }],
            visibility: Visibility::Public,
            span: Span::new(985, 992),
        }],
        span: Span::new(980, 993),
    };
    // Through the cluster entry: the default body's overload call joins the
    // cluster's finalize drain (defect 1074), and its callee harvest takes
    // that late resolution.
    tc.check_program_self(&[TopLevel::TraitImpl(impl_)])
        .unwrap();
    assert_eq!(
        callees_of(&tc, "test", "HomeDefault.choose$primitives/Int$traits-home"),
        vec![FQSymbol {
            module: trait_home,
            symbol: Symbol::from("pick"),
        }],
        "default-body SigDispatch must retain the authored overload owner",
    );
}

// spec: tests/plan/s101-coverage-postmortem.md §2.1 item 1(e)/(g) (F4
//   sibling, /review S101) — a curried partial application of an IMPORTED
//   fn records the recorder's HOME-module edge. Pins the dual-channel
//   cover: the AutoCurry `ResolvedCall` channel stamps `current_module`
//   (the pre-existing Step-5 approximation), so the recorder's
//   chain-followed home edge is what makes the reverse index reach the
//   defining module.
#[test]
fn callees_records_cross_module_curried_imported_fn_at_home() {
    let mut tc = tc_with_prims();
    let util = ModuleFullPath::from("util");
    tc.set_current_module(util.clone());
    seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
    check_src(
        &mut tc,
        "(defn ucallee2 [:primitives/Int a :primitives/Int b] :primitives/Int (add-i64 a b))",
    );
    tc.set_current_module(ModuleFullPath::from("test"));
    seed_specific_import(&mut tc, &util, &["ucallee2"]);
    check_src(
        &mut tc,
        "(defn c [:primitives/Int x] :primitives/Int ((ucallee2 x) x))",
    );
    let edges = callees_of(&tc, "test", "c");
    assert!(
        edges.contains(&fq_sym("util", "ucallee2")),
        "curried imported fn must record the recorder's home-module edge; \
         got {edges:?}",
    );
}

// Self-edge disposition (FIXME 0470: "may be recorded or skipped — pick
// whichever is cheaper and document it"). SKIPPED is the structural
// outcome and the cheap choice: `check_defn_body` binds the recursion
// name as a LOCAL (`mono(fn_type)`), so the local-shadow gate in
// `record_user_fn_ref` never sees a module reference — zero extra checks.
// The transaction's SCC condensation is indifferent, and
// `save.rs::dependency_sort` filters self-edges anyway.
// spec: design/int/session-transaction.md §3.2
#[test]
fn callees_skips_recursive_self_edge() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn r [:primitives/Int x] :primitives/Int\n\
           (if (lt-i64 x 1) x (r (sub-i64 x 1))))",
    );
    assert!(
        !callees_of(&tc, "test", "r").contains(&fq_sym("test", "r")),
        "recursion records NO self-edge (documented disposition: the \
         recursion name is a local binding); got {:?}",
        callees_of(&tc, "test", "r"),
    );
}

// =====================================================================
// FIXME 0488 — generic-fn missing monomorphisation (typecheck-side)
// Unit shapes per `tests/plan/0488-isolation.md` §"Unit-test shapes".
// =====================================================================

// ---- FD1: a call of a family is an edge to the family ----
// (`design/typecheck/typecheck.md` §12, rows FD-a to FD-i.)

/// Every callee a binding holds: a callable's, or each clause's of a family,
/// as `src/callee_edges.rs::binding_callees` reads them.
fn fd_callees(tc: &TestFixture, module: &str, name: &str) -> Vec<String> {
    let guard = tc
        .modules
        .get(&ModuleFullPath::from(module))
        .expect("module exists");
    let binding = guard
        .get(name)
        .unwrap_or_else(|| panic!("`{name}` not found in module `{module}`"));
    let lives: Vec<&cranelisp_types::Life<_>> = match &binding.declaration {
        cranelisp_types::Decl::Callable(callable) => vec![&callable.arm.life],
        cranelisp_types::Decl::Overloaded(family) => {
            family.arms.iter().map(|arm| &arm.callable.life).collect()
        }
        _ => Vec::new(),
    };
    lives
        .into_iter()
        .flat_map(|life| match life {
            cranelisp_types::Life::Template { callees, .. }
            | cranelisp_types::Life::Concrete { callees, .. } => callees.to_vec(),
            _ => Vec::new(),
        })
        .map(|fq| fq.to_string())
        .collect()
}

const FD_PICK: &str = "(defn pick ([x] x) ([x y] y))\n";

/// `pick` checked in module `m`.
fn fd_pick_in_m(tc: &mut TestFixture) {
    tc.set_current_module(ModuleFullPath::from("m"));
    check_src(tc, FD_PICK);
    tc.set_current_module(ModuleFullPath::from("test"));
}

// spec: design/typecheck/typecheck.md §12 (FD1), row FD-a — a generic caller
// of a generic family holds the family; its instance holds nothing.
#[test]
fn fd_a_a_generic_caller_holds_the_family() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        &format!("{FD_PICK}(defn wrap [x] (pick x x))\n(defn u [] (wrap 1))"),
    );
    assert_eq!(fd_callees(&tc, "test", "wrap"), ["test/pick"]);
    assert_eq!(
        fd_callees(&tc, "test", "(test/wrap [primitives/Int] primitives/Int)"),
        Vec::<String>::new()
    );
}

// spec: design/typecheck/typecheck.md §12 (FD1), row FD-b — an imported
// family: the edge names its home.
#[test]
fn fd_b_an_imported_family() {
    let mut tc = tc_with_prims();
    fd_pick_in_m(&mut tc);
    seed_specific_import(&mut tc, &ModuleFullPath::from("m"), &["pick"]);
    // Checked as a session checks a cluster: `check_forms` loads the
    // imported family on demand, which the fixture's direct check does not.
    let entries = cranelisp_frontend::parse("(defn wrap [x] (pick x x))")
        .expect("parse")
        .iter()
        .flat_map(|sexp| cranelisp_frontend::build_form(sexp).expect("build"))
        .collect();
    crate::check_forms(
        entries,
        &mut crate::SymbolTableAccess::live(&tc.modules, ModuleFullPath::from("test")),
        &tc.modules,
        &tc.module_aliases,
        &tc.prelude_fallback,
    )
    .unwrap_or_else(|error| panic!("refused: {error:?}"));
    assert_eq!(fd_callees(&tc, "test", "wrap"), ["m/pick"]);
}

// spec: design/typecheck/typecheck.md §12 (FD1), row FD-c — the family
// written in full, not imported.
#[test]
fn fd_c_a_family_written_in_full() {
    let mut tc = tc_with_prims();
    fd_pick_in_m(&mut tc);
    check_src(&mut tc, "(defn wrap [x] (m/pick x x))");
    assert_eq!(fd_callees(&tc, "test", "wrap"), ["m/pick"]);
}

// spec: design/typecheck/typecheck.md §12 (FD1), row FD-d — the family as a
// value: the language refuses it, and the row asserts that outcome only.
#[test]
fn fd_d_the_family_as_a_value() {
    let mut tc = tc_with_prims();
    let source = format!("{FD_PICK}(defn wrap [x] (let [f pick] (f x x)))");
    let forms =
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(&source).expect("parse"))
            .expect("build");
    // The language refuses a family as a value: that is the outcome.
    let message = tc
        .check_program_self(&forms)
        .map(|_| ())
        .expect_err("a family as a value is refused")
        .message()
        .to_string();
    assert!(
        message.contains("multi-sig function 'pick' cannot be used as a value"),
        "{message}"
    );
}

// spec: design/typecheck/typecheck.md §12 (FD1), row FD-e — a closure's body.
#[test]
fn fd_e_inside_a_closure() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        &format!("{FD_PICK}(defn wrap [x] ((fn [y] (pick y y)) x))"),
    );
    assert_eq!(fd_callees(&tc, "test", "wrap"), ["test/pick"]);
}

// spec: design/typecheck/typecheck.md §12 (FD1), row FD-f — a default
// method's body: the inherited copy holds the family.
#[test]
fn fd_f_an_inherited_default() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        &format!("{FD_PICK}(deftrait T (tm [self] (pick self self)))\n(impl T primitives/Int)"),
    );
    // The copy for `Int` is concrete: it also holds the clause's instance.
    let copy = fd_callees(&tc, "test", "T.tm$primitives/Int$test");
    assert!(copy.contains(&"test/pick".to_string()), "{copy:?}");
}

// spec: design/typecheck/typecheck.md §12 (FD1), row FD-g — negatives: a
// parameter or a local of the family's name holds no edge to it.
#[test]
fn fd_g_a_shadowing_name_holds_no_edge() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        &format!(
            "{FD_PICK}(defn wrap [pick x] (pick x))\n\
             (defn wrap2 [x] (let [pick (fn [a] a)] (pick x)))"
        ),
    );
    assert_eq!(fd_callees(&tc, "test", "wrap"), Vec::<String>::new());
    assert_eq!(fd_callees(&tc, "test", "wrap2"), Vec::<String>::new());
}

// spec: design/typecheck/typecheck.md §12 (FD1), row FD-h — negative: a
// family's clause calling the family holds no edge to it.
#[test]
fn fd_h_a_clause_calling_its_family_holds_no_edge() {
    let mut tc = tc_with_prims();
    check_src(&mut tc, "(defn pick ([x] (pick x x)) ([x y] y))");
    assert!(
        !fd_callees(&tc, "test", "pick").contains(&"test/pick".to_string()),
        "{:?}",
        fd_callees(&tc, "test", "pick")
    );
}

// spec: design/typecheck/typecheck.md §12 (FD1), row FD-i — controls: a
// concrete caller of the generic family holds the clause's instance; a
// generic caller of a concrete family holds the family once.
#[test]
fn fd_i_controls() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        &format!(
            "{FD_PICK}(defn u [] (pick 1 2))\n\
             (defn pk ([:primitives/Int x] x) ([:primitives/Int x :primitives/Int y] y))\n\
             (defn g [x] (pk 1 2))"
        ),
    );
    // The chosen clause's instance, as before; the family edge is FD1's.
    let u = fd_callees(&tc, "test", "u");
    assert!(
        u.contains(&"test/(test/pick [primitives/Int primitives/Int] primitives/Int)".to_string()),
        "{u:?}"
    );
    assert_eq!(fd_callees(&tc, "test", "g"), ["test/pk"]);
}

// ---- FD1 by every route to the family (S130 evidence delta §13.202) ----

/// Check `source` in `module` as a session checks one cluster.
fn fd_cluster(tc: &TestFixture, module: &str, source: &str) -> Result<(), String> {
    let entries = cranelisp_frontend::parse(source)
        .expect("parse")
        .iter()
        .flat_map(|sexp| cranelisp_frontend::build_form(sexp).expect("build"))
        .collect();
    tc.env().ensure_module_exists(&ModuleFullPath::from(module));
    crate::check_forms(
        entries,
        &mut crate::SymbolTableAccess::live(&tc.modules, ModuleFullPath::from(module)),
        &tc.modules,
        &tc.module_aliases,
        &tc.prelude_fallback,
    )
    .map(|_| ())
    .map_err(|error| format!("{error:?}"))
}

/// Expose `name` in the fixture's current module as `target`.
fn fd_expose(tc: &mut TestFixture, name: &str, target: (&str, &str), visibility: Visibility) {
    tc.symbol_table_mut()
        .expose_candidate(Symbol::from(name), fq_sym(target.0, target.1), visibility)
        .expect("exposure installs");
}

/// How the caller in `test` reaches the family `pick`.
#[derive(Clone, Copy, Debug)]
enum FdRoute {
    OwnModule,
    ByName,
    Renamed,
    Glob,
    WrittenInFull,
    Reexport,
    ContestedWithPlain,
    ContestedWithFamily,
    Prelude,
    /// The negative's world: `n`'s plain `pick` takes three arguments.
    ContestedWithPlainOfThree,
    /// The other negative's world: `n`'s family takes three or four.
    ContestedWithFamilyOfThree,
}

const FD_ROUTES: [FdRoute; 9] = [
    FdRoute::OwnModule,
    FdRoute::ByName,
    FdRoute::Renamed,
    FdRoute::Glob,
    FdRoute::WrittenInFull,
    FdRoute::Reexport,
    FdRoute::ContestedWithPlain,
    FdRoute::ContestedWithFamily,
    FdRoute::Prelude,
];

/// The world of `route`: the caller's spelling of the family and the
/// family's identity.
fn fd_route_world(route: FdRoute) -> (TestFixture, &'static str, String) {
    let mut tc = tc_with_prims();
    let home = match route {
        FdRoute::OwnModule => "test",
        FdRoute::Prelude => "prelude",
        _ => "m",
    };
    if home != "test" {
        fd_cluster(&tc, home, FD_PICK).expect("the family");
    }
    if matches!(route, FdRoute::ContestedWithPlain) {
        fd_cluster(&tc, "n", "(defn pick [] true)\n").expect("n's plain pick");
    }
    if matches!(route, FdRoute::ContestedWithFamily) {
        // No clause of `n` takes two arguments, whole or in part.
        fd_cluster(&tc, "n", "(defn pick ([] 1) ([:primitives/Bool a] a))\n").expect("n's family");
    }
    if matches!(route, FdRoute::ContestedWithFamilyOfThree) {
        fd_cluster(&tc, "n", "(defn pick ([a b c] c) ([a b c d] d))\n").expect("n's family");
    }
    if matches!(route, FdRoute::ContestedWithPlainOfThree) {
        fd_cluster(&tc, "n", "(defn pick [a b c] c)\n").expect("n's plain pick");
    }
    if matches!(route, FdRoute::Reexport) {
        tc.set_current_module(ModuleFullPath::from("r"));
        fd_expose(&mut tc, "pick", ("m", "pick"), Visibility::Public);
    }
    tc.set_current_module(ModuleFullPath::from("test"));
    let spelling = match route {
        FdRoute::OwnModule => {
            fd_cluster(&tc, "test", FD_PICK).expect("the family");
            "pick"
        }
        FdRoute::ByName => {
            seed_specific_import(&mut tc, &ModuleFullPath::from("m"), &["pick"]);
            "pick"
        }
        FdRoute::Renamed => {
            fd_expose(&mut tc, "pk", ("m", "pick"), Visibility::Private);
            "pk"
        }
        FdRoute::Glob => {
            seed_glob_import(&mut tc, &ModuleFullPath::from("m"));
            "pick"
        }
        FdRoute::WrittenInFull => "m/pick",
        FdRoute::Reexport => {
            seed_specific_import(&mut tc, &ModuleFullPath::from("r"), &["pick"]);
            "pick"
        }
        FdRoute::ContestedWithPlain
        | FdRoute::ContestedWithFamily
        | FdRoute::ContestedWithPlainOfThree
        | FdRoute::ContestedWithFamilyOfThree => {
            seed_specific_import(&mut tc, &ModuleFullPath::from("m"), &["pick"]);
            seed_specific_import(&mut tc, &ModuleFullPath::from("n"), &["pick"]);
            "pick"
        }
        FdRoute::Prelude => {
            tc.prelude_fallback
                .insert(ModuleFullPath::from("test"), true);
            "pick"
        }
    };
    (tc, spelling, format!("{home}/pick"))
}

/// The callees `wrap` stores for the call `form` (with `S` the spelling),
/// or the refusal.
fn fd_route_callees(route: FdRoute, form: &str) -> (Result<Vec<String>, String>, String) {
    let (tc, spelling, family) = fd_route_world(route);
    let source = form.replace('S', spelling);
    let outcome = fd_cluster(&tc, "test", &source).map(|()| fd_callees(&tc, "test", "wrap"));
    (outcome, family)
}

// spec: design/typecheck/typecheck.md §12 (FD1); tests/plan/s130-evidence-delta.md
// §13.202 — every route, the clause left open: `wrap` stores the family under
// its home and own symbol, and nothing else for that call.
#[test]
fn fd_routes_clause_open() {
    let mut legs = crate::program::dispatch_test_support::Legs::default();
    for route in FD_ROUTES {
        legs.run(format!("{route:?}"), || {
            let (outcome, family) = fd_route_callees(route, "(defn wrap [x] (S x x))");
            assert_eq!(outcome.expect("accepted"), [family]);
        });
    }
    legs.finish();
}

// spec: design/typecheck/typecheck.md §12 (FD1); tests/plan/s130-evidence-delta.md
// §13.202 — every route, the clause chosen at the call: `wrap` stores the
// family, and beside it only the chosen clause's instance.
#[test]
fn fd_routes_clause_chosen() {
    let mut legs = crate::program::dispatch_test_support::Legs::default();
    for route in FD_ROUTES {
        legs.run(format!("{route:?}"), || {
            let (outcome, family) = fd_route_callees(route, "(defn wrap [] (S 1 2))");
            let callees = outcome.expect("accepted");
            assert!(callees.contains(&family), "{callees:?}");
            let instance = format!("({family} [");
            assert!(
                callees
                    .iter()
                    .all(|callee| *callee == family || callee.contains(&instance)),
                "{callees:?}"
            );
        });
    }
    legs.finish();
}

// spec: tests/plan/s130-evidence-delta.md §13.202 — negative: contested, the
// use picks `n`'s plain `pick`: the edge is to `n` only.
#[test]
fn fd_route_negative_the_plain_function_picked() {
    let (outcome, _) = fd_route_callees(
        FdRoute::ContestedWithPlainOfThree,
        "(defn wrap [x] (S x x x))",
    );
    assert_eq!(outcome.expect("accepted"), ["n/pick"]);
}

// spec: tests/plan/s130-evidence-delta.md §13.202 — negative: between two
// families, the edge is only to the one picked.
#[test]
fn fd_route_negative_the_other_family_picked() {
    let (outcome, _) = fd_route_callees(
        FdRoute::ContestedWithFamilyOfThree,
        "(defn wrap [x] (S x x x))",
    );
    assert_eq!(outcome.expect("accepted"), ["n/pick"]);
}
