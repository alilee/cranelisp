use super::*;
use crate::program::test_support::*;

/// A fixture with each `(module, source)` checked as its own unit, the
/// current module `test` last.
fn world(units: &[(&str, &str)]) -> TestFixture {
    let mut tc = tc_with_prims();
    for (module, source) in units {
        tc.set_current_module(ModuleFullPath::from(*module));
        check_src(&mut tc, source);
        tc.clear_transient_state();
        tc.state.overloads.clear();
        tc.state.resolved_overloads.clear();
        tc.state.overload_homes.clear();
    }
    tc.set_current_module(ModuleFullPath::from("test"));
    tc
}

/// The sole terminal `module` exposes under `spelling`.
fn terminal(tc: &TestFixture, module: &str, spelling: &str) -> FQSymbol {
    let candidates = tc
        .modules
        .get(&ModuleFullPath::from(module))
        .expect("module exists")
        .name_candidates(&Symbol::from(spelling));
    assert_eq!(candidates.len(), 1, "{module} exposes one `{spelling}`");
    candidates[0].source.clone()
}

fn check(tc: &TestFixture, exposures: &[(&str, FQSymbol)]) -> Result<(), CranelispError> {
    let exposures: Vec<_> = exposures
        .iter()
        .map(|(spelling, fq)| (Symbol::from(*spelling), fq.clone()))
        .collect();
    crate::check_exposure_overlap(
        &tc.modules,
        &ModuleFullPath::from("test"),
        &tc.prelude_fallback,
        &exposures,
        Span::new(7, 9),
    )
}

/// The refusal names the spelling, both declarations and the overlap.
fn assert_refused(result: Result<(), CranelispError>, spelling: &str, pair: [&str; 2]) {
    let error = result.expect_err("an overlapping pair is refused");
    let message = error.message().to_string();
    for needle in [
        format!("`{spelling}`"),
        pair[0].to_string(),
        pair[1].to_string(),
    ] {
        assert!(message.contains(&needle), "missing {needle}: {message}");
    }
    assert!(message.contains("overlap"), "{message}");
    assert!(
        matches!(&error, CranelispError::TypeError { location, .. } if location.span == Span::new(7, 9)),
        "the refusal is located at the caller's span: {error:?}"
    );
}

const INT_F: &str = "(defn f [:primitives/Int x] 1)";
const BOOL_F: &str = "(defn f [:primitives/Bool x] 1)";

// spec: spec/08-modules.md §8.6.4 — an import whose declaration unifies with a
// live definition of the module is refused; one of another type is not.
#[test]
fn import_overlapping_a_definition_is_refused_and_disjoint_is_not() {
    let tc = world(&[("m", INT_F), ("n", BOOL_F), ("test", INT_F)]);
    assert_refused(
        check(&tc, &[("f", fq_sym("m", "f"))]),
        "f",
        ["m/f", "test/f"],
    );
    check(&tc, &[("f", fq_sym("n", "f"))]).expect("Bool -> Int and Int -> Int are disjoint");
}

// spec: spec/08-modules.md §8.6.4 — a constructor and a function of the
// constructor's type overlap.
#[test]
fn constructor_and_function_overlap() {
    let tc = world(&[
        ("m", "(deftype T (Mk [:primitives/Int v]))"),
        ("n", "(defn Mk [:primitives/Int x] (m/T.Mk x))"),
    ]);
    let constructor = terminal(&tc, "m", "Mk");
    assert_refused(
        check(
            &tc,
            &[("Mk", constructor.clone()), ("Mk", fq_sym("n", "Mk"))],
        ),
        "Mk",
        [&constructor.to_string(), "n/Mk"],
    );
}

// spec: spec/08-modules.md §8.6.4 — an accessor and a trait method under one
// spelling overlap when the method's receiver is a variable.
#[test]
fn accessor_and_trait_method_overlap() {
    let tc = world(&[
        ("m", "(deftype P [:primitives/Int v])"),
        ("n", "(deftrait Tr (v [self] primitives/Int))"),
    ]);
    let accessor = terminal(&tc, "m", "v");
    let method = terminal(&tc, "n", "v");
    assert_refused(
        check(&tc, &[("v", accessor.clone()), ("v", method.clone())]),
        "v",
        [&accessor.to_string(), &method.to_string()],
    );
}

// spec: spec/08-modules.md §8.6.4 — for families any one unifying pair of
// constituent signatures suffices; here it is each family's second clause.
// Families sharing no clause shape are disjoint.
#[test]
fn families_overlap_by_any_constituent_pair() {
    const M: &str = "(defn f ([:primitives/Int x] 1) ([:primitives/Int x :primitives/Int y] 2))";
    const SHARED: &str =
        "(defn f ([:primitives/Bool x] 1) ([:primitives/Int x :primitives/Int y] 3))";
    const DISJOINT: &str =
        "(defn f ([:primitives/Bool x] 1) ([:primitives/Bool x :primitives/Bool y] 3))";
    let tc = world(&[("m", M), ("n", SHARED), ("k", DISJOINT)]);
    assert_refused(
        check(&tc, &[("f", fq_sym("m", "f")), ("f", fq_sym("n", "f"))]),
        "f",
        ["m/f", "n/f"],
    );
    check(&tc, &[("f", fq_sym("m", "f")), ("f", fq_sym("k", "f"))])
        .expect("no clause of one family unifies with a clause of the other");
}

// spec: spec/08-modules.md §8.6.4, §8.8.3 — the prelude's public names are
// candidates of a module that has the fallback; a suppressed prelude is not.
#[test]
fn prelude_name_is_compared_only_under_the_fallback() {
    let tc = world(&[("prelude", INT_F), ("m", INT_F)]);
    tc.prelude_fallback
        .insert(ModuleFullPath::from("test"), false);
    check(&tc, &[("f", fq_sym("m", "f"))]).expect("a suppressed prelude is no candidate");
    tc.prelude_fallback
        .insert(ModuleFullPath::from("test"), true);
    assert_refused(
        check(&tc, &[("f", fq_sym("m", "f"))]),
        "f",
        ["m/f", "prelude/f"],
    );
}

// spec: spec/08-modules.md §8.6.4 — bounds are disregarded: two constrained
// schemes with different bounds unify on structure.
#[test]
fn constrained_schemes_with_different_bounds_overlap() {
    let tc = world(&[
        (
            "m",
            "(deftrait A (a [self] primitives/Int)) (defn f [x] (a x))",
        ),
        (
            "n",
            "(deftrait B (b [self] primitives/Int)) (defn f [x] (b x))",
        ),
    ]);
    assert_refused(
        check(&tc, &[("f", fq_sym("m", "f")), ("f", fq_sym("n", "f"))]),
        "f",
        ["m/f", "n/f"],
    );
}

// spec: spec/08-modules.md §8.6.4 — two exposures of one declaration are one
// candidate: an exposure already held, or repeated in the batch, is skipped.
#[test]
fn one_terminal_reached_by_two_routes_is_no_overlap() {
    let tc = world(&[("m", INT_F)]);
    tc.symbol_table_mut()
        .expose_candidate(Symbol::from("f"), fq_sym("m", "f"), Visibility::Private)
        .expect("import installs");
    check(&tc, &[("f", fq_sym("m", "f")), ("f", fq_sym("m", "f"))])
        .expect("one declaration does not overlap itself");
}

// spec: spec/08-modules.md §8.6.4 — only value declarations are compared: a
// type sharing a function's spelling is no overlap.
#[test]
fn a_type_is_not_compared_with_a_function() {
    let tc = world(&[("m", "(deftype T A B)"), ("test", "(defn T [x] x)")]);
    check(&tc, &[("T", fq_sym("m", "T"))]).expect("types and values are separate categories");
}

// spec: design/typecheck/typecheck.md §5.3 — which overlap is named is decided
// by display order, never by batch order.
#[test]
fn the_named_overlap_does_not_depend_on_batch_order() {
    let tc = world(&[
        ("k", INT_F),
        ("m", INT_F),
        ("n", INT_F),
        ("a", "(defn g [x] x)"),
    ]);
    let orders = [
        vec![
            ("g", fq_sym("a", "g")),
            ("f", fq_sym("n", "f")),
            ("f", fq_sym("m", "f")),
            ("f", fq_sym("k", "f")),
        ],
        vec![
            ("f", fq_sym("k", "f")),
            ("f", fq_sym("m", "f")),
            ("f", fq_sym("n", "f")),
            ("g", fq_sym("a", "g")),
        ],
    ];
    let messages: Vec<String> = orders
        .iter()
        .map(|order| {
            check(&tc, order)
                .expect_err("three overlapping imports are refused")
                .message()
                .to_string()
        })
        .collect();
    assert_eq!(messages[0], messages[1]);
    assert!(
        messages[0].contains("k/f") && messages[0].contains("m/f") && !messages[0].contains("n/f"),
        "the least pair in display order is named: {}",
        messages[0]
    );

    // The least pair may join a held candidate to the batch's later member.
    tc.symbol_table_mut()
        .expose_candidate(Symbol::from("f"), fq_sym("k", "f"), Visibility::Private)
        .expect("import installs");
    for order in [
        [("f", fq_sym("m", "f")), ("f", fq_sym("n", "f"))],
        [("f", fq_sym("n", "f")), ("f", fq_sym("m", "f"))],
    ] {
        let message = check(&tc, &order)
            .expect_err("both imports overlap the held one")
            .message()
            .to_string();
        assert!(
            message.contains("k/f") && message.contains("m/f") && !message.contains("n/f"),
            "the least pair joins the held `k/f`: {message}"
        );
    }
}

// spec: design/typecheck/typecheck.md §5.3 — a terminal with no declaration in
// its home's table is an internal error at the caller's span, never a gap.
#[test]
fn a_terminal_without_a_declaration_is_an_internal_error() {
    let tc = world(&[("m", INT_F)]);
    let error = check(
        &tc,
        &[("f", fq_sym("m", "f")), ("f", fq_sym("m", "absent"))],
    )
    .expect_err("an unpublished terminal cannot be compared");
    assert!(
        matches!(&error, CranelispError::TypeError { location, .. } if location.span == Span::new(7, 9)),
        "{error:?}"
    );
    assert!(error.message().contains("m/absent"), "{error:?}");
}

// spec: design/typecheck/typecheck.md §5.3 — every type variable of the two
// signatures is renamed apart before unification: two schemes that reuse one
// variable id for unrelated roles still overlap, and a variable is not
// mistaken for a shared one.
#[test]
fn signatures_are_renamed_apart_before_unification() {
    let left = Scheme {
        type_vars: vec![5],
        constraints: Default::default(),
        ty: Type::Fn(vec![Type::Var(5)], Box::new(Type::Int)),
    };
    let right = Scheme {
        type_vars: vec![5],
        constraints: Default::default(),
        ty: Type::Fn(vec![Type::Bool], Box::new(Type::Var(5))),
    };
    assert!(overlapping_constituents(&[&left], &[&right]).is_some());
    let disjoint = Scheme {
        type_vars: Vec::new(),
        constraints: Default::default(),
        ty: Type::Fn(vec![Type::Bool], Box::new(Type::Bool)),
    };
    assert!(overlapping_constituents(&[&left], &[&disjoint]).is_none());
}

// --- Asker 1: the end of a cluster's inference ---

fn parse(source: &str) -> Vec<cranelisp_types::TopLevel> {
    let sexps = cranelisp_frontend::parse(source).expect("parse");
    cranelisp_frontend::build_forms(&sexps).expect("build_forms")
}

fn check_cluster(tc: &mut TestFixture, source: &str) -> Result<(), CranelispError> {
    tc.check_program_self(&parse(source)).map(|_| ())
}

/// A fixture whose `prelude` defines `f : Int -> Int` and whose current
/// module `test` has the prelude fallback when `fallback`.
fn with_prelude_f(fallback: bool) -> TestFixture {
    let tc = world(&[("prelude", INT_F)]);
    tc.prelude_fallback
        .insert(ModuleFullPath::from("test"), fallback);
    tc
}

const BOX_V: &str = "(deftype Box [:primitives/Int v])";

// spec: spec/08-modules.md §8.6.4, §8.8.3 — a local definition overlapping a
// prelude name is refused though unused; a suppressed prelude is no
// candidate.
#[test]
fn cluster_definition_overlapping_a_prelude_name_is_refused() {
    let mut tc = with_prelude_f(true);
    assert_refused_at(
        check_cluster(&mut tc, "(defn f [:primitives/Int x] 2)"),
        "f",
        ["prelude/f", "test/f"],
    );
    let mut suppressed = with_prelude_f(false);
    check_cluster(&mut suppressed, "(defn f [:primitives/Int x] 2)")
        .expect("a suppressed prelude is no candidate");
}

/// As [`assert_refused`], for a refusal located at a declaration.
fn assert_refused_at(result: Result<(), CranelispError>, spelling: &str, pair: [&str; 2]) {
    let error = result.expect_err("an overlapping pair is refused");
    let message = error.message().to_string();
    for needle in [
        format!("`{spelling}`"),
        pair[0].to_string(),
        pair[1].to_string(),
    ] {
        assert!(message.contains(&needle), "missing {needle}: {message}");
    }
    assert!(message.contains("overlap"), "{message}");
}

// spec: spec/08-modules.md §8.6.4 — two siblings of one cluster, a product's
// accessor `v` and a `defn v`, unused, are refused in either source order,
// naming the same pair, located at the first of the two in source order. A
// disjoint sibling is kept.
#[test]
fn cluster_siblings_overlap_in_either_order() {
    let defn = "(defn v [x] 99)";
    let messages: Vec<String> = [format!("{BOX_V} {defn}"), format!("{defn} {BOX_V}")]
        .iter()
        .map(|source| {
            let mut tc = tc_with_prims();
            let first_form = match &parse(source)[0] {
                cranelisp_types::TopLevel::Defn(defn) => defn.span,
                cranelisp_types::TopLevel::TypeDef { span, .. } => *span,
                other => panic!("unexpected form {other:?}"),
            };
            let error = check_cluster(&mut tc, source).expect_err(source);
            assert_eq!(
                error.span(),
                first_form,
                "located at the first cluster declaration in source order: {source}"
            );
            let message = error.message().to_string();
            for needle in ["`v`", "test/Box.v", "test/v", "overlap"] {
                assert!(message.contains(needle), "missing {needle}: {message}");
            }
            message
        })
        .collect();
    assert_eq!(messages[0], messages[1]);

    let mut kept = tc_with_prims();
    check_cluster(
        &mut kept,
        &format!("{BOX_V} (defn v [:primitives/Bool x] 99)"),
    )
    .expect("Bool -> Int is disjoint from Box -> Int");
}

// spec: spec/08-modules.md §8.6.4 — a family overlaps a sibling through one
// clause; and a scheme compared is the inferred one, not a written one.
#[test]
fn cluster_family_clause_and_inferred_scheme_overlap() {
    for source in [
        format!("{BOX_V} (defn v ([:primitives/Int x :primitives/Int y] 2) ([:Box b] 1))"),
        format!("{BOX_V} (defn v [b] (Box.v b))"),
    ] {
        let mut tc = tc_with_prims();
        let result = check_cluster(&mut tc, &source);
        assert_refused_at(result, "v", ["test/Box.v", "test/v"]);
    }
}

// spec: spec/08-modules.md §8.6.4 — a use that selects one candidate does not
// rescue the pair; the same declaration reached again is no pair.
#[test]
fn cluster_pair_with_a_selecting_use_is_refused_and_a_redeclaration_is_not() {
    let mut tc = with_prelude_f(true);
    assert_refused_at(
        check_cluster(
            &mut tc,
            "(defn f [:primitives/Int x] 2) (defn g [] (test/f 1))",
        ),
        "f",
        ["prelude/f", "test/f"],
    );

    let mut again = tc_with_prims();
    check_cluster(&mut again, INT_F).expect("first declaration");
    check_cluster(&mut again, INT_F).expect("the same declaration again is one candidate");
}

// spec: design/typecheck/typecheck.md §5.3 — the comparison changes nothing
// it reads: the fresh-identifier counter and the substitution are equal
// before and after it, for a kept pair and for a refused one.
#[test]
fn cluster_comparison_leaves_counter_and_substitution_unchanged() {
    for (source, refused) in [
        (format!("{BOX_V} (defn v [:primitives/Bool x] 99)"), false),
        (format!("{BOX_V} (defn v [:Box b] 99)"), true),
    ] {
        let mut tc = tc_with_prims();
        let program = parse(&source);
        assert_eq!(
            tc.check_program_self(&program).is_err(),
            refused,
            "{source}"
        );
        let counter = tc.next_id.load(std::sync::atomic::Ordering::SeqCst);
        let substitution = tc.state.subst.clone();
        let outcome = tc.env().check_cluster_overlaps(&tc.state, &program);
        assert_eq!(outcome.is_err(), refused, "{source}");
        assert_eq!(
            tc.next_id.load(std::sync::atomic::Ordering::SeqCst),
            counter
        );
        assert_eq!(tc.state.subst, substitution);
    }
}

// spec: design/typecheck/typecheck.md §5.3 "Precedence" — a body type error
// and a use ambiguous between the pair's members end the cluster before the
// comparison; a residual-type ambiguity comes after it. A refused cluster
// publishes no checked body.
#[test]
fn cluster_overlap_precedence() {
    let mut body_error = tc_with_prims();
    let error = check_cluster(
        &mut body_error,
        &format!("{BOX_V} (defn v [:Box b] 99) (defn g [] (primitives/add-i64 1 true))"),
    )
    .expect_err("a body type error");
    assert!(!error.message().contains("overlap"), "{error}");

    let mut ambiguous = with_prelude_f(true);
    let error = check_cluster(
        &mut ambiguous,
        "(defn f [:primitives/Int x] 2) (defn g [] (f 1))",
    )
    .expect_err("an ambiguous use");
    assert!(error.message().contains("ambiguous"), "{error}");

    let mut residual = tc_with_prims_and_option();
    let error = check_cluster(
        &mut residual,
        &format!("{BOX_V} (defn v [:Box b] 99) (defn m [] (let [x None] 0))"),
    )
    .expect_err("an overlap and a residual-type ambiguity");
    assert!(error.message().contains("overlap"), "{error}");

    let mut unpublished = tc_with_prims();
    check_cluster(
        &mut unpublished,
        &format!("{BOX_V} (defn v [:Box b] 99) (defn g [] 1)"),
    )
    .expect_err("refused");
    assert!(
        unpublished
            .symbol_table()
            .get("g")
            .and_then(Binding::codegen_view)
            .is_none(),
        "a refused cluster publishes no checked body"
    );
}

// spec: spec/08-modules.md §8.6.4 — a cluster's trait method is a value
// declaration under its bare spelling: it overlaps a sibling accessor,
// refused at the first declaration in source order.
#[test]
fn cluster_trait_method_overlaps_a_sibling_accessor() {
    let source = format!("(deftrait Tr (v [self] primitives/Int)) {BOX_V}");
    let mut tc = tc_with_prims();
    let error = check_cluster(&mut tc, &source).expect_err("refused");
    let message = error.message().to_string();
    for needle in ["`v`", "test/Box.v", "test/Tr.v", "overlap"] {
        assert!(message.contains(needle), "missing {needle}: {message}");
    }
    let cranelisp_types::TopLevel::TraitDecl(decl) = &parse(&source)[0] else {
        panic!("a trait declaration first")
    };
    assert_eq!(error.span(), decl.span);
}

// spec: spec/08-modules.md §8.6.4; design/typecheck/typecheck.md §5.3 — a
// cluster that replaces a committed family is compared through the family's
// settled cluster clauses, never the live ones it replaces: the replacement
// is disjoint from the sibling accessor, so the cluster is kept. Control: a
// replacement that keeps an overlapping clause is refused.
#[test]
fn cluster_family_replacement_is_compared_by_its_settled_clauses() {
    let mut tc = tc_with_prims();
    check_cluster(
        &mut tc,
        "(defn f ([x] 1) ([:primitives/Int x :primitives/Int y] 2))",
    )
    .expect("the committed family");
    check_staged(
        &mut tc,
        "(deftype Box [:primitives/Int f]) \
         (defn f ([:primitives/Bool x] 1) ([:primitives/Int x :primitives/Int y] 2))",
    )
    .expect("the replacement is disjoint from Box.f");

    let mut control = tc_with_prims();
    check_cluster(
        &mut control,
        "(defn f ([:primitives/Bool x] 1) ([:primitives/Int x :primitives/Int y] 2))",
    )
    .expect("the committed family");
    assert_refused_at(
        check_staged(
            &mut control,
            "(deftype Box [:primitives/Int f]) \
             (defn f ([x] 1) ([:primitives/Int x :primitives/Int y] 2))",
        ),
        "f",
        ["test/Box.f", "test/f"],
    );
}

/// Check `source` as a cluster of module `test` staged over its live table,
/// as the binary's scheduler does; the staging table is dropped, not
/// committed.
fn check_staged(tc: &mut TestFixture, source: &str) -> Result<(), CranelispError> {
    let module = ModuleFullPath::from("test");
    let mut staging = cranelisp_types::SymbolTable::new(module.clone());
    let staging_cell = std::cell::RefCell::new(&mut staging);
    let lookup_dependencies = crate::checker::LookupDependencyCollector::default();
    tc.state.current_module = module.clone();
    let env = crate::checker::TypeCheckEnv::new_with_staging(
        &tc.modules,
        &tc.next_id,
        module.clone(),
        &staging_cell,
        &lookup_dependencies,
        &tc.module_aliases,
        &tc.prelude_fallback,
    );
    let ctx = cranelisp_types::CompileContext {
        module,
        codegen: cranelisp_types::CodegenBehaviour::InMemoryAndObject,
    };
    env.check_via_forms(
        &mut tc.state,
        &parse(source),
        &ctx,
        cranelisp_types::ModuleStrategy::Additive,
    )
    .map(|_| ())
}
