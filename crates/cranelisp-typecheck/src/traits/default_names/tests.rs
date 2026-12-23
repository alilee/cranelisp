use cranelisp_types::{CranelispError, ModuleFullPath, Span};

/// Check `source` as one cluster of module `test`, which imports nothing:
/// `primitives` is reached only by qualified names.
fn check(source: &str) -> Result<(), CranelispError> {
    let mut tc = crate::program::test_support::tc_with_prims();
    tc.set_current_module(ModuleFullPath::from("test"));
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(source).expect("parse"))
        .expect("build");
    tc.check_program_self(&forms).map(|_| ())
}

/// The span of the `nth` occurrence of `name` in `source`.
fn at(source: &str, name: &str, nth: usize) -> Span {
    let start = source.match_indices(name).nth(nth).expect("occurs").0 as u32;
    Span::new(start, start + name.len() as u32)
}

// spec: spec/07-traits.md §7.1.5 (S127-Q6) — an undefined name in a default
// body is an error at the declaration, located where it is written, whether
// the trait has no implementation, an inheriting one or an overriding one,
// and only once.
#[test]
fn an_undefined_name_in_a_default_body_is_refused_at_the_declaration() {
    for (shape, source, name) in [
        (
            "no impl",
            "(deftrait T (value [self] (nosuch self)))",
            "nosuch",
        ),
        (
            "inheriting impl",
            "(deftrait T (req [self] self) (value [self] (nosuch self)))\n\
             (impl T primitives/Int (defn req [x] x))",
            "nosuch",
        ),
        (
            "overriding impl",
            "(deftrait T (value [self] (nosuch self)))\n\
             (impl T primitives/Int (defn value [x] 7))",
            "nosuch",
        ),
        // The fixture reaches `Int` through its prelude, so an unknown
        // capitalised tail stands for spec §7.1.5's unimported `Int`.
        (
            "an unresolved type name in the tail",
            "(deftrait T (f [self] Absent))",
            "Absent",
        ),
        (
            "a dotted member the trait lacks",
            "(deftrait T (value [self] (T.other self)))",
            "T.other",
        ),
    ] {
        let error = check(source).expect_err(shape);
        assert!(
            matches!(error, CranelispError::TypeError { .. })
                && error
                    .message()
                    .contains(&format!("undefined name `{name}`")),
            "{shape}: {error:?}"
        );
        assert_eq!(
            error.span(),
            at(source, name, 0),
            "{shape}: located at the name"
        );
    }
}

// spec: spec/07-traits.md §7.1.5 (S127-Q6) — what the check must not report:
// a helper defined later in the cluster, `self`, a parameter, a `let`, lambda
// or match binder, a sibling method declared before or after, and a
// module-qualified name; and a per-impl constraint is not checked here.
#[test]
fn names_defined_by_module_completion_are_not_reported() {
    for (shape, source) in [
        (
            "later helper",
            "(deftrait T (value [self] (helper self)))\n(defn helper [x] 42)",
        ),
        ("self", "(deftrait T (value [self] self))"),
        ("parameter", "(deftrait T (value [self n] n))"),
        ("let", "(deftrait T (value [self] (let [n 42] n)))"),
        ("lambda", "(deftrait T (value [self] ((fn [y] y) self)))"),
        (
            "sibling before and after",
            "(deftrait T (a [self] self) (value [self] (b (a self))) (b [self] self))",
        ),
        (
            "dotted sibling",
            "(deftrait T (a [self] self) (value [self] (T.a self)))",
        ),
        (
            "qualified",
            "(deftrait T (value [self] (primitives/add-i64 1 2)))",
        ),
        (
            "overload family of the cluster",
            "(deftrait T (value [self] (pick 1)))\n\
             (defn pick ([:primitives/Int x] x) ([:primitives/String x] 0))",
        ),
        (
            "per-impl constraint",
            "(deftrait S (show [self] primitives/Int))\n\
             (deftrait L (shout [self] (show self)))\n\
             (impl L primitives/Bool (defn shout [x] 1))",
        ),
    ] {
        check(source).unwrap_or_else(|e| panic!("{shape}: {e:?}"));
    }
}

/// Check `source` in module `test` after module `helpers` has checked
/// `helpers_source`; `test` imports `imports` from `helpers`.
fn check_beside_helpers(
    helpers_source: &str,
    imports: &[&str],
    source: &str,
) -> Result<(), CranelispError> {
    let build = |src: &str| {
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(src).expect("parse"))
            .expect("build")
    };
    let mut tc = crate::program::test_support::tc_with_prims();
    let helpers = ModuleFullPath::from("helpers");
    tc.set_current_module(helpers.clone());
    tc.check_program_self(&build(helpers_source))
        .expect("helpers checks");
    tc.set_current_module(ModuleFullPath::from("test"));
    crate::program::test_support::seed_specific_import(&mut tc, &helpers, imports);
    tc.state = crate::checker::CheckState::new(ModuleFullPath::from("test"));
    tc.check_program_self(&build(source)).map(|_| ())
}

// spec: spec/07-traits.md §7.1.5 (S127-Q6); review finding (a) — an imported
// overload family is defined, bare or qualified, as inference's call gate
// finds it; a missing member of the same module is still refused.
#[test]
fn an_imported_overload_family_is_defined_in_a_default_body() {
    let family = "(defn pick ([:primitives/Int x] x) ([:primitives/String x] 0))";
    for (shape, imports, call) in [
        ("bare", &["pick"][..], "pick"),
        ("qualified", &[][..], "helpers/pick"),
    ] {
        let source = format!("(deftrait T (value [self] ({call} 1)))");
        check_beside_helpers(family, imports, &source).unwrap_or_else(|e| panic!("{shape}: {e:?}"));
    }
    let source = "(deftrait T (value [self] (helpers/pikc self)))";
    let error = check_beside_helpers(family, &[], source).expect_err("a missing member");
    assert_eq!(error.span(), at(source, "helpers/pikc", 0), "{error:?}");
}

// spec: spec/07-traits.md §7.1.5 (S127-Q6), spec/06 §6.2; review finding (b) —
// a constructor a pattern names is a reference: an undefined one is refused at
// the declaration, at its own span, bare or qualified; a defined one, one
// defined later in the cluster and a pattern binder are not reported.
#[test]
fn a_pattern_constructor_is_checked_at_the_declaration() {
    for (shape, source, name) in [
        (
            "bare",
            "(deftrait T (value [self] (match self [(Missing x) x])))",
            "Missing",
        ),
        (
            "qualified",
            "(deftrait T (value [self] (match self [(primitives/Missing x) x])))",
            "primitives/Missing",
        ),
    ] {
        let error = check(source).expect_err(shape);
        assert!(
            error
                .message()
                .contains(&format!("undefined name `{name}`")),
            "{shape}: {error:?}"
        );
        assert_eq!(
            error.span(),
            at(source, name, 0),
            "{shape}: at the constructor"
        );
    }
    for (shape, source) in [
        (
            "defined before",
            "(deftype S (Mk [:primitives/Int x]) Nul)\n\
             (deftrait T (value [self] (match self [(Mk x) x Nul 0 _ 1])))",
        ),
        (
            "defined later",
            "(deftrait T (value [self] (match self [(Mk x) x _ 1])))\n\
             (deftype S (Mk [:primitives/Int x]))",
        ),
        (
            "binder named like an undefined function",
            "(deftrait T (value [self] (match self [x x])))",
        ),
    ] {
        check(source).unwrap_or_else(|e| panic!("{shape}: {e:?}"));
    }
    // A constructor of a type in scope whose constructors are not imported is
    // selected through a scrutinee of that type (spec §6.2.1): defined. With
    // the type not imported either, it is undefined.
    let shapes = "(deftype S (Mk [:primitives/Int x]))";
    let source = "(deftrait T (value [self] :primitives/Int (match self [(Mk x) x _ 1])))";
    check_beside_helpers(shapes, &["S"], source)
        .unwrap_or_else(|e| panic!("through the scrutinee's type: {e:?}"));
    let error = check_beside_helpers(shapes, &[], source).expect_err("no type in scope");
    assert!(error.message().contains("undefined name `Mk`"), "{error:?}");
}
