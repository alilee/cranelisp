//! Rows PV-a to PV-d of `design/typecheck/monomorphisation.md` §3.7.1: an
//! instance's body is checked in its template's written scope, each name
//! standing for its type in this instance.

use cranelisp_types::ModuleFullPath;

use crate::checker::TestFixture;
use crate::program::dispatch_test_support::*;
use crate::program::test_support::{seed_glob_import, tc_with_prims};

const TYPES: &str = "(deftype (Box t) (Bx [:t v]))\n(deftype (Opt t) Nn (Sm [:t v]))\n";

/// The trait whose binder a generic implementation fixes to its target's
/// variable through `anchor`.
const TRAIT_P: &str = "(deftrait (P [a]) (w1 [self] (let [f (fn [:a z] z)] 11)) \
     (anchor [self :a y] primitives/Int))\n";

/// Where the instances are minted from.
#[derive(Clone, Copy, Debug)]
enum Route {
    /// The template and its uses in one cluster.
    ThisCluster,
    /// The uses in a later turn of the template's module.
    LaterTurn,
    /// The uses in a later module that imports the template's.
    LaterModule,
}

const ROUTES: [Route; 3] = [Route::ThisCluster, Route::LaterTurn, Route::LaterModule];

/// Check `definitions`, then `uses` by `route`; the fixture whose module
/// `test` holds the instances.
fn check(route: Route, definitions: &str, uses: &str) -> Result<TestFixture, String> {
    let mut tc = tc_with_prims();
    let checked = match route {
        Route::ThisCluster => turn(&mut tc, &format!("{definitions}{uses}")),
        Route::LaterTurn => {
            turn(&mut tc, definitions).map_err(|message| format!("the template: {message}"))?;
            turn(&mut tc, uses)
        }
        Route::LaterModule => {
            turn_in(&mut tc, "lib", definitions)
                .map_err(|message| format!("the template: {message}"))?;
            tc.set_current_module(ModuleFullPath::from("test"));
            seed_glob_import(&mut tc, &ModuleFullPath::from("lib"));
            turn_in(&mut tc, "test", uses)
        }
    };
    checked.map(|()| tc)
}

/// Every node type of `expr`, displayed, each marked if a lambda's.
fn node_types(expr: &cranelisp_types::MonoExpr, out: &mut Vec<(bool, String)>) {
    out.push((
        matches!(expr, cranelisp_types::MonoExpr::Lambda { .. }),
        expr.ty().to_type().to_string(),
    ));
    for child in mono_children(expr) {
        node_types(child, out);
    }
}

/// Each instance at `(Box Int)` and at `(Box Bool)` names its own written
/// type and never the other's: a scope kept from one instance for the next
/// gives the second the first's.
fn instances_keep_their_own_types(tc: &TestFixture, template: &str, both: bool) {
    let mut seen = [false, false];
    for (owner, view) in concrete_views(tc) {
        if !owner.contains(template) {
            continue;
        }
        for (index, (own, other)) in [("Int", "Bool"), ("Bool", "Int")].iter().enumerate() {
            if !owner.contains(&format!("Box primitives/{own})")) {
                continue;
            }
            seen[index] = true;
            let mut types = Vec::new();
            node_types(&view.body, &mut types);
            // Its own: the lambda is exactly `(Fn [ty] ty)`, or the
            // annotation's `(Opt ty)`. The other's: either, anywhere.
            let own_named = types.iter().any(|(lambda, t)| {
                (*lambda && *t == format!("(Fn [{own}] {own})"))
                    || t.ends_with(&format!("Opt {own})"))
            });
            let other_named = types.iter().any(|(_, t)| {
                t.contains(&format!("(Fn [{other}] {other})"))
                    || t.contains(&format!("Opt {other})"))
            });
            assert!(own_named, "{owner} names its own {own}: {types:?}");
            assert!(!other_named, "{owner} names {other}: {types:?}");
        }
    }
    assert!(seen[0], "an instance at (Box Int)");
    assert!(!both || seen[1], "an instance at (Box Bool)");
}

/// Each `(definitions, uses)` accepted by every route.
/// `template` is the text every instance of the template's name holds.
fn accepted_by_every_route(
    legs: &mut Legs,
    row: &str,
    template: &str,
    cases: &[(&str, String, &str)],
) {
    for (label, definitions, uses) in cases {
        for route in ROUTES {
            // The fixture's later turn does not see a family of several
            // signatures from an earlier one, whatever its body; the later
            // module holds the clause's later cluster.
            if *label == "a clause" && matches!(route, Route::LaterTurn) {
                continue;
            }
            legs.run(format!("{row} {label} {route:?}"), || {
                match check(route, definitions, uses) {
                    // An empty `template`: acceptance alone.
                    Ok(_) if template.is_empty() => {}
                    Ok(tc) => instances_keep_their_own_types(&tc, template, uses.contains("true")),
                    Err(message) => panic!("refused: {message}"),
                }
            });
        }
    }
}

/// Both instances, at `(Box Int)` and `(Box Bool)`.
fn both(call: &str) -> String {
    format!(
        "(defn u1 [] (primitives/add-i64 0 ({call} (Bx 3))))\n\
         (defn u2 [] (primitives/add-i64 0 ({call} (Bx true))))\n"
    )
}

// spec: spec/03-types.md §3.3.1 — PV-a: a name a definition's parameter
// annotation writes is that parameter's type in each instance, wherever the
// body's unapplied lambda or annotation names it.
#[test]
fn pv_a_a_definitions_written_names_are_its_instances() {
    let mut legs = Legs::default();
    let defn = |body: &str| format!("{TYPES}(defn g [:(Box t) x] {body})\n");
    let uses = both("g");
    accepted_by_every_route(
        &mut legs,
        "PV-a",
        "/g [",
        &[
            ("a lambda", defn("(let [f (fn [:t z] z)] 11)"), &uses),
            ("an annotation", defn("(let [k :(Opt t) Nn] 5)"), &uses),
            (
                "a match arm",
                defn("(match x [(Bx v) (let [f (fn [:t z] z)] 11)])"),
                &uses,
            ),
            (
                "an applied lambda",
                defn("(let [f (fn [:t z] z)] (let [n (f (match x [(Bx v) v]))] 11))"),
                &uses,
            ),
            (
                "a nested let",
                defn("(let [n 1] (let [f (fn [:t z] z)] 11))"),
                &uses,
            ),
            (
                "a clause",
                format!(
                    "{TYPES}(defn g ([:(Box t) x] (let [f (fn [:t z] z)] 11)) \
                     ([:(Box t) x :primitives/Int y] (let [k :(Opt t) Nn] 5)))\n"
                ),
                "(defn u1 [] (primitives/add-i64 (g (Bx 3)) (g (Bx 3) 1)))\n\
                 (defn u2 [] (primitives/add-i64 (g (Bx true)) (g (Bx true) 1)))\n",
            ),
        ],
    );
    legs.finish();
}

// spec: spec/03-types.md §3.3.1; spec/07-traits.md §7.3 — PV-b: the target's
// variable a written method's body names is the receiver's argument in each
// instance.
#[test]
fn pv_b_a_written_methods_target_variable() {
    let mut legs = Legs::default();
    let definitions = format!(
        "{TYPES}(deftrait (P [a]) (w1 [self] primitives/Int) (anchor [self :a y] primitives/Int))\n\
         (impl P (Box t) (defn w1 [x] (let [f (fn [:t z] z)] 11)) (defn anchor [x :t y] 1))\n"
    );
    accepted_by_every_route(
        &mut legs,
        "PV-b",
        "/P.w1$",
        &[("", definitions, &both("w1"))],
    );
    legs.finish();
}

// spec: spec/03-types.md §3.3.1; spec/07-traits.md §7.1.5 — PV-c: the trait's
// parameter an inherited default names is the implementation's binding at the
// receiver (PV1).
#[test]
fn pv_c_an_inherited_defaults_trait_parameter() {
    let mut legs = Legs::default();
    let definitions = format!(
        "{TYPES}{TRAIT_P}(impl P (Box t) (defn anchor [x :t y] 1))\n\
         (defn via-bound [:(P primitives/Int) x] (w1 x))\n"
    );
    accepted_by_every_route(
        &mut legs,
        "PV-c",
        "/P.w1$",
        &[
            (
                "through via-bound",
                definitions.clone(),
                "(defn u1 [] (primitives/add-i64 0 (via-bound (Bx 3))))\n",
            ),
            ("directly", definitions, &both("w1")),
        ],
    );
    legs.finish();
}

// spec: spec/03-types.md §3.3.1, §3.11 — PV-d: a name only the body writes, and
// any name in a concrete definition, is fresh, and is refused as today.
#[test]
fn pv_d_a_name_only_the_body_writes_is_fresh() {
    let mut legs = Legs::default();
    for route in ROUTES {
        legs.run(format!("pn {route:?}"), || {
            let message = check(
                route,
                "(defn pn [x] (let [f (fn [:u z] z)] 5))\n",
                "(defn u1 [] (primitives/add-i64 0 (pn 3)))\n",
            )
            .err()
            .expect("ambiguous");
            assert!(
                message.starts_with(
                    "ambiguous type; add an annotation to pin the type of the polymorphic \
                     value monomorphised in `"
                ) && message
                    .ends_with("(a residual unbound type variable reached a codegen position)"),
                "{message}"
            );
        });
    }
    legs.run("h", || {
        let message = check(
            Route::ThisCluster,
            "(defn h [] (let [f (fn [:t z] z)] 11))\n",
            "",
        )
        .err()
        .expect("ambiguous");
        assert_eq!(
            message,
            "ambiguous type; add an annotation to pin the type of the polymorphic value bound in `h` (spec §3.11)"
        );
    });
    for route in ROUTES {
        legs.run(format!("a contradicting annotation {route:?}"), || {
            let message = check(
                route,
                &format!("{TYPES}(defn g [:(Box t) x] (let [k :t \"s\"] 5))\n"),
                "(defn u1 [] (primitives/add-i64 0 (g (Bx 3))))\n",
            )
            .err()
            .expect("refused");
            assert!(message.contains("primitives/String"), "{message}");
            assert!(!message.contains("ambiguous"), "{message}");
        });
    }
    legs.finish();
}

/// A trait for bounded annotations, with an implementation for `Int` alone.
const TRAIT_V: &str =
    "(deftrait V (vv [self] primitives/Int))\n(impl V primitives/Int (defn vv [x] 1))\n";

/// The uses of PV-e: at `(Box Int)`, where `V` holds.
const AT_INT: &str = "(defn u1 [] (primitives/add-i64 0 (g (Bx 3))))\n";

// spec: spec/03-types.md §3.3.1, §3.4 — PV-e: a bound type variable in an
// annotation is read for its name; its bound is judged by the recheck.
#[test]
fn pv_e_a_bounded_annotation_is_read_for_its_name() {
    let mut legs = Legs::default();
    let defn = |params: &str, body: &str| format!("{TYPES}{TRAIT_V}(defn g [{params} x] {body})\n");
    accepted_by_every_route(
        &mut legs,
        "PV-e",
        "",
        &[
            (
                "a parameter",
                defn(":(Box :V t)", "(let [f (fn [:t z] z)] 11)"),
                AT_INT,
            ),
            (
                "a lambda",
                defn(":(Box t)", "(let [f (fn [:(Box :V t) z] z)] 11)"),
                AT_INT,
            ),
            (
                "both",
                defn(":(Box :V t)", "(let [f (fn [:(Box :V t) z] z)] 11)"),
                AT_INT,
            ),
            (
                "a value annotation",
                defn(":(Box :V t)", "(let [k :(Opt :V t) Nn] 5)"),
                AT_INT,
            ),
            (
                "nested in a constructor",
                defn(":(Box t)", "(let [k :(Opt (Box :V t)) Nn] 5)"),
                AT_INT,
            ),
            (
                "a function type with a bounded part",
                defn(":(Box t)", "(let [f (fn [:(Fn [(Box :V t)] t) z] z)] 11)"),
                AT_INT,
            ),
        ],
    );
    let target = format!(
        "{TYPES}{TRAIT_V}(deftrait (P [a]) (w1 [self] primitives/Int) (anchor [self :a y] primitives/Int))\n\
         (impl P (Box :V t) (defn w1 [x] (let [f (fn [:t z] z)] 11)) (defn anchor [x :t y] 1))\n"
    );
    accepted_by_every_route(
        &mut legs,
        "PV-e",
        "",
        &[(
            "a target",
            target,
            "(defn u1 [] (primitives/add-i64 0 (w1 (Bx 3))))\n",
        )],
    );
    // At a type without `V` the recheck's bound check refuses, as today.
    for (label, params, body) in [
        ("a parameter", ":(Box :V t)", "(let [f (fn [:t z] z)] 11)"),
        (
            "a lambda",
            ":(Box t)",
            "(let [f (fn [:(Box :V t) z] z)] 11)",
        ),
        (
            "a value annotation",
            ":(Box t)",
            "(let [k :(Opt :V t) Nn] 5)",
        ),
    ] {
        for route in ROUTES {
            legs.run(format!("PV-e {label} without V {route:?}"), || {
                let message = check(
                    route,
                    &defn(params, body),
                    "(defn u2 [] (primitives/add-i64 0 (g (Bx true))))\n",
                )
                .err()
                .expect("refused");
                assert!(
                    message.contains("V") && message.contains("Bool"),
                    "the missing implementation: {message}"
                );
                assert!(!message.contains("residual"), "{message}");
            });
        }
    }
    legs.finish();
}

// spec: spec/03-types.md §3.3.1 — PV-f: a name only the body writes, which
// the template's check tied to a parameter's, is that parameter's type in
// each instance.
#[test]
fn pv_f_a_body_name_tied_to_a_parameter() {
    let mut legs = Legs::default();
    let definitions = "(defn g [:t x] (let [q (fn [:u z] z) y :u x] 11))\n".to_string();
    for route in ROUTES {
        legs.run(format!("PV-f {route:?}"), || {
            let tc = check(
                route,
                &definitions,
                "(defn u1 [] (primitives/add-i64 0 (g 3)))\n\
                 (defn u2 [] (primitives/add-i64 0 (g true)))\n",
            )
            .unwrap_or_else(|message| panic!("refused: {message}"));
            for (own, other) in [("Int", "Bool"), ("Bool", "Int")] {
                let (_, view) = concrete_views(&tc)
                    .into_iter()
                    .find(|(owner, _)| owner.contains(&format!("/g [primitives/{own}]")))
                    .unwrap_or_else(|| panic!("an instance at {own}"));
                let mut types = Vec::new();
                node_types(&view.body, &mut types);
                assert!(
                    types
                        .iter()
                        .any(|(lambda, t)| *lambda && *t == format!("(Fn [{own}] {own})")),
                    "{own}: {types:?}"
                );
                assert!(
                    !types
                        .iter()
                        .any(|(_, t)| t.contains(&format!("(Fn [{other}] {other})"))),
                    "{own}: {types:?}"
                );
            }
        });
    }
    legs.finish();
}

/// The kind of every node of an annotation. The match is exhaustive, so a
/// kind added to the language fails to compile here until a sample below
/// covers it.
fn kinds(written: &cranelisp_types::TypeExpr, out: &mut std::collections::BTreeSet<&'static str>) {
    use cranelisp_types::TypeExpr;
    match written {
        TypeExpr::Named(_) => {
            out.insert("named");
        }
        TypeExpr::SelfType => {
            out.insert("self");
        }
        TypeExpr::FnType(params, ret) => {
            out.insert("function");
            params.iter().for_each(|param| kinds(param, out));
            kinds(ret, out);
        }
        TypeExpr::TypeVar(_) => {
            out.insert("variable");
        }
        TypeExpr::Applied(_, args) => {
            out.insert("applied");
            args.iter().for_each(|arg| kinds(arg, out));
        }
        TypeExpr::Bounds(_) => {
            out.insert("bounds");
        }
        TypeExpr::BoundedVar(..) => {
            out.insert("bounded variable");
        }
    }
}

// spec: spec/03-types.md §3.3.1, §3.11 — every kind of annotation a lambda's
// parameter can carry, walked from the annotation's own type: each is read
// into the instance's scope, or names nothing there and is judged as today.
#[test]
fn every_kind_of_annotation_is_read() {
    let mut legs = Legs::default();
    let mut covered = std::collections::BTreeSet::new();
    // `None`: the instance is accepted; `Some`: refused with that refusal,
    // as `pn` is or at the template.
    for (annotation, refusal) in [
        (":t", None),
        (":(Opt t)", None),
        (":(Opt :V t)", None),
        (":(Fn [primitives/Int] t)", None),
        (":(Fn [(Opt :V t)] (Box t))", None),
        // A run of bounds names no variable of its own: the parameter's type
        // is free, and an unused lambda is refused as `pn` is.
        (
            ":V :W",
            Some(
                "ambiguous type; add an annotation to pin the type of the polymorphic value \
                 monomorphised in `",
            ),
        ),
        // `self` is no type outside a trait's signatures.
        (":self", Some("unknown type `self` (from module `")),
    ] {
        let lambda = format!("(fn [{annotation} z] z)");
        let parsed = cranelisp_frontend::build_forms(
            &cranelisp_frontend::parse(&format!("(defn k [] {lambda})")).expect("parse"),
        )
        .expect("build");
        let cranelisp_types::TopLevel::Defn(defn) = &parsed[0] else {
            panic!("a defn")
        };
        let cranelisp_types::Expr::Lambda { params, .. } = defn.body() else {
            panic!("a lambda")
        };
        kinds(params[0].1.as_ref().expect("annotated"), &mut covered);
        for route in ROUTES {
            legs.run(format!("{annotation} {route:?}"), || {
                let outcome = check(
                    route,
                    &format!(
                        "{TYPES}{TRAIT_V}(deftrait W (ww [self] primitives/Int))\n\
                         (defn g [:(Box :V t) x] (let [f {lambda}] 11))\n"
                    ),
                    AT_INT,
                );
                match (outcome, refusal) {
                    (Ok(_), None) => {}
                    (Err(message), Some(expected)) => {
                        assert!(message.contains(expected), "{expected}: {message}")
                    }
                    (Ok(_), Some(expected)) => panic!("accepted, expected {expected}"),
                    (Err(message), None) => panic!("refused: {message}"),
                }
            });
        }
    }
    assert_eq!(
        covered.into_iter().collect::<Vec<_>>(),
        [
            "applied",
            "bounded variable",
            "bounds",
            "function",
            "named",
            "self",
            "variable"
        ]
    );
    legs.finish();
}

// spec: design/typecheck monomorphisation §3.7.1 — an annotation the written
// scope cannot read is a loud internal error that names it, never a silently
// short scope. Each cause is forced by hand: the checker itself stores a
// readable type at every annotation it accepted.
#[test]
fn pv_g_an_unreadable_annotation_is_named_loudly() {
    use cranelisp_types::{Expr, Scheme, TopLevel, Type};
    let cases: [(&str, Option<Type>, &str); 3] = [
        (
            ":(Nope t)",
            None,
            "the template's own reading of it fails here",
        ),
        (":(Opt t)", None, "the template stored no type at it"),
        (
            ":(Opt t)",
            Some(Type::Fn(vec![Type::Int], Box::new(Type::Int))),
            "its stored type has another shape",
        ),
    ];
    for (annotation, stored, cause) in cases {
        let tc = check(Route::ThisCluster, TYPES, "").expect("the types");
        let parsed = cranelisp_frontend::build_forms(
            &cranelisp_frontend::parse(&format!("(defn g [x] (fn [{annotation} z] z))"))
                .expect("parse"),
        )
        .expect("build");
        let TopLevel::Defn(mut defn) = parsed.into_iter().next().expect("a form") else {
            panic!("a defn")
        };
        let Expr::Lambda { inferred_type, .. } = defn.body_mut() else {
            panic!("a lambda")
        };
        *inferred_type = stored.map(Box::new);
        let scheme = Scheme {
            type_vars: vec![],
            constraints: Default::default(),
            ty: Type::Fn(vec![Type::Int], Box::new(Type::Int)),
        };
        let mut state = crate::checker::CheckState::new(ModuleFullPath::from("test"));
        let outcome = tc.env().instance_scope(
            &mut state,
            &defn,
            &[Type::Int],
            &Type::Int,
            super::ScopeSource {
                scheme: &scheme,
                in_window: false,
            },
        );
        let message = format!("{:?}", outcome.expect_err(cause));
        assert!(
            message.contains("internal: the written scope of an instance of `g`")
                && message.contains(cause),
            "{annotation}: {message}"
        );
        // It names the annotation it could not read.
        assert!(
            message.contains("Opt") || message.contains("Nope"),
            "{message}"
        );
    }
}

// spec: spec/03-types.md §3.3.1; tests/plan/s130-evidence-delta.md §13.189
// (the survey) — an instance's recheck reads the overload families of the
// cluster it is minted in, written before the template or after it, and a
// live one: the recheck runs in the cluster's own state, not a fresh one.
#[test]
fn sv1_an_instance_recheck_reads_the_clusters_families() {
    let family = "(defn pick ([x] x) ([x y] y))\n";
    let template = "(defn wrap [x] (pick x x))\n";
    let uses = "(defn u1 [] (primitives/add-i64 0 (wrap 3)))\n";
    let mut legs = Legs::default();
    for (label, definitions) in [
        (
            "the family before the template",
            format!("{family}{template}"),
        ),
        (
            "the family after the template",
            format!("{template}{family}"),
        ),
    ] {
        for route in [Route::ThisCluster, Route::LaterModule] {
            legs.run(format!("{label} {route:?}"), || {
                let tc = check(route, &definitions, uses)
                    .unwrap_or_else(|message| panic!("refused: {message}"));
                let minted = concrete_views(&tc)
                    .into_iter()
                    .any(|(owner, _)| owner.contains("wrap") && owner.contains("primitives/Int"));
                assert!(minted, "an instance of `wrap` at Int");
            });
        }
    }
    legs.finish();
}
