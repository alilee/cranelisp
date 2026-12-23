//! Per-submodule tests for `program/body.rs` — Pass-2 body checking: infer each
//! defn body against its registered signature, harvest resolutions/edges, and
//! populate the per-form `FormCheckResult`. Split from the pooled
//! `program/tests.rs` (FIXME 0722); the AST-annotation writeback and the
//! two-pass `check_form` body arms are the sub-topics in sibling files.

use super::*;
use cranelisp_types::ReferenceScope;

use crate::program::test_support::*;

mod annotation;

mod check_form_arms;

fn sentinel_body_frame(module: &ModuleFullPath) -> crate::checker::BodyFrame {
    crate::checker::BodyFrame {
        rigid_vars: HashSet::from([999]),
        held_vars: HashMap::from([(997, Symbol::from("outer-held"))]),
        written_var_scope: Some(HashMap::from([(Symbol::from("outer"), 998)])),
        recursion: Some(crate::checker::RecursionBinding {
            name: Symbol::from("outer-recursion"),
            frame: 0,
        }),
        definition: Some(FQSymbol {
            module: module.clone(),
            symbol: Symbol::from("outer-recursion"),
        }),
        pending_name_uses: vec![crate::candidate_selection::PendingNameUse {
            written_name: Symbol::from("outer-name"),
            source_span: Span::new(80, 81),
            anchor: Type::Int,
            survivors: vec![FQSymbol {
                module: module.clone(),
                symbol: Symbol::from("outer-name"),
            }],
            considered: Vec::new(),
            applications: vec![crate::candidate_selection::PendingApplication {
                call_span: Span::new(82, 83),
                argument_types: vec![Type::Int],
                result_type: Type::Int,
                direct: true,
            }],
        }],
        pending_pattern_uses: vec![crate::candidate_selection::PendingPatternUse {
            written_name: Symbol::from("OuterCtor"),
            source_span: Span::new(84, 85),
            scrutinee: Type::Int,
            binder_anchors: vec![Type::Int],
            survivors: Vec::new(),
            considered: Vec::new(),
        }],
        user_fn_refs: HashMap::from([(
            Span::new(90, 91),
            FQSymbol {
                module: module.clone(),
                symbol: Symbol::from("outer-ref"),
            },
        )]),
        conformance: None,
    }
}

fn register_then_require_body_error(
    tc: &mut crate::checker::TestFixture,
    module: &ModuleFullPath,
    defn: &TopLevel,
) {
    let mut accumulator = ModuleCheckAccumulator::new();
    let registered = tc.register_form(defn, &mut accumulator).unwrap();
    tc.merge_form_result(module, &mut accumulator, registered);
    let expected_frame = sentinel_body_frame(module);
    tc.state.body_frame = expected_frame.clone();
    let frames_before = tc.state.env.top_frame_index();

    assert!(tc.check_form_body(defn, &mut accumulator).is_err());
    assert_eq!(tc.state.env.top_frame_index(), frames_before);
    assert_eq!(tc.state.body_frame, expected_frame);
}

// spec: design/typecheck/checked-body-publication.md §7.3;
//   tests/plan/s121-test-plan.md §3.8 BF-1.
#[test]
fn body_frame_and_scope_restore_together_on_body_error() {
    let mut tc = tc_with_prims();
    let module = ModuleFullPath::from("test");
    let defn = TopLevel::Defn(Defn {
        name: Symbol::from("bad"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None)],
            body: Expr::Apply {
                callee: Box::new(Expr::var(Symbol::from("add-i64"), span(10, 17))),
                args: vec![
                    Expr::var(Symbol::from("x"), span(18, 19)),
                    Expr::BoolLit {
                        value: true,
                        span: span(20, 24),
                        inferred_type: None,
                    },
                ],
                span: span(9, 25),
                resolved_call: None,
                inferred_type: None,
            },
            span: span(0, 26),
        }],
        visibility: Visibility::Public,
        span: span(0, 26),
    });
    register_then_require_body_error(&mut tc, &module, &defn);

    // Candidate-settlement failure takes the same restore path. Two equally
    // typed imported candidates survive inference and are refused only by the
    // final body-scoped candidate drain.
    for source in ["left", "right"] {
        tc.set_current_module(ModuleFullPath::from(source));
        seed_glob_import(&mut tc, &ModuleFullPath::from("primitives"));
        check_src(&mut tc, "(defn choice [:Int x] :Int x)");
    }
    tc.set_current_module(module.clone());
    for source in ["left", "right"] {
        tc.symbol_table_mut()
            .expose_candidate(
                Symbol::from("choice"),
                FQSymbol {
                    module: ModuleFullPath::from(source),
                    symbol: Symbol::from("choice"),
                },
                Visibility::Public,
            )
            .unwrap();
    }
    let candidate_error = TopLevel::Defn(Defn {
        name: Symbol::from("candidate-error"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(
                Symbol::from("x"),
                Some(TypeExpr::Named(cranelisp_types::TypeRef::new(
                    None,
                    TypeName::from("Int"),
                    ReferenceScope::Enclosing,
                ))),
            )],
            body: Expr::Apply {
                callee: Box::new(Expr::var(Symbol::from("choice"), span(110, 116))),
                args: vec![Expr::var(Symbol::from("x"), span(117, 118))],
                span: span(109, 119),
                resolved_call: None,
                inferred_type: None,
            },
            span: span(100, 120),
        }],
        visibility: Visibility::Public,
        span: span(100, 120),
    });
    register_then_require_body_error(&mut tc, &module, &candidate_error);
}

// spec: 03-types §3.5.1 — recursive function inferred as monomorphic via self-reference
#[test]
fn test_check_program_recursive_function() {
    let mut tc = tc_with_prims();
    // (defn fact [n] (if (eq-i64 n 0) 1 (mul-i64 n (fact (sub-i64 n 1)))))
    let program = vec![TopLevel::Defn(Defn {
        name: Symbol::from("fact"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("n"), None)],
            body: Expr::If {
                cond: Box::new(Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("eq-i64"), span(20, 26))),
                    args: vec![
                        Expr::var(Symbol::from("n"), span(27, 28)),
                        Expr::IntLit {
                            value: 0,
                            span: span(29, 30),
                            inferred_type: None,
                        },
                    ],
                    span: span(19, 31),
                    resolved_call: None,
                    inferred_type: None,
                }),
                then_branch: Box::new(Expr::IntLit {
                    value: 1,
                    span: span(33, 34),
                    inferred_type: None,
                }),
                else_branch: Box::new(Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("mul-i64"), span(36, 43))),
                    args: vec![
                        Expr::var(Symbol::from("n"), span(44, 45)),
                        Expr::Apply {
                            callee: Box::new(Expr::var(Symbol::from("fact"), span(47, 51))),
                            args: vec![Expr::Apply {
                                callee: Box::new(Expr::var(Symbol::from("sub-i64"), span(53, 60))),
                                args: vec![
                                    Expr::var(Symbol::from("n"), span(61, 62)),
                                    Expr::IntLit {
                                        value: 1,
                                        span: span(63, 64),
                                        inferred_type: None,
                                    },
                                ],
                                span: span(52, 65),
                                resolved_call: None,
                                inferred_type: None,
                            }],
                            span: span(46, 66),
                            resolved_call: None,
                            inferred_type: None,
                        },
                    ],
                    span: span(35, 67),
                    resolved_call: None,
                    inferred_type: None,
                }),
                span: span(15, 68),
                inferred_type: None,
            },
            span: span(0, 69),
        }],
        visibility: Visibility::Public,
        span: span(0, 69),
    })];

    tc.check_program_self(&program).unwrap();

    if let Some(scheme) = tc
        .symbol_table()
        .get("fact")
        .and_then(Binding::callable)
        .map(|c| &c.arm.scheme)
    {
        assert!(
            scheme.type_vars.is_empty(),
            "fact should be monomorphic (Int -> Int)"
        );
        assert_eq!(scheme.ty, Type::Fn(vec![Type::Int], Box::new(Type::Int)));
    } else {
        panic!("fact not found in symbol table");
    }
}

// spec: 03-types §3.8 — unification failure produces type error
#[test]
fn test_check_program_type_error() {
    let mut tc = tc_with_prims();
    // (defn bad [x] (add-i64 x true)) -- type error: Bool arg to monomorphic Int primitive
    let program = vec![TopLevel::Defn(Defn {
        name: Symbol::from("bad"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None)],
            body: Expr::Apply {
                callee: Box::new(Expr::var(Symbol::from("add-i64"), span(16, 23))),
                args: vec![
                    Expr::var(Symbol::from("x"), span(24, 25)),
                    Expr::BoolLit {
                        value: true,
                        span: span(26, 30),
                        inferred_type: None,
                    },
                ],
                span: span(15, 31),
                resolved_call: None,
                inferred_type: None,
            },
            span: span(0, 32),
        }],
        visibility: Visibility::Public,
        span: span(0, 32),
    })];

    // add-i64 has monomorphic type (Fn [Int Int] Int) so (add-i64 x true) is a
    // type error: Bool cannot unify with Int.
    let result = tc.check_program_self(&program);
    assert!(result.is_err());
}

// spec: 03-types §3.5.1 — all expression types fully resolved after inference
#[test]
fn test_check_program_expr_types_resolved() {
    let mut tc = tc_with_prims();
    // (defn inc [x] (add-i64 x 1))
    let program = vec![TopLevel::Defn(Defn {
        name: Symbol::from("inc"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None)],
            body: Expr::Apply {
                callee: Box::new(Expr::var(Symbol::from("add-i64"), span(16, 23))),
                args: vec![
                    Expr::var(Symbol::from("x"), span(24, 25)),
                    Expr::IntLit {
                        value: 1,
                        span: span(26, 27),
                        inferred_type: None,
                    },
                ],
                span: span(15, 28),
                resolved_call: None,
                inferred_type: None,
            },
            span: span(0, 29),
        }],
        visibility: Visibility::Public,
        span: span(0, 29),
    })];

    let _result = tc.check_program_self(&program).unwrap();

    // All expr_types should be resolved (no Var types)
    for (span, ty) in &tc.state_expr_types_resolved() {
        if let Type::Var(_) = ty {
            panic!("unresolved Var in expr_types at {span}");
        }
    }
}

// spec: 03-types §3.1 — REPL expression inferred as literal type
#[test]
fn test_check_repl_expression() {
    let mut tc = tc_with_prims();
    let input = TopLevel::Expr(Expr::IntLit {
        value: 42,
        span: span(0, 2),
        inferred_type: None,
    });
    let result = tc.check_repl_input_self(&input).unwrap();
    assert_eq!(result.display.as_ref().unwrap().ty, Type::Int);
    assert!(result.display.as_ref().unwrap().scheme.is_none());
}

/// Parse and check `src` in a fresh `tc_with_prims()` fixture (the `test`
/// module glob-imports `primitives`, so every `primitives` name is in scope).
fn check_in_prims(src: &str) -> Result<crate::result::CheckResult, CranelispError> {
    let mut tc = tc_with_prims();
    let sexps = cranelisp_frontend::parse(src).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program)
}

/// Every spelling of an `IO` constructor: bare (reachable through the glob
/// import), module-qualified, dotted, and qualified dotted.
const IO_CTOR_SPELLINGS: &[&str] = &[
    "Pure",
    "Effect",
    "Bind",
    "primitives/Pure",
    "primitives/Effect",
    "primitives/Bind",
    "IO.Pure",
    "IO.Effect",
    "IO.Bind",
    "primitives/IO.Pure",
    "primitives/IO.Bind",
];

// spec: 10-io §10.1 — `IO` is opaque: every spelling of an `IO` constructor
// in expression position is an ordinary undefined name, not a gated one
// (design/typecheck/io-types.md §1).
#[test]
fn io_constructor_spellings_are_undefined_in_value_position() {
    for spelling in IO_CTOR_SPELLINGS {
        let err = check_in_prims(&format!("(defn f [] ({spelling} 1))"))
            .expect_err(&format!("`{spelling}` must not resolve"));
        let message = err.message();
        assert!(
            message.contains("undefined variable") && message.contains(spelling),
            "`{spelling}` must be refused as an undefined name, got: {message}"
        );
        assert!(
            !message.contains("internal"),
            "`{spelling}` has no internal-constructor gate, got: {message}"
        );
    }
}

// spec: 10-io §10.1 — no `IO` constructor spelling resolves in pattern
// position; a bare arm on an `IO` scrutinee finds no `IO.Pure` key and no
// bare candidate (design/typecheck/io-types.md §1).
#[test]
fn io_constructor_spellings_are_unknown_in_pattern_position() {
    for spelling in IO_CTOR_SPELLINGS {
        let err = check_in_prims(&format!(
            "(defn f [:(IO Int) io] (match io [({spelling} x) 0 _ 1]))"
        ))
        .expect_err(&format!("pattern `{spelling}` must not resolve"));
        let message = err.message();
        assert!(
            message.contains("unknown constructor in pattern") && message.contains(spelling),
            "pattern `{spelling}` must be an unknown constructor, got: {message}"
        );
    }
}

// spec: 06-pattern-matching §6.2.2, 08-modules §8.6.6 — control for the two
// refusal cells: a user sum type's constructors resolve in every spelling
// the refusals use, in both positions.
#[test]
fn user_constructor_spellings_resolve_in_value_and_pattern_position() {
    for spelling in ["Wrap", "test/Wrap", "Box2.Wrap", "test/Box2.Wrap"] {
        check_in_prims(&format!(
            "(deftype (Box2 a) Empty (Wrap [:a v]))
             (defn f [] ({spelling} 1))
             (defn g [b] (match b [({spelling} x) x Empty 0]))"
        ))
        .unwrap_or_else(|e| panic!("`{spelling}` must resolve: {}", e.message()));
    }
}

// spec: 10-io §10.2 — a `pure` call resolves to the host-promised primitive
// and is typed from its scheme (design/typecheck/io-types.md §5).
#[test]
fn pure_call_records_builtin_fn() {
    let mut tc = tc_with_prims();
    let sexps = cranelisp_frontend::parse("(defn f [] (pure 1))").expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program)
        .unwrap_or_else(|e| panic!("(pure 1) must check: {}", e.message()));

    let resolutions: Vec<_> = tc.annotated_resolutions().into_values().collect();
    assert!(
        resolutions.iter().any(|r| matches!(
            r,
            cranelisp_types::ResolvedCall::BuiltinFn { name } if name.as_ref() == "pure"
        )),
        "the `pure` call must record BuiltinFn(pure), got {resolutions:?}"
    );
    let f = tc
        .symbol_table()
        .get("f")
        .and_then(Binding::callable)
        .cloned();
    let scheme = f.expect("f is registered").arm.scheme;
    assert_eq!(
        scheme.ty,
        Type::Fn(
            vec![],
            Box::new(Type::ADT(
                FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("IO")),
                vec![Type::Int]
            ))
        )
    );
}

// spec: 03-types §3.5.1 — forward references resolved via two-pass inference
#[test]
fn test_check_program_forward_reference() {
    let mut tc = tc_with_prims();
    // Two functions where the first calls the second
    // (defn double [x] (add-self x))
    // (defn add-self [y] (add-i64 y y))
    //
    // add-i64 is monomorphic (Fn [Int Int] Int), so add-self is pinned to Int.
    // double's type unifies with add-self's type through the call.
    let program = vec![
        TopLevel::Defn(Defn {
            name: Symbol::from("double"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("x"), None)],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-self"), span(18, 26))),
                    args: vec![Expr::var(Symbol::from("x"), span(27, 28))],
                    span: span(17, 29),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: span(0, 30),
            }],
            visibility: Visibility::Public,
            span: span(0, 30),
        }),
        TopLevel::Defn(Defn {
            name: Symbol::from("add-self"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("y"), None)],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-i64"), span(48, 55))),
                    args: vec![
                        Expr::var(Symbol::from("y"), span(56, 57)),
                        Expr::var(Symbol::from("y"), span(58, 59)),
                    ],
                    span: span(47, 60),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: span(31, 61),
            }],
            visibility: Visibility::Public,
            span: span(31, 61),
        }),
    ];

    tc.check_program_self(&program).unwrap();

    // add-self is monomorphic: Fn([Int], Int) — add-i64 pins y to Int
    if let Some(scheme) = tc
        .symbol_table()
        .get("add-self")
        .and_then(Binding::callable)
        .map(|c| &c.arm.scheme)
    {
        assert!(
            scheme.type_vars.is_empty(),
            "add-self should have no quantified vars (monomorphic via add-i64)"
        );
        assert_eq!(
            scheme.ty,
            Type::Fn(vec![Type::Int], Box::new(Type::Int)),
            "add-self: (Fn [Int] Int)"
        );
    } else {
        panic!("add-self not found in symbol table");
    }

    // double should also be monomorphic (calls add-self with Int)
    if let Some(scheme) = tc
        .symbol_table()
        .get("double")
        .and_then(Binding::callable)
        .map(|c| &c.arm.scheme)
    {
        assert!(
            scheme.type_vars.is_empty(),
            "double should have no quantified vars (monomorphic via add-self)"
        );
        assert_eq!(
            scheme.ty,
            Type::Fn(vec![Type::Int], Box::new(Type::Int)),
            "double: (Fn [Int] Int)"
        );
    } else {
        panic!("double not found in symbol table");
    }
}

// spec: 03-types §3.9 — type annotation pins parameter type in forward reference
#[test]
fn test_check_program_forward_reference_pinned() {
    let mut tc = tc_with_prims();
    // (defn double [:Int x] (add-self x))
    // (defn add-self [y] (add-i64 y y))
    // Both are monomorphic: add-i64 pins y to Int, and annotation pins x to Int.
    let program = vec![
        TopLevel::Defn(Defn {
            name: Symbol::from("double"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(
                    Symbol::from("x"),
                    Some(cranelisp_types::TypeExpr::Named(
                        cranelisp_types::TypeRef::new(
                            None,
                            TypeName::from("Int"),
                            ReferenceScope::Enclosing,
                        ),
                    )),
                )],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-self"), span(118, 126))),
                    args: vec![Expr::var(Symbol::from("x"), span(127, 128))],
                    span: span(117, 129),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: span(100, 130),
            }],
            visibility: Visibility::Public,
            span: span(100, 130),
        }),
        TopLevel::Defn(Defn {
            name: Symbol::from("add-self"),
            docstring: None,
            variants: vec![DefnVariant {
                params: vec![(Symbol::from("y"), None)],
                body: Expr::Apply {
                    callee: Box::new(Expr::var(Symbol::from("add-i64"), span(148, 155))),
                    args: vec![
                        Expr::var(Symbol::from("y"), span(156, 157)),
                        Expr::var(Symbol::from("y"), span(158, 159)),
                    ],
                    span: span(147, 160),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: span(131, 161),
            }],
            visibility: Visibility::Public,
            span: span(131, 161),
        }),
    ];

    tc.check_program_self(&program).unwrap();

    // double is pinned: Fn([Int], Int) — annotation + add-i64 both constrain to Int
    if let Some(scheme) = tc
        .symbol_table()
        .get("double")
        .and_then(Binding::callable)
        .map(|c| &c.arm.scheme)
    {
        assert_eq!(scheme.ty, Type::Fn(vec![Type::Int], Box::new(Type::Int)));
    } else {
        panic!("double not found");
    }

    // add-self is also pinned: Fn([Int], Int) — add-i64 constrains y to Int
    if let Some(scheme) = tc
        .symbol_table()
        .get("add-self")
        .and_then(Binding::callable)
        .map(|c| &c.arm.scheme)
    {
        assert_eq!(scheme.ty, Type::Fn(vec![Type::Int], Box::new(Type::Int)));
    } else {
        panic!("add-self not found");
    }
}

// spec: 07-traits §7.5 — builtin function call resolved as BuiltinFn in method resolutions
#[test]
fn test_check_program_check_result_has_builtin_resolutions() {
    let mut tc = tc_with_prims();
    // (defn inc [x] (add-i64 x 1))
    let program = vec![TopLevel::Defn(Defn {
        name: Symbol::from("inc"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None)],
            body: Expr::Apply {
                callee: Box::new(Expr::var(Symbol::from("add-i64"), span(16, 23))),
                args: vec![
                    Expr::var(Symbol::from("x"), span(24, 25)),
                    Expr::IntLit {
                        value: 1,
                        span: span(26, 27),
                        inferred_type: None,
                    },
                ],
                span: span(15, 28),
                resolved_call: None,
                inferred_type: None,
            },
            span: span(0, 29),
        }],
        visibility: Visibility::Public,
        span: span(0, 29),
    })];

    let _result = tc.check_program_self(&program).unwrap();

    // The add-i64 call site should have a BuiltinFn resolution. Post-slim,
    // resolutions are drained off `state` into annotated ASTs on the
    // unified `check_forms` pipeline (which `check_program_self` now uses),
    // so read them back via `annotated_resolutions()`.
    let method_resolutions = tc.annotated_resolutions();
    assert!(!method_resolutions.is_empty());
    let resolution = method_resolutions.get(&span(15, 28)).unwrap();
    match resolution {
        cranelisp_types::ResolvedCall::BuiltinFn { name } => {
            assert_eq!(name.as_ref(), "add-i64");
        }
        _ => panic!("expected BuiltinFn"),
    }
}

// --- Ring 1: Polymorphic ADT program tests ---

// spec: 03-types §3.1 — string literal inferred as String type
#[test]
fn test_check_repl_string_expression() {
    let mut tc = tc_with_prims();
    let input = TopLevel::Expr(Expr::StringLit {
        value: "hello".to_string(),
        span: span(0, 7),
        inferred_type: None,
    });
    let result = tc.check_repl_input_self(&input).unwrap();
    assert_eq!(result.display.as_ref().unwrap().ty, Type::String);
}

// spec: 03-types §3.1 — function returning string literal has String return type
#[test]
fn test_check_program_string_in_function() {
    let mut tc = tc_with_prims();
    // (defn greet [] "hello")
    let program = vec![TopLevel::Defn(Defn {
        name: Symbol::from("greet"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::StringLit {
                value: "hello".to_string(),
                span: span(16, 23),
                inferred_type: None,
            },
            span: span(0, 24),
        }],
        visibility: Visibility::Public,
        span: span(0, 24),
    })];

    tc.check_program_self(&program).unwrap();

    if let Some(scheme) = tc
        .symbol_table()
        .get("greet")
        .and_then(Binding::callable)
        .map(|c| &c.arm.scheme)
    {
        assert_eq!(scheme.ty, Type::Fn(vec![], Box::new(Type::String)));
    } else {
        panic!("greet not found in symbol table");
    }
}

// --- Ring 2: Constrained polymorphism tests ---

// spec: 03-types §3.3.4 / §3.10 [S109 W6.3 — user ruling] (U7) — a `defn`
// body that DEFINES a rank-1 polymorphic function value is a legitimate
// syntactic value; the written `:b` is IRRELEVANT. `(defn mk [] (fn [:b y]
// y))` and its unwritten twin `(defn mkid [] (fn [y] y))` are the SAME thing
// — BOTH accepted with the SAME scheme (`∀a. (Fn [] (Fn [a] a))`). Likewise
// `(defn weird [x] (fn [:b y] x))` == `(defn constf [x] (fn [y] x))`
// (`∀a b. (Fn [a] (Fn [b] a))`). The former eager escape check
// ("a polymorphic function cannot be returned or stored as a value: rank-2")
// OVER-REJECTED the written forms while their unwritten twins compiled; it
// was removed. This test pins the written≡unwritten PARITY — it fails if the
// eager check is re-introduced (the written forms would reject again).
#[test]
fn u7_rank1_poly_fn_return_written_and_unwritten_parity_accepted() {
    // Accept `src`, return the named entry's generalized scheme (clone).
    fn scheme_of(src: &str, name: &str) -> cranelisp_types::Scheme {
        let mut tc = tc_with_prims();
        let sexps = cranelisp_frontend::parse(src).expect("parse");
        let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
        tc.check_program_self(&program).unwrap_or_else(|e| {
            panic!("`{src}` MUST be accepted (rank-1 poly-return, W6.3 ruling); got {e:?}")
        });
        let table = tc.symbol_table();
        let Some(scheme) = table
            .get(name)
            .and_then(Binding::callable)
            .map(|c| &c.arm.scheme)
        else {
            panic!("{name} not found after checking `{src}`");
        };
        scheme.clone()
    }

    // Shape assertion: `∀a. (Fn [] (Fn [a] a))` — ONE quantified var, a
    // nullary outer fn whose result is the identity fn (inner param ≡ ret).
    fn assert_mk_shape(scheme: &cranelisp_types::Scheme, label: &str) {
        assert_eq!(
            scheme.type_vars.len(),
            1,
            "{label} MUST generalize to ONE quantified var; got {scheme:?}"
        );
        match &scheme.ty {
            Type::Fn(outer_params, outer_ret) => {
                assert!(
                    outer_params.is_empty(),
                    "{label} outer fn is nullary; got {scheme:?}"
                );
                match &**outer_ret {
                    Type::Fn(inner_params, inner_ret) => {
                        assert_eq!(inner_params.len(), 1, "{label}: {scheme:?}");
                        assert_eq!(
                            inner_params[0], **inner_ret,
                            "{label} inner fn MUST be the identity (param ≡ ret); got {scheme:?}"
                        );
                    }
                    other => panic!("{label} result MUST be a Fn; got {other:?}"),
                }
            }
            other => panic!("{label} MUST be a Fn; got {other:?}"),
        }
    }

    // mk (written `:b`) ≡ mkid (unwritten) — same scheme, both accepted.
    assert_mk_shape(
        &scheme_of("(defn mk [] (fn [:b y] y))", "mk"),
        "mk (written)",
    );
    assert_mk_shape(
        &scheme_of("(defn mkid [] (fn [y] y))", "mkid"),
        "mkid (unwritten)",
    );

    // weird (written `:b`) ≡ constf (unwritten) — `∀a b. (Fn [a] (Fn [b] a))`.
    for (src, name, label) in [
        ("(defn weird [x] (fn [:b y] x))", "weird", "weird (written)"),
        (
            "(defn constf [x] (fn [y] x))",
            "constf",
            "constf (unwritten)",
        ),
    ] {
        let scheme = scheme_of(src, name);
        assert_eq!(
            scheme.type_vars.len(),
            2,
            "{label} MUST generalize to TWO quantified vars; got {scheme:?}"
        );
    }
}

// spec: 03-types §3.3.4 / §3.10 / §3.11 [S109 W6.3 — user ruling] (U7) — with
// the eager poly-as-value escape check REMOVED, defining a rank-1 poly value
// (applied in place, OR let-stored-and-returned) is accepted; the GENUINE
// restrictions are enforced by their real mechanisms, NOT an eager check:
//   - B-1 `(defn f1 [x] ((fn [:b y] y) x))` — applied in place → `∀a. (Fn
//     [a] a)`, accepted (unchanged);
//   - mk3 `(defn mk3 [] (let [g (fn [:b y] y)] g))` — the FORMER fence,
//     now ACCEPTED (it defines a rank-1 poly value; the written `:b` is
//     irrelevant, cf. its unwritten twin which always compiled);
//   - MULTI-TYPE use of one instance → the value restriction / unification
//     (a type conflict), STILL rejected;
//   - RANK-2 (poly value used at two types inside a callee) → unification,
//     STILL rejected;
//   - a RESULT-ONLY var held unresolved → the §3.11 ambiguity gate, STILL
//     rejected. These three confirm the removed check was purely over-firing.
#[test]
fn u7_rank1_poly_value_accepted_genuine_restrictions_enforced_elsewhere() {
    // B-1 accept — `∀a. (Fn [a] a)`, ONE quantified var, inner identity.
    let mut tc = tc_with_prims();
    let sexps = cranelisp_frontend::parse("(defn f1 [x] ((fn [:b y] y) x))").expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program).expect(
        "a lambda APPLIED IN PLACE at a generic arg is instantiation-at-use \
         (§3.10) — MUST be accepted (B-1)",
    );
    let table = tc.symbol_table();
    let Some(scheme) = table
        .get("f1")
        .and_then(Binding::callable)
        .map(|c| &c.arm.scheme)
    else {
        panic!("f1 not found");
    };
    assert_eq!(
        scheme.type_vars.len(),
        1,
        "f1 MUST generalize to ONE quantified var (∀a. (Fn [a] a)); got {scheme:?}"
    );
    match &scheme.ty {
        Type::Fn(params, ret) => {
            assert_eq!(params.len(), 1);
            assert_eq!(
                params[0], **ret,
                "f1 param and return MUST be the SAME var (identity); got {:?}",
                scheme.ty
            );
        }
        _ => panic!("f1 MUST be a Fn type; got {:?}", scheme.ty),
    }

    // mk3 accept (FLIPPED from the former reject) — a let-stored-and-returned
    // rank-1 poly value is legitimate; `∀a. (Fn [] (Fn [a] a))`.
    let mut tc2 = tc_with_prims();
    let sexps2 =
        cranelisp_frontend::parse("(defn mk3 [] (let [g (fn [:b y] y)] g))").expect("parse");
    let program2 = cranelisp_frontend::build_forms(&sexps2).expect("build_forms");
    tc2.check_program_self(&program2).expect(
        "a let-stored-and-returned rank-1 poly `fn` MUST be accepted (W6.3 ruling — \
         the written `:b` is irrelevant, cf. its always-compiling unwritten twin)",
    );

    // MULTI-TYPE use of ONE instance is STILL rejected — by unification, not
    // an eager check: `mkid` yields a fresh `(Fn [a] a)`; using it at String
    // then Int inside a body is a type conflict.
    let mut tc3 = tc_with_prims();
    let sexps3 = cranelisp_frontend::parse(
        "(defn mkid [] (fn [y] y))\n\
         (defn mtu [] (let [f (mkid)] (let [a (f \"x\")] (f 5))))",
    )
    .expect("parse");
    let program3 = cranelisp_frontend::build_forms(&sexps3).expect("build_forms");
    let err3 = tc3.check_program_self(&program3).expect_err(
        "multi-type USE of one poly instance MUST be rejected by unification (value \
         restriction), independent of the removed eager check",
    );
    let msg3 = format!("{err3}").to_lowercase();
    assert!(
        msg3.contains("mismatch") || msg3.contains("expected"),
        "multi-type-use rejection is a unification type conflict; got: {msg3}"
    );

    // RANK-2 (a poly value used at two types inside a callee) is STILL
    // rejected — by unification.
    let mut tc4 = tc_with_prims();
    let sexps4 =
        cranelisp_frontend::parse("(defn apply2 [f] (let [a (f \"x\")] (f 5)))").expect("parse");
    let program4 = cranelisp_frontend::build_forms(&sexps4).expect("build_forms");
    let err4 = tc4
        .check_program_self(&program4)
        .expect_err("rank-2 (poly arg used at two types) MUST be rejected by unification");
    let msg4 = format!("{err4}").to_lowercase();
    assert!(
        msg4.contains("mismatch") || msg4.contains("expected"),
        "rank-2 rejection is a unification type conflict; got: {msg4}"
    );

    // An unused generic definition is admitted; its unresolved runtime use is not.
    let mut tc5 = tc_with_prims();
    let sexps5 = cranelisp_frontend::parse("(defn constf [x] (fn [y] x))\n(defn g [] (constf 5))")
        .expect("parse");
    let program5 = cranelisp_frontend::build_forms(&sexps5).expect("build_forms");
    tc5.check_program_self(&program5)
        .expect("an unused generic wrapper is admitted");
    let mut tc5 = tc_with_prims();
    let use_sexps = cranelisp_frontend::parse(
        "(defn constf [x] (fn [y] x)) (defn g [] (constf 5)) (let [f (g)] 0)",
    )
    .unwrap();
    let use_forms = cranelisp_frontend::build_forms(&use_sexps).unwrap();
    let err5 = tc5
        .check_program_self(&use_forms)
        .expect_err("an unresolved runtime use is rejected");
    let msg5 = format!("{err5}").to_lowercase();
    assert!(
        msg5.contains("ambiguous"),
        "the result-var rejection is the §3.11 ambiguity gate; got: {msg5}"
    );
}

// spec: 03-types §3.3.3 [S109 W6.3] (U4 / R12 neg, FIXME 0597) — the
// value-position satisfaction check MUST reject a CONCRETE but NON-NOMINAL
// expr type. `concrete_type_name` returns `None` for a `Fn` type; treating
// `None` as "skip the check" silently ACCEPTED `(defn g1 [] :NumT (fn [:Int
// y] y))` — a function type implements NO trait (impls are keyed by type
// name), so MUST (c)'s "iff" requires rejection. The `Type::Var` skip
// (row 17) is correct; the concrete-non-nominal skip was the false accept.
#[test]
fn u4_value_position_constraint_rejects_non_nominal_fn_type() {
    const NUMT: &str = "(deftrait NumT (nadd [a b] self))\n\
         (impl NumT Int (defn nadd [a b] (add-i64 a b)))\n";
    let mut tc = tc_with_prims();
    let sexps = cranelisp_frontend::parse(&format!("{NUMT}(defn g1 [] :NumT (fn [:Int y] y))"))
        .expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    let err = tc.check_program_self(&program).expect_err(
        "a value-position `:NumT` on a `(Fn [Int] Int)` MUST be rejected — a \
         function type implements no trait (§3.3.3 MUST (c), FIXME 0597)",
    );
    let msg = format!("{err:?}");
    assert!(
        !msg.contains("unknown type"),
        "the failed satisfaction check MUST name the trait, never `unknown type`; got: {msg}"
    );
}

// spec: 03-types §3.3.3 [S109 W6.3] (U4) — a value-position CONSTRAINT is a
// pure SATISFACTION CHECK (`infer_annotate` trait arm): accepted iff the
// expr's concrete type implements the trait, and it changes NOTHING. R12 pos:
// `(defn f12 [] :Num2 5)` → `(Fn [] Int)` (Int satisfies Num2; the type of `5`
// is unchanged). R12 neg: `(defn f12b [] :Num2 "s")` → rejected (String has no
// Num2 impl), and NEVER `unknown type` (the trait is recognised as a
// constraint, not resolved as a missing type).
#[test]
fn u4_value_position_constraint_is_a_satisfaction_check() {
    const NUM2: &str = "(deftrait Num2 (nadd [a b] self))\n\
         (impl Num2 Int (defn nadd [a b] (add-i64 a b)))\n";
    // R12 pos — Int satisfies Num2; the type of `5` is unchanged.
    let mut tc = tc_with_prims();
    let sexps = cranelisp_frontend::parse(&format!("{NUM2}(defn f12 [] :Num2 5)")).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program)
        .expect("a value-position `:Num2 5` MUST be an accepted satisfaction check (row 12)");
    let table = tc.symbol_table();
    let Some(scheme) = table
        .get("f12")
        .and_then(Binding::callable)
        .map(|c| &c.arm.scheme)
    else {
        panic!("f12 not found");
    };
    assert_eq!(
        scheme.ty,
        Type::Fn(vec![], Box::new(Type::Int)),
        "`:Num2 5` MUST NOT change the type of `5` — f12 is `(Fn [] Int)`; got {:?}",
        scheme.ty
    );

    // R12 neg — String has no Num2 impl; the satisfaction check rejects it,
    // never `unknown type`.
    let mut tc2 = tc_with_prims();
    let sexps2 =
        cranelisp_frontend::parse(&format!("{NUM2}(defn f12b [] :Num2 \"s\")")).expect("parse");
    let program2 = cranelisp_frontend::build_forms(&sexps2).expect("build_forms");
    let err = tc2
        .check_program_self(&program2)
        .expect_err("`:Num2 \"s\"` (no String impl) MUST fail the satisfaction check (row 12)");
    let msg = format!("{err:?}");
    assert!(
        !msg.contains("unknown type"),
        "the failed satisfaction check MUST name the trait, never `unknown type`; got: {msg}"
    );
}

// spec: 07-traits §7.11.2 edge (c) (F-D2-10, FIXME 0672) — a NULLARY
// return-type-dispatched method (`(zed)`, `Self` in return) pinned by an
// annotation to a type with NO impl MUST reject at typecheck with the located
// "no impl of trait X for type Y" error naming the owning trait — uniform with
// the unary sibling (F-D2-7), NEVER a codegen `undefined function` leak. The
// chokepoint is `retry_trait_uses`: the nullary dispatch defers at
// `infer_apply` (return type still a Var), settles under the `:Widget`
// annotation, and the settlement re-attempt now PROPAGATES the located no-impl
// error `try_resolve_trait_method` raises (pre-S114 it swallowed it via
// `if let Ok(Some(..))`). This unit-pins the producer chokepoint the e2e
// F-D2-10 cells flip against; it FAILS on revert of the Err-propagation.
#[test]
fn nullary_return_dispatch_no_impl_rejects_at_typecheck_naming_trait() {
    const SRC: &str = "(deftrait Zeroable (zed [] self))\n\
         (impl Zeroable Int (defn zed [] 0))\n\
         (deftype Widget (MkW [:Int n]))\n\
         (defn getw [] (let [x :Widget (zed)] x))\n";
    let mut tc = tc_with_prims();
    let sexps = cranelisp_frontend::parse(SRC).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    let err = tc.check_program_self(&program).expect_err(
        "a nullary return-dispatch `:Widget (zed)` to a type with NO Zeroable \
         impl MUST reject at typecheck (F-D2-10, §7.11.2(c)), never leak to codegen",
    );
    let msg = format!("{err:?}");
    assert!(
        msg.contains("no impl") && msg.contains("Zeroable"),
        "the no-impl reject MUST name the owning trait `Zeroable` \
         (§7.11.2(c)); got: {msg}"
    );
}

// spec: 07-traits §7.11.2 edge (c) (F-D2-10 precision twin) — the fix must not
// over-reject: a nullary return-dispatch pinned to a type that DOES have an
// impl (`:Int (zed)`) type-checks cleanly. Guards against the Err-propagation
// rejecting a valid dispatch.
#[test]
fn nullary_return_dispatch_with_impl_type_checks_clean() {
    const SRC: &str = "(deftrait Zeroable (zed [] self))\n\
         (impl Zeroable Int (defn zed [] 0))\n\
         (defn getz [] (let [x :Int (zed)] x))\n";
    let mut tc = tc_with_prims();
    let sexps = cranelisp_frontend::parse(SRC).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program).expect(
        "a nullary return-dispatch `:Int (zed)` to a type WITH a Zeroable impl \
         MUST type-check cleanly (F-D2-10 must not over-reject)",
    );
}

// spec: spec/05-definitions.md §5.1.2 — multi-clause `defn` self-call
//   (S112 leg a back-flow; UW-7 unit counterpart, was FIXME 0432 Face B).
//   A multi-signature `defn` is inference-equivalent to its clauses written
//   as separate mutually-recursive functions, so an UNannotated `sum-to`
//   whose 1-arg clause delegates `(sum-to n 0)` to the 2-arg clause — whose
//   own `add-i64`/`sub-i64`/`eq-i64` pin it to `(Fn [Int Int] Int)` — now
//   INFERS: the delegation pins `n : Int`. It MUST type-check cleanly (no
//   `ambiguous` error, no monomorphiser panic — the residual `Var` the old
//   drifted §5.1.2 left is dissolved by the back-flow).
#[test]
fn multi_clause_defn_self_call_backflow_infers_not_ambiguous() {
    let mut tc = tc_with_prims();
    // The 0642/0432 shape verbatim: 1-arg clause delegates to the 2-arg
    // clause, which self-recurses; all arithmetic qualified/concrete.
    let src = "\
        (defn sum-to ([n] (sum-to n 0))\n\
                     ([n acc] (if (primitives/eq-i64 n 0) acc\n\
                                  (sum-to (primitives/sub-i64 n 1) (primitives/add-i64 acc n)))))";
    let sexps = cranelisp_frontend::parse(src).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    // MUST be Ok — NEVER a panic and NEVER an ambiguity error. Drives the
    // full pipeline in a debug build (the build the old `:1016`
    // `debug_assert!` was live in), so it also guards the no-panic property.
    tc.check_program_self(&program).expect(
        "the delegating 1-arg clause pins `n : Int` through the 2-arg sibling \
         (§5.1.2 back-flow) — `sum-to` MUST infer, not be ambiguous",
    );
}

// spec: spec/03-types.md §3.11 — NEGATIVE companion: a generic top-level
//   defn is a sound `Polymorphic` template, NOT an ambiguity error. This
//   distinguishes a quantified scheme variable (fine) from a free-at-root
//   un-generalisable var (ambiguous).
#[test]
fn generic_defn_is_polymorphic_not_ambiguous() {
    let mut tc = tc_with_prims();
    let sexps = cranelisp_frontend::parse("(defn id [x] x)").expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    // A generic defn must check cleanly (no ambiguity error) and land in the
    // slot-less Polymorphic arm.
    tc.check_program_self(&program)
        .expect("a generic defn must NOT be rejected as ambiguous");
    assert!(
        matches!(
            tc.symbol_table()
                .get("id")
                .and_then(Binding::callable)
                .map(|c| &c.arm.life),
            Some(Life::Template {
                kind: TemplateKind::Parametric,
                ..
            })
        ),
        "a generic defn is a sound Polymorphic template, not an error",
    );
}

// spec: spec/09-macros.md §9.3.4 — forward reference to undefined macro is
// not expanded. Harvested from
// `tests/legacy/ring3_repl.rs::r3_neg_forward_reference_not_expanded`
// (FIXME 0125, REGRESSION-GUARD). Macro expansion is a frontend concern;
// the typecheck-internal fact this guards is the consequence: calling a
// name that was never defined as a macro is treated as an ordinary
// application of an undefined symbol and MUST fail to typecheck (it is NOT
// silently macro-expanded into success). This pins the "no implicit
// forward-ref expansion" guarantee at the typecheck seam.
#[test]
fn r3_neg_forward_reference_not_expanded() {
    let mut tc = tc_with_prims();
    let sexps = cranelisp_frontend::parse("(defn use-it [] (not-yet-defined 42))")
        .expect("parse must succeed");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms must succeed");
    let result = tc.check(
        &program,
        &test_ctx(),
        cranelisp_types::ModuleStrategy::Additive,
    );
    assert!(
        result.is_err(),
        "a forward reference to an undefined name must fail to typecheck, \
         not be silently macro-expanded; got Ok"
    );
}

// =========================================================================
// S82 harvest (FIXME 0134): `assert_type_error(...)` callsites from the
// quarantined legacy ring0/ring1 files, reduced to direct `tc.check()`
// Err-expecting unit tests. Each pins a typecheck-internal rejection that
// is not separately covered by the existing infer/program unit suite.
// Source programs are reproduced verbatim from the legacy file; assertions
// assert ONLY that the program fails to typecheck (error message text is
// not pinned — the legacy `assert_type_error` passed `""`).
// =========================================================================

// spec: spec/03-types.md §3.5 — Float cannot be passed to an Int-typed
// primitive. Harvested from `tests/legacy/ring0.rs::float_type_error_mixed`.
#[test]
fn harvest_float_type_error_mixed() {
    assert_check_rejects("(defn main [] (add-i64 1 1.5))");
}

// spec: spec/03-types.md §3.5 — String cannot be passed where Int is
// expected. Harvested from
// `tests/legacy/ring1.rs::error_string_where_int_expected`.
#[test]
fn harvest_error_string_where_int_expected() {
    assert_check_rejects("(defn main [] (add-i64 \"hello\" 1))");
}

// spec: spec/03-types.md §3.5 — Int cannot be passed where String is
// expected (str-len arg). Harvested from
// `tests/legacy/ring1.rs::error_int_where_string_expected`.
#[test]
fn harvest_error_int_where_string_expected() {
    assert_check_rejects("(defn main [] (str-len 42))");
}

// spec: spec/05-definitions.md §5.2.7 — a constructor field's declared type
// is enforced at the call site (Bool where the field is :Int). Harvested
// from `tests/legacy/ring1.rs::error_adt_constructor_wrong_type`.
#[test]
fn harvest_error_adt_constructor_wrong_type() {
    assert_check_rejects(
        "(deftype Point [:Int x :Int y]) (defn main [] (match (Point true 2) [(Point x y) x]))",
    );
}

// spec: spec/04-expressions.md §4.4 — `if` branches must unify; a String
// then-branch and an Int else-branch is a type error. Harvested from
// `tests/legacy/ring1.rs::error_if_branches_type_mismatch_string_int`.
#[test]
fn harvest_error_if_branches_type_mismatch_string_int() {
    assert_check_rejects("(defn main [] (if true \"hello\" 42))");
}

// spec: spec/08-modules.md §8.6.1; S126 ruling "own-module qualified names are
// canonical" — a `let` binder named `helper` does not capture `test/helper`:
// the qualified name is the module's `helper` (returns Bool), so `caller`
// returns Bool. Capture by the identity binder would return Int.
#[test]
fn self_qualified_ref_let_binder_does_not_capture_sec_8_6_1() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn helper [:primitives/Int y] :primitives/Bool true)\n\
         (defn caller [:primitives/Int x] (let [helper (fn [:primitives/Int z] z)] (test/helper x)))",
    );
    assert_eq!(return_type_of(&tc, "caller"), Type::Bool);
    assert_eq!(
        var_resolutions_named(&tc, "caller", "test/helper"),
        vec![cranelisp_types::VarRef::Global(fq_sym("test", "helper"))],
    );
}

// spec: spec/08-modules.md §8.6.1; S126 ruling "own-module qualified names are
// canonical" — the match-arm twin: a whole-value pattern binder `helper` does
// not capture `test/helper` in value position, so `caller` returns the module
// function `(Fn [Int] Bool)`, not the Int scrutinee.
#[test]
fn self_qualified_ref_match_arm_binder_does_not_capture_sec_8_6_1() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn helper [:primitives/Int y] :primitives/Bool true)\n\
         (defn caller [:primitives/Int x] (match x [helper test/helper]))",
    );
    assert_eq!(
        return_type_of(&tc, "caller"),
        Type::Fn(vec![Type::Int], Box::new(Type::Bool))
    );
    assert_eq!(
        var_resolutions_named(&tc, "caller", "test/helper"),
        vec![cranelisp_types::VarRef::Global(fq_sym("test", "helper"))],
    );
}

// spec: spec/08-modules.md §8.6.6 + S113 0655 (ruling (a)) — an UNSHADOWED
// self-qualified defn-body self-call `(test/qloop x)` type-checks (the
// normalized bare `qloop` hits the recursion-local env binding), the seam the
// §4.6 shadow cells above share with the top-level path. The CARRIER the
// backend keys its ONE fetch on (whose mid-graph absence is the batch
// `undefined function: user/qloop` leak, FIXME 0655) is drained from the
// transient `method_resolutions` into the codegen_view at finalize and is
// observed END-TO-END by the e2e cell
// `qualified_self_reference_mc_x3::qualified_own_module_self_ref_batch_no_codegen_leak`
// (the fixture's committed view resolves the qualified spelling the batch
// module-graph path cannot, so the carrier drop is only an e2e-visible fault).
#[test]
fn self_qualified_defn_body_self_call_type_checks() {
    let mut tc = tc_with_prims();
    let src = "(defn qloop [x] (if true 0 (test/qloop x)))";
    let sexps = cranelisp_frontend::parse(src).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program).expect(
        "a self-qualified defn-body self-call MUST type-check (ruling (a): \
         `test/qloop` in module `test` IS the recursion-local `qloop`)",
    );
    let table = tc.symbol_table();
    let Some(scheme) = table
        .get("qloop")
        .and_then(Binding::callable)
        .map(|c| &c.arm.scheme)
    else {
        panic!("qloop not found");
    };
    // Body `(if true 0 (test/qloop x))`: the `0` branch fixes the return to
    // Int; `x` is otherwise unconstrained (passed only to the recursive
    // self-call), so the param stays a free var — `(Fn [a] Int)`. The
    // load-bearing fact is that the self-call RESOLVED (the recursion is
    // well-typed with an Int result), not that it errored on `test/qloop`.
    match &scheme.ty {
        Type::Fn(params, ret) => {
            assert_eq!(params.len(), 1);
            assert_eq!(
                **ret,
                Type::Int,
                "the self-referencing `qloop` MUST return Int; got {:?}",
                scheme.ty
            );
        }
        other => panic!("expected qloop: (Fn [a] Int); got {other:?}"),
    }
}

/// Check `src` in module `m` (with `f` public there), then make `test` the
/// current module with `m/f` imported — the condition 47 world: an own-module
/// `f` and an imported `f` share one spelling. The exposure is private, as
/// `(import [m [f]])` installs it; `seed_specific_import` exposes publicly,
/// which is an export and would answer `test/f` (§8.6.5 rule 1).
fn tc_with_imported_f(imported_f: &str) -> TestFixture {
    let mut tc = tc_with_prims();
    tc.set_current_module(ModuleFullPath::from("m"));
    check_src(&mut tc, imported_f);
    tc.clear_transient_state();
    tc.set_current_module(ModuleFullPath::from("test"));
    tc.symbol_table_mut()
        .expose_candidate(
            Symbol::from("f"),
            fq_sym("m", "f"),
            cranelisp_types::Visibility::Private,
        )
        .expect("test import must install");
    tc
}

/// The `VarRef` recorded for every `Var` named `name` in `defn`'s codegen view.
fn var_resolutions_named(tc: &TestFixture, defn: &str, name: &str) -> Vec<cranelisp_types::VarRef> {
    let view = main_codegen_view_of(tc, defn);
    let mut out = Vec::new();
    collect_var_resolutions(&view, &mut out);
    out.into_iter()
        .filter(|(written, _)| written == name)
        .map(|(_, resolution)| resolution)
        .collect()
}

fn return_type_of(tc: &TestFixture, defn: &str) -> Type {
    let table = tc.symbol_table();
    let scheme = &table
        .get(defn)
        .and_then(Binding::callable)
        .unwrap_or_else(|| panic!("{defn} not found"))
        .arm
        .scheme;
    match &scheme.ty {
        Type::Fn(_, ret) => (**ret).clone(),
        other => panic!("{defn} is not a function: {other:?}"),
    }
}

// spec: spec/08-modules.md §8.6.1, §8.6.5 rule 1 — condition 47 (S126): in a
// module that defines `f` and imports a different `f`, the own-module
// spelling `test/f` names the local definition. The call takes the local
// type (Int, where the import returns String), records the `VarRef::Global`
// carrier on the local identity, and records the `callees` edge. Bare `(f 2)`
// keeps both candidates and stays ambiguous: qualification adds no shadowing.
#[test]
fn own_module_qualified_call_selects_local_over_import() {
    let mut tc = tc_with_imported_f("(defn f [:primitives/Int n] :primitives/String \"s\")");
    check_src(
        &mut tc,
        "(defn f [:primitives/Int n] :primitives/Int (primitives/mul-i64 n 9))\n\
         (defn g [] (test/f 2))",
    );
    assert_eq!(return_type_of(&tc, "g"), Type::Int);
    assert_eq!(
        var_resolutions_named(&tc, "g", "test/f"),
        vec![cranelisp_types::VarRef::Global(fq_sym("test", "f"))],
    );
    assert_eq!(callees_of(&tc, "test", "g"), vec![fq_sym("test", "f")]);

    // Control: the bare spelling has two candidates both accepting Int, and
    // nothing constrains the result, so it is ambiguous.
    let mut bare = tc_with_imported_f("(defn f [:primitives/Int n] :primitives/String \"s\")");
    let sexps = cranelisp_frontend::parse(
        "(defn f [:primitives/Int n] :primitives/Int (primitives/mul-i64 n 9))\n\
         (defn h [] (f 2))",
    )
    .expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    let err = bare
        .check_program_self(&program)
        .expect_err("bare `(f 2)` names two candidates and MUST stay ambiguous");
    assert!(
        format!("{err}").to_lowercase().contains("ambiguous"),
        "bare control must be an ambiguity; got {err}"
    );
}

// spec: spec/08-modules.md §8.6.1, §8.6.5 rule 1 — S126 §31.3 lead 3: the
// own-module spelling `test/f` names the local `f` (Int) only, so a call whose
// argument fits only the imported `m/f` (String) is a type mismatch. It must
// not fall back to the whole candidate set, where `m/f` would type-check and be
// called silently. The control `(m/f "s")` checks and records the `m/f` edge,
// which arms the `callees` observation used against the subject.
#[test]
fn own_module_qualified_call_refuses_argument_fitting_only_import() {
    const IMPORTED_F: &str = "(defn f [:primitives/String s] :primitives/Int 7)";
    const LOCAL_F: &str = "(defn f [:primitives/Int n] :primitives/Int (primitives/mul-i64 n 9))";

    let mut tc = tc_with_imported_f(IMPORTED_F);
    let sexps = cranelisp_frontend::parse(&format!("{LOCAL_F}\n(defn g [] (test/f \"s\"))"))
        .expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    let err = tc
        .check_program_self(&program)
        .expect_err("`(test/f \"s\")` names only the local Int `f` and MUST be refused");
    let message = format!("{err}");
    assert!(
        message.contains("type mismatch")
            && message.contains("primitives/Int")
            && message.contains("primitives/String"),
        "the refusal must be the Int/String type mismatch; got {message}"
    );
    let m_f = fq_sym("m", "f");
    let path = ModuleFullPath::from("test");
    let published_callees = tc
        .modules
        .get(&path)
        .and_then(|module| module.get("g").map(|g| g.callees().to_vec()));
    assert!(
        !published_callees
            .as_ref()
            .is_some_and(|callees| callees.contains(&m_f)),
        "`g` must record no `callees` edge to `m/f`; found {published_callees:?}"
    );

    // Control: the import's own spelling takes the String argument and records
    // the edge the subject must not.
    let mut control = tc_with_imported_f(IMPORTED_F);
    check_src(&mut control, &format!("{LOCAL_F}\n(defn h [] (m/f \"s\"))"));
    assert_eq!(return_type_of(&control, "h"), Type::Int);
    assert_eq!(callees_of(&control, "test", "h"), vec![m_f]);
}

// spec: spec/08-modules.md §8.6.1, §8.6.6 — a same-program call through the
// own-module spelling, `main` → `(test/f 1)`, with no competing import: the
// carrier names the local and the `callees` edge is recorded. This driver
// writes into the live tables, so it does not exercise cluster staging; the
// batch e2e cell (`qualified_self_reference_mc_x3`) is the staging guard.
#[test]
fn own_module_qualified_same_program_call_records_carrier_and_edge() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn f [:primitives/Int n] :primitives/Int (primitives/add-i64 n 1))\n\
         (defn main [] (test/f 1))",
    );
    assert_eq!(return_type_of(&tc, "main"), Type::Int);
    assert_eq!(
        var_resolutions_named(&tc, "main", "test/f"),
        vec![cranelisp_types::VarRef::Global(fq_sym("test", "f"))],
    );
    assert_eq!(callees_of(&tc, "test", "main"), vec![fq_sym("test", "f")]);
}

// spec: spec/05-definitions.md §5.1.2, spec/08-modules.md §8.6.6 — a
// same-unit multi-arity family called through the own-module spelling
// `(test/f 1 2)` selects the two-parameter arm, as the bare spelling does.
#[test]
fn own_module_qualified_multi_arity_call_selects_arm() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn f ([:primitives/Int a] :primitives/Int a)\n\
                 ([:primitives/Int a :primitives/Int b] :primitives/Int (primitives/add-i64 a b)))\n\
         (defn g [] (test/f 1 2))",
    );
    assert_eq!(return_type_of(&tc, "g"), Type::Int);
    let dispatches: Vec<_> = tc
        .annotated_resolutions()
        .into_values()
        .filter_map(|resolution| match resolution {
            ResolvedCall::SigDispatch { target } => Some(target),
            _ => None,
        })
        .collect();
    assert!(
        dispatches.contains(&overload_target("test", "f", 1)),
        "`(test/f 1 2)` must select the two-parameter arm; found {dispatches:?}"
    );
    assert!(
        !dispatches.contains(&overload_target("test", "f", 0)),
        "`(test/f 1 2)` must not select the one-parameter arm; found {dispatches:?}"
    );
}

/// The module function every binder cell calls: Int → Int. A captured
/// binder in these cells has a Bool result or is not callable at one Int.
const OWN_F: &str = "(defn f [:primitives/Int n] :primitives/Int (primitives/mul-i64 n 9))\n";

/// Check `OWN_F` plus `src` and assert `defn` returns Int and records `test/f`
/// as the module's `f`, never the binder.
fn assert_binder_does_not_capture(src: &str, defn: &str) -> TestFixture {
    let mut tc = tc_with_prims();
    check_src(&mut tc, &format!("{OWN_F}{src}"));
    assert_eq!(return_type_of(&tc, defn), Type::Int, "{src}");
    assert_eq!(
        var_resolutions_named(&tc, defn, "test/f"),
        vec![cranelisp_types::VarRef::Global(fq_sym("test", "f"))],
        "{src}"
    );
    tc
}

// spec: spec/08-modules.md §8.6.1; S126 ruling "own-module qualified names are
// canonical" — a defn parameter named `f` does not capture `test/f`.
#[test]
fn own_module_qualified_parameter_binder_does_not_capture() {
    let tc = assert_binder_does_not_capture(
        "(defn g [:(Fn [primitives/Int] primitives/Bool) f] (test/f 5))",
        "g",
    );
    assert_eq!(callees_of(&tc, "test", "g"), vec![fq_sym("test", "f")]);
}

// spec: spec/08-modules.md §8.6.1; S126 ruling — `fn`-parameter and `let`
// binders named `f`, outside `f`'s own body, do not capture `test/f`.
#[test]
fn own_module_qualified_fn_and_let_binders_outside_own_body_do_not_capture() {
    assert_binder_does_not_capture(
        "(defn g [] ((fn [:(Fn [primitives/Int] primitives/Bool) f] (test/f 5)) \
                     (fn [:primitives/Int x] true)))",
        "g",
    );
    assert_binder_does_not_capture(
        "(defn g [] (let [f (fn [:primitives/Int x] true)] (test/f 5)))",
        "g",
    );
}

/// `f` counting down through its own qualified name, the recursive call
/// wrapped by `wrap` (`{}` is the call). Int-typed throughout, so a binder
/// with a Bool result cannot be the callee.
fn countdown_f(wrap: &str) -> String {
    let call = "(test/f (primitives/add-i64 n -1))";
    format!(
        "(defn f [:primitives/Int n] :primitives/Int \
           (if (primitives/eq-i64 n 0) 0 {}))",
        wrap.replace("{}", call)
    )
}

// spec: spec/08-modules.md §8.6.1, spec/05-definitions.md §5.1.2; S126 ruling —
// inside `f`'s own body, `fn`-parameter and `let` binders named `f` do not
// capture `test/f`: the shadowed self-reference reaches `f`'s own
// registration, records `f` as `VarRef::Global`, and adds no `callees`
// self-edge, as the unshadowed self-call does.
#[test]
fn own_module_qualified_binders_inside_own_body_do_not_capture() {
    for wrap in [
        "(let [f (fn [:primitives/Int x] true)] {})",
        "((fn [:(Fn [primitives/Int] primitives/Bool) f] {}) (fn [:primitives/Int x] true))",
    ] {
        let mut tc = tc_with_prims();
        let src = countdown_f(wrap);
        check_src(&mut tc, &src);
        assert_eq!(return_type_of(&tc, "f"), Type::Int, "{src}");
        assert_eq!(
            var_resolutions_named(&tc, "f", "test/f"),
            vec![cranelisp_types::VarRef::Global(fq_sym("test", "f"))],
            "{src}"
        );
        assert_eq!(
            callees_of(&tc, "test", "f"),
            Vec::<FQSymbol>::new(),
            "{src}"
        );
    }
}

// spec: spec/05-definitions.md §5.1.2, spec/08-modules.md §8.6.6 — the
// unshadowed qualified self-call keeps the recursion carve-out: it records
// `f`'s own storage identity as `VarRef::Global` and no `callees` self-edge.
// The shadowed cell above must match it.
#[test]
fn own_module_qualified_unshadowed_self_call_records_target() {
    let mut tc = tc_with_prims();
    check_src(&mut tc, &countdown_f("{}"));
    assert_eq!(return_type_of(&tc, "f"), Type::Int);
    assert_eq!(
        var_resolutions_named(&tc, "f", "test/f"),
        vec![cranelisp_types::VarRef::Global(fq_sym("test", "f"))],
    );
    assert_eq!(callees_of(&tc, "test", "f"), Vec::<FQSymbol>::new());
}

// spec: spec/08-modules.md §8.6.1, spec/05-definitions.md §5.1.2; S126 ruling —
// `(defn f [f] (test/f 1))`: the parameter `f` suppresses the recursion
// binding, yet `test/f` is still `f` itself (Int → Int), not the Int
// parameter, with no `callees` self-edge.
#[test]
fn own_module_qualified_name_of_parameter_named_like_definition() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn f [:primitives/Int f] :primitives/Int (test/f 1))",
    );
    assert_eq!(return_type_of(&tc, "f"), Type::Int);
    assert_eq!(
        var_resolutions_named(&tc, "f", "test/f"),
        vec![cranelisp_types::VarRef::Global(fq_sym("test", "f"))],
    );
    assert_eq!(callees_of(&tc, "test", "f"), Vec::<FQSymbol>::new());
}

// spec: spec/05-definitions.md §5.1.2, spec/08-modules.md §8.6.1; S126 ruling —
// a same-unit overload family called through `test/fam` under a binder named
// `fam` takes the family queue, selecting the two-parameter arm; the binder
// (one parameter, Bool result) is not consulted.
#[test]
fn own_module_qualified_family_under_same_named_binder_selects_arm() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(defn fam ([:primitives/Int a] :primitives/Int a)\n\
                   ([:primitives/Int a :primitives/Int b] :primitives/Int (primitives/add-i64 a b)))\n\
         (defn g [] (let [fam (fn [:primitives/Int x] true)] (test/fam 1 2)))",
    );
    assert_eq!(return_type_of(&tc, "g"), Type::Int);
    assert_eq!(
        var_resolutions_named(&tc, "g", "test/fam"),
        vec![cranelisp_types::VarRef::Global(fq_sym("test", "fam"))],
    );
    let dispatches: Vec<_> = tc
        .annotated_resolutions()
        .into_values()
        .filter_map(|resolution| match resolution {
            ResolvedCall::SigDispatch { target } => Some(target),
            _ => None,
        })
        .collect();
    assert!(
        dispatches.contains(&overload_target("test", "fam", 1)),
        "`(test/fam 1 2)` must select the two-parameter arm; found {dispatches:?}"
    );
}

/// `m` defines `T` with constructor `MkT`; `test` imports `T` from it.
fn tc_with_imported_t() -> TestFixture {
    let mut tc = tc_with_prims();
    tc.set_current_module(ModuleFullPath::from("m"));
    check_src(&mut tc, "(deftype T (MkT [:primitives/Int x]))");
    tc.clear_transient_state();
    tc.set_current_module(ModuleFullPath::from("test"));
    seed_specific_import(&mut tc, &ModuleFullPath::from("m"), &["T"]);
    tc
}

// spec: spec/08-modules.md §8.6.5 rule 1, §8.5.2; S126 ruling — with a local
// and an imported `T`, `test/T.MkT` counts only the current module's parent
// and names the local constructor. Bare `T.MkT` keeps both parents and stays
// ambiguous.
#[test]
fn own_module_dotted_member_selects_local_parent() {
    const LOCAL_T: &str = "(deftype T (MkT [:primitives/Int x]))\n";
    let mut tc = tc_with_imported_t();
    check_src(&mut tc, &format!("{LOCAL_T}(defn g [] (test/T.MkT 4))"));
    let local_t = cranelisp_types::FQTypeName::new(
        ModuleFullPath::from("test"),
        cranelisp_types::TypeName::from("T"),
    );
    assert_eq!(return_type_of(&tc, "g"), Type::ADT(local_t, Vec::new()));
    assert_eq!(
        var_resolutions_named(&tc, "g", "test/T.MkT"),
        vec![cranelisp_types::VarRef::Global(fq_sym("test", "T.MkT"))],
    );

    let mut bare = tc_with_imported_t();
    let sexps =
        cranelisp_frontend::parse(&format!("{LOCAL_T}(defn h [] (T.MkT 4))")).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    let err = bare
        .check_program_self(&program)
        .expect_err("bare `T.MkT` names two parents and MUST stay ambiguous");
    assert!(
        format!("{err}").to_lowercase().contains("ambiguous"),
        "bare control must be an ambiguity; got {err}"
    );
}

/// Check `(defn g [] (<callee> 1))` in the condition-47 world (`test` current,
/// `m` loaded with `f`, `t` aliased to `test`) and return the not-found message
/// with the load gap the resolution left pending. The miss is a `TypeError`
/// either way at this driver; the pending gap is what the session would lift
/// to `CheckError::Gap` and treat as a load target (`form.rs::lift_error`).
fn qualified_miss(callee: &str) -> (String, Option<cranelisp_types::ResolutionGap>) {
    let mut tc = tc_with_imported_f("(defn f [:primitives/Int n] :primitives/String \"s\")");
    tc.module_aliases.insert(
        cranelisp_types::module_alias_key(&ModuleFullPath::from("test"), "t"),
        cranelisp_types::ModuleAliasEntry::new(
            ModuleFullPath::from("test"),
            cranelisp_types::Visibility::Public,
            Span::SYNTHETIC,
        ),
    );
    let sexps = cranelisp_frontend::parse(&format!("(defn g [] ({callee} 1))")).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    let err = tc
        .check_program_self(&program)
        .expect_err(&format!("`{callee}` names no definition and MUST fail"));
    (err.message().to_string(), tc.state.pending_gap.clone())
}

// spec: spec/08-modules.md §8.6.1 — condition 47 (S126): the current module is
// never a load target. An own-module qualified miss `test/nosuch` is the
// ordinary `undefined variable`, exactly as the bare spelling's, with no
// `SymbolTypechecked` gap for the session to park on.
#[test]
fn own_module_qualified_miss_is_undefined_without_gap() {
    let (message, gap) = qualified_miss("test/nosuch");
    assert!(
        message.contains("undefined variable: test/nosuch"),
        "own-module miss must be the ordinary undefined variable; got {message}"
    );
    assert_eq!(gap, None, "the current module is never a load target");
}

// spec: spec/08-modules.md §8.6.5 rule 1 — an import alone does not define a
// qualified name (user ruling 2026-12-04, S126): with `m/f` imported and no
// local `f`, `test/f` and its alias spelling `t/f` are the ordinary undefined
// variable with no load gap, while bare `f` (the control) reaches the import.
#[test]
fn own_module_qualified_import_only_is_undefined_without_gap() {
    for callee in ["test/f", "t/f"] {
        let (message, gap) = qualified_miss(callee);
        assert!(
            message.contains(&format!("undefined variable: {callee}")),
            "an import-only `{callee}` must be the ordinary undefined variable; got {message}"
        );
        assert_eq!(
            gap, None,
            "`{callee}`: the current module is never a load target"
        );
    }

    let mut tc = tc_with_imported_f("(defn f [:primitives/Int n] :primitives/String \"s\")");
    check_src(&mut tc, "(defn g [] (f 1))");
    assert_eq!(return_type_of(&tc, "g"), Type::String);
}

// spec: spec/08-modules.md §8.6.1, §8.6.6 — the same holds when the qualifier
// is an alias whose target is the current module: `t/nosuch` with `t` → `test`
// is undefined, with no load gap.
#[test]
fn own_module_alias_qualified_miss_is_undefined_without_gap() {
    let (message, gap) = qualified_miss("t/nosuch");
    assert!(
        message.contains("undefined variable: t/nosuch"),
        "aliased own-module miss must be the ordinary undefined variable; got {message}"
    );
    assert_eq!(
        gap, None,
        "an alias to the current module is not a load target"
    );
}

// spec: spec/08-modules.md §8.6.4 — control: a miss in a FOREIGN loaded module
// `m/nosuch` still yields the `SymbolTypechecked` gap naming `m/nosuch`, so the
// session decides from `m`'s live state (park, or "module m has no member").
#[test]
fn foreign_module_qualified_miss_still_yields_gap() {
    let (_, gap) = qualified_miss("m/nosuch");
    assert_eq!(
        gap,
        Some(cranelisp_types::ResolutionGap::SymbolTypechecked(fq_sym(
            "m", "nosuch"
        ))),
        "a foreign-module member miss must keep its load gap"
    );
}

/// `p` declares `inner` with `visibility`; `p.inner` defines a public `f` and
/// a public type `T`; the current module is `test`, outside `p`'s subtree.
fn tc_with_submodule_of_p(visibility: cranelisp_types::Visibility) -> TestFixture {
    let mut tc = tc_with_prims();
    tc.set_current_module(ModuleFullPath::from("p.inner"));
    check_src(
        &mut tc,
        "(defn f [:primitives/Int n] n) (deftype T (MkT [:primitives/Int v])) \
         (deftrait Tr (tm [self] primitives/Int))",
    );
    tc.clear_transient_state();
    tc.set_current_module(ModuleFullPath::from("p"));
    tc.symbol_table_mut()
        .submodules
        .push(cranelisp_types::ModDecl {
            name: cranelisp_types::ModuleName::from("inner"),
            visibility,
            inline_body: None,
            span: Span::SYNTHETIC,
        });
    tc.set_current_module(ModuleFullPath::from("test"));
    tc
}

// spec: spec/08-modules.md §8.2.3 — a qualified reference through a private
// submodule from outside its declaring subtree is refused as such, in value
// and type position: typecheck carries `ResolveError::PrivateSubmodule`
// through rather than collapsing it to a not-found or a load gap. The public
// declaration is the control. Positions: a value, a type annotation, an impl
// target and an impl's trait.
#[test]
fn qualified_reference_through_private_submodule_is_refused_as_private() {
    for source in [
        "(defn g [] (p.inner/f 1))",
        "(defn g [:p.inner/T x] 1)",
        "(deftrait Sz (sz [self] primitives/Int)) (impl Sz p.inner/T (defn sz [self] 1))",
        "(impl p.inner/Tr primitives/Int (defn tm [self] self))",
    ] {
        let mut tc = tc_with_submodule_of_p(cranelisp_types::Visibility::Private);
        let sexps = cranelisp_frontend::parse(source).expect("parse");
        let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
        let err = tc
            .check_program_self(&program)
            .expect_err("a private submodule is not reachable from `test`");
        let message = err.message().to_string();
        assert!(
            message.contains("private submodule of `p`") && message.contains("p.inner"),
            "`{source}` must be refused as a private submodule; got {message}"
        );
        assert_eq!(
            tc.state.pending_gap, None,
            "`{source}`: a refusal is no load gap"
        );

        let mut control = tc_with_submodule_of_p(cranelisp_types::Visibility::Public);
        check_src(&mut control, source);
    }
}

/// `p` defines `T` (constructor `MkT`) and trait `Tr` with an `Int` impl; the
/// current module `x` holds `T` and `Tr` as exposures of `exposure`.
fn tc_with_p_members_in_x(exposure: cranelisp_types::Visibility) -> TestFixture {
    let mut tc = tc_with_prims();
    tc.set_current_module(ModuleFullPath::from("p"));
    check_src(
        &mut tc,
        "(deftype T (MkT [:primitives/Int v])) \
         (deftrait Tr (tm [self] primitives/Int)) \
         (impl Tr primitives/Int (defn tm [self] self))",
    );
    tc.clear_transient_state();
    tc.set_current_module(ModuleFullPath::from("x"));
    for name in ["T", "Tr"] {
        tc.symbol_table_mut()
            .expose_candidate(Symbol::from(name), fq_sym("p", name), exposure)
            .expect("exposure installs");
    }
    tc
}

// spec: spec/08-modules.md §8.5.2, §8.7.3 — ACT-1123's inside face (condition
// 50): inside `x`, which re-exports `p`'s `T` and `Tr`, the own-module dotted
// spellings `x/T.MkT` (value and pattern) and `x/Tr.tm` name `p`'s members,
// answered by the one qualified rule (row AC-1 rule 5). With the parents only
// imported, the own-module spelling reaches nothing (§8.6.5 rule 1).
#[test]
fn own_module_dotted_member_through_reexported_parent() {
    let mut tc = tc_with_p_members_in_x(cranelisp_types::Visibility::Public);
    check_src(
        &mut tc,
        "(defn g [] (match (x/T.MkT 4) [(x/T.MkT v) v])) (defn h [] (x/Tr.tm 4))",
    );
    assert_eq!(return_type_of(&tc, "g"), Type::Int);
    assert_eq!(return_type_of(&tc, "h"), Type::Int);
    assert_eq!(
        var_resolutions_named(&tc, "g", "x/T.MkT"),
        vec![cranelisp_types::VarRef::Global(fq_sym("p", "T.MkT"))],
    );

    for source in ["(defn g [] (x/T.MkT 4))", "(defn h [] (x/Tr.tm 4))"] {
        let mut imported = tc_with_p_members_in_x(cranelisp_types::Visibility::Private);
        let sexps = cranelisp_frontend::parse(source).expect("parse");
        let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
        let err = imported
            .check_program_self(&program)
            .expect_err("an imported parent is not the module's own");
        assert!(
            err.message().contains("undefined variable"),
            "`{source}` with imported parents; got {err}"
        );
    }
}

/// `m` and `n` each define a family `f` from source; `test` imports both.
fn tc_with_two_families(m_family: &str, n_family: &str) -> TestFixture {
    let mut tc = tc_with_prims();
    for (module, source) in [("m", m_family), ("n", n_family)] {
        tc.set_current_module(ModuleFullPath::from(module));
        check_src(&mut tc, source);
        tc.clear_transient_state();
    }
    // Each module was checked as its own unit; `test` starts with no family
    // of its own.
    tc.state.overloads.clear();
    tc.state.resolved_overloads.clear();
    tc.state.overload_homes.clear();
    tc.set_current_module(ModuleFullPath::from("test"));
    for module in ["m", "n"] {
        seed_specific_import(&mut tc, &ModuleFullPath::from(module), &["f"]);
    }
    tc
}

const INT_UNARY_FIRST: &str =
    "(defn f ([:primitives/Int x] 11) ([:primitives/Int x :primitives/Int y] 12))";
const INT_BINARY_FIRST: &str =
    "(defn f ([:primitives/Int x :primitives/Int y] 12) ([:primitives/Int x] 11))";
const BOOL_FAMILY: &str =
    "(defn f ([:primitives/Bool x] true) ([:primitives/Bool x :primitives/Bool y] false))";

// spec: spec/08-modules.md §8.6.5 rule 3, spec/05-definitions.md §5.1.2 —
// T-MSIG: a family is compatible with a use when any one of its clauses is,
// whatever the clause order. Each call selects `m/f` by the clause its
// arguments fit, and the drain picks that clause.
#[test]
fn contested_family_survives_by_any_clause_in_either_order() {
    for m_family in [INT_UNARY_FIRST, INT_BINARY_FIRST] {
        let mut tc = tc_with_two_families(m_family, BOOL_FAMILY);
        check_src(&mut tc, "(defn g1 [] (f 0)) (defn g2 [] (f 0 0))");
        assert_eq!(return_type_of(&tc, "g1"), Type::Int, "{m_family}");
        assert_eq!(return_type_of(&tc, "g2"), Type::Int, "{m_family}");
        for defn in ["g1", "g2"] {
            assert_eq!(
                var_resolutions_named(&tc, defn, "f"),
                vec![cranelisp_types::VarRef::Global(fq_sym("m", "f"))],
                "{m_family}: `{defn}` selects m's family"
            );
        }
    }
}

// spec: spec/08-modules.md §8.6.5 — T-MSIG, replay commits no clause: before
// the overload drain runs, a selected family has bound its use to the call's
// own shape and queued the call, so the call's type is still open. A replayed
// first clause (`[Int Int] Int`) would type `(f 0)` as a partial application.
#[test]
fn selected_family_replay_commits_no_clause() {
    let mut tc = tc_with_two_families(INT_BINARY_FIRST, BOOL_FAMILY);
    let call_span = Span::new(10, 15);
    let callee_span = Span::new(11, 12);
    let mut call = Expr::Apply {
        callee: Box::new(Expr::var(Symbol::from("f"), callee_span)),
        args: vec![Expr::IntLit {
            value: 0,
            span: Span::new(13, 14),
            inferred_type: None,
        }],
        span: call_span,
        resolved_call: None,
        inferred_type: None,
    };
    let call_type = tc
        .infer_expr_for_test(&mut call)
        .expect("the call selects m/f");
    assert!(
        matches!(call_type, Type::Var(_)),
        "the drain, not the replay, chooses the clause; the call was typed {call_type:?}"
    );
    assert!(
        tc.state
            .pending_overload_resolutions
            .iter()
            .any(|pending| pending.span == call_span),
        "the selected family's call is queued for the drain"
    );
    assert_eq!(
        tc.state.method_resolutions.var_refs.get(&callee_span),
        Some(&cranelisp_types::VarRef::Global(fq_sym("m", "f")))
    );
}

// spec: spec/05-definitions.md §5.1.2, use-site selection §5.5 — a family is
// not a first-class value: at a site used as a value, or through a `let`
// alias, it is no candidate, even where a clause would fit the alias's call.
#[test]
fn contested_family_is_no_candidate_as_a_value() {
    for source in ["(defn g [] (let [a f] (a 0)))", "(defn g [] f)"] {
        let mut tc = tc_with_two_families(INT_UNARY_FIRST, BOOL_FAMILY);
        let sexps = cranelisp_frontend::parse(source).expect("parse");
        let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
        let err = tc
            .check_program_self(&program)
            .expect_err("a family used as a value has no candidate");
        assert!(
            err.message().contains("no matching declaration for 'f'"),
            "`{source}`: got {err}"
        );
    }
}

// spec: spec/08-modules.md §8.6.5, use-site selection §5.5 — in an isolated
// impl body, a contested value use `f` whose candidates are a `Bool` family
// and an implemented trait method selects the method once the family, which
// a value use never admits, is excluded; the method's value-position dispatch
// is settled before the body is published.
#[test]
fn unapplied_family_exclusion_settles_trait_method_value_in_isolated_body() {
    let mut tc = tc_with_prims();
    for (module, source) in [
        ("m", BOOL_FAMILY),
        (
            "n",
            "(deftrait Tr (f [self] primitives/Int)) \
             (impl Tr primitives/Int (defn f [self] self))",
        ),
    ] {
        tc.set_current_module(ModuleFullPath::from(module));
        check_src(&mut tc, source);
        tc.clear_transient_state();
    }
    tc.state.overloads.clear();
    tc.state.resolved_overloads.clear();
    tc.state.overload_homes.clear();
    tc.set_current_module(ModuleFullPath::from("test"));
    for module in ["m", "n"] {
        seed_specific_import(&mut tc, &ModuleFullPath::from(module), &["f"]);
    }
    assert_eq!(
        tc.symbol_table().name_candidates(&Symbol::from("f")).len(),
        2,
        "the use is contested"
    );
    check_src(
        &mut tc,
        "(deftrait Get (get [self] (Fn [primitives/Int] primitives/Int))) \
         (impl Get primitives/Int (defn get [self] f))",
    );
    let table = tc.symbol_table();
    let uses: Vec<_> = table
        .all_symbols()
        .filter_map(|(_, binding)| binding.codegen_view())
        .filter_map(|view| match &view.body {
            // The impl method's whole body is the global use of `f`; the
            // other bodies are `self`, a local.
            MonoExpr::Var {
                resolved_call,
                resolution: resolution @ cranelisp_types::VarRef::Global(_),
                ..
            } => Some((resolution.clone(), resolved_call.is_some())),
            _ => None,
        })
        .collect();
    assert_eq!(uses.len(), 1, "the impl method's body is the use of `f`");
    let (resolution, dispatched) = &uses[0];
    assert!(
        matches!(resolution, cranelisp_types::VarRef::Global(fq) if fq.module.as_ref() == "n"),
        "`f` selects n's trait method: {resolution:?}"
    );
    assert!(
        *dispatched,
        "the selected method's value-position dispatch is settled before publication"
    );
}

// spec: spec/03-types.md §3.3.2; spec/05-definitions.md §5.13.1;
// design/typecheck/monomorphisation.md §5.1 (T-NARROW) — a constrained
// function's scheme is written back at its body boundary like any other, so
// one later caller instantiates it at `Int` and at `Float`, and each use
// mints its own instance.
#[test]
fn constrained_scheme_written_back_so_a_caller_instantiates_it_twice() {
    let mut tc = tc_with_prims();
    check_src(
        &mut tc,
        "(deftrait Ad (ad [:self x :self y] self)) \
         (impl Ad primitives/Int (defn ad [x y] (add-i64 x y))) \
         (impl Ad primitives/Float (defn ad [x y] (add-f64 x y))) \
         (defn g [x] (ad x x)) \
         (defn main [] (if (eq-i64 (g 3) 6) (eq-f64 (g 1.5) 3.0) false))",
    );
    for instance in ["(test/g [primitives/Int]", "(test/g [primitives/Float]"] {
        assert!(
            !symbol_names_containing(&tc, instance).is_empty(),
            "{instance} is minted from its own use site; minted: {:?}",
            symbol_names_containing(&tc, "g")
        );
    }
}

// spec: spec/03-types.md §3.3.2, §3.5.2; spec/05-definitions.md §5.13.1 — a
// definition's inferred trait constraint survives the checks of the bodies
// after it: the published scheme is constrained wherever the definition sits
// in its cluster. Control: the same body checked last.
#[test]
fn inferred_constraint_survives_later_bodies_into_the_published_scheme() {
    const AD: &str = "(deftrait Ad (ad [:self x :self y] self)) \
                      (impl Ad primitives/Int (defn ad [x y] (add-i64 x y)))";
    for (order, source) in [
        ("first", format!("{AD} (defn g [x] (ad x x)) (defn h [] 1)")),
        ("last", format!("{AD} (defn h [] 1) (defn g [x] (ad x x))")),
    ] {
        let mut tc = tc_with_prims();
        check_src(&mut tc, &source);
        let table = tc.symbol_table();
        let callable = table
            .get("g")
            .and_then(Binding::callable)
            .expect("g is published");
        let constraints: Vec<_> = callable.arm.scheme.constraints.values().flatten().collect();
        assert!(
            constraints
                .iter()
                .any(|t| t.trait_name.name.as_ref() == "Ad"),
            "g {order}: published scheme keeps `Ad`: {:?}",
            callable.arm.scheme
        );
        assert!(
            matches!(
                callable.arm.life,
                Life::Template {
                    kind: TemplateKind::Constrained,
                    ..
                }
            ),
            "g {order}: a constrained template"
        );
    }
}

fn check_cluster_source(tc: &mut TestFixture, source: &str) -> Result<(), CranelispError> {
    let sexps = cranelisp_frontend::parse(source).expect("parse");
    let program = cranelisp_frontend::build_forms(&sexps).expect("build_forms");
    tc.check_program_self(&program).map(|_| ())
}

// spec: spec/03-types.md §3.5.2 (Q-D, "dependency order decided"); spec/05-
// definitions.md §5.13.1; design/typecheck/monomorphisation.md §5.1
// (condition 54) — a helper written after its users is checked and
// generalised before them, so each user instantiates it at its own type,
// constrained or not. Control: the helper written first.
#[test]
fn helper_written_after_its_users_is_generalised_before_them() {
    const PASS: &str = "(deftrait Pass (pass [:self x] self)) \
                        (impl Pass primitives/Int (defn pass [x] x)) \
                        (impl Pass primitives/Bool (defn pass [x] x))";
    for (shape, source) in [
        (
            "generalised",
            "(defn a [] (id 40)) (defn b [] (id true)) (defn id [x] x)".to_string(),
        ),
        (
            "constrained",
            format!(
                "{PASS} (defn a [] (id 40)) (defn b [] (id true)) (defn id [:Pass x] (pass x))"
            ),
        ),
        (
            "control",
            "(defn id [x] x) (defn a [] (id 40)) (defn b [] (id true))".to_string(),
        ),
    ] {
        let mut tc = tc_with_prims();
        if let Err(error) = check_cluster_source(&mut tc, &source) {
            panic!("{shape}: helper generalised before its users: {error}");
        }
    }
}

// spec: spec/03-types.md §3.5.2, §3.10 — negative leg: a mutually recursive
// group is checked together, its recursive references monomorphic, whatever
// the order; an outside caller still instantiates it freshly.
#[test]
fn recursive_group_stays_monomorphic_inside_under_dependency_order() {
    let mut tc = tc_with_prims();
    let error = check_cluster_source(
        &mut tc,
        "(defn f [x] (if (g true) (g 1) 0)) (defn g [x] (f x))",
    )
    .expect_err("g is one monomorphic binding inside its group");
    assert!(error.to_string().contains("mismatch"), "{error}");

    let mut outside = tc_with_prims();
    check_cluster_source(
        &mut outside,
        "(defn a [] (f 40 2)) (defn b [] (g true 2)) \
         (defn f [x n] (if (eq-i64 n 0) x (g x (sub-i64 n 1)))) \
         (defn g [x n] (if (eq-i64 n 0) x (f x (sub-i64 n 1))))",
    )
    .expect("the group generalises for its outside callers");
}

// spec: spec/03-types.md §3.5.2, §3.10 (review finding 1) — a later member of
// a recursive group must not instantiate an earlier, already-checked member
// polymorphically: the group generalises only once every member is checked.
#[test]
fn recursive_group_generalises_only_after_every_member_is_checked() {
    let mut tc = tc_with_prims();
    let error = check_cluster_source(
        &mut tc,
        "(defn f [x] (if true true (g x))) (defn g [x] (if (f true) (f 1) true))",
    )
    .expect_err("f is one monomorphic binding inside its group, used from g");
    assert!(error.to_string().contains("mismatch"), "{error}");
}

// spec: spec/03-types.md §3.5.2 (review finding 2) — a parameter spelled like
// a cluster definition is a local, not a reference: `id` does not depend on
// `use`, so `id` generalises first and `use` instantiates it twice.
#[test]
fn a_local_named_like_a_definition_adds_no_dependency() {
    let mut tc = tc_with_prims();
    check_cluster_source(
        &mut tc,
        "(defn use [] (if (id true) (id 1) 0)) (defn id [use] use)",
    )
    .expect("id is independent of use and generalises before it");
}

// spec: spec/03-types.md §3.5.2; design/typecheck/typecheck.md §5.4
// "Implementation bodies come last" (§19.29) — an implementation body is
// checked after every binding group, so a generic helper is generalised before
// it, wherever either is written: an impl uses `id` at `Int` beside a
// definition using it at `Float`, and two impls use it at `Int` and `Bool`.
#[test]
fn impl_bodies_are_checked_after_every_binding_group() {
    const TRAIT: &str = "(deftrait T (f [x] primitives/Int))";
    const HELPER: &str = "(defn id [x] x)";
    for (shape, users) in [
        (
            "impl and definition",
            "(impl T primitives/Int (defn f [x] (id x))) (defn g [] (id 1.5))",
        ),
        (
            "two impls",
            "(impl T primitives/Int (defn f [x] (id x))) \
             (impl T primitives/Bool (defn f [x] (if (id x) 1 2)))",
        ),
    ] {
        for (order, source) in [
            ("helper last", format!("{TRAIT} {users} {HELPER}")),
            ("helper first", format!("{TRAIT} {HELPER} {users}")),
        ] {
            let mut tc = tc_with_prims();
            if let Err(error) = check_cluster_source(&mut tc, &source) {
                panic!("{shape}, {order}: `id` is generalised before the impl bodies: {error}");
            }
        }
    }
}

// spec: spec/07-traits.md §7.1.5, §3.11; design/typecheck/typecheck.md §5.4
// "Implementations are nodes of the order" — a definition calling a method
// whose trait leaves the result unannotated takes that result from the
// implementation's checked body, so the implementation is checked first:
// `main`'s result is `Int`, inherited or written, though `main` is written
// first. Control: an annotated trait result needs no edge.
#[test]
fn unannotated_inherited_result_is_settled_before_its_caller() {
    for (shape, source) in [
        (
            "inherited",
            "(defn main [] (value 0)) (deftrait Defaults (value [self] 17)) \
             (impl Defaults primitives/Int)",
        ),
        (
            "written override",
            "(defn main [] (value 0)) (deftrait Defaults (value [self] 17)) \
             (impl Defaults primitives/Int (defn value [x] 19))",
        ),
        (
            "annotated control",
            "(defn main [] (value 0)) \
             (deftrait Defaults (value [self] :primitives/Int 17)) \
             (impl Defaults primitives/Int)",
        ),
    ] {
        let mut tc = tc_with_prims();
        check_cluster_source(&mut tc, source)
            .unwrap_or_else(|error| panic!("{shape}: the caller's result is settled: {error}"));
        let scheme = tc
            .symbol_table()
            .get("main")
            .and_then(Binding::callable)
            .map(|callable| callable.arm.scheme.ty.clone())
            .expect("main is a callable");
        assert_eq!(
            scheme,
            Type::Fn(vec![], Box::new(Type::Int)),
            "{shape}: `main` returns the implementation's `Int`"
        );
    }
}

// ---- Writeback withholds what a closed drain item decides (inference §3) ----

const PICK: &str = "(defn pick ([:primitives/Int x] 41) ([:primitives/Bool x] 73))";

fn check_turn(tc: &mut TestFixture, src: &str) -> Result<(), String> {
    let forms = cranelisp_frontend::build_forms(&cranelisp_frontend::parse(src).unwrap()).unwrap();
    tc.check_program_self(&forms)
        .map(|_| ())
        .map_err(|error| error.message().to_string())
}

fn scheme_text(tc: &TestFixture, name: &str) -> String {
    let scheme = tc
        .lookup(name)
        .unwrap_or_else(|| panic!("{name} has a scheme"));
    format!("{}", scheme.ty)
}

// spec: spec/03-types.md §3.5.2; spec/05-definitions.md §5.1.2 — a closed
// overloaded call in a definition with no caller settles it concrete.
#[test]
fn a_closed_drain_item_settles_a_caller_free_definition_concrete() {
    let mut tc = tc_with_prims();
    check_turn(&mut tc, &format!("{PICK}\n(defn r [] (pick 1))")).expect("checks");
    assert_eq!(scheme_text(&tc, "r"), "(Fn [] Int)");
}

// spec: spec/03-types.md §3.5.2; spec/05-definitions.md §5.1.2 — a same-cluster
// caller uses the closed item's result in a fixed position, in either form
// order, as one form per turn does.
#[test]
fn a_same_cluster_caller_shares_the_closed_items_result() {
    for src in [
        format!("{PICK}\n(defn r [] (pick 1))\n(defn m [] (primitives/pure (r)))"),
        format!("{PICK}\n(defn m [] (primitives/pure (r)))\n(defn r [] (pick 1))"),
    ] {
        let mut tc = tc_with_prims();
        check_turn(&mut tc, &src).unwrap_or_else(|message| panic!("{src}: {message}"));
        assert_eq!(scheme_text(&tc, "r"), "(Fn [] Int)", "{src}");
        assert!(
            scheme_text(&tc, "m").contains("Int"),
            "{src}: {}",
            scheme_text(&tc, "m")
        );
    }
}

// spec: spec/03-types.md §3.5.2 — a consumer in a later cluster reads the
// settled concrete scheme.
#[test]
fn a_later_cluster_reads_the_settled_scheme() {
    let mut tc = tc_with_prims();
    check_turn(&mut tc, &format!("{PICK}\n(defn r [] (pick 1))")).expect("first");
    check_turn(&mut tc, "(defn m [] (primitives/add-i64 (r) 1))").expect("later");
    assert_eq!(scheme_text(&tc, "m"), "(Fn [] Int)");
}

const CHAIN: [&str; 3] = ["(defn r [] (pick 1))", "(defn s [] (r))", "(defn t [] (s))"];

// spec: spec/03-types.md §3.5.2 — inference §3: the withheld set is the
// cluster's, so a chain of callers of a closed item shares its variable and
// every member settles once the drain decides it, whatever the form order.
#[test]
fn a_chain_of_callers_shares_the_closed_items_variable() {
    let forward = format!("{PICK}\n{}", CHAIN.join("\n"));
    let mut reversed = CHAIN.to_vec();
    reversed.reverse();
    let reversed = format!("{PICK}\n{}", reversed.join("\n"));
    for src in [forward, reversed] {
        let mut tc = tc_with_prims();
        check_turn(
            &mut tc,
            &format!("{src}\n(defn u [] (primitives/add-i64 (t) 1))"),
        )
        .unwrap_or_else(|message| panic!("{src}: {message}"));
        for name in ["r", "s", "t", "u"] {
            assert_eq!(scheme_text(&tc, name), "(Fn [] Int)", "{name} in {src}");
        }
    }
}

// spec: spec/03-types.md §3.5.2 — inference §3: a `let` binding's
// generalisation inside a body excludes the withheld set too.
#[test]
fn a_let_bound_caller_shares_the_closed_items_variable() {
    let mut tc = tc_with_prims();
    check_turn(
        &mut tc,
        &format!(
            "{PICK}\n(defn r [] (pick 1))\n(defn s2 [] (let [y (r)] y))\n\
             (defn c [] (s2))"
        ),
    )
    .expect("checks");
    for name in ["s2", "c"] {
        assert_eq!(scheme_text(&tc, name), "(Fn [] Int)", "{name}");
    }
}

// spec: spec/03-types.md §3.5.2 — inference §3: an implementation method that
// calls a closed item's definition (here the default body it inherits) shares
// its variable, and so does a definition that calls the method.
#[test]
fn an_implementation_method_caller_shares_the_closed_items_variable() {
    let mut tc = tc_with_prims();
    check_turn(
        &mut tc,
        &format!(
            "{PICK}\n(defn r [] (pick 1))\n\
             (deftype B (B [:primitives/Int v]))\n\
             (deftrait Gt (gt [x] (r)))\n\
             (impl Gt B)\n\
             (defn c [] (gt (B 1)))"
        ),
    )
    .expect("checks");
    assert_eq!(scheme_text(&tc, "c"), "(Fn [] Int)");
}

// spec: spec/03-types.md §3.5.2 — inference §3: the set holds only what a
// closed item decides; an unrelated definition stays generic and is used at
// two types.
#[test]
fn the_withheld_set_does_not_reach_an_unrelated_definition() {
    let mut tc = tc_with_prims();
    check_turn(
        &mut tc,
        &format!(
            "{PICK}\n{}\n(defn id [x] x)\n\
             (defn two [] (primitives/add-i64 (id 1) (primitives/str-len (id \"s\"))))",
            CHAIN.join("\n")
        ),
    )
    .expect("checks");
    let id = tc.lookup("id").expect("id");
    assert_eq!(id.type_vars.len(), 1, "{}", id.ty);
}

// spec: spec/03-types.md §3.5.2 — inference §3 "Uses copy a withheld
// variable": two uses of `(r2)` at `Int` and at `Bool` each take a copy of
// `r2`'s withheld result, so both are accepted, and `r2` publishes
// `∀y. (Fn [] (Fn [y] y))`, as one form per REPL turn does.
#[test]
fn uses_copy_a_withheld_variable_rather_than_share_it() {
    let mut tc = tc_with_prims();
    check_turn(
        &mut tc,
        "(defn pick2 ([:primitives/Int x] (fn [y] y)) ([:primitives/Bool x] (fn [y] y)))\n\
         (defn r2 [] (pick2 1))\n(defn z1 [] ((r2) 5))\n(defn z2 [] ((r2) true))",
    )
    .unwrap_or_else(|message| panic!("{message}"));
    let r2 = tc.lookup("r2").expect("r2");
    assert_eq!(r2.type_vars.len(), 1, "{}", r2.ty);
    assert!(
        matches!(&r2.ty, Type::Fn(params, result) if params.is_empty()
            && matches!(&**result, Type::Fn(inner, out)
                if matches!((&inner[..], &**out), ([Type::Var(a)], Type::Var(b)) if a == b))),
        "{}",
        r2.ty
    );
    assert_eq!(scheme_text(&tc, "z1"), "(Fn [] Int)");
    assert_eq!(scheme_text(&tc, "z2"), "(Fn [] Bool)");
}

// spec: spec/03-types.md §3.5.2; spec/07-traits.md §7.3.6 — inference §3 "The
// whole scheme is copied": `f`'s withheld variable occurs only in its bound's
// binding, `Lookup(w)` on `stack`, so each use copies it there too. Two uses
// at receivers whose `Lookup` bindings differ are both accepted in one
// cluster.
#[test]
fn a_withheld_variable_in_a_constraint_binding_is_copied() {
    let mut tc = tc_with_prims();
    check_turn(
        &mut tc,
        "(defn pick2 ([:primitives/Int x] (fn [y] y)) ([:primitives/Bool x] (fn [y] y)))\n\
         (defn r2 [] (pick2 1))\n\
         (deftrait (Lookup [e]) (contains? [:e needle stack] primitives/Bool))\n\
         (deftype IF (MkIF [:primitives/Int v]))\n\
         (deftype BF (MkBF [:primitives/Int v]))\n\
         (impl Lookup IF (defn contains? [needle stack] (primitives/eq-i64 (needle 1) 1)))\n\
         (impl Lookup BF (defn contains? [needle stack] (needle true)))\n\
         (defn f [stack] (contains? (r2) stack))\n\
         (defn u1 [] (f (MkIF 1)))\n\
         (defn u2 [] (f (MkBF 1)))",
    )
    .unwrap_or_else(|message| panic!("{message}"));
    for name in ["u1", "u2"] {
        assert_eq!(scheme_text(&tc, name), "(Fn [] Bool)", "{name}");
    }
}

// spec: spec/03-types.md §3.5.2 — inference §3 "Discharging obligations": a
// use that contradicts what the drain decides is refused at the use when its
// obligation is discharged: `r` settles to `Int`, so its use as a `String`
// fails at `r`.
#[test]
fn a_use_that_contradicts_the_drain_is_refused_at_the_use() {
    let source = format!("{PICK}\n(defn r [] (pick 1))\n(defn bad [] (primitives/str-len (r)))");
    let forms =
        cranelisp_frontend::build_forms(&cranelisp_frontend::parse(&source).unwrap()).unwrap();
    let error = tc_with_prims()
        .check_program_self(&forms)
        .expect_err("`r` is an Int");
    let message = error.message();
    assert!(
        message.contains("String") && message.contains("Int"),
        "{message}"
    );
    assert_eq!(
        error.span().start as usize,
        source.find("(r))").expect("use") + 1,
        "located at the use of `r`: {message}"
    );
}

// spec: spec/05-definitions.md §5.1.2; spec/07-traits.md §7.3.3 — inference §3:
// an open item that two clauses can take is refused as an ambiguous call at
// the call, in either form order; a later caller does not make it selectable.
// Control: an open item one clause alone takes by arity.
#[test]
fn an_open_item_two_clauses_can_take_is_refused_at_the_call() {
    for src in [
        format!("{PICK}\n(defn r2 [x] (pick x))\n(defn c [] (r2 1))"),
        format!("{PICK}\n(defn c [] (r2 1))\n(defn r2 [x] (pick x))"),
    ] {
        let mut tc = tc_with_prims();
        let message = check_turn(&mut tc, &src).expect_err(&src);
        assert!(
            message.contains("ambiguous call to 'pick'"),
            "{src}: {message}"
        );
    }
    let mut tc = tc_with_prims();
    check_turn(
        &mut tc,
        "(defn pk ([:primitives/Int x] 1) ([x y] 2))\n(defn r3 [x] (pk x))\n\
         (defn c [] (r3 1))",
    )
    .expect("one clause takes the open item by arity");
}
