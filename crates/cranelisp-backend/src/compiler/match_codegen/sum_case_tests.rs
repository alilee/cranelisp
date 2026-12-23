//! A match decides from the scrutinee type's case
//! (`design/backend/sum-representation.md` §5).

use crate::test_support::*;
use cranelisp_types::{FQSymbol, FQTypeName, MatchArm, Pattern, SymbolRef, TypeName};

fn main_symbol(name: &str) -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from("main"),
        symbol: Symbol::from(name),
    }
}

fn option_type() -> Type {
    Type::ADT(
        FQTypeName::new(ModuleFullPath::from("main"), TypeName::from("Option")),
        vec![],
    )
}

/// One arm: the constructor it matches, its binding if it has a field, and
/// the integer it yields (its binding's value when it binds).
struct Arm {
    ctor: &'static str,
    binds: bool,
    yields: i64,
}

/// `(match <scrutinee> arms…)` over `main/Option` holding `ctors`, run once,
/// with the run's allocations less its frees. The scrutinee is the
/// constructor `scrutinee` applied to `5` when `scrutinee_field` holds, else
/// the field-less constructor as a value.
fn run_match(
    ctors: &[(&str, usize, usize)],
    scrutinee: &str,
    scrutinee_field: bool,
    arms: &[Arm],
) -> (i64, i64) {
    let mut check = empty_check();
    let callee_span = Span::new(11, 15);
    check
        .resolved_targets
        .insert(callee_span, main_symbol(scrutinee));
    let callee = Expr::Var {
        scope: cranelisp_types::ReferenceScope::Enclosing,
        name: Symbol::from(scrutinee),
        span: callee_span,
        resolved_call: None,
        inferred_type: Some(Box::new(option_type())),
    };
    let scrutinee = if scrutinee_field {
        Expr::Apply {
            callee: Box::new(callee),
            args: vec![Expr::IntLit {
                value: 5,
                span: Span::new(16, 17),
                inferred_type: None,
            }],
            span: Span::new(10, 20),
            resolved_call: None,
            inferred_type: Some(Box::new(option_type())),
        }
    } else {
        callee
    };
    let arms = arms
        .iter()
        .enumerate()
        .map(|(i, arm)| {
            let base = 100 + 20 * i as u32;
            let pattern_span = Span::new(base, base + 8);
            check
                .pattern_ctors
                .insert(pattern_span, main_symbol(arm.ctor));
            let (bindings, body) = if arm.binds {
                (
                    vec![Symbol::from("x")],
                    Expr::Var {
                        scope: cranelisp_types::ReferenceScope::Enclosing,
                        name: Symbol::from("x"),
                        span: Span::new(base + 9, base + 10),
                        resolved_call: None,
                        inferred_type: None,
                    },
                )
            } else {
                (
                    vec![],
                    Expr::IntLit {
                        value: arm.yields,
                        span: Span::new(base + 9, base + 10),
                        inferred_type: None,
                    },
                )
            };
            MatchArm {
                pattern: Pattern::Constructor {
                    name: SymbolRef::new(
                        None,
                        Symbol::from(arm.ctor),
                        cranelisp_types::ReferenceScope::Enclosing,
                    ),
                    bindings,
                    span: pattern_span,
                },
                body,
                span: Span::new(base, base + 10),
            }
        })
        .collect();
    let expr = Expr::Match {
        scrutinee: Box::new(scrutinee),
        arms,
        span: Span::new(0, 400),
        compiler_generated: false,
        inferred_type: None,
    };
    let tables = sum_type_tables(ctors);
    let allocs = cranelisp_intrinsics::alloc_count();
    let deallocs = cranelisp_intrinsics::dealloc_count();
    let value = test_compile_and_run(&expr, &check, &tables).expect("match compiles and runs");
    let net = (cranelisp_intrinsics::alloc_count() - allocs) as i64
        - (cranelisp_intrinsics::dealloc_count() - deallocs) as i64;
    (value, net)
}

fn some_then_none() -> [Arm; 2] {
    [
        Arm {
            ctor: "Some",
            binds: true,
            yields: 0,
        },
        Arm {
            ctor: "None",
            binds: false,
            yields: 7,
        },
    ]
}

fn none_then_some() -> [Arm; 2] {
    [
        Arm {
            ctor: "None",
            binds: false,
            yields: 7,
        },
        Arm {
            ctor: "Some",
            binds: true,
            yields: 0,
        },
    ]
}

const BLOCKS: [(&str, usize, usize); 2] = [("None", 1024, 0), ("Some", 0, 1)];
const TAG_OR_BLOCK: [(&str, usize, usize); 2] = [("None", 0, 0), ("Some", 1, 1)];

// spec: design/backend/sum-representation.md §5 — a field-less pattern of a
// `Blocks` type selects its arm by the stored tag, and the arm releases the
// matched block, so the run balances.
#[test]
fn blocks_fieldless_pattern_matches_by_stored_tag_and_releases() {
    let (value, net) = run_match(&BLOCKS, "None", false, &some_then_none());
    assert_eq!(value, 7, "the None arm is selected");
    assert_eq!(net, 0, "the field-less block is released at its arm");
}

// spec: design/backend/sum-representation.md §5 (NEGATIVE) — a field-less
// pattern of a `Blocks` type does not select a block of another constructor:
// the Some arm after it binds the field, and the run balances.
#[test]
fn blocks_fieldless_pattern_rejects_another_constructor_neg() {
    let (value, net) = run_match(&BLOCKS, "Some", true, &none_then_some());
    assert_eq!(value, 5, "the Some arm is selected");
    assert_eq!(net, 0);
}

// spec: design/backend/sum-representation.md §5 — control: a `TagOrBlock`
// type's field-less pattern still compares the word, in either arm order.
#[test]
fn tag_or_block_patterns_are_unchanged() {
    assert_eq!(
        run_match(&TAG_OR_BLOCK, "None", false, &some_then_none()),
        (7, 0)
    );
    assert_eq!(
        run_match(&TAG_OR_BLOCK, "Some", true, &none_then_some()),
        (5, 0)
    );
}

// spec: design/backend/sum-representation.md §5 — control: a `Tags` type's
// field-less pattern compares the word.
#[test]
fn tags_patterns_are_unchanged() {
    let ctors = [("None", 0, 0), ("Other", 1, 0)];
    let arms = [
        Arm {
            ctor: "Other",
            binds: false,
            yields: 1,
        },
        Arm {
            ctor: "None",
            binds: false,
            yields: 7,
        },
    ];
    assert_eq!(run_match(&ctors, "None", false, &arms), (7, 0));
}
