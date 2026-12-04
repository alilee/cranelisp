//! `div-i64` is never lowered inline (`design/backend/backend.md` §7.1): a
//! direct call, a value use and a partial application each reach the
//! primitive's extern body through its `primitives` slot.
//!
//! The backend does not link `cranelisp-primitives` (BC §4a invariant 3), so
//! the slot holds a stand-in that records its operands and returns the `None`
//! tag. What the backend owns is that every division reaches the slot with its
//! operands in order and returns the body's value untouched; the quotient and
//! the failure cases are the body's, pinned by `cranelisp-primitives`'
//! `behavioural_div_i64_through_got_slot`.

use std::collections::HashMap;
use std::sync::atomic::{AtomicI64, AtomicUsize, Ordering};

use cranelisp_types::{
    Defn, DefnVariant, Expr, FQSymbol, ModuleFullPath, ResolvedCall, Scheme, Span, Symbol,
    SymbolTable, Type, Visibility,
};

use crate::jit::Jit;
use crate::test_support::{
    compile_names_to_module, empty_tables, enrich_defn_from_side_maps,
    install_def_entry_at_slot_with_targets, install_primitives_option, primitives_option,
};

static CALLS: AtomicUsize = AtomicUsize::new(0);
static LHS: AtomicI64 = AtomicI64::new(0);
static RHS: AtomicI64 = AtomicI64::new(0);

/// The `None` tag the stand-in returns.
const STAND_IN_RESULT: i64 = 0;

extern "C" fn div_stand_in(lhs: i64, rhs: i64) -> i64 {
    CALLS.fetch_add(1, Ordering::SeqCst);
    LHS.store(lhs, Ordering::SeqCst);
    RHS.store(rhs, Ordering::SeqCst);
    STAND_IN_RESULT
}

fn div_key() -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from("primitives"),
        symbol: Symbol::from("div-i64"),
    }
}

fn div_type() -> Type {
    Type::Fn(
        vec![Type::Int, Type::Int],
        Box::new(primitives_option(Type::Int)),
    )
}

fn int(value: i64, at: u32) -> Expr {
    Expr::IntLit {
        value,
        span: Span::new(at, at + 1),
        inferred_type: Some(Box::new(Type::Int)),
    }
}

fn var(name: &str, at: u32, ty: Type) -> Expr {
    Expr::Var {
        name: Symbol::from(name),
        span: Span::new(at, at + 1),
        resolved_call: None,
        inferred_type: Some(Box::new(ty)),
    }
}

/// How the program reaches `div-i64`.
#[derive(Clone, Copy, Debug)]
enum Use {
    /// `(div-i64 a b)`.
    Direct,
    /// `(let [f div-i64] (f a b))`.
    Value,
    /// `(let [g (div-i64 a)] (g b))`.
    Partial,
}

const USES: [Use; 3] = [Use::Direct, Use::Value, Use::Partial];

/// The program for `use_` over `a` and `b`, its resolutions and its carriers.
fn program(
    use_: Use,
    a: i64,
    b: i64,
) -> (Expr, HashMap<Span, ResolvedCall>, HashMap<Span, FQSymbol>) {
    let option_int = primitives_option(Type::Int);
    let mut resolutions = HashMap::new();
    let mut targets = HashMap::new();
    let body = match use_ {
        Use::Direct => {
            let call = Span::new(10, 30);
            resolutions.insert(
                call,
                ResolvedCall::BuiltinFn {
                    name: Symbol::from("div-i64"),
                },
            );
            targets.insert(call, div_key());
            Expr::Apply {
                callee: Box::new(var("div-i64", 11, div_type())),
                args: vec![int(a, 20), int(b, 22)],
                span: call,
                resolved_call: None,
                inferred_type: Some(Box::new(option_int.clone())),
            }
        }
        Use::Value => {
            let reference = var("div-i64", 11, div_type());
            targets.insert(Span::new(11, 12), div_key());
            Expr::Let {
                bindings: vec![(Symbol::from("f"), reference)],
                body: Box::new(Expr::Apply {
                    callee: Box::new(var("f", 40, div_type())),
                    args: vec![int(a, 42), int(b, 44)],
                    span: Span::new(39, 50),
                    resolved_call: None,
                    inferred_type: Some(Box::new(option_int.clone())),
                }),
                span: Span::new(5, 55),
                inferred_type: Some(Box::new(option_int.clone())),
            }
        }
        Use::Partial => {
            let curried = Type::Fn(vec![Type::Int], Box::new(option_int.clone()));
            Expr::Let {
                bindings: vec![(
                    Symbol::from("g"),
                    Expr::Apply {
                        callee: Box::new(var("div-i64", 11, div_type())),
                        args: vec![int(a, 20)],
                        span: Span::new(10, 30),
                        resolved_call: Some(Box::new(ResolvedCall::AutoCurry {
                            target_name: Symbol::from("div-i64"),
                            applied_count: 1,
                            total_count: 2,
                            trait_resolution: Some(Box::new(ResolvedCall::BuiltinFn {
                                name: Symbol::from("div-i64"),
                            })),
                        })),
                        inferred_type: Some(Box::new(curried.clone())),
                    },
                )],
                body: Box::new(Expr::Apply {
                    callee: Box::new(var("g", 40, curried)),
                    args: vec![int(b, 44)],
                    span: Span::new(39, 50),
                    resolved_call: None,
                    inferred_type: Some(Box::new(option_int.clone())),
                }),
                span: Span::new(5, 55),
                inferred_type: Some(Box::new(option_int)),
            }
        }
    };
    (body, resolutions, targets)
}

/// Compile and run `use_` over `a` and `b` against a `primitives` table whose
/// `div-i64` slot holds the stand-in. Returns the result and the CLIF.
fn run(use_: Use, a: i64, b: i64) -> (i64, String) {
    run_in(use_, a, b, false)
}

/// What the unit's own `div-i64` returns when it, wrongly, is the one called.
const LOCAL_RESULT: i64 = 99;

/// As [`run`]; with `local_div`, the compiled unit also defines its own
/// `div-i64`, which the program's `primitives/div-i64` must not reach.
fn run_in(use_: Use, a: i64, b: i64, local_div: bool) -> (i64, String) {
    let user = ModuleFullPath::from("user");
    let prims = ModuleFullPath::from("primitives");
    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(prims.clone());
        install_primitives_option(&mut st);
        let slot = st
            .install_extern(
                Symbol::from("div-i64"),
                Scheme {
                    type_vars: vec![],
                    constraints: HashMap::new(),
                    ty: div_type(),
                },
                vec![Symbol::from("lhs"), Symbol::from("rhs")],
                None,
                0,
                None,
                Visibility::Public,
            )
            .expect("install div-i64 fixture")
            .index();
        st.got.store_slot(slot, div_stand_in as *const u8);
        tables.insert(prims.clone(), st);
    }
    let (body, resolutions, targets) = program(use_, a, b);
    let mut consumer = Defn {
        name: Symbol::from("divide"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body,
            span: Span::new(0, 60),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 60),
    };
    enrich_defn_from_side_maps(&mut consumer, &resolutions, &HashMap::new());
    let mut names = vec![Symbol::from("divide")];
    {
        let mut st = SymbolTable::new(user.clone());
        install_def_entry_at_slot_with_targets(&mut st, consumer, 0, &targets);
        if local_div {
            let local = Defn {
                name: Symbol::from("div-i64"),
                docstring: None,
                variants: vec![DefnVariant {
                    params: vec![(Symbol::from("x"), None), (Symbol::from("y"), None)],
                    body: int(LOCAL_RESULT, 70),
                    span: Span::new(65, 80),
                }],
                visibility: Visibility::Public,
                span: Span::new(65, 80),
            };
            install_def_entry_at_slot_with_targets(&mut st, local, 1, &HashMap::new());
            names.push(Symbol::from("div-i64"));
        }
        tables.insert(user.clone(), st);
    }
    let got_user = crate::compiler::got_data_symbol_name(&user);
    let got_prims = crate::compiler::got_data_symbol_name(&prims);
    let bases = [&user, &prims].map(|m| tables.get(m).expect("table").got.base_ptr());
    let extras = [
        (got_user.as_str(), bases[0]),
        (got_prims.as_str(), bases[1]),
    ];
    let mut jit = Jit::new_with_symbols(&extras).expect("JIT construction");
    let name = Symbol::from("divide");
    let targets = crate::test_support::binding_targets(&user, &names);
    let artifacts = compile_names_to_module(user, &names, &tables, jit.jit_module(), true)
        .unwrap_or_else(|e| panic!("{use_:?}: division compiles: {e:?}"));
    let clif = crate::test_support::joined_clif(&artifacts, &targets);
    let ptr = jit.get_ptr_by_name(&name, 0).expect("finalized");
    let f: extern "C" fn() -> i64 = unsafe { std::mem::transmute(ptr) };
    (f(), clif)
}

// spec: design/backend/backend.md §7.1 — every use of `div-i64` calls the
// primitive's body through its slot, with its operands in order, and returns
// the body's value; the zero divisor and `Int.MIN / -1` are no exception.
#[test]
fn every_division_reaches_the_slot_body() {
    for use_ in USES {
        for (a, b) in [(7, 2), (7, 0), (i64::MIN, -1)] {
            let before = CALLS.load(Ordering::SeqCst);
            let (result, clif) = run(use_, a, b);
            let what = format!("{use_:?} {a} / {b}");
            assert_eq!(
                CALLS.load(Ordering::SeqCst),
                before + 1,
                "{what}: one call\n{clif}"
            );
            assert_eq!(
                (LHS.load(Ordering::SeqCst), RHS.load(Ordering::SeqCst)),
                (a, b),
                "{what}: operands in order"
            );
            assert_eq!(result, STAND_IN_RESULT, "{what}: the body's value");
        }
    }
}

// spec: design/backend/backend.md §7.1, §7.7 (NEGATIVE) — no division is
// emitted inline: a direct call is an indirect call through the slot, and no
// use emits `sdiv`.
#[test]
fn a_division_emits_a_slot_call_and_no_sdiv_neg() {
    for use_ in USES {
        let (_, clif) = run(use_, 7, 2);
        assert!(!clif.contains("sdiv"), "{use_:?}: no sdiv\n{clif}");
        assert!(!clif.contains("srem"), "{use_:?}: no srem\n{clif}");
        assert!(
            clif.contains("call_indirect"),
            "{use_:?}: an indirect call through a slot\n{clif}"
        );
    }
    let (_, clif) = run(Use::Direct, 7, 2);
    assert!(
        !clif.lines().any(|l| l.trim_start().starts_with("trap")),
        "a direct division traps nothing\n{clif}"
    );
}

// spec: design/backend/backend.md §7.1; design/arch/principles.md Principle 24
// (NEGATIVE) — a unit that defines its own `div-i64` does not capture a use of
// `primitives/div-i64`: every use still calls the primitive's slot body, never
// the unit's function. `every_division_reaches_the_slot_body` is the
// collision-free control.
#[test]
fn a_unit_local_div_does_not_capture_the_primitive_neg() {
    for use_ in USES {
        let before = CALLS.load(Ordering::SeqCst);
        let (result, clif) = run_in(use_, 7, 2, true);
        assert_ne!(
            result, LOCAL_RESULT,
            "{use_:?}: the unit's own div-i64 was called\n{clif}"
        );
        assert_eq!(
            CALLS.load(Ordering::SeqCst),
            before + 1,
            "{use_:?}: one call to the primitive's body\n{clif}"
        );
        assert_eq!(
            (LHS.load(Ordering::SeqCst), RHS.load(Ordering::SeqCst)),
            (7, 2),
            "{use_:?}: operands in order"
        );
        assert_eq!(result, STAND_IN_RESULT, "{use_:?}: the body's value");
    }
}
