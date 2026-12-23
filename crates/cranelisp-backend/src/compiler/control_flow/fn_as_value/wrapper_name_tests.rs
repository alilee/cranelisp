//! A value wrapper's name is composed from its target's whole `fq`: rows W1 and
//! W2 of `design/backend/binding-scope.md` §"Which references are local (rows
//! MH-1, MH-1b)". Each row compiles, then reads the declared name of every
//! local `wrap` function.

use std::collections::HashMap;

use cranelift_module::Module;

use cranelisp_types::{
    CallableOrigin, ConcreteType, MonoDefnVariant, MonoExpr, Realization, Scheme, VarRef,
};

use crate::compiler::resolution::LOCAL_FUNCTION_MARKER;
use crate::test_support::*;

fn fq(module: &str, symbol: &str) -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from(module),
        symbol: Symbol::from(symbol),
    }
}

fn int_fn() -> ConcreteType {
    ConcreteType::Fn(vec![ConcreteType::Int], Box::new(ConcreteType::Int))
}

/// `(defn f [n] value)`.
fn constant_fn(value: i64) -> Defn {
    Defn {
        name: Symbol::from("f"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("n"), None)],
            body: Expr::IntLit {
                value,
                span: Span::new(1, 2),
                inferred_type: Some(Box::new(Type::Int)),
            },
            span: Span::new(0, 3),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 3),
    }
}

fn global(target: FQSymbol, span: Span) -> MonoExpr {
    MonoExpr::Var {
        span,
        resolved_call: None,
        resolution: VarRef::Global(target),
        ty: int_fn(),
    }
}

fn local(binder: &str, ty: ConcreteType) -> MonoExpr {
    MonoExpr::Var {
        span: Span::SYNTHETIC,
        resolved_call: None,
        resolution: VarRef::Local {
            binder: Symbol::from(binder),
            binding_span: Span::SYNTHETIC,
        },
        ty,
    }
}

/// `(let [g a/f h b/f] (<called> 1))`, the two value uses at `spans`.
fn both_uses_calling(called: &str, spans: [Span; 2]) -> MonoExpr {
    MonoExpr::Let {
        bindings: vec![
            (Symbol::from("g"), global(fq("a", "f"), spans[0])),
            (Symbol::from("h"), global(fq("b", "f"), spans[1])),
        ],
        body: Box::new(MonoExpr::Apply {
            callee: Box::new(local(called, int_fn())),
            args: vec![MonoExpr::IntLit {
                value: 1,
                span: Span::SYNTHETIC,
                ty: ConcreteType::Int,
            }],
            span: Span::SYNTHETIC,
            resolved_call: None,
            dispatch: cranelisp_types::ApplyRef::ViaCallee,
            ty: ConcreteType::Int,
            escapes: None,
            confined: None,
            provenance: None,
            unique_static: None,
        }),
        span: Span::SYNTHETIC,
        ty: ConcreteType::Int,
    }
}

/// Install the zero-argument function `name` in `user` with `body` as its view.
fn install_view(table: &mut SymbolTable, name: &str, body: MonoExpr) {
    let name = Symbol::from(name);
    let ast = DefnVariant {
        params: vec![],
        body: Expr::IntLit {
            value: 0,
            span: Span::SYNTHETIC,
            inferred_type: Some(Box::new(Type::Int)),
        },
        span: Span::SYNTHETIC,
    };
    let view = MonoDefnVariant {
        name: name.clone(),
        params: vec![],
        body,
        span: Span::SYNTHETIC,
        mode_summary: None,
    };
    table
        .install_concrete(
            name,
            Scheme {
                type_vars: vec![],
                constraints: HashMap::new(),
                ty: Type::Fn(vec![], Box::new(Type::Int)),
            },
            vec![],
            None,
            0,
            CallableOrigin::Plain,
            Realization::Body { view, code: None },
            Some(ast),
            Vec::new(),
            Visibility::Public,
        )
        .expect("install consumer");
}

/// The components of a declared value wrapper's name: target, discriminator,
/// span start, span end.
type WrapperName = [String; 4];

/// The components of each declared value wrapper's name.
fn wrapper_names(jit: &mut Jit) -> Vec<WrapperName> {
    let prefix = format!("{LOCAL_FUNCTION_MARKER}wrap");
    let mut names: Vec<WrapperName> = jit
        .jit_module()
        .declarations()
        .get_functions()
        .filter_map(|(_, decl)| decl.name.clone())
        .filter_map(|name| {
            let mut rest = name.strip_prefix(&prefix)?.to_string();
            if rest.starts_with(|c: char| !c.is_ascii_digit()) {
                return None; // another tag sharing the prefix, e.g. `wraptm`
            }
            let mut parts = Vec::new();
            while !rest.is_empty() {
                let (len, tail) = rest.split_once('_').expect("length-prefixed part");
                let len: usize = len.parse().expect("part length");
                parts.push(tail[..len].to_string());
                rest = tail[len..].to_string();
            }
            parts.try_into().ok()
        })
        .collect();
    names.sort();
    names
}

/// Compile `a/f` (11), `b/f` (22) and two consumers holding value uses of both
/// at `spans`: one calls `a/f`'s closure, the other `b/f`'s. Returns what each
/// consumer answers and the declared wrapper names.
fn run_two_targets(spans: [Span; 2]) -> Result<((i64, i64), Vec<WrapperName>), CranelispError> {
    let tables = empty_tables();
    for (module, value) in [("a", 11), ("b", 22)] {
        let mut st = SymbolTable::new(ModuleFullPath::from(module));
        install_def_entry(&mut st, constant_fn(value));
        tables.insert(ModuleFullPath::from(module), st);
    }
    let user = ModuleFullPath::from("user");
    let mut st = SymbolTable::new(user.clone());
    install_view(&mut st, "calls-a", both_uses_calling("g", spans));
    install_view(&mut st, "calls-b", both_uses_calling("h", spans));
    tables.insert(user.clone(), st);

    // One JIT per target module: the two targets are both named `f`, and a
    // target's own symbol is its label. Each publishes its code to its slot.
    let mut target_jits = Vec::new();
    for module in ["a", "b"] {
        let mut jit = Jit::new(&tables)?;
        compile_names_to_module(
            ModuleFullPath::from(module),
            &[Symbol::from("f")],
            &tables,
            jit.jit_module(),
            false,
        )?;
        target_jits.push(jit);
    }
    let mut jit = Jit::new(&tables)?;
    compile_names_to_module(
        user,
        &[Symbol::from("calls-a"), Symbol::from("calls-b")],
        &tables,
        jit.jit_module(),
        false,
    )?;
    let mut call = |name: &str| -> Result<i64, CranelispError> {
        let ptr = jit.get_ptr_by_name(&Symbol::from(name), 0)?;
        let function: extern "C" fn() -> i64 = unsafe { std::mem::transmute(ptr) };
        Ok(function())
    };
    let answers = (call("calls-a")?, call("calls-b")?);
    Ok((answers, wrapper_names(&mut jit)))
}

// spec: design/backend/binding-scope.md §"Which references are local" row W1 —
// value uses of `a/f` and `b/f` at one span get distinct wrappers, each
// calling its own target.
#[test]
fn w1_same_symbol_targets_at_one_span_get_distinct_wrappers() {
    let ((a, b), names) = run_two_targets([Span::SYNTHETIC, Span::SYNTHETIC])
        .expect("two targets sharing a symbol and a span compile");
    assert_eq!((a, b), (11, 22), "each closure answers its own target");
    let targets: Vec<&str> = names.iter().map(|[target, ..]| target.as_str()).collect();
    assert_eq!(targets, ["a/f", "a/f", "b/f", "b/f"], "names: {names:?}");
    let mut distinct = names.clone();
    distinct.dedup();
    assert_eq!(distinct.len(), names.len(), "names: {names:?}");
}

// spec: design/backend/binding-scope.md §"Which references are local" row W1
// control — the same uses at different spans compile on either composition.
#[test]
fn w1_control_same_symbol_targets_at_different_spans() {
    let ((a, b), names) = run_two_targets([Span::new(10, 11), Span::new(20, 21)])
        .expect("two targets at different spans compile");
    assert_eq!((a, b), (11, 22));
    assert_eq!(names.len(), 4, "names: {names:?}");
}

// spec: design/backend/binding-scope.md §"Which references are local" row W2 —
// one target written `f` and `m/f` gets wrappers whose target part is the
// whole `fq`, differing only in span.
#[test]
fn w2_one_target_written_two_ways_shares_the_whole_fq() {
    let consumer = Defn {
        name: Symbol::from("uses"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Let {
                bindings: vec![
                    (
                        Symbol::from("g"),
                        Expr::var(Symbol::from("f"), Span::new(10, 11)),
                    ),
                    (
                        Symbol::from("h"),
                        Expr::var(Symbol::from("m/f"), Span::new(20, 23)),
                    ),
                ],
                body: Box::new(Expr::IntLit {
                    value: 0,
                    span: Span::new(30, 31),
                    inferred_type: Some(Box::new(Type::Int)),
                }),
                span: Span::new(0, 32),
                inferred_type: Some(Box::new(Type::Int)),
            },
            span: Span::new(0, 32),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 32),
    };
    let targets = HashMap::from([
        (Span::new(10, 11), fq("m", "f")),
        (Span::new(20, 23), fq("m", "f")),
    ]);
    let tables = empty_tables();
    let mut st = SymbolTable::new(ModuleFullPath::from("m"));
    install_def_entry(&mut st, constant_fn(7));
    tables.insert(ModuleFullPath::from("m"), st);
    let user = ModuleFullPath::from("user");
    let mut st = SymbolTable::new(user.clone());
    install_def_entry_with_targets(&mut st, consumer, &targets);
    tables.insert(user.clone(), st);

    let mut jit = Jit::new(&tables).expect("jit init");
    compile_names_to_module(
        ModuleFullPath::from("m"),
        &[Symbol::from("f")],
        &tables,
        jit.jit_module(),
        false,
    )
    .expect("target compiles");
    compile_names_to_module(
        user,
        &[Symbol::from("uses")],
        &tables,
        jit.jit_module(),
        false,
    )
    .expect("consumer compiles");

    let names = wrapper_names(&mut jit);
    assert_eq!(names.len(), 2, "names: {names:?}");
    let [first, second] = [&names[0], &names[1]];
    assert_eq!(
        first[0], "m/f",
        "the target part is the whole fq: {names:?}"
    );
    assert_eq!(first[..2], second[..2], "same target and discriminator");
    assert_ne!(first[2..], second[2..], "the names differ in span");
}
