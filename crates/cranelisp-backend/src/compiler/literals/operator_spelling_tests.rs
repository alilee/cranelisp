//! A global whose name is an operator spelling is an ordinary function in
//! value position: it takes the keyed function-as-value path and calls its own
//! body, never a primitive chosen by the spelling
//! (`design/backend/backend.md` §7.5; Principle 24).

use crate::test_support::*;

/// `(defn <op> [a b] 42)` and `(defn useit [] (let [f <op>] (f 10 2)))` in
/// `user`, compiled and run; returns `useit`'s result.
fn run_operator_named_global_as_value(op: &str) -> i64 {
    let module = ModuleFullPath::from("user");
    let op_defn = Defn {
        name: Symbol::from(op),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("a"), None), (Symbol::from("b"), None)],
            body: Expr::IntLit {
                value: 42,
                span: Span::new(10, 12),
                inferred_type: None,
            },
            span: Span::new(0, 13),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 13),
    };
    let int = |value, at| Expr::IntLit {
        value,
        span: Span::new(at, at + 1),
        inferred_type: None,
    };
    let consumer_body = Expr::Let {
        bindings: vec![(
            Symbol::from("f"),
            Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from(op),
                span: Span::new(100, 101),
                resolved_call: None,
                inferred_type: None,
            },
        )],
        body: Box::new(Expr::Apply {
            callee: Box::new(Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("f"),
                span: Span::new(110, 111),
                resolved_call: None,
                inferred_type: None,
            }),
            args: vec![int(10, 112), int(2, 114)],
            span: Span::new(109, 116),
            resolved_call: None,
            inferred_type: None,
        }),
        span: Span::new(90, 117),
        inferred_type: None,
    };
    let consumer_defn = Defn {
        name: Symbol::from("useit"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: consumer_body,
            span: Span::new(90, 117),
        }],
        visibility: Visibility::Public,
        span: Span::new(90, 117),
    };

    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(module.clone());
        install_def_entry_at_slot(&mut st, op_defn.clone(), 0);
        // The value `<op>` carries its storage identity, as typecheck records it.
        let targets = HashMap::from([(
            Span::new(100, 101),
            cranelisp_types::FQSymbol {
                module: module.clone(),
                symbol: Symbol::from(op),
            },
        )]);
        install_def_entry_at_slot_with_targets(&mut st, consumer_defn.clone(), 1, &targets);
        tables.insert(module.clone(), st);
    }
    let (got_data_name, got_base) = tables
        .get(&module)
        .map(|st| (st.got_data_symbol(), st.got.base_ptr()))
        .expect("user table just inserted");
    let extras: Vec<(&str, *const u8)> = vec![(got_data_name.as_ref(), got_base)];
    let mut jit = Jit::new_with_symbols(&extras).expect("jit init");
    let names = vec![op_defn.name.clone(), consumer_defn.name.clone()];
    compile_names_to_module(module, &names, &tables, jit.jit_module(), true)
        .unwrap_or_else(|e| panic!("`{op}` as a value compiles: {e:?}"));
    let ptr = jit
        .get_ptr_by_name(&consumer_defn.name, 0)
        .expect("finalize consumer");
    let func: extern "C" fn() -> i64 = unsafe { std::mem::transmute(ptr) };
    func()
}

// spec: spec/07-traits.md §7.5 — operator symbols have no special status; a
// user's `/` bound as a value calls the user's function, not `div-i64`.
#[test]
fn global_named_slash_as_value_calls_its_own_body() {
    assert_eq!(run_operator_named_global_as_value("/"), 42);
}

// spec: spec/07-traits.md §7.5 — the same for `+`, whose primitive would
// return 12 for `(f 10 2)`.
#[test]
fn global_named_plus_as_value_calls_its_own_body() {
    assert_eq!(run_operator_named_global_as_value("+"), 42);
}
