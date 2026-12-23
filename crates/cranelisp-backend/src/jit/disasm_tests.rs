//! `produce_disasm` and the per-function artefacts it reads: the slot check,
//! a live listing, and the `capture_clif` gate (compile-to-module §8, §11, §13.1).

use crate::test_support::*;

// spec: design/backend/compile-to-module.md §11 — produce_disasm reads the
// caller-supplied artefact's `code_size` bytes at the address its live slot
// holds, and capstone-disassembles them.
#[test]
fn produce_disasm_returns_nonempty_for_jit_compiled_fn() {
    let defn = Defn {
        name: Symbol::from("seven"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::IntLit {
                value: 7,
                span: Span::new(0, 1),
                inferred_type: None,
            },
            span: Span::new(0, 20),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 20),
    };

    let module = ModuleFullPath::from("user");
    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(module.clone());
        install_def_entry_at_slot(&mut st, defn.clone(), 0);
        tables.insert(module.clone(), st);
    }

    let mut jit = Jit::new_with_symbols(&[]).unwrap();
    let artifacts = compile_names_to_module(
        module.clone(),
        std::slice::from_ref(&defn.name),
        &tables,
        jit.jit_module(),
        true,
    )
    .expect("JIT compile should succeed");

    // The caller passes the target's artefact back: the backend persists no size.
    let seven = &artifacts.functions[&binding_target(&module, &defn.name)];
    assert!(seven.code_size() > 0, "JIT codegen must report a code size");

    let disasm =
        produce_disasm(seven, &tables).expect("produce_disasm should disassemble live JIT code");
    assert!(
        !disasm.trim().is_empty(),
        "produce_disasm must return non-empty disassembly text for a live fn"
    );
}

/// A `user` table holding `defns`, each at the slot of its position.
fn unit_tables(defns: &[&Defn]) -> DashMap<ModuleFullPath, SymbolTable> {
    let module = ModuleFullPath::from("user");
    let mut table = SymbolTable::new(module.clone());
    for (slot, defn) in defns.iter().enumerate() {
        install_def_entry_at_slot(&mut table, (*defn).clone(), slot);
    }
    let tables = empty_tables();
    tables.insert(module, table);
    tables
}

/// `defn`'s artefact from one compile of `defn` alone onto `module`.
fn compile_alone<M>(
    defn: &Defn,
    tables: &DashMap<ModuleFullPath, SymbolTable>,
    module: &mut M,
) -> crate::FunctionArtifacts
where
    M: cranelift_module::Module + crate::CodeFinalizer,
{
    let user = ModuleFullPath::from("user");
    let mut artifacts = compile_names_to_module(
        user.clone(),
        std::slice::from_ref(&defn.name),
        tables,
        module,
        true,
    )
    .expect("the target compiles");
    artifacts
        .functions
        .remove(&binding_target(&user, &defn.name))
        .expect("the target has its entry")
}

// spec: design/backend/compile-to-module.md §8 — test B: `capture_clif`
// selects whether every entry carries CLIF; uncaptured is `None`, never an
// empty string, and the code size is produced either way.
#[test]
fn capture_clif_selects_clif_in_every_entry() {
    let defns = [make_int_defn("first", 1), make_int_defn("second", 2)];
    let names: Vec<Symbol> = defns.iter().map(|d| d.name.clone()).collect();
    let compile = |capture_clif: bool| {
        let tables = unit_tables(&[&defns[0], &defns[1]]);
        let mut jit = Jit::new_with_symbols(&[]).unwrap();
        compile_names_to_module(
            ModuleFullPath::from("user"),
            &names,
            &tables,
            jit.jit_module(),
            capture_clif,
        )
        .expect("the unit compiles")
    };

    let without = compile(false);
    let with = compile(true);
    for artifacts in [&without, &with] {
        assert_eq!(artifacts.functions.len(), 2);
        assert!(
            artifacts.functions.values().all(|f| f.code_size() > 0),
            "code_size must be produced regardless of capture_clif"
        );
    }
    assert!(
        without.functions.values().all(|f| f.clif_ir().is_none()),
        "capture_clif = false must leave every entry's CLIF None: {:?}",
        without.functions
    );
    assert!(
        with.functions
            .values()
            .all(|f| f.clif_ir().is_some_and(|clif| !clif.is_empty())),
        "capture_clif = true must give every entry its CLIF"
    );
}

// spec: design/backend/compile-to-module.md §11.1 — test E: an artefact whose
// address the slot no longer holds is refused, as is one with no address; the
// artefact the slot holds disassembles. JIT A stays alive, so its code stays
// mapped and its address cannot be reused by JIT B.
#[test]
fn a_stale_artifact_is_refused() {
    let defn = make_int_defn("seven", 7);
    let tables = unit_tables(&[&defn]);

    let mut jit_a = Jit::new_with_symbols(&[]).unwrap();
    let stale = compile_alone(&defn, &tables, jit_a.jit_module());
    let mut jit_b = Jit::new_with_symbols(&[]).unwrap();
    let live = compile_alone(&defn, &tables, jit_b.jit_module());
    assert_ne!(
        stale.jit_address(),
        live.jit_address(),
        "precondition: the second compile republished the slot elsewhere"
    );
    let mut object = make_object_module();
    let uninstalled = compile_alone(&defn, &tables, &mut object);

    for (what, code) in [("stale", &stale), ("object-mode", &uninstalled)] {
        match produce_disasm(code, &tables) {
            Err(crate::CompilationError::SymbolNotCompilable { module, symbol }) => {
                assert_eq!(
                    (module, symbol),
                    (ModuleFullPath::from("user"), defn.name.clone())
                );
            }
            other => panic!("the {what} artefact must be refused, got {other:?}"),
        }
    }

    let listing = produce_disasm(&live, &tables).expect("the live artefact disassembles");
    let rets = listing
        .lines()
        .filter(|line| line.split('\t').nth(1) == Some("ret"))
        .count();
    assert_eq!(rets, 1, "one function, one return:\n{listing}");
    drop((jit_a, jit_b));
}

/// A `user` table holding `f`, overloaded with two arms of different code
/// size: `(fn [x] x)` and `(fn [x y] <wide literal>)`.
fn overloaded_tables() -> DashMap<ModuleFullPath, SymbolTable> {
    use cranelisp_types::Scheme;

    let int_fn = |arity: usize| Scheme {
        type_vars: vec![],
        constraints: HashMap::new(),
        ty: Type::Fn(vec![Type::Int; arity], Box::new(Type::Int)),
    };
    let f = Defn {
        name: Symbol::from("f"),
        docstring: None,
        variants: vec![
            DefnVariant {
                params: vec![(Symbol::from("x"), None)],
                body: Expr::Var {
                    scope: cranelisp_types::ReferenceScope::Enclosing,
                    name: Symbol::from("x"),
                    span: Span::new(5, 6),
                    resolved_call: None,
                    inferred_type: Some(Box::new(Type::Int)),
                },
                span: Span::new(0, 10),
            },
            DefnVariant {
                params: vec![(Symbol::from("x"), None), (Symbol::from("y"), None)],
                body: Expr::IntLit {
                    value: 0x1234_5678_9abc_def0,
                    span: Span::new(15, 30),
                    inferred_type: None,
                },
                span: Span::new(10, 30),
            },
        ],
        visibility: Visibility::Public,
        span: Span::new(0, 30),
    };
    let module = ModuleFullPath::from("user");
    let mut table = SymbolTable::new(module.clone());
    install_overloaded_entry(&mut table, f, vec![int_fn(1), int_fn(2)], &empty_check());
    let tables = empty_tables();
    tables.insert(module, table);
    tables
}

/// One JIT compile of `targets` onto `jit`.
fn compile_targets(
    targets: &[CallableTarget],
    tables: &DashMap<ModuleFullPath, SymbolTable>,
    jit: &mut Jit,
) -> CompilationArtifacts {
    compile_to_module(
        ModuleFullPath::from("user"),
        &targets_covering(targets, &std::collections::BTreeSet::new()),
        tables,
        jit.jit_module(),
        false,
    )
    .expect("the arms compile")
}

/// The listing's instruction lines that return.
fn ret_count(listing: &str) -> usize {
    listing
        .lines()
        .filter(|line| line.split('\t').nth(1) == Some("ret"))
        .count()
}

// spec: design/backend/compile-to-module.md §13.2 — test F: each overload arm
// of one compile has its own artefact, read through the arm's own GOT slot
// (§11.1); each listing starts at that artefact's address and holds one return.
#[test]
fn two_overload_arms_both_disassemble() {
    let tables = overloaded_tables();
    let user = ModuleFullPath::from("user");
    let arms = [
        overload_target(&user, "f", 0),
        overload_target(&user, "f", 1),
    ];
    let mut jit = Jit::new_with_symbols(&[]).unwrap();
    let artifacts = compile_targets(&arms, &tables, &mut jit);

    assert_eq!(artifacts.functions.len(), 2);
    let (first, second) = (
        &artifacts.functions[&arms[0]],
        &artifacts.functions[&arms[1]],
    );
    assert_ne!(first.jit_address(), second.jit_address(), "precondition");
    assert_ne!(first.code_size(), second.code_size(), "precondition");

    for (arm, code) in [(&arms[0], first), (&arms[1], second)] {
        let listing = produce_disasm(code, &tables)
            .unwrap_or_else(|err| panic!("{arm:?} must disassemble, got {err:?}"));
        let address = code.jit_address().expect("JIT mode records the address");
        let first_line = listing.lines().next().unwrap_or_default();
        assert_eq!(
            first_line.split('\t').next(),
            Some(format!("0x{address:x}").as_str()),
            "{arm:?}'s listing starts at its own address:\n{listing}"
        );
        assert_eq!(ret_count(&listing), 1, "{arm:?}: one return:\n{listing}");
    }
    drop(jit);
}

// spec: design/backend/compile-to-module.md §13.2 — test G: recompiling one
// arm makes only that arm's earlier artefact stale (§11.1). JIT A stays alive,
// so its code stays mapped and its addresses cannot be reused by JIT B.
#[test]
fn a_recompiled_arms_old_artifact_is_refused() {
    let tables = overloaded_tables();
    let user = ModuleFullPath::from("user");
    let arms = [
        overload_target(&user, "f", 0),
        overload_target(&user, "f", 1),
    ];
    let mut jit_a = Jit::new_with_symbols(&[]).unwrap();
    let mut from_a = compile_targets(&arms, &tables, &mut jit_a);
    let mut jit_b = Jit::new_with_symbols(&[]).unwrap();
    let mut from_b = compile_targets(&arms[..1], &tables, &mut jit_b);
    let stale = from_a.functions.remove(&arms[0]).unwrap();
    let sibling = from_a.functions.remove(&arms[1]).unwrap();
    let live = from_b.functions.remove(&arms[0]).unwrap();
    assert_ne!(stale.jit_address(), live.jit_address(), "precondition");

    match produce_disasm(&stale, &tables) {
        Err(crate::CompilationError::SymbolNotCompilable { module, symbol }) => {
            assert_eq!((module, symbol), (user.clone(), Symbol::from("f")));
        }
        other => panic!("arm 0's JIT A artefact must be refused, got {other:?}"),
    }
    for (what, code) in [("arm 1 from JIT A", &sibling), ("arm 0 from JIT B", &live)] {
        let listing = produce_disasm(code, &tables)
            .unwrap_or_else(|err| panic!("{what} must disassemble, got {err:?}"));
        assert_eq!(ret_count(&listing), 1, "{what}: one return:\n{listing}");
    }
    drop((jit_a, jit_b));
}
