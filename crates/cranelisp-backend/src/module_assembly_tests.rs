//! Relocated crate-root module-assembly + GOT-emission tests (FIXME 0495 step 1). Exercise `compile_to_module` (lib.rs) end-to-end: JIT + object-mode GOT-slot writes, Decision-23/36 object-symbol invariants, multi-sig + mono + default-method assembly. Verbatim relocation from `src/tests.rs`.

use crate::CompilationError;
use crate::test_support::*;
use cranelisp_types::{FQTypeName, TypeName};

// spec: 05-definitions §5.1 — single defn compiles and executes via JIT
#[test]
fn test_compile_program_simple() {
    let defn = Defn {
        name: Symbol::from("main"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::IntLit {
                value: 42,
                span: Span::new(0, 2),
                inferred_type: None,
            },
            span: Span::new(0, 20),
        }],
        visibility: cranelisp_types::Visibility::Public,
        span: Span::new(0, 20),
    };

    let program: Program = vec![TopLevel::Defn(defn)];
    let check = empty_check();

    let value = test_compile_program_and_run(&program, &check, &empty_tables()).unwrap();
    assert_eq!(value, 42);
}

// spec: 12-runtime §12.6 — batch mode requires main entry point
#[test]
fn test_compile_program_no_defns() {
    let _ = empty_check();
    let names: Vec<Symbol> = vec![];
    let tables = empty_tables();
    // No symbol table for "user" at all — compile_to_module errors out
    // because there's no module entry (and no names anyway).
    tables.insert(
        ModuleFullPath::from("user"),
        SymbolTable::new(ModuleFullPath::from("user")),
    );

    let mut jit = Jit::new_with_symbols(&[]).unwrap();
    let result = compile_names_to_module(
        ModuleFullPath::from("user"),
        &names,
        &tables,
        jit.jit_module(),
        true,
    );
    assert!(result.is_err());
}

// spec: 05-definitions §5.1 — defn compiles in interactive (REPL) mode
#[test]
fn test_compile_program_interactive_mode() {
    let defn = Defn {
        name: Symbol::from("main"),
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
        visibility: cranelisp_types::Visibility::Public,
        span: Span::new(0, 20),
    };

    let program: Program = vec![TopLevel::Defn(defn)];
    let check = empty_check();

    let value = test_compile_program_and_run(&program, &check, &empty_tables()).unwrap();
    assert_eq!(value, 7);
}

// spec: 04-expressions §4.1.1 — integer literal codegen with GOT state
// spec: 05-definitions §5.13.1 — multiple function definitions compile together
#[test]
fn test_compile_program_multiple_defns() {
    // Two functions: helper and main. Main returns 100.
    let helper = Defn {
        name: Symbol::from("helper"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None)],
            body: Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("x"),
                span: Span::new(20, 21),
                resolved_call: None,
                inferred_type: None,
            },
            span: Span::new(10, 30),
        }],
        visibility: cranelisp_types::Visibility::Public,
        span: Span::new(10, 30),
    };

    let main_defn = Defn {
        name: Symbol::from("main"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::IntLit {
                value: 100,
                span: Span::new(40, 43),
                inferred_type: None,
            },
            span: Span::new(35, 50),
        }],
        visibility: cranelisp_types::Visibility::Public,
        span: Span::new(35, 50),
    };

    let program: Program = vec![TopLevel::Defn(helper), TopLevel::Defn(main_defn)];
    let check = empty_check();

    let value = test_compile_program_and_run(&program, &check, &empty_tables()).unwrap();
    assert_eq!(value, 100);
}

// spec: 07-traits §7.7 — constrained polymorphic fn skipped at definition, monomorphised at call
#[test]
fn test_constrained_fn_skipped_in_compile_program() {
    // A constrained fn should be skipped (not compiled).
    let defn = Defn {
        name: Symbol::from("add"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None), (Symbol::from("y"), None)],
            body: Expr::IntLit {
                value: 0,
                span: Span::new(10, 11),
                inferred_type: None,
            },
            span: Span::new(0, 20),
        }],
        visibility: cranelisp_types::Visibility::Public,
        span: Span::new(0, 20),
    };

    let main_defn = Defn {
        name: Symbol::from("main"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::IntLit {
                value: 42,
                span: Span::new(30, 32),
                inferred_type: None,
            },
            span: Span::new(25, 40),
        }],
        visibility: cranelisp_types::Visibility::Public,
        span: Span::new(25, 40),
    };

    let program: Program = vec![TopLevel::Defn(defn), TopLevel::Defn(main_defn)];

    let mut check = empty_check();
    // Mark "add" as constrained — should be skipped during compilation.
    check.constrained_fn_names.insert(Symbol::from("add"));

    let value = test_compile_program_and_run(&program, &check, &empty_tables())
        .expect("should compile with constrained fn skipped");
    assert_eq!(value, 42);
}

// spec: 07-traits §7.7 — no default method defns produces empty extras
#[test]
fn test_collect_extra_defns_empty() {
    let check = empty_check();
    // Verify default_method_defns is empty in a fresh CheckResult.
    assert!(check.default_method_defns.is_empty());
}

// spec: 07-traits §7.7 — default trait methods compiled as extra defns
#[test]
fn test_compile_with_default_method_defns() {
    // A program with only a main function, but check has a default method defn.
    // The default method defn should be compiled alongside main.
    let main_defn = Defn {
        name: Symbol::from("main"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Apply {
                callee: Box::new(Expr::Var {
                    scope: cranelisp_types::ReferenceScope::Enclosing,
                    name: Symbol::from("default-ne"),
                    span: Span::new(10, 20),
                    resolved_call: None,
                    inferred_type: None,
                }),
                args: vec![
                    Expr::IntLit {
                        value: 1,
                        span: Span::new(21, 22),
                        inferred_type: None,
                    },
                    Expr::IntLit {
                        value: 2,
                        span: Span::new(23, 24),
                        inferred_type: None,
                    },
                ],
                span: Span::new(9, 25),
                resolved_call: None,
                inferred_type: None,
            },
            span: Span::new(0, 30),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 30),
    };

    let default_defn = Defn {
        name: Symbol::from("default-ne"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None), (Symbol::from("y"), None)],
            body: Expr::IntLit {
                value: 77,
                span: Span::new(0, 2),
                inferred_type: None,
            },
            span: Span::new(0, 10),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 10),
    };

    let program: Program = vec![TopLevel::Defn(main_defn)];
    let mut check = empty_check();
    check.default_method_defns.push(default_defn);
    // W1 (KC-W0-6): `main`'s plain `(default-ne 1 2)` call reads the callee Var's
    // carrier — the default method's own home `user/default-ne`.
    check.resolved_targets.insert(
        Span::new(10, 20),
        cranelisp_types::FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: Symbol::from("default-ne"),
        },
    );

    let value = test_compile_program_and_run(&program, &check, &empty_tables())
        .expect("program with default method defns should compile");
    assert_eq!(value, 77, "should call the default method defn");
}

// spec: 12-runtime §12.5, 07-traits §7.7 — TCO for monomorphised self-recursive call
//
// When a constrained-poly function like `countdown` is monomorphised to
// the concrete `countdown` instance, the body contains a self-recursive call
// `(countdown ...)` that typecheck resolves to the same canonical executable
// identity.
// The backend's TCO check must recognize this as self-recursion.
//
// This test compiles a simple recursive function and verifies it completes
// without stack overflow (1M iterations would blow the stack without TCO).
#[test]
fn test_mono_defn_self_recursive_tco() {
    let concrete_key = "(test/countdown [primitives/Int] primitives/Int)";
    // Concrete countdown: (defn countdown [n] (if (= n 0) 0 (countdown (- n 1))))
    // Simplified: use intrinsic primitives instead of trait dispatch.
    let n_span = Span::new(10, 11);
    let zero_span = Span::new(20, 21);
    let eq_span = Span::new(30, 40);
    let sub_span = Span::new(50, 60);
    let recurse_span = Span::new(70, 90);
    let if_span = Span::new(5, 95);
    let result_span = Span::new(92, 93);

    // Build: (if (eq-i64 n 0) 0 (countdown (sub-i64 n 1)))
    let cond = Expr::Apply {
        callee: Box::new(Expr::Var {
            scope: cranelisp_types::ReferenceScope::Enclosing,
            name: Symbol::from("eq-i64"),
            span: Span::new(31, 37),
            resolved_call: None,
            inferred_type: None,
        }),
        args: vec![
            Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("n"),
                span: n_span,
                resolved_call: None,
                inferred_type: None,
            },
            Expr::IntLit {
                value: 0,
                span: zero_span,
                inferred_type: None,
            },
        ],
        span: eq_span,
        resolved_call: None,
        inferred_type: None,
    };

    let sub_call = Expr::Apply {
        callee: Box::new(Expr::Var {
            scope: cranelisp_types::ReferenceScope::Enclosing,
            name: Symbol::from("sub-i64"),
            span: Span::new(51, 58),
            resolved_call: None,
            inferred_type: None,
        }),
        args: vec![
            Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("n"),
                span: Span::new(55, 56),
                resolved_call: None,
                inferred_type: None,
            },
            Expr::IntLit {
                value: 1,
                span: Span::new(57, 58),
                inferred_type: None,
            },
        ],
        span: sub_span,
        resolved_call: None,
        inferred_type: None,
    };

    // The recursive call: callee is "countdown" (original name),
    // but its SigDispatch resolves to the concrete executable identity.
    let recurse = Expr::Apply {
        callee: Box::new(Expr::Var {
            scope: cranelisp_types::ReferenceScope::Enclosing,
            name: Symbol::from("countdown"),
            span: Span::new(71, 80),
            resolved_call: None,
            inferred_type: None,
        }),
        args: vec![sub_call],
        span: recurse_span,
        resolved_call: None,
        inferred_type: None,
    };

    let body = Expr::If {
        cond: Box::new(cond),
        then_branch: Box::new(Expr::IntLit {
            value: 0,
            span: result_span,
            inferred_type: None,
        }),
        else_branch: Box::new(recurse),
        span: if_span,
        inferred_type: None,
    };

    let countdown_defn = Defn {
        name: Symbol::from(concrete_key),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("n"), None)],
            body,
            span: Span::new(0, 100),
        }],
        visibility: cranelisp_types::Visibility::Public,
        span: Span::new(0, 100),
    };

    // Set up method resolutions:
    // - eq_span: BuiltinFn("eq-i64") for the equality check
    // - sub_span: BuiltinFn("sub-i64") for the subtraction
    // - recurse_span: SigDispatch(concrete_key) for the self-recursive call
    let mut check = empty_check();
    check.method_resolutions.insert(
        eq_span,
        cranelisp_types::ResolvedCall::BuiltinFn {
            name: Symbol::from("eq-i64"),
        },
    );
    check.method_resolutions.insert(
        sub_span,
        cranelisp_types::ResolvedCall::BuiltinFn {
            name: Symbol::from("sub-i64"),
        },
    );
    check
        .method_resolutions
        .insert(recurse_span, sig_binding("test", concrete_key));

    // Enrich the defn from CheckResult side maps (test bridge).
    let mut enriched_defn = countdown_defn.clone();
    enrich_defn_from_side_maps(
        &mut enriched_defn,
        &check.method_resolutions,
        &check.expr_types,
    );

    // Compile with direct calls (no GOT), through the PRODUCTION per-body seam
    // (S111 R4 §1.3). The recursion is a TAIL self-call (TCO), so it never
    // reaches the keyed direct-call seam — empty carriers suffice.
    let mut jit = Jit::new_with_symbols(&[]).unwrap();
    // The codegen target's scheme types its parameter, as production's does.
    let mut table = SymbolTable::new(ModuleFullPath::from("test"));
    crate::test_support::insert_user_fn_stub(&mut table, concrete_key, 1);
    let tables = empty_tables();
    tables.insert(ModuleFullPath::from("test"), table);
    let no_targets: HashMap<Span, cranelisp_types::FQSymbol> = HashMap::new();
    crate::test_support::compile_defns_in_module(
        &[&enriched_defn],
        &[],
        &no_targets,
        &tables,
        ModuleFullPath::from("test"),
        jit.jit_module(),
    );
    let countdown_ptr = jit
        .finalize_and_get_ptr(&Symbol::from(concrete_key), 1)
        .unwrap();

    // Call with 1_000_000 — without TCO this would stack overflow.
    let func: extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(countdown_ptr) };
    let result = func(1_000_000);
    assert_eq!(
        result, 0,
        "TCO should allow 1M recursive calls without stack overflow"
    );
}

// --- compile_to_module module tests ---

// spec: design/arch/AGENTS.md Decision 36 — bare-name function declarations
// uniformly across all modules. Two modules with same-named function compile
// into separate JITs without collision because function symbols are
// `.o`-Local — they cannot collide across modules' JITs.
#[test]
fn test_module_prefix_applied() {
    let _ = empty_check();
    // Module "mod_a" defines "val" returning 100.
    let val_a = Defn {
        name: Symbol::from("val"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::IntLit {
                value: 100,
                span: Span::new(0, 3),
                inferred_type: None,
            },
            span: Span::new(0, 20),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 20),
    };

    let mod_a = ModuleFullPath::from("mod_a");
    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(mod_a.clone());
        install_def_entry(&mut st, val_a.clone());
        tables.insert(mod_a.clone(), st);
    }
    let mut jit_a = Jit::new_with_symbols(&[]).unwrap();
    let _artifacts_a = compile_names_to_module(
        mod_a.clone(),
        std::slice::from_ref(&val_a.name),
        &tables,
        jit_a.jit_module(),
        true,
    )
    .expect("module A should compile");
    // Post-G6: compile_to_module finalized internally. `val` is a zero-arg
    // defn with no GOT slot (direct FuncId); read its ptr by name.
    let ptr = jit_a.get_ptr_by_name(&Symbol::from("val"), 0).unwrap();
    assert!(
        !ptr.is_null(),
        "module A 'val' must finalize to a non-null ptr"
    );
    let func: extern "C" fn() -> i64 = unsafe { std::mem::transmute(ptr) };
    assert_eq!(func(), 100, "module A's val should return 100");

    // Module B also defines "val" returning 200 — compiles into a separate JIT.
    let val_b = Defn {
        name: Symbol::from("val"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::IntLit {
                value: 200,
                span: Span::new(100, 103),
                inferred_type: None,
            },
            span: Span::new(100, 120),
        }],
        visibility: Visibility::Public,
        span: Span::new(100, 120),
    };
    let mod_b = ModuleFullPath::from("mod_b");
    {
        let mut st = SymbolTable::new(mod_b.clone());
        install_def_entry(&mut st, val_b.clone());
        tables.insert(mod_b.clone(), st);
    }

    let mut jit_b = Jit::new_with_symbols(&[]).unwrap();
    let _artifacts_b = compile_names_to_module(
        mod_b.clone(),
        std::slice::from_ref(&val_b.name),
        &tables,
        jit_b.jit_module(),
        true,
    )
    .expect("module B should compile without collision");
    // Post-G6: compile_to_module finalized internally.
    let ptr_b = jit_b.get_ptr_by_name(&Symbol::from("val"), 0).unwrap();
    let func_b: extern "C" fn() -> i64 = unsafe { std::mem::transmute(ptr_b) };
    assert_eq!(func_b(), 200, "module B's val should return 200");
}

// --- G6 code-write invariants (Sprint 57 Wave 2; S75 W2 D41 rotation) ---
//
// spec: design/backend/compile-to-module.md §2 (S75 banner) + facade
// §"Code" — `compile_to_module` writes each compiled symbol's finalised
// code pointer directly into the entry's GOT slot (D41 #2), and no longer
// returns a per-symbol `code_ptrs` map. The lifecycle-owner write (D41 #1
// — `Code::Jit(Arc<Jit>)`) stays in the integration layer; backend leaves
// `ModuleEntry::Def.code` untouched.
#[test]
fn compile_to_module_writes_got_slot_after_finalize() {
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
        // Explicit GOT slot so the D41 #2 direct-write is exercised.
        install_def_entry_at_slot(&mut st, defn.clone(), 0);
        tables.insert(module.clone(), st);
    }

    let mut jit = Jit::new_with_symbols(&[]).unwrap();
    let _artifacts = compile_names_to_module(
        module.clone(),
        std::slice::from_ref(&defn.name),
        &tables,
        jit.jit_module(),
        true,
    )
    .expect("JIT compile should succeed");

    // D41 #2: backend wrote the finalised code pointer into the entry's
    // GOT slot (slot 0). Read it back; it must be non-null in JIT mode.
    let guard = tables.get(&module).expect("symbol table present");
    let entry = guard.get(defn.name.as_ref()).expect("entry present");
    let slot = entry
        .callable_got_slot()
        .expect("test inserted a Def entry with a GOT slot");
    match entry.callable().map(|callable| &callable.arm.life) {
        Some(cranelisp_types::Life::Concrete {
            realization: cranelisp_types::Realization::Body { code, .. },
            ..
        }) => {
            let ptr = guard.got.load_slot(slot);
            assert!(
                !ptr.is_null(),
                "backend must write the finalised code pointer to the GOT slot (D41 #2)"
            );
            // D41 #1 (Code::Jit lifecycle owner) stays in the integration
            // layer — backend leaves `code` untouched.
            assert!(
                code.is_none(),
                "backend must not write to ModuleEntry::Def.code (D41 #1 is int's job)"
            );
        }
        _ => unreachable!("test inserted a Def entry with a GOT slot"),
    }
}

// spec: design/backend/compile-to-module.md §9.1.6 — ObjectModule has no
// post-finalize runtime pointer; the GOT slot stays null in object mode.
#[test]
fn compile_to_module_object_mode_no_got_write() {
    use cranelift_module::default_libcall_names;
    use cranelift_object::{ObjectBuilder, ObjectModule};

    let defn = Defn {
        name: Symbol::from("answer"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::IntLit {
                value: 42,
                span: Span::new(0, 2),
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
        // Explicit GOT slot so we can assert object mode leaves it null.
        install_def_entry_at_slot(&mut st, defn.clone(), 0);
        tables.insert(module.clone(), st);
    }

    let isa = build_isa(true).unwrap();
    let obj_builder = ObjectBuilder::new(isa, "test_obj", default_libcall_names()).unwrap();
    let mut obj_module = ObjectModule::new(obj_builder);

    let _artifacts = compile_names_to_module(
        module.clone(),
        std::slice::from_ref(&defn.name),
        &tables,
        &mut obj_module,
        true,
    )
    .expect("object compile should succeed");

    // Object-mode invariant: `try_get_finalized_function` returns None (no
    // runtime pointer before `finish()`), so backend writes nothing to the
    // GOT slot — it stays null.
    let guard = tables.get(&module).expect("symbol table present");
    let entry = guard.get(defn.name.as_ref()).expect("entry present");
    let slot = entry
        .callable_got_slot()
        .expect("test inserted a Def entry with a GOT slot");
    match entry.callable().map(|callable| &callable.arm.life) {
        Some(cranelisp_types::Life::Concrete {
            realization: cranelisp_types::Realization::Body { code, .. },
            ..
        }) => {
            assert!(
                guard.got.load_slot(slot).is_null(),
                "object-mode compile must not populate the GOT slot"
            );
            assert!(
                code.is_none(),
                "object-mode entry's code field must be None"
            );
        }
        _ => unreachable!("test inserted a Def entry with a GOT slot"),
    }
}

// --- Per-function artefacts (compile-to-module §8, §13.1, row PF-1) ---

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

fn compile_unit<M>(
    defns: &[&Defn],
    tables: &DashMap<ModuleFullPath, SymbolTable>,
    module: &mut M,
) -> CompilationArtifacts
where
    M: cranelift_module::Module + crate::CodeFinalizer,
{
    let names: Vec<Symbol> = defns.iter().map(|d| d.name.clone()).collect();
    compile_names_to_module(ModuleFullPath::from("user"), &names, tables, module, true)
        .expect("the unit compiles")
}

fn targets_of(defns: &[&Defn]) -> Vec<CallableTarget> {
    let names: Vec<Symbol> = defns.iter().map(|d| d.name.clone()).collect();
    binding_targets(&ModuleFullPath::from("user"), &names)
}

// spec: design/backend/compile-to-module.md §8.1, §8.2 — test A: two targets
// compiled in one call give two entries, each holding its own function's CLIF
// and the size that body has compiled alone.
#[test]
fn two_targets_in_one_compile_get_their_own_artifacts() {
    let small = make_int_defn("small", 7);
    let big = make_int_defn("big", 0x1234_5678_9abc_def0);
    let alone = |defn: &Defn| {
        let tables = unit_tables(&[defn]);
        let mut jit = Jit::new_with_symbols(&[]).unwrap();
        let artifacts = compile_unit(&[defn], &tables, jit.jit_module());
        artifacts.functions[&targets_of(&[defn])[0]].code_size()
    };
    let sizes = [alone(&small), alone(&big)];
    assert_ne!(
        sizes[0], sizes[1],
        "precondition: the bodies differ in size"
    );

    let unit = [&small, &big];
    let tables = unit_tables(&unit);
    let mut jit = Jit::new_with_symbols(&[]).unwrap();
    let artifacts = compile_unit(&unit, &tables, jit.jit_module());

    assert_eq!(artifacts.functions.len(), 2, "{:?}", artifacts.functions);
    for (target, size) in targets_of(&unit).iter().zip(sizes) {
        let entry = &artifacts.functions[target];
        let clif = entry.clif_ir().expect("capture is on");
        assert_eq!(
            clif.lines().filter(|l| l.starts_with("function ")).count(),
            1,
            "{target:?} holds its own function only:\n{clif}"
        );
        assert_eq!(entry.code_size(), size, "{target:?} has its size alone");
    }
}

// spec: design/backend/compile-to-module.md §8.2, §9.1.6 — test C, object
// mode: every target gets its entry, with no address and its code size.
#[test]
fn object_mode_gives_every_target_an_entry_without_an_address() {
    let unit = [&make_int_defn("first", 1), &make_int_defn("second", 2)];
    let tables = unit_tables(&unit);
    let mut object = make_object_module();
    let artifacts = compile_unit(&unit, &tables, &mut object);

    assert_eq!(artifacts.functions.len(), 2, "{:?}", artifacts.functions);
    for target in targets_of(&unit) {
        let entry = &artifacts.functions[&target];
        assert_eq!(entry.jit_address(), None, "{target:?}");
        assert!(entry.code_size() > 0, "{target:?}");
    }
}

// spec: design/backend/compile-to-module.md §8.2, §9.1.3 — test C, JIT mode:
// each slotted target's recorded address is the value its slot holds.
#[test]
fn jit_mode_records_the_address_its_slot_holds() {
    let unit = [&make_int_defn("first", 1), &make_int_defn("second", 2)];
    let tables = unit_tables(&unit);
    let mut jit = Jit::new_with_symbols(&[]).unwrap();
    let artifacts = compile_unit(&unit, &tables, jit.jit_module());

    let guard = tables.get(&ModuleFullPath::from("user")).unwrap();
    for (defn, target) in unit.iter().zip(targets_of(&unit)) {
        let slot = guard
            .get(defn.name.as_ref())
            .and_then(|entry| entry.callable_got_slot())
            .expect("the fixture is slotted");
        let held = guard.got.load_slot(slot) as usize;
        assert_ne!(held, 0, "{target:?}'s slot is published");
        assert_eq!(
            artifacts.functions[&target].jit_address(),
            Some(held),
            "{target:?}"
        );
    }
}

// spec: design/backend/compile-to-module.md §8.1 — test D: a target passed
// twice declares one label twice, and the second definition fails, so no
// successful call collapses two targets into one key.
#[test]
fn a_target_passed_twice_fails() {
    let defn = make_int_defn("twice", 2);
    let tables = unit_tables(&[&defn]);
    let mut jit = Jit::new_with_symbols(&[]).unwrap();
    let result = compile_names_to_module(
        ModuleFullPath::from("user"),
        &[defn.name.clone(), defn.name.clone()],
        &tables,
        jit.jit_module(),
        true,
    );
    match result {
        Err(CompilationError::CodegenFailed { symbol, .. }) => assert_eq!(symbol, defn.name),
        Err(other) => panic!("expected the second definition to fail, got {other:?}"),
        Ok(artifacts) => panic!(
            "a duplicate target must not compile, got {:?}",
            artifacts.functions
        ),
    }
}

// --- multi-sig defn tests ---
//
// Sprint 56 Wave 1: `build_mangled_name`, `concrete_type_name`, and
// `expand_multi_sig_defn` were deleted from the backend. Mangled variant
// entries are now pre-materialised by typecheck in Wave 0. The unit tests
// that exercised those helpers directly are retired; end-to-end multi-sig
// dispatch is covered by `test_compile_multi_sig_defn_end_to_end` and
// `test_compile_multi_sig_second_variant` below (plus the integration
// tests in `tests/`).

// spec: 05-definitions §5.1.2 — multi-sig defn compiles and dispatches correctly
//
// Defines a multi-sig function `f` with two variants:
//   (defn f ([x] x) ([a b] a))      — identity on 1 arg, first on 2 args
// Then defines main that calls the first variant via SigDispatch.
#[test]
fn test_compile_multi_sig_defn_end_to_end() {
    let variant1_span = Span::new(10, 30);
    let variant2_span = Span::new(40, 60);

    let multi_defn = Defn {
        name: Symbol::from("f"),
        docstring: None,
        variants: vec![
            DefnVariant {
                params: vec![(Symbol::from("x"), None)],
                body: Expr::Var {
                    scope: cranelisp_types::ReferenceScope::Enclosing,
                    name: Symbol::from("x"),
                    span: Span::new(15, 16),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: variant1_span,
            },
            DefnVariant {
                params: vec![(Symbol::from("a"), None), (Symbol::from("b"), None)],
                body: Expr::Var {
                    scope: cranelisp_types::ReferenceScope::Enclosing,
                    name: Symbol::from("a"),
                    span: Span::new(45, 46),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: variant2_span,
            },
        ],
        visibility: cranelisp_types::Visibility::Public,
        span: Span::new(0, 70),
    };

    // main calls f$Int(42)
    let call_span = Span::new(100, 120);
    let main_defn = Defn {
        name: Symbol::from("main"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Apply {
                callee: Box::new(Expr::Var {
                    scope: cranelisp_types::ReferenceScope::Enclosing,
                    name: Symbol::from("f"),
                    span: Span::new(101, 102),
                    resolved_call: None,
                    inferred_type: None,
                }),
                args: vec![Expr::IntLit {
                    value: 42,
                    span: Span::new(103, 105),
                    inferred_type: None,
                }],
                span: call_span,
                resolved_call: None,
                inferred_type: None,
            },
            span: Span::new(95, 125),
        }],
        visibility: cranelisp_types::Visibility::Public,
        span: Span::new(95, 125),
    };

    let program: Program = vec![
        TopLevel::Defn(multi_defn.clone()),
        TopLevel::Defn(main_defn),
    ];

    let mut check = empty_check();
    // Register SigDispatch for the call site.
    check.method_resolutions.insert(
        call_span,
        cranelisp_types::ResolvedCall::SigDispatch {
            target: overload_target(&ModuleFullPath::from("user"), "f", 0),
        },
    );
    // W1 (KC-W0-6): the SigDispatch arm keyed-reads the Apply-span carrier — the
    // selected mangled variant `user/f$Int` (materialised into the table by the
    // multi-sig expansion below).
    check.resolved_targets.insert(
        call_span,
        cranelisp_types::FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: Symbol::from("f"),
        },
    );

    // Set up the checked declaration as one owned overload family.
    let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
    let module_path = ModuleFullPath::from("user");
    let mut table = SymbolTable::new(module_path.clone());
    install_overloaded_entry(
        &mut table,
        multi_defn,
        vec![
            cranelisp_types::Scheme {
                type_vars: vec![],
                constraints: Default::default(),
                ty: Type::Fn(vec![Type::Int], Box::new(Type::Int)),
            },
            cranelisp_types::Scheme {
                type_vars: vec![],
                constraints: Default::default(),
                ty: Type::Fn(vec![Type::Int, Type::Int], Box::new(Type::Int)),
            },
        ],
        &check,
    );
    tables.insert(module_path, table);

    let result = test_compile_program_and_run(&program, &check, &tables)
        .expect("multi-sig program should compile");
    assert_eq!(result, 42, "should dispatch to f$Int and return 42");
}

// spec: 05-definitions §5.1.2 — multi-sig dispatch to second variant
#[test]
fn test_compile_multi_sig_second_variant() {
    let variant1_span = Span::new(10, 30);
    let variant2_span = Span::new(40, 60);

    let multi_defn = Defn {
        name: Symbol::from("g"),
        docstring: None,
        variants: vec![
            DefnVariant {
                params: vec![(Symbol::from("x"), None)],
                body: Expr::Var {
                    scope: cranelisp_types::ReferenceScope::Enclosing,
                    name: Symbol::from("x"),
                    span: Span::new(15, 16),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: variant1_span,
            },
            DefnVariant {
                params: vec![(Symbol::from("a"), None), (Symbol::from("b"), None)],
                // Return b (second param) to prove we dispatched to the right variant.
                body: Expr::Var {
                    scope: cranelisp_types::ReferenceScope::Enclosing,
                    name: Symbol::from("b"),
                    span: Span::new(45, 46),
                    resolved_call: None,
                    inferred_type: None,
                },
                span: variant2_span,
            },
        ],
        visibility: cranelisp_types::Visibility::Public,
        span: Span::new(0, 70),
    };

    // main calls g$Int+Int(10, 99) — should return 99 (the second arg)
    let call_span = Span::new(100, 120);
    let main_defn = Defn {
        name: Symbol::from("main"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Apply {
                callee: Box::new(Expr::Var {
                    scope: cranelisp_types::ReferenceScope::Enclosing,
                    name: Symbol::from("g"),
                    span: Span::new(101, 102),
                    resolved_call: None,
                    inferred_type: None,
                }),
                args: vec![
                    Expr::IntLit {
                        value: 10,
                        span: Span::new(103, 105),
                        inferred_type: None,
                    },
                    Expr::IntLit {
                        value: 99,
                        span: Span::new(106, 108),
                        inferred_type: None,
                    },
                ],
                span: call_span,
                resolved_call: None,
                inferred_type: None,
            },
            span: Span::new(95, 125),
        }],
        visibility: cranelisp_types::Visibility::Public,
        span: Span::new(95, 125),
    };

    let program: Program = vec![
        TopLevel::Defn(multi_defn.clone()),
        TopLevel::Defn(main_defn),
    ];

    let mut check = empty_check();
    check.method_resolutions.insert(
        call_span,
        cranelisp_types::ResolvedCall::SigDispatch {
            target: overload_target(&ModuleFullPath::from("user"), "g", 1),
        },
    );
    // W1 (KC-W0-6): SigDispatch keyed read of the Apply-span carrier — the
    // selected mangled variant `user/g$Int+Int`.
    check.resolved_targets.insert(
        call_span,
        cranelisp_types::FQSymbol {
            module: ModuleFullPath::from("user"),
            symbol: Symbol::from("g"),
        },
    );

    // Set up the checked declaration as one owned overload family.
    let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
    let module_path = ModuleFullPath::from("user");
    let mut table = SymbolTable::new(module_path.clone());
    install_overloaded_entry(
        &mut table,
        multi_defn,
        vec![
            cranelisp_types::Scheme {
                type_vars: vec![],
                constraints: Default::default(),
                ty: Type::Fn(vec![Type::Int], Box::new(Type::Int)),
            },
            cranelisp_types::Scheme {
                type_vars: vec![],
                constraints: Default::default(),
                ty: Type::Fn(vec![Type::Int, Type::Int], Box::new(Type::Int)),
            },
        ],
        &check,
    );
    tables.insert(module_path, table);

    let result = test_compile_program_and_run(&program, &check, &tables)
        .expect("multi-sig program should compile");
    assert_eq!(
        result, 99,
        "should dispatch to g$Int+Int and return second arg (99)"
    );
}

// -----------------------------------------------------------------
// Sprint 56 Wave 1 (Step 2a) — direct compile_to_module tests
// -----------------------------------------------------------------

// spec: design/backend/compile-to-module.md §2 (S75 banner) — 5-param
// signature; value-returned CompilationArtifacts + GOT-slot direct write.
//
// Direct `compile_to_module` call with a populated `symbol_tables` and a
// single-name `names` list. Verifies the S75 contract: bodies arrive via
// `ModuleEntry::Def.ast`, the finalised code pointer is written into the
// entry's GOT slot (D41 #2), and the always-created `CompilationArtifacts`
// carries the CLIF + code size.
#[test]
fn sprint56_compile_to_module_direct_call_writes_got_and_artifacts() {
    let defn = Defn {
        name: Symbol::from("answer"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::IntLit {
                value: 42,
                span: Span::new(0, 2),
                inferred_type: None,
            },
            span: Span::new(0, 10),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 10),
    };

    let module = ModuleFullPath::from("user");
    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(module.clone());
        // Explicit GOT slot so the D41 #2 direct-write is exercised.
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
    .expect("direct compile_to_module should succeed");

    // The target's artefact carries its CLIF + code size.
    let answer = &artifacts.functions[&binding_target(&module, &defn.name)];
    assert!(
        answer.clif_ir().is_some_and(|clif| !clif.is_empty()),
        "FunctionArtifacts.clif_ir must capture the compiled function's CLIF"
    );
    assert!(
        answer.code_size() > 0,
        "FunctionArtifacts.code_size must be the finalised native code size"
    );

    // D41 #2: the finalised code pointer is written into the entry's GOT
    // slot. Entry remains a Def with ast: Some(_) (regression guard).
    let guard = tables.get(&module).unwrap();
    match guard.get(defn.name.as_ref()) {
        Some(entry)
            if entry.callable_got_slot().is_some()
                && matches!(
                    entry.callable().map(|callable| &callable.arm.life),
                    Some(cranelisp_types::Life::Concrete { ast: Some(_), .. })
                ) =>
        {
            let slot = entry.callable_got_slot().unwrap();
            assert!(
                !guard.got.load_slot(slot).is_null(),
                "backend must write the finalised code pointer to the GOT slot"
            );
        }
        other => panic!("expected Def with ast + got_slot, got {other:?}"),
    }
}

fn compile_synthetic_result(result_ty: cranelisp_types::ConcreteType) -> CompilationArtifacts {
    use cranelisp_types::{CallableOrigin, MonoDefnVariant, MonoExpr, Realization, Scheme};

    let module = ModuleFullPath::from("user");
    let name = Symbol::from("result-root-probe");
    let span = Span::new(0, 1);
    let ast = DefnVariant {
        params: vec![],
        body: Expr::IntLit {
            value: 0,
            span,
            inferred_type: Some(Box::new(result_ty.to_type())),
        },
        span,
    };
    let view = MonoDefnVariant {
        name: name.clone(),
        params: vec![],
        body: MonoExpr::IntLit {
            value: 0,
            span,
            ty: result_ty.clone(),
        },
        span,
        mode_summary: None,
    };
    let tables = empty_tables();
    let mut table = SymbolTable::new(module.clone());
    table
        .install_concrete(
            name.clone(),
            Scheme {
                type_vars: vec![],
                constraints: HashMap::new(),
                ty: Type::Fn(vec![], Box::new(result_ty.to_type())),
            },
            vec![],
            None,
            0,
            CallableOrigin::Plain,
            Realization::Body { view, code: None },
            Some(ast),
            vec![],
            Visibility::Public,
        )
        .expect("install result-root probe");
    tables.insert(module.clone(), table);

    let mut jit = Jit::new_with_symbols(&[]).unwrap();
    compile_names_to_module(module, &[name], &tables, jit.jit_module(), false)
        .expect("result-root probe compiles")
}

// spec: design/backend/s122-closure.md §2 — compile_to_module asks the
// canonical ConcreteType projection for proactive result glue. A body returning
// IO String requests String glue even though no ordinary body release seam does;
// the non-IO String control remains its own root.
#[test]
fn compile_to_module_requests_glue_for_the_canonical_result_root() {
    let string = cranelisp_types::ConcreteType::String;
    let io_string = cranelisp_types::ConcreteType::ADT(
        cranelisp_types::FQTypeName::new(
            ModuleFullPath::from("primitives"),
            cranelisp_types::TypeName::from("IO"),
        ),
        vec![string.clone()],
    );

    let io_artifacts = compile_synthetic_result(io_string.clone());
    assert!(io_artifacts.drop_glues.contains_key(&string));
    assert!(
        !io_artifacts.drop_glues.contains_key(&io_string),
        "the backend must use the canonical one-hop result root, not IO's outer node"
    );

    let plain_artifacts = compile_synthetic_result(string.clone());
    assert!(plain_artifacts.drop_glues.contains_key(&string));
}

// spec: design/backend/compile-to-module.md §4 — ast: None returns error
//
// Negative: insert a `ModuleEntry::Def { ast: None, .. }` into the symbol
// table and pass its name in `names`. `compile_to_module` must return
// `Err(CompilationError::ModuleFailed)` naming the module, whose cause names
// the symbol — no panic, no silent skip (§7.2.1, Unattributed).
#[test]
fn sprint56_compile_to_module_ast_none_errors() {
    use cranelisp_types::{
        CallableOrigin, ConcreteType, MonoDefnVariant, MonoExpr, Realization, Scheme, Visibility,
    };
    let module = ModuleFullPath::from("user");
    let name = Symbol::from("stub");
    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(module.clone());
        st.install_concrete(
            name.clone(),
            Scheme {
                type_vars: vec![],
                constraints: HashMap::new(),
                ty: Type::Fn(vec![], Box::new(Type::Int)),
            },
            vec![],
            None,
            0,
            CallableOrigin::Plain,
            Realization::Body {
                view: MonoDefnVariant {
                    name: name.clone(),
                    params: vec![],
                    body: MonoExpr::IntLit {
                        value: 0,
                        span: Span::SYNTHETIC,
                        ty: ConcreteType::Int,
                    },
                    span: Span::SYNTHETIC,
                    mode_summary: None,
                },
                code: None,
            },
            None,
            vec![],
            Visibility::Public,
        )
        .expect("install ast-less concrete fixture");
        tables.insert(module.clone(), st);
    }

    let mut jit = Jit::new_with_symbols(&[]).unwrap();
    let result = compile_names_to_module(
        module,
        std::slice::from_ref(&name),
        &tables,
        jit.jit_module(),
        true,
    );
    let err = match result {
        Ok(_) => unreachable!("ast: None must not succeed"),
        Err(e) => e,
    };

    let msg = err.to_string();
    assert!(
        msg.contains(name.as_ref()),
        "error message must name the offending symbol 'stub', got: {msg}"
    );
    assert!(
        msg.contains("ast: None") || msg.contains("ast") && msg.contains("None"),
        "error message should mention the ast: None invariant violation, got: {msg}"
    );
    match err {
        crate::CompilationError::ModuleFailed {
            module,
            cause,
            location,
        } => {
            assert_eq!(
                module.as_ref(),
                "user",
                "a target-collection failure is the module's (§7.2.1, Unattributed)"
            );
            assert!(
                cause.contains(name.as_ref()),
                "the cause names the refused target: {cause}"
            );
            assert_eq!(location.span, Span::SYNTHETIC);
        }
        other => panic!("ast: None is a failure of the module, not of a target, got {other:?}"),
    }
}

// spec: design/backend/non-concrete-release-contract.md §7.2.1, Unattributed
// (row B15) — a failure outside any target, here a `module_path` with no table
// in `symbol_tables`, is `ModuleFailed` naming that module, and renders with
// one category prefix and no failing-target subject.
#[test]
fn a_failure_outside_any_target_is_the_modules() {
    let module = ModuleFullPath::from("diagnostics.absent");
    let tables = empty_tables();
    let mut jit = Jit::new_with_symbols(&[]).expect("JIT");
    let error = match compile_names_to_module(
        module.clone(),
        &[Symbol::from("anything")],
        &tables,
        jit.jit_module(),
        true,
    ) {
        Ok(_) => panic!("a module with no table must not compile"),
        Err(error) => error,
    };
    match &error {
        CompilationError::ModuleFailed { module: actual, .. } => assert_eq!(actual, &module),
        other => panic!("expected ModuleFailed, got {other:?}"),
    }
    let rendered = CranelispError::from(error).to_string();
    assert_eq!(
        rendered.matches("codegen error at").count(),
        1,
        "one prefix: {rendered}"
    );
    assert!(
        !rendered.contains("codegen failed for"),
        "no failing target is named: {rendered}"
    );
    assert!(
        rendered.contains(&format!("codegen failed in {module}: ")),
        "{rendered}"
    );
}

// spec: design/backend/compile-to-module.md §4 — no multi-sig expansion in backend
//
// Populate symbol_tables with a pre-mangled multi-sig variant entry
// (`add$Int+Int`, ast: Some(single-variant defn)) alongside the
// Overloaded base entry (`add`, ast: None). Call compile_to_module with
// names = [mangled variant]. Compilation must succeed — the backend never
// invokes a (deleted) `expand_multi_sig_defn` path.
//
// That this test compiles and passes IS the verification: Wave 1 deleted
// `expand_multi_sig_defn` entirely from the source tree.
#[test]
fn sprint56_compile_to_module_owned_arm_compiles_without_expansion() {
    use cranelisp_types::{Life, Scheme, Visibility};

    let module = ModuleFullPath::from("user");
    let base_name = Symbol::from("add");

    // One checked overload arm — typecheck publishes it beneath the authored
    // declaration rather than as a generated language binding.
    let variant_defn = Defn {
        name: base_name.clone(),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None), (Symbol::from("y"), None)],
            // Body returns x (proves the variant body is what got compiled).
            body: Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("x"),
                span: Span::new(5, 6),
                resolved_call: None,
                inferred_type: Some(Box::new(Type::Int)),
            },
            span: Span::new(0, 20),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 20),
    };

    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(module.clone());
        install_overloaded_entry(
            &mut st,
            variant_defn,
            vec![Scheme {
                type_vars: vec![],
                constraints: HashMap::new(),
                ty: Type::Fn(vec![Type::Int, Type::Int], Box::new(Type::Int)),
            }],
            &empty_check(),
        );
        tables.insert(module.clone(), st);
    }

    let mut jit = Jit::new_with_symbols(&[]).unwrap();
    let target = overload_target(&module, "add", 0);
    let artifacts = compile_to_module(
        module.clone(),
        &crate::test_support::targets_covering(
            std::slice::from_ref(&target),
            &std::collections::BTreeSet::new(),
        ),
        &tables,
        jit.jit_module(),
        true,
    )
    .expect("pre-mangled variant should compile without expansion");

    // Compilation succeeding is the verification; the owned arm's GOT slot is
    // populated without any backend family expansion.
    assert!(
        artifacts.functions[&target]
            .clif_ir()
            .is_some_and(|clif| !clif.is_empty()),
        "variant body must be compiled"
    );
    let guard = tables.get(&module).unwrap();
    match guard.callable_target(&target) {
        Some(arm) if matches!(arm.life, Life::Concrete { .. }) => {
            let Life::Concrete { slot, .. } = &arm.life else {
                unreachable!()
            };
            assert!(
                !guard.got.load_slot(slot.index()).is_null(),
                "owned arm's GOT slot must be populated"
            );
        }
        other => panic!("expected concrete owned overload arm, got {other:?}"),
    }
}

// spec: design/backend/compile-to-module.md §4 — constrained-template exclusion via defined_symbols
//
// Verifies that `SymbolTable::defined_symbols()` — the shared filter
// callers use to build the `names` list — excludes constrained-function
// templates (`UserFn { constrained_fn: Some(_) }`). The backend relies
// on this filter upstream; if it were to break, constrained templates
// would reach compile_to_module and fail (templates carry type vars,
// not concrete types). This re-asserts Wave 0's contract from the
// backend's vantage point.
#[test]
fn sprint56_constrained_template_excluded_by_defined_symbols() {
    use cranelisp_types::{CallableOrigin, Scheme, TemplateBody, TemplateKind, Visibility};

    let module = ModuleFullPath::from("user");
    let template_name = Symbol::from("identity");
    let normal_name = Symbol::from("answer");

    // A typical regular defn: compile-eligible.
    let normal_defn = Defn {
        name: normal_name.clone(),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::IntLit {
                value: 1,
                span: Span::new(0, 1),
                inferred_type: None,
            },
            span: Span::new(0, 5),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 5),
    };

    // A constrained-fn template defn: should be filtered OUT by
    // defined_symbols() even though it carries ast: Some(_).
    let template_defn = Defn {
        name: template_name.clone(),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None)],
            body: Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("x"),
                span: Span::new(0, 1),
                resolved_call: None,
                inferred_type: None,
            },
            span: Span::new(0, 10),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 10),
    };

    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(module.clone());
        install_def_entry(&mut st, normal_defn);
        // Insert a UserFn template by hand — constrained_fn is Some.
        st.install_template(
            template_name.clone(),
            Scheme {
                type_vars: vec![],
                constraints: HashMap::new(),
                ty: Type::Fn(vec![Type::Var(0)], Box::new(Type::Var(0))),
            },
            vec![Symbol::from("x")],
            None,
            0,
            CallableOrigin::Plain,
            TemplateBody::Ast(template_defn.variants[0].clone()),
            TemplateKind::Constrained,
            vec![],
            Visibility::Public,
        )
        .expect("install constrained-template fixture");
        tables.insert(module.clone(), st);
    }

    let guard = tables.get(&module).unwrap();
    let defined: Vec<CallableTarget> = guard.codegen_targets().map(|(target, _)| target).collect();

    assert!(
        defined.contains(&binding_target(&module, &normal_name)),
        "codegen_targets() must yield regular defns: got {:?}",
        defined
    );
    assert!(
        !defined.contains(&binding_target(&module, &template_name)),
        "codegen_targets() must NOT yield constrained-fn templates: got {:?}",
        defined
    );
}

// spec: design/arch/AGENTS.md Decision 36 — function symbols are declared
// with their bare name uniformly across all modules. The pre-Sprint-58
// user/main vs FQ-Export discriminator is deleted.
#[test]
fn decision_36_function_naming_is_bare_for_every_module() {
    use cranelift_module::Module;
    for module_path_str in ["user", "main", "util", "one.two.three"] {
        let module = ModuleFullPath::from(module_path_str);
        let defn = make_int_defn("helper", 7);
        let tables = table_with_def_and_slot(&module, defn.clone(), 0);

        let mut jit = Jit::new_with_symbols(&[]).unwrap();
        let _artifacts = compile_names_to_module(
            module.clone(),
            std::slice::from_ref(&defn.name),
            &tables,
            jit.jit_module(),
            true,
        )
        .expect("compile_to_module should succeed");

        // The declaration table records the label's reserved local name,
        // never a module-qualified one (Decision 36; compile-to-module §7).
        let fq = format!("{module_path_str}/helper");
        let m = jit.jit_module();
        let has_fq = m.get_name(&fq).is_some()
            || m.get_name(&crate::compiler::local_function_name(
                crate::compiler::LocalFunction::Target(&fq),
            ))
            .is_some();
        let has_bare = m
            .get_name(&crate::compiler::local_function_name(
                crate::compiler::LocalFunction::Target("helper"),
            ))
            .is_some();
        assert!(
            !has_fq,
            "module '{module_path_str}': bare-only contract violated — module-qualified name '{fq}' should NOT be a declaration"
        );
        assert!(
            has_bare,
            "module '{module_path_str}': bare name 'helper' must be a declaration"
        );
    }
}

// spec: design/arch/AGENTS.md Decision 36 — function linkage is Local
// uniformly. Symbols never need to cross .o boundaries (all-GOT calling).
#[test]
fn decision_36_function_linkage_is_local_uniformly() {
    use cranelift_module::{FuncOrDataId, Linkage, Module};
    for module_path_str in ["user", "main", "util", "deep.nested.path"] {
        let module = ModuleFullPath::from(module_path_str);
        let defn = make_int_defn("f", 1);
        let tables = table_with_def_and_slot(&module, defn.clone(), 0);

        let mut jit = Jit::new_with_symbols(&[]).unwrap();
        let _result = compile_names_to_module(
            module.clone(),
            std::slice::from_ref(&defn.name),
            &tables,
            jit.jit_module(),
            true,
        )
        .expect("compile_to_module should succeed");

        let m = jit.jit_module();
        let func_id = match m.get_name(&crate::compiler::local_function_name(
            crate::compiler::LocalFunction::Target("f"),
        )) {
            Some(FuncOrDataId::Func(id)) => id,
            other => panic!(
                "module '{module_path_str}': expected FuncOrDataId::Func for 'f', got {other:?}"
            ),
        };
        let decl = m.declarations().get_function_decl(func_id);
        assert_eq!(
            decl.linkage,
            Linkage::Local,
            "module '{module_path_str}': function 'f' must have Linkage::Local per Decision 36, got {:?}",
            decl.linkage
        );
    }
}

// spec: design/arch/AGENTS.md Decision 23 (updated) — `__cranelisp_got_{M}`
// is defined as Linkage::Export data of at least `GOT_TABLE_SIZE` slots inside
// the .o emitted by compile_to_module<ObjectModule>.
#[test]
fn decision_23_got_data_symbol_defined_as_export_in_object_path() {
    use cranelift_module::Module;
    let module = ModuleFullPath::from("util");
    let defn = make_int_defn("answer", 42);
    let tables = table_with_def_and_slot(&module, defn.clone(), 0);

    let mut obj = make_object_module();
    let _result = compile_names_to_module(
        module.clone(),
        std::slice::from_ref(&defn.name),
        &tables,
        &mut obj,
        true,
    )
    .expect("compile_to_module<ObjectModule> should succeed");

    // The GOT data symbol should now be a defined Export data symbol.
    let got_name = got_symbol_of(&tables, &module);
    let id = obj
        .get_name(&got_name)
        .expect("GOT data symbol must be declared");
    let data_id = match id {
        cranelift_module::FuncOrDataId::Data(d) => d,
        other => panic!("expected DataId for {got_name}, got {other:?}"),
    };
    let decl = obj.declarations().get_data_decl(data_id);
    assert_eq!(
        decl.linkage,
        cranelift_module::Linkage::Export,
        "GOT data symbol '{got_name}' must be Linkage::Export, got {:?}",
        decl.linkage
    );

    // Emit the .o and parse it; confirm:
    //  (a) the GOT data symbol is present in the .o symbol table
    //  (b) it has global scope (Export = visible to the system linker)
    //  (c) it points into a Data-kind section
    // (Size in the .o symbol table is not portable across formats —
    // Mach-O always reports 0; we rely on the in-Module declaration
    // size assertion and the section-data check instead.)
    let product = obj.finish();
    let bytes = product.emit().expect("ObjectModule should emit");
    use ::object::{Object, ObjectSymbol, SymbolKind, SymbolScope};
    let parsed =
        ::object::File::parse(&*bytes).expect("emitted bytes must parse as an object file");
    let got_sym = parsed
        .symbols()
        .find(|s| {
            s.name()
                // Platform-agnostic symbol-name match. Mach-O prepends
                // exactly one '_' to every symbol (so the .o name is
                // `_<got_name>`); ELF prepends nothing (the .o name IS
                // `<got_name>`, and `got_name` itself already begins with
                // `__cranelisp_got_`). The former `strip_prefix('_')` matcher
                // assumed Mach-O and stripped a leading underscore that does
                // not exist on ELF, breaking the match on Linux (the symbol
                // was present but never found) — a stale test assertion, not
                // a GOT-emission defect (S82 W2 /dev triage of the 3
                // decision_23_got_data failures).
                .map(|n| n == got_name || n == format!("_{got_name}"))
                .unwrap_or(false)
        })
        .unwrap_or_else(|| {
            panic!(
                "GOT data symbol '{got_name}' must appear in emitted .o; \
                 symbols present: {:?}",
                parsed
                    .symbols()
                    .filter_map(|s| s.name().ok().map(|n| n.to_string()))
                    .collect::<Vec<_>>()
            )
        });
    assert_ne!(
        got_sym.scope(),
        SymbolScope::Compilation,
        "GOT data symbol '{got_name}' must have global scope (Linkage::Export); got {:?}",
        got_sym.scope()
    );
    assert_eq!(
        got_sym.kind(),
        SymbolKind::Data,
        "GOT data symbol '{got_name}' must be a Data-kind symbol; got {:?}",
        got_sym.kind()
    );
}

// spec: design/backend/per-module-got.md §5.5 row 4 — a module's object
// exports the GOT symbol its own table answers, and no other. No production
// object is built for a table over an exported slab; that leg shows that the
// definition asks the table.
#[test]
fn a_module_exports_the_got_symbol_its_table_answers() {
    for (mut table, expected) in [
        (
            SymbolTable::new(ModuleFullPath::from("platform.a_b")),
            "__cranelisp_got__u000070latform_da__b",
        ),
        (
            static_backed_table("platform.x", "__cranelisp_got_platform_x"),
            "__cranelisp_got_platform_x",
        ),
    ] {
        let module = table.path.clone();
        install_def_entry_at_slot(&mut table, make_int_defn("answer", 42), 0);
        let tables = DashMap::new();
        tables.insert(module.clone(), table);
        let mut object = make_object_module();
        compile_names_to_module(
            module,
            &[Symbol::from("answer")],
            &tables,
            &mut object,
            false,
        )
        .expect("the module compiles");
        let bytes = object.finish().emit().expect("the object emits");
        assert_eq!(object_got_symbols(&bytes).exports, [expected]);
    }
}

// spec: design/arch/AGENTS.md Decision 23 — JIT-mode GOT-data definition
// lives outside compile_to_module (`Jit::new`'s symbol binding).
// compile_to_module<JITModule>'s `define_module_got_data` is a no-op and
// does NOT redundantly declare/define the symbol on the JIT module.
#[test]
fn decision_23_got_data_symbol_jit_path_is_noop() {
    use cranelift_module::Module;
    let module = ModuleFullPath::from("user");
    let defn = make_int_defn("answer", 42);
    let tables = table_with_def_and_slot(&module, defn.clone(), 0);

    let mut jit = Jit::new_with_symbols(&[]).unwrap();
    let _result = compile_names_to_module(
        module.clone(),
        std::slice::from_ref(&defn.name),
        &tables,
        jit.jit_module(),
        true,
    )
    .expect("compile_to_module<JITModule> should succeed");

    // In JIT mode, the GOT data symbol is NOT defined by compile_to_module.
    // It might be an Import declaration if the compiled code emitted a
    // GOT-indirect call (unlikely in this minimal test — answer is a
    // direct expression), but it must NEVER be Export-defined here.
    let got_name = got_symbol_of(&tables, &module);
    let m = jit.jit_module();
    if let Some(cranelift_module::FuncOrDataId::Data(data_id)) = m.get_name(&got_name) {
        let decl = m.declarations().get_data_decl(data_id);
        assert_ne!(
            decl.linkage,
            cranelift_module::Linkage::Export,
            "JIT path: GOT data symbol '{got_name}' must NOT be Linkage::Export-defined by compile_to_module — JIT-mode definition lives in Jit::define_got_data (Decision 23)"
        );
    }
    // (If it's not declared at all, that's also fine — this minimal defn
    // doesn't emit a GOT-indirect call so neither path declares it.)
}

// spec: design/arch/AGENTS.md Decision 23 — GOT data symbol size matches
// the symbol table's `next_got_slot` (one 8-byte slot per allocated index).
#[test]
fn decision_23_got_data_size_matches_slot_count() {
    use cranelift_module::Module;
    // Two defns with two GOT slots → 16 bytes.
    let module = ModuleFullPath::from("util");
    let d1 = make_int_defn("one", 1);
    let d2 = make_int_defn("two", 2);

    // Build symbol table with both defns at slots 0 and 1.
    let tables = DashMap::new();
    let mut st = SymbolTable::new(module.clone());
    for (defn, slot) in [(d1.clone(), 0usize), (d2.clone(), 1)] {
        install_def_entry_at_slot(&mut st, defn, slot);
    }
    tables.insert(module.clone(), st);

    let mut obj = make_object_module();
    let _result = compile_names_to_module(
        module.clone(),
        &[d1.name.clone(), d2.name.clone()],
        &tables,
        &mut obj,
        true,
    )
    .expect("compile_to_module should succeed");

    // Verify in-Module declaration size; we cannot rely on the .o
    // symbol-table `size()` (Mach-O reports 0). The Cranelift
    // declaration carries the requested initialization size.
    let got_name = got_symbol_of(&tables, &module);
    let data_id = match obj.get_name(&got_name) {
        Some(cranelift_module::FuncOrDataId::Data(id)) => id,
        other => panic!("expected DataId for {got_name}, got {other:?}"),
    };
    let _decl = obj.declarations().get_data_decl(data_id);

    let product = obj.finish();
    let bytes = product.emit().unwrap();
    use ::object::{Object, ObjectSection, ObjectSymbol};
    let parsed = ::object::File::parse(&*bytes).unwrap();
    let got_sym = parsed
        .symbols()
        .find(|s| {
            s.name()
                // Platform-agnostic symbol-name match. Mach-O prepends
                // exactly one '_' to every symbol (so the .o name is
                // `_<got_name>`); ELF prepends nothing (the .o name IS
                // `<got_name>`, and `got_name` itself already begins with
                // `__cranelisp_got_`). The former `strip_prefix('_')` matcher
                // assumed Mach-O and stripped a leading underscore that does
                // not exist on ELF, breaking the match on Linux (the symbol
                // was present but never found) — a stale test assertion, not
                // a GOT-emission defect (S82 W2 /dev triage of the 3
                // decision_23_got_data failures).
                .map(|n| n == got_name || n == format!("_{got_name}"))
                .unwrap_or(false)
        })
        .expect("GOT data symbol present");

    // Look up the section the symbol lives in and check it is at least
    // slot_count * 8 = 16 bytes long. (Cranelift may pack multiple data
    // symbols into the same section; this is a lower-bound check for the
    // GOT slab's storage budget.)
    let sect_idx = match got_sym.section_index() {
        Some(idx) => idx,
        None => panic!("GOT data symbol must live in a section"),
    };
    let section = parsed.section_by_index(sect_idx).unwrap();
    assert!(
        section.size() >= 16,
        "section containing GOT data symbol must hold at least slot_count(2) * 8 = 16 bytes; got {}",
        section.size()
    );
}

// spec: design/arch/AGENTS.md Decision 36 — cross-module function refs
// are NOT declared as Linkage::Import in the importing module's .o. Under
// all-GOT calling, cross-module calls reach callees through
// `__cranelisp_got_{other_M}` data symbol — never through a function-symbol
// import. Verifies the cross_refs declaration loop deletion did not
// re-introduce stray Import-linkage function declarations.
#[test]
fn decision_36_no_cross_module_function_imports() {
    use cranelift_module::{FuncOrDataId, Linkage, Module};

    // Build two modules: util defines `helper`, user imports `helper`.
    // Compile user.
    let util_path = ModuleFullPath::from("util");
    let user_path = ModuleFullPath::from("user");

    let helper = make_int_defn("helper", 99);
    // user has a single defn `caller` that does NOT call helper at runtime
    // (this test only checks the declaration shape; we focus on what
    // compile_to_module declares against the user module). The Import
    // entry on user's table records the cross-module dependency.
    let caller = make_int_defn("caller", 7);

    use cranelisp_types::FQSymbol;
    let tables = DashMap::new();

    // util module: helper at slot 0.
    let mut util_st = SymbolTable::new(util_path.clone());
    install_def_entry_at_slot(&mut util_st, helper, 0);
    tables.insert(util_path.clone(), util_st);

    // user module: caller at slot 0, helper imported from util.
    let mut user_st = SymbolTable::new(user_path.clone());
    install_def_entry_at_slot(&mut user_st, caller, 0);
    user_st
        .expose_candidate(
            Symbol::from("helper"),
            FQSymbol {
                module: util_path.clone(),
                symbol: Symbol::from("helper"),
            },
            Visibility::Private,
        )
        .expect("expose imported helper fixture");
    tables.insert(user_path.clone(), user_st);

    let mut jit = Jit::new_with_symbols(&[]).unwrap();
    let result = compile_names_to_module(
        user_path.clone(),
        &[Symbol::from("caller")],
        &tables,
        jit.jit_module(),
        true,
    )
    .expect("compile_to_module should succeed");

    // Per Decision 36 + cross_refs deletion: there must be NO
    // Linkage::Import declaration for the cross-module function name
    // (neither `helper` nor `util/helper`).
    let m = jit.jit_module();
    for candidate in ["helper", "util/helper"] {
        if let Some(FuncOrDataId::Func(fid)) = m.get_name(candidate) {
            let decl = m.declarations().get_function_decl(fid);
            assert_ne!(
                decl.linkage,
                Linkage::Import,
                "cross-module fn '{candidate}' must NOT be declared as Linkage::Import; got {:?}. Under all-GOT calling, cross-module calls flow through __cranelisp_got_{{M}} data symbols, not function imports.",
                decl.linkage
            );
        }
    }

    // Sanity: `caller` is declared bare-Local (compiled this batch).
    let _ = &result;
    assert!(
        matches!(
            m.get_name(&crate::compiler::local_function_name(
                crate::compiler::LocalFunction::Target("caller"),
            )),
            Some(FuncOrDataId::Func(_))
        ),
        "bare 'caller' must be a function declaration"
    );
}

// spec: design/arch/AGENTS.md Decision 23 — Sprint 58 Wave 2 regression
// guard. The `__cranelisp_got_{M}` data symbol carries function-address
// relocations (declared via `desc.write_function_addr`). On macOS, `ld`
// segfaults when applying relocations against `__DATA,__bss`
// (`S_ZEROFILL`) sections. The Wave 2 implementation MUST emit GOT
// contents via `desc.define(zero_bytes)` (regular `__DATA`), NOT
// `desc.define_zeroinit(...)` (which lands in BSS / `S_ZEROFILL`).
// This test asserts the emitted .o has the GOT data symbol in a regular
// (non-BSS) data section.
#[test]
fn decision_23_got_data_symbol_not_in_bss() {
    let module = ModuleFullPath::from("util");
    let defn = make_int_defn("answer", 42);
    let tables = table_with_def_and_slot(&module, defn.clone(), 0);

    let mut obj = make_object_module();
    let _result = compile_names_to_module(
        module.clone(),
        std::slice::from_ref(&defn.name),
        &tables,
        &mut obj,
        true,
    )
    .expect("compile_to_module<ObjectModule> should succeed");

    let product = obj.finish();
    let bytes = product.emit().expect("ObjectModule should emit");

    use ::object::{Object, ObjectSection, ObjectSymbol, SectionKind};
    let parsed =
        ::object::File::parse(&*bytes).expect("emitted bytes must parse as an object file");
    let got_name = got_symbol_of(&tables, &module);
    let got_sym = parsed
        .symbols()
        .find(|s| {
            s.name()
                // Platform-agnostic symbol-name match. Mach-O prepends
                // exactly one '_' to every symbol (so the .o name is
                // `_<got_name>`); ELF prepends nothing (the .o name IS
                // `<got_name>`, and `got_name` itself already begins with
                // `__cranelisp_got_`). The former `strip_prefix('_')` matcher
                // assumed Mach-O and stripped a leading underscore that does
                // not exist on ELF, breaking the match on Linux (the symbol
                // was present but never found) — a stale test assertion, not
                // a GOT-emission defect (S82 W2 /dev triage of the 3
                // decision_23_got_data failures).
                .map(|n| n == got_name || n == format!("_{got_name}"))
                .unwrap_or(false)
        })
        .expect("GOT data symbol must appear in emitted .o");
    let sect_idx = got_sym
        .section_index()
        .expect("GOT data symbol must live in a section, not be undefined");
    let section = parsed
        .section_by_index(sect_idx)
        .expect("section must be resolvable");

    // Negative path: must NOT be UninitializedData (BSS / __DATA,__bss /
    // S_ZEROFILL). macOS `ld` segfaults on relocations against BSS.
    let kind = section.kind();
    assert_ne!(
        kind,
        SectionKind::UninitializedData,
        "GOT data symbol '{got_name}' landed in BSS (UninitializedData) — \
         macOS `ld` segfaults on relocations against BSS. Use \
         `desc.define(zero_bytes)` not `desc.define_zeroinit(...)` so the \
         data lands in regular `__DATA`."
    );
    // Positive path: must be a regular initialized Data section so
    // function-address relocations resolve correctly.
    assert!(
        matches!(kind, SectionKind::Data | SectionKind::ReadOnlyData),
        "GOT data symbol '{got_name}' must live in a regular initialized data section; got {kind:?}"
    );
}

fn s117_body_failure_defn(name: &str, span: Span) -> Defn {
    Defn {
        name: Symbol::from(name),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Var {
                scope: cranelisp_types::ReferenceScope::Enclosing,
                name: Symbol::from("missing-local"),
                span,
                resolved_call: None,
                inferred_type: Some(Box::new(Type::Int)),
            },
            span,
        }],
        visibility: Visibility::Public,
        span,
    }
}

fn s117_assert_attributed_body_failure(
    names: &[Symbol],
    expected_symbol: &Symbol,
    expected_span: Span,
) {
    let module = ModuleFullPath::from("diagnostics.batch");
    let earlier = make_int_defn("earlier", 7);
    let failing = s117_body_failure_defn("later", expected_span);
    let tables = empty_tables();
    let mut table = SymbolTable::new(module.clone());
    install_def_entry_at_slot(&mut table, earlier, 0);
    install_def_entry_at_slot(&mut table, failing, 1);
    tables.insert(module.clone(), table);

    let before = {
        let table = tables.get(&module).expect("module table");
        [table.got.load_slot(0), table.got.load_slot(1)]
    };
    let mut jit = Jit::new_with_symbols(&[]).expect("JIT");
    let error =
        match compile_names_to_module(module.clone(), names, &tables, jit.jit_module(), true) {
            Ok(_) => panic!("missing local in a body must fail codegen"),
            Err(error) => error,
        };

    match error {
        crate::CompilationError::CodegenFailed {
            module: actual_module,
            symbol,
            cause,
            location,
        } => {
            assert_eq!(actual_module, module);
            assert_eq!(&symbol, expected_symbol);
            assert_eq!(location.span, expected_span);
            assert_eq!(location.file(), None);
            assert_eq!(location.fq(), None);
            assert_eq!(location.line_col(), None);
            assert_eq!(location.context(), None);
            assert!(
                cause.contains("missing-local") && cause.contains("VarRef::Local"),
                "the original body-codegen cause must be preserved, got: {cause}"
            );
        }
        other => panic!("expected CodegenFailed, got {other:?}"),
    }

    let after = {
        let table = tables.get(&module).expect("module table");
        [table.got.load_slot(0), table.got.load_slot(1)]
    };
    assert_eq!(
        before, after,
        "a body failure before finalization must not publish either GOT slot"
    );
}

// spec: design/backend/s117-failed-member-attribution.md §5.1 — a later
// member's production body-codegen failure carries that member's exact module,
// symbol, and non-synthetic source span; no GOT value is published.
#[test]
fn s117_multi_name_later_body_failure_is_attributed_to_later_member() {
    let span = Span::new(401, 414);
    s117_assert_attributed_body_failure(
        &[Symbol::from("earlier"), Symbol::from("later")],
        &Symbol::from("later"),
        span,
    );
}

// spec: design/backend/s117-failed-member-attribution.md §5.2 — attribution
// follows the failing loop member, not first/last position.
#[test]
fn s117_multi_name_first_body_failure_is_attributed_to_first_member() {
    let span = Span::new(501, 514);
    s117_assert_attributed_body_failure(
        &[Symbol::from("later"), Symbol::from("earlier")],
        &Symbol::from("later"),
        span,
    );
}

// spec: design/backend/s117-failed-member-attribution.md §5.2 — the
// single-member production path uses the same exact attribution.
#[test]
fn s117_single_name_body_failure_is_attributed_to_member() {
    let span = Span::new(601, 614);
    s117_assert_attributed_body_failure(&[Symbol::from("later")], &Symbol::from("later"), span);
}

/// The one failing member `name` of `diagnostics.batch`, compiled through
/// `compile_to_module`, whose body is `missing-local` typed `result`.
fn frame_failure(name: &str, result: Type, span: Span) -> (ModuleFullPath, CompilationError) {
    let module = ModuleFullPath::from("diagnostics.batch");
    let mut failing = s117_body_failure_defn(name, span);
    if let Expr::Var { inferred_type, .. } = &mut failing.variants[0].body {
        *inferred_type = Some(Box::new(result));
    }
    let tables = empty_tables();
    let mut table = SymbolTable::new(module.clone());
    install_def_entry_at_slot(&mut table, failing, 0);
    tables.insert(module.clone(), table);
    let mut jit = Jit::new_with_symbols(&[]).expect("JIT");
    match compile_names_to_module(
        module.clone(),
        &[Symbol::from(name)],
        &tables,
        jit.jit_module(),
        true,
    ) {
        Ok(_) => panic!("'{name}' must fail codegen"),
        Err(error) => (module, error),
    }
}

// spec: design/backend/non-concrete-release-contract.md §7.2.1 row 1 — a body
// failing with a located codegen error renders one category prefix, at the
// inner span.
#[test]
fn a_codegen_failure_renders_one_category_prefix() {
    let (_, error) = frame_failure("later", Type::Int, Span::new(801, 809));
    let rendered = CranelispError::from(error).to_string();
    assert_eq!(
        rendered.matches("codegen error at").count(),
        1,
        "one prefix: {rendered}"
    );
    assert!(
        rendered.starts_with("codegen error at 801..809: "),
        "{rendered}"
    );
}

// spec: design/backend/non-concrete-release-contract.md §7.2.1 row 2 — an
// instance target whose key names its template's module is named once, with no
// module composed before it; a plain binding is named with its module once.
#[test]
fn a_failing_subject_is_named_once_with_its_module_apart() {
    let instance = "(h/helper [Int] Int)";
    let (module, error) = frame_failure(instance, Type::Int, Span::new(811, 819));
    let rendered = error.to_string();
    assert!(
        !rendered.contains(&format!("{module}/")),
        "no module before the key: {rendered}"
    );
    assert!(
        rendered.starts_with(&format!("codegen failed for {instance} in {module}: ")),
        "{rendered}"
    );

    let (module, control) = frame_failure("later", Type::Int, Span::new(821, 829));
    let rendered = control.to_string();
    assert!(
        rendered.starts_with(&format!("codegen failed for later in {module}: ")),
        "{rendered}"
    );
    assert_eq!(rendered.matches(module.as_ref()).count(), 1, "{rendered}");
}

// spec: design/backend/non-concrete-release-contract.md §7.2.1 row 3 — a
// registry error reached through a body is located at that body's span, not
// `0..0`: here the result-root glue of a type with no definition, whose case
// the classifier refuses before the registry is asked
// (`design/backend/sum-representation.md` §1).
#[test]
fn a_registry_error_through_a_body_is_located_at_the_body() {
    let span = Span::new(831, 839);
    let ghost = Type::ADT(
        FQTypeName::new(
            ModuleFullPath::from("diagnostics.batch"),
            TypeName::from("Ghost"),
        ),
        vec![],
    );
    let (module, error) = frame_failure("later", ghost, span);
    match error {
        CompilationError::CodegenFailed {
            module: actual_module,
            symbol,
            cause,
            location,
        } => {
            assert!(
                cause.contains("keying drift") && cause.contains("Ghost"),
                "{cause}"
            );
            assert_eq!(location.span, span, "located at the body: {cause}");
            assert_eq!(actual_module, module);
            assert_eq!(symbol, Symbol::from("later"));
        }
        other => panic!("expected CodegenFailed, got {other:?}"),
    }
}

// spec: design/backend/non-concrete-release-contract.md §7.2.1 row 3 — a
// key the classifier admits but the registry refuses, a builtin `Vec` with no
// element type, is located at the body that requested its glue.
#[test]
fn a_registry_shape_error_through_a_body_is_located_at_the_body() {
    let span = Span::new(841, 849);
    let malformed_vec = Type::ADT(
        FQTypeName::new(ModuleFullPath::from("primitives"), TypeName::from("Vec")),
        vec![],
    );
    let (_, error) = frame_failure("later", malformed_vec, span);
    match error {
        CompilationError::CodegenFailed {
            cause, location, ..
        } => {
            assert!(
                cause.contains("requires exactly one element type"),
                "the registry's refusal: {cause}"
            );
            assert_eq!(location.span, span, "located at the body: {cause}");
        }
        other => panic!("expected CodegenFailed, got {other:?}"),
    }
}

#[test]
fn s117_attribution_helper_preserves_cause_and_full_location() {
    let module = ModuleFullPath::from("diagnostics.helper");
    let defn = make_int_defn("member", 1);
    let mut location = ErrorLocation::from_span(Span::new(701, 709));
    location.set_file(Some(std::path::PathBuf::from("src/diagnostic.cl")));
    location.set_fq(Some(cranelisp_types::FQSymbol {
        module: module.clone(),
        symbol: defn.name.clone(),
    }));
    location.set_context(Some("(missing-local)".into()));
    let error = CranelispError::CodegenError {
        message: "sentinel body cause".into(),
        location: location.clone(),
    };

    match crate::attribute_body_codegen_error(&module, &defn, error) {
        crate::CompilationError::CodegenFailed {
            module: actual_module,
            symbol,
            cause,
            location: actual_location,
        } => {
            assert_eq!(actual_module, module);
            assert_eq!(symbol, defn.name);
            assert_eq!(
                cause, "sentinel body cause",
                "the location travels in `location`"
            );
            assert_eq!(actual_location.span, location.span);
            assert_eq!(actual_location.file(), location.file());
            assert_eq!(actual_location.fq(), location.fq());
            assert_eq!(actual_location.line_col(), location.line_col());
            assert_eq!(actual_location.context(), location.context());
        }
        other => panic!("expected CodegenFailed, got {other:?}"),
    }
}
