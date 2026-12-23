//! compile-to-module §19.4: a by-name import never binds a function of the
//! unit. Each arm that imports a host symbol by name is compiled beside a
//! unit function spelled like that symbol (the subject) and beside one with
//! another spelling (the control). Either way the module's declaration of the
//! host symbol stays an import, and the caller's call references it.

use crate::test_support::*;
use cranelift_module::{FuncOrDataId, Linkage, Module};
use cranelisp_types::{FQSymbol, ResolvedCall};

fn caller_span() -> Span {
    Span::new(300, 340)
}
fn callee_span() -> Span {
    Span::new(301, 305)
}

fn int_scheme(arity: usize) -> cranelisp_types::Scheme {
    cranelisp_types::Scheme {
        type_vars: vec![],
        constraints: HashMap::new(),
        ty: Type::Fn(vec![Type::Int; arity], Box::new(Type::Int)),
    }
}

/// `(defn <name> [p0 …] 0)`, all `Int`.
fn unit_fn(name: &str, arity: usize) -> Defn {
    Defn {
        name: Symbol::from(name),
        docstring: None,
        variants: vec![DefnVariant {
            params: (0..arity)
                .map(|i| (Symbol::from(format!("p{i}")), None))
                .collect(),
            body: Expr::IntLit {
                value: 0,
                span: Span::new(10, 11),
                inferred_type: None,
            },
            span: Span::new(0, 20),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 20),
    }
}

/// `(defn caller [x] (<host> x …))`, `arity` copies of `x`.
fn caller(host: &str, arity: usize, resolved_call: Option<ResolvedCall>) -> Defn {
    Defn {
        name: Symbol::from("caller"),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![(Symbol::from("x"), None)],
            body: Expr::Apply {
                callee: Box::new(Expr::Var {
                    scope: cranelisp_types::ReferenceScope::Enclosing,
                    name: Symbol::from(host),
                    span: callee_span(),
                    resolved_call: None,
                    inferred_type: None,
                }),
                args: (0..arity)
                    .map(|i| Expr::Var {
                        scope: cranelisp_types::ReferenceScope::Enclosing,
                        name: Symbol::from("x"),
                        span: Span::new(310 + i as u32, 311 + i as u32),
                        resolved_call: None,
                        inferred_type: None,
                    })
                    .collect(),
                span: caller_span(),
                resolved_call: resolved_call.map(Box::new),
                inferred_type: None,
            },
            span: Span::new(290, 350),
        }],
        visibility: Visibility::Public,
        span: Span::new(290, 350),
    }
}

/// How the primitive the caller names is settled in `primitives`.
#[derive(Clone, Copy)]
enum Settled {
    HostPromised,
    Inline,
}

/// One arm's fixture: the host symbol, its arity, how it is settled, and the
/// carrier the caller's call holds.
struct Arm {
    host: &'static str,
    arity: usize,
    settled: Settled,
    resolved_call: Option<ResolvedCall>,
}

/// Compile `[<unit_name>, caller]` in `user` and observe the host symbol's
/// declaration: its linkage, and whether the caller's CLIF references it.
fn compile_arm(arm: &Arm, unit_name: &str) -> (Linkage, bool) {
    let user = ModuleFullPath::from("user");
    let primitives = ModuleFullPath::from("primitives");
    let tables = empty_tables();
    {
        let mut st = SymbolTable::new(primitives.clone());
        let params = (0..arm.arity)
            .map(|i| Symbol::from(format!("p{i}")))
            .collect();
        match arm.settled {
            Settled::HostPromised => st.install_host_promised(
                Symbol::from(arm.host),
                int_scheme(arm.arity),
                params,
                None,
                0,
                Visibility::Public,
            ),
            Settled::Inline => st.install_inline(
                Symbol::from(arm.host),
                int_scheme(arm.arity),
                params,
                None,
                0,
                None,
                Visibility::Public,
            ),
        }
        .expect("install the primitive");
        tables.insert(primitives.clone(), st);
    }
    let call = caller(arm.host, arm.arity, arm.resolved_call.clone());
    {
        let mut st = SymbolTable::new(user.clone());
        install_def_entry(&mut st, unit_fn(unit_name, arm.arity));
        let target = FQSymbol {
            module: primitives,
            symbol: Symbol::from(arm.host),
        };
        let mut targets = HashMap::from([(callee_span(), target.clone())]);
        if arm.resolved_call.is_some() {
            targets.insert(caller_span(), target);
        }
        install_def_entry_with_targets(&mut st, call.clone(), &targets);
        tables.insert(user.clone(), st);
    }
    let mut obj = make_object_module();
    let names = [Symbol::from(unit_name), call.name.clone()];
    let artifacts = compile_names_to_module(user.clone(), &names, &tables, &mut obj, true)
        .unwrap_or_else(|e| panic!("the unit compiles: {e:?}"));
    let clif = joined_clif(&artifacts, &[binding_target(&user, &call.name)]);
    let Some(FuncOrDataId::Func(id)) = obj.get_name(arm.host) else {
        panic!("'{}' is declared as a function\n{clif}", arm.host);
    };
    let linkage = obj.declarations().get_function_decl(id).linkage;
    (linkage, !clif_func_refs(&clif, id).is_empty())
}

fn assert_import_survives(arm: Arm, control: &str) {
    for unit_name in [arm.host, control] {
        let (linkage, referenced) = compile_arm(&arm, unit_name);
        assert_eq!(
            linkage,
            Linkage::Import,
            "beside a unit function named '{unit_name}', '{}' stays an import",
            arm.host
        );
        assert!(
            referenced,
            "the caller calls the imported '{}' beside '{unit_name}'",
            arm.host
        );
    }
}

// spec: design/backend/compile-to-module.md §19.4 — the host-promised arm
// imports `discover-tests` by its key; a unit function of that name is not
// bound by it. RED at 66561a42: the import merged into the unit's function.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_extern_call found=S127 owner=/dev
#[test]
fn the_host_promised_import_never_binds_a_unit_function() {
    assert_import_survives(
        Arm {
            host: "discover-tests",
            arity: 1,
            settled: Settled::HostPromised,
            resolved_call: None,
        },
        "wrapper-dt",
    );
}

// spec: design/backend/compile-to-module.md §19.4 — the slotless
// extern-primitive arm imports by name; a unit function of that name is not
// bound by it. RED at 66561a42.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_extern_call found=S127 owner=/dev
#[test]
fn the_slotless_extern_primitive_import_never_binds_a_unit_function() {
    assert_import_survives(
        Arm {
            host: "str-eq",
            arity: 2,
            settled: Settled::HostPromised,
            resolved_call: Some(ResolvedCall::BuiltinFn {
                name: Symbol::from("str-eq"),
            }),
        },
        "wrapper-eq",
    );
}

// spec: design/backend/compile-to-module.md §19.4 — the vec-op fallthrough
// (an arity the inline Vec lowering declines) imports by name; a unit
// function of that name is not bound by it. RED at 66561a42.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/compiler/apply.rs::compile_extern_call found=S127 owner=/dev
#[test]
fn the_vec_op_fallthrough_import_never_binds_a_unit_function() {
    assert_import_survives(
        Arm {
            host: "vec-len",
            arity: 2,
            settled: Settled::Inline,
            resolved_call: Some(ResolvedCall::BuiltinFn {
                name: Symbol::from("vec-len"),
            }),
        },
        "wrapper-len",
    );
}

// spec: design/backend/compile-to-module.md §19.1, §19.4 — a unit function
// labelled like any catalog intrinsic, with the catalog row's arity, leaves
// the intrinsic's declaration an import and compiles. RED at 66561a42: the
// label merged into the intrinsic's declaration, or was refused as a
// redeclaration with another signature.
// defect: class=spelling-keyed-decision locus=crates/cranelisp-backend/src/lib.rs::declare_module_functions found=S127 owner=/dev
#[test]
fn a_unit_function_under_each_catalog_name_keeps_the_intrinsic_an_import() {
    let user = ModuleFullPath::from("user");
    let mut failures = Vec::new();
    for entry in cranelisp_intrinsics::intrinsics_table() {
        let tables = empty_tables();
        let mut st = SymbolTable::new(user.clone());
        install_def_entry(&mut st, unit_fn(entry.name, entry.params.len()));
        tables.insert(user.clone(), st);
        let mut obj = make_object_module();
        let names = [Symbol::from(entry.name)];
        if let Err(e) = compile_names_to_module(user.clone(), &names, &tables, &mut obj, false) {
            failures.push(format!("{}: refused: {e:?}", entry.name));
            continue;
        }
        let linkage = match obj.get_name(entry.name) {
            Some(FuncOrDataId::Func(id)) => obj.declarations().get_function_decl(id).linkage,
            other => panic!("'{}' is declared as a function: {other:?}", entry.name),
        };
        if linkage != Linkage::Import {
            failures.push(format!("{}: linkage {linkage:?}", entry.name));
        }
    }
    assert!(
        failures.is_empty(),
        "catalog names bound by a unit function:\n{}",
        failures.join("\n")
    );
}
