//! The catalog's one declaration and the calls that read it
//! (`design/backend/compile-to-module.md` §18.1, §18.2, §18.5).

use cranelift::prelude::*;
use cranelift_module::{FuncOrDataId, Linkage, Module};

use cranelisp_intrinsics::catalog::{AbiClass, intrinsics_table};
use cranelisp_types::{CranelispError, Span};

use super::{PollLeaf, declared, emit_intrinsic_call};
use crate::jit::{FarCallModule, Jit, declare_intrinsics_generic};

/// A JIT module with the catalog declared.
fn declared_module() -> (Jit, crate::jit::IntrinsicFuncIds) {
    let mut jit = Jit::new_with_symbols(&[]).expect("JIT construction");
    let ids = declare_intrinsics_generic(jit.jit_module()).expect("declare intrinsics");
    (jit, ids)
}

fn signature_of(module: &FarCallModule, name: &str) -> Signature {
    let Some(FuncOrDataId::Func(id)) = module.get_name(name) else {
        panic!("'{name}' is declared");
    };
    module
        .declarations()
        .get_function_decl(id)
        .signature
        .clone()
}

fn param(ty: Type) -> AbiParam {
    AbiParam::new(ty)
}

fn bool_param() -> AbiParam {
    AbiParam::new(types::I8).uext()
}

// spec: design/backend/compile-to-module.md §18.1 — one entry per class
// combination in use is declared with its row's classes: `Bool` as an `I8`
// extended without sign, `Float` as an `F64`, no result as no return.
#[test]
fn each_class_combination_is_declared_from_its_row() {
    let (mut jit, _) = declared_module();
    let module = jit.far_call_module();
    let cases: [(&str, Vec<AbiParam>, Vec<AbiParam>); 6] = [
        (
            "cranelisp_spark_budget_try_reserve",
            vec![param(types::I64)],
            vec![bool_param()],
        ),
        (
            "cranelisp_trace_param_float",
            vec![param(types::F64)],
            vec![],
        ),
        ("cranelisp_trace_param_bool", vec![bool_param()], vec![]),
        (
            "cranelisp_collect_trace_bool",
            vec![param(types::I64), bool_param()],
            vec![param(types::I64)],
        ),
        ("runtime/vec_drop_scalar", vec![param(types::I64)], vec![]),
        (
            "vec-set-copy-counted",
            vec![param(types::I64); 4],
            vec![param(types::I64)],
        ),
    ];
    for (name, params, returns) in cases {
        let sig = signature_of(module, name);
        assert_eq!(sig.params, params, "{name}: parameters");
        assert_eq!(sig.returns, returns, "{name}: result");
    }
}

// spec: design/backend/compile-to-module.md §18.1 — every catalog row's
// declaration states exactly its classes; none is a uniform-word default.
#[test]
fn every_row_is_declared_with_its_classes() {
    let (mut jit, _) = declared_module();
    let module = jit.far_call_module();
    let lower = |class: &AbiClass| match class {
        AbiClass::Word => param(types::I64),
        AbiClass::Float => param(types::F64),
        AbiClass::Bool => bool_param(),
    };
    for entry in intrinsics_table() {
        let sig = signature_of(module, entry.name);
        let params: Vec<AbiParam> = entry.params.iter().map(lower).collect();
        let returns: Vec<AbiParam> = entry.result.iter().map(lower).collect();
        assert_eq!(sig.params, params, "{}: parameters", entry.name);
        assert_eq!(sig.returns, returns, "{}: result", entry.name);
    }
}

// spec: design/backend/compile-to-module.md §18.1 (NEGATIVE) — the structural
// leg: after the loop, a by-name all-word declaration of a `Bool`-class entry
// is refused, so a stray second declaration fails compilation.
#[test]
fn an_all_word_redeclaration_of_a_bool_entry_is_refused_neg() {
    let (mut jit, _) = declared_module();
    let module = jit.far_call_module();
    let mut sig = module.make_signature();
    sig.params.push(param(types::I64));
    sig.returns.push(param(types::I64));
    assert!(
        module
            .declare_function("cranelisp_spark_budget_try_reserve", Linkage::Import, &sig)
            .is_err(),
        "a second signature for a Bool-class entry must be refused"
    );
}

/// The CLIF of one function of `module` whose body is
/// `emit(builder, module, word)`.
fn clif_of(
    module: &mut FarCallModule,
    emit: impl FnOnce(&mut FunctionBuilder, &mut FarCallModule, Value) -> Result<(), CranelispError>,
) -> Result<String, CranelispError> {
    let mut ctx = module.make_context();
    ctx.func.signature.params.push(param(types::I64));
    let mut fbc = FunctionBuilderContext::new();
    {
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fbc);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let word = builder.block_params(entry)[0];
        emit(&mut builder, module, word)?;
        builder.ins().return_(&[]);
        builder.finalize();
    }
    Ok(ctx.func.display().to_string())
}

// spec: design/backend/compile-to-module.md §18.2 — a `Bool` argument is the
// word compared against zero, never a truncation; a `Float` argument is the
// word's bits.
#[test]
fn bool_and_float_arguments_are_converted_at_the_call() {
    let (mut jit, _) = declared_module();
    let clif = clif_of(jit.far_call_module(), |builder, module, word| {
        emit_intrinsic_call(
            builder,
            module,
            "cranelisp_trace_param_bool",
            &[word],
            Span::SYNTHETIC,
        )?;
        emit_intrinsic_call(
            builder,
            module,
            "cranelisp_trace_param_float",
            &[word],
            Span::SYNTHETIC,
        )?;
        Ok(())
    })
    .expect("emit");
    assert!(
        clif.contains("icmp_imm ne v0, 0"),
        "Bool by comparison:\n{clif}"
    );
    assert!(!clif.contains("ireduce"), "never a truncation:\n{clif}");
    assert!(
        clif.contains("bitcast.f64 v0"),
        "Float by its bits:\n{clif}"
    );
}

// spec: design/backend/compile-to-module.md §18.1 (NEGATIVE) — a name the
// loop did not declare is a located codegen error, never a fallback
// declaration.
#[test]
fn an_undeclared_intrinsic_is_a_located_error_neg() {
    let span = Span::new(5, 9);
    let (mut jit, _) = declared_module();
    let error = clif_of(jit.far_call_module(), |builder, module, word| {
        emit_intrinsic_call(builder, module, "cranelisp_no_such_entry", &[word], span).map(drop)
    })
    .unwrap_err();
    let CranelispError::CodegenError { message, location } = error else {
        panic!("expected a codegen error");
    };
    assert!(message.contains("not declared"), "{message}");
    assert_eq!(location.span, span);
}

// spec: design/backend/compile-to-module.md §18.5 — the poll leaf is an
// address: the loop holds it apart, the call path refuses it, and its handle
// takes its address with no call.
#[test]
fn the_poll_leaf_is_an_address_never_a_call() {
    let (mut jit, ids) = declared_module();
    let leaf = ids.poll_leaf.expect("the loop holds the poll leaf");
    assert!(
        !ids.by_name
            .keys()
            .any(|name| name.as_ref() == "runtime/sleep_pollfn"),
        "the poll leaf is outside the callable map"
    );
    let module = jit.far_call_module();
    assert!(
        declared(&*module, "runtime/sleep_pollfn", Span::SYNTHETIC).is_err(),
        "the call path refuses the poll leaf"
    );
    let clif = clif_of(module, |builder, module, _| {
        let _ = leaf.address(builder, module);
        Ok(())
    })
    .expect("emit");
    assert!(clif.contains("func_addr.i64"), "{clif}");
    assert!(!clif.contains("call "), "{clif}");
    assert!(PollLeaf::claim("runtime/alloc", ids.alloc.unwrap()).is_none());
}

/// Every function the module declares, by name.
fn declared_function_names(module: &impl Module) -> Vec<String> {
    module
        .declarations()
        .get_functions()
        .filter_map(|(_, decl)| decl.name.clone())
        .collect()
}

/// `Err` naming the first declaration of the former panic entry.
fn refuse_panic_declaration(names: &[String]) -> Result<(), String> {
    match names.iter().find(|name| name.as_str() == "runtime/panic") {
        Some(name) => Err(format!("the module declares `{name}`")),
        None => Ok(()),
    }
}

/// Tables for `user/every_former_raise_site`: `primitives` holds `Option`, the
/// robust `vec-get` and `vec-set`, and an extern `div-i64`; the user body is
///
/// ```clojure
/// (let [q (div-i64 7 2)
///       g (vec-get [10 20] 1)
///       s (vec-set [10 20] 0 9)]
///   (match g [(Some x) x] [None 0]))
/// ```
fn every_former_raise_site() -> (
    dashmap::DashMap<cranelisp_types::ModuleFullPath, cranelisp_types::SymbolTable>,
    cranelisp_types::ModuleFullPath,
    cranelisp_types::Symbol,
) {
    use std::collections::HashMap;

    use cranelisp_types::{
        Defn, DefnVariant, Expr, FQSymbol, MatchArm, ModuleFullPath, Pattern, ResolvedCall, Scheme,
        Symbol, SymbolRef, SymbolTable, Type, Visibility,
    };

    use crate::test_support::{
        enrich_defn_from_side_maps, install_def_entry_inner, primitives_option, robust_vec_tables,
    };

    let prims = ModuleFullPath::from("primitives");
    let user = ModuleFullPath::from("user");
    let tables = robust_vec_tables();
    let div_type = Type::Fn(
        vec![Type::Int, Type::Int],
        Box::new(primitives_option(Type::Int)),
    );
    tables
        .get_mut(&prims)
        .expect("primitives table")
        .install_extern(
            Symbol::from("div-i64"),
            Scheme {
                type_vars: vec![],
                constraints: HashMap::new(),
                ty: div_type.clone(),
            },
            vec![Symbol::from("lhs"), Symbol::from("rhs")],
            None,
            0,
            None,
            Visibility::Public,
        )
        .expect("install div-i64 fixture");

    let vec_int = Type::adt(
        prims.clone(),
        cranelisp_types::TypeName::from("Vec"),
        vec![Type::Int],
    );
    let int = |value: i64, at: u32| Expr::IntLit {
        value,
        span: Span::new(at, at + 1),
        inferred_type: Some(Box::new(Type::Int)),
    };
    let callee = |name: &str, at: u32, ty: Option<Type>| Expr::Var {
        scope: cranelisp_types::ReferenceScope::Enclosing,
        name: Symbol::from(name),
        span: Span::new(at, at + 1),
        resolved_call: None,
        inferred_type: ty.map(Box::new),
    };
    let vec_lit = |at: u32| Expr::VecLit {
        elements: vec![int(10, at + 1), int(20, at + 3)],
        span: Span::new(at, at + 5),
        inferred_type: Some(Box::new(vec_int.clone())),
    };
    let (div_call, get_call, set_call) = (Span::new(10, 30), Span::new(40, 60), Span::new(70, 95));
    let mut resolutions = HashMap::new();
    for (span, name) in [
        (div_call, "div-i64"),
        (get_call, "vec-get"),
        (set_call, "vec-set"),
    ] {
        resolutions.insert(
            span,
            ResolvedCall::BuiltinFn {
                name: Symbol::from(name),
            },
        );
    }
    let targets = HashMap::from([(
        div_call,
        FQSymbol {
            module: prims.clone(),
            symbol: Symbol::from("div-i64"),
        },
    )]);
    let bindings = vec![
        (
            Symbol::from("q"),
            Expr::Apply {
                callee: Box::new(callee("div-i64", 11, Some(div_type))),
                args: vec![int(7, 20), int(2, 22)],
                span: div_call,
                resolved_call: None,
                inferred_type: Some(Box::new(primitives_option(Type::Int))),
            },
        ),
        (
            Symbol::from("g"),
            Expr::Apply {
                callee: Box::new(callee("vec-get", 41, None)),
                args: vec![vec_lit(45), int(1, 52)],
                span: get_call,
                resolved_call: None,
                inferred_type: Some(Box::new(primitives_option(Type::Int))),
            },
        ),
        (
            Symbol::from("s"),
            Expr::Apply {
                callee: Box::new(callee("vec-set", 71, None)),
                args: vec![vec_lit(75), int(0, 82), int(9, 84)],
                span: set_call,
                resolved_call: None,
                inferred_type: Some(Box::new(primitives_option(vec_int.clone()))),
            },
        ),
    ];
    let (some_at, none_at) = (Span::new(104, 105), Span::new(110, 111));
    let pattern_ctors = HashMap::from([
        (
            some_at,
            FQSymbol {
                module: prims.clone(),
                symbol: cranelisp_types::member_key("Option", "Some"),
            },
        ),
        (
            none_at,
            FQSymbol {
                module: prims.clone(),
                symbol: cranelisp_types::member_key("Option", "None"),
            },
        ),
    ]);
    let ctor = |name: &str, bindings: Vec<Symbol>, span: Span| Pattern::Constructor {
        name: SymbolRef::new(
            None,
            Symbol::from(name),
            cranelisp_types::ReferenceScope::Enclosing,
        ),
        bindings,
        span,
    };
    let matched = Expr::Match {
        scrutinee: Box::new(callee("g", 101, Some(primitives_option(Type::Int)))),
        arms: vec![
            MatchArm {
                pattern: ctor("Some", vec![Symbol::from("x")], some_at),
                body: callee("x", 106, Some(Type::Int)),
                span: Span::new(103, 108),
            },
            MatchArm {
                pattern: ctor("None", vec![], none_at),
                body: int(0, 112),
                span: Span::new(109, 114),
            },
        ],
        span: Span::new(100, 115),
        inferred_type: Some(Box::new(Type::Int)),
        compiler_generated: false,
    };
    let name = Symbol::from("every_former_raise_site");
    let mut defn = Defn {
        name: name.clone(),
        docstring: None,
        variants: vec![DefnVariant {
            params: vec![],
            body: Expr::Let {
                bindings,
                body: Box::new(matched),
                span: Span::new(5, 120),
                inferred_type: Some(Box::new(Type::Int)),
            },
            span: Span::new(0, 125),
        }],
        visibility: Visibility::Public,
        span: Span::new(0, 125),
    };
    enrich_defn_from_side_maps(&mut defn, &resolutions, &HashMap::new());
    let mut st = SymbolTable::new(user.clone());
    install_def_entry_inner(&mut st, defn, Some(0), &pattern_ctors, &targets);
    tables.insert(user.clone(), st);
    (tables, user, name)
}

/// The function names a production compile of [`every_former_raise_site`]
/// declares into `module`, after `plant` has had its turn at the module.
fn names_after_compiling_every_former_raise_site<M>(
    module: &mut M,
    tables: &dashmap::DashMap<cranelisp_types::ModuleFullPath, cranelisp_types::SymbolTable>,
    user: cranelisp_types::ModuleFullPath,
    name: cranelisp_types::Symbol,
    plant: impl FnOnce(&mut M),
) -> Vec<String>
where
    M: Module + crate::CodeFinalizer,
{
    let target = crate::test_support::binding_target(&user, &name);
    let artifacts = crate::test_support::compile_names_to_module(
        user,
        std::slice::from_ref(&name),
        tables,
        module,
        true,
    )
    .unwrap_or_else(|e| panic!("every former raise site compiles: {e:?}"));
    let clif = crate::test_support::joined_clif(&artifacts, &[target]);
    for site in ["sdiv", "call_indirect", "trap user1"] {
        let expected = site != "sdiv";
        assert_eq!(
            clif.contains(site),
            expected,
            "`{site}` in the body\n{clif}"
        );
    }
    plant(module);
    declared_function_names(module)
}

/// Both module modes' declared names, each after `plant`.
fn names_in_both_modes(plant: fn(&mut dyn PlantPanic)) -> [(&'static str, Vec<String>); 2] {
    let (tables, user, name) = every_former_raise_site();
    let mut jit = Jit::new(&tables).expect("JIT construction");
    let in_jit = names_after_compiling_every_former_raise_site(
        jit.jit_module(),
        &tables,
        user.clone(),
        name.clone(),
        |module| plant(module),
    );
    let (tables, user, name) = every_former_raise_site();
    let mut object = crate::test_support::make_object_module();
    let in_object =
        names_after_compiling_every_former_raise_site(&mut object, &tables, user, name, |module| {
            plant(module)
        });
    [("JIT", in_jit), ("object", in_object)]
}

/// A module the detection proof can declare an import into.
trait PlantPanic {
    fn declare_import(&mut self, name: &str);
}

impl<M: Module> PlantPanic for M {
    fn declare_import(&mut self, name: &str) {
        let sig = self.make_signature();
        self.declare_function(name, Linkage::Import, &sig)
            .expect("planted declaration");
    }
}

// spec: design/backend/backend.md §7.6, §7.8 — no compile declares
// `runtime/panic`: a body that reaches every former raise site (a static
// `div-i64`, a guarded `vec-get` and `vec-set`, and a match) compiles in
// both module modes, and no function declaration in either module is named
// `runtime/panic`.
#[test]
fn no_compile_declares_runtime_panic() {
    for (mode, names) in names_in_both_modes(|_| {}) {
        assert!(
            names.iter().any(|n| n == "vec-set-copy-counted"),
            "{mode}: the catalog was declared: {names:?}"
        );
        if let Err(found) = refuse_panic_declaration(&names) {
            panic!("{mode}: {found}");
        }
    }
}

// spec: design/backend/backend.md §7.8 (NEGATIVE) — the detection proof: with
// `runtime/panic` declared as an import into the same module before the read,
// the check fails, naming it.
#[test]
fn no_compile_declares_runtime_panic_detects_a_planted_declaration_neg() {
    for (mode, names) in names_in_both_modes(|module| module.declare_import("runtime/panic")) {
        let refusal = refuse_panic_declaration(&names)
            .expect_err(&format!("{mode}: the planted declaration is seen"));
        assert!(refusal.contains("`runtime/panic`"), "{mode}: {refusal}");
    }
}
