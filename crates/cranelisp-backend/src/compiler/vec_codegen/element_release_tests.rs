use super::{ElementPolicy, ElementRelease};
use crate::compiler::{CompileContext, FnCompiler};
use crate::jit::FarCallModule;
use crate::test_support::{empty_tables, probe_glue_registry};
use cranelift::prelude::*;
use cranelift_module::Module;
use cranelisp_types::{ConcreteType, CranelispError, ModuleFullPath, Span};

/// Run `probe` against a body compiler whose builder sits in an open block.
fn with_compiler(probe: impl FnOnce(&mut FnCompiler<'_, FarCallModule>)) {
    let mut jit = crate::jit::Jit::new_with_symbols(&[]).unwrap();
    let ids = crate::jit::declare_intrinsics_generic(jit.jit_module()).unwrap();
    let tables = empty_tables();
    let module_path = ModuleFullPath::from("user");
    let ctx = CompileContext {
        unit_slots: &std::collections::HashMap::new(),
        symbol_tables: &tables,
        trace_modules: &std::collections::BTreeSet::new(),
        current_module: module_path.clone(),
        alloc_func_id: ids.alloc,
        dealloc_func_id: ids.dealloc.unwrap(),
        alloc_string_func_id: ids.alloc_string,
        vec_new_func_id: ids.vec_new,
        poll_leaf: ids.poll_leaf,
    };
    let mut func = cranelift::codegen::ir::Function::with_name_signature(
        cranelift::codegen::ir::UserFuncName::user(0, 0),
        jit.jit_module().make_signature(),
    );
    let mut builder_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut func, &mut builder_ctx);
    let block = builder.create_block();
    builder.switch_to_block(block);
    let mut glue = probe_glue_registry(module_path, &ids);
    let mut compiler = FnCompiler::inner(
        builder,
        jit.far_call_module(),
        ctx,
        crate::compiler::census::Frame::for_test(),
        Span::SYNTHETIC,
        &mut glue,
        0,
        crate::compiler::ownership_plan::OwnershipPlan::default(),
    );
    probe(&mut compiler);
}

fn expect_located_refusal(error: CranelispError, span: Span) {
    let CranelispError::CodegenError { message, location } = error else {
        panic!("expected located codegen refusal, got {error:?}");
    };
    assert!(message.contains("missing element type"), "{message}");
    assert_eq!(location.span, span);
}

// spec: design/backend/non-concrete-release-contract.md §7.4 — absence is not a scalar type.
#[test]
fn element_release_requires_type_and_is_scalar_without_heap() {
    with_compiler(|compiler| {
        let span = Span::new(117, 129);
        assert!(matches!(
            compiler
                .element_release(&Some(ConcreteType::Int), span)
                .unwrap(),
            ElementRelease::Scalar
        ));
        assert!(matches!(
            compiler
                .element_release(&Some(ConcreteType::String), span)
                .unwrap(),
            ElementRelease::Counted(_)
        ));
        let error = compiler.element_release(&None, span).unwrap_err();
        expect_located_refusal(error, span);
    });
}

// spec: design/backend/compile-to-module.md §18.3 — the element category
// chooses the policy: a heap element is counted with its retain and release
// adapters, a scalar element is scalar and builds no adapter, and a missing
// element type is a located refusal where it was once assumed to own no heap.
#[test]
fn element_policy_requires_type_and_follows_the_category() {
    with_compiler(|compiler| {
        let span = Span::new(40, 52);
        let ElementPolicy::Counted { retain, .. } = compiler
            .element_policy(&Some(ConcreteType::String), span)
            .expect("a heap element is counted")
        else {
            panic!("a String element takes the counted policy");
        };
        assert_eq!(
            compiler
                .module
                .get_name(&crate::compiler::local_function_name(
                    crate::compiler::LocalFunction::VecElemInc { guarded: false },
                )),
            Some(cranelift_module::FuncOrDataId::Func(retain)),
            "a heap element's retain adapter is the unguarded increment"
        );
        assert!(matches!(
            compiler
                .element_policy(&Some(ConcreteType::Int), span)
                .expect("a scalar element"),
            ElementPolicy::Scalar
        ));
        assert!(
            compiler
                .module
                .get_name(&crate::compiler::local_function_name(
                    crate::compiler::LocalFunction::VecElemInc { guarded: true },
                ))
                .is_none(),
            "a scalar element builds no retain adapter"
        );
        let error = compiler.element_policy(&None, span).unwrap_err();
        expect_located_refusal(error, span);
    });
}
