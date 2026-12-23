//! RC / drop-glue emission: [`FnCompiler::emit_typed_rc_dec`], the ONE
//! canonical glue-call emitter every release goes through, and the closure
//! release through a box's embedded glue pointer.

use cranelift::prelude::*;
use cranelift_module::{FuncId, Module};

use cranelisp_types::{ConcreteType, CranelispError, Span};

use crate::heap;

use super::FnCompiler;

/// Release a CLOSURE box through its **embedded** `DROP_GLUE_PTR` — the
/// borrowed-builder body of [`FnCompiler::emit_closure_dec_inline`].
///
/// A closure box OWNS its captures, and the only thing that knows how to
/// release them is the glue pointer the allocating site stored in the box: a
/// bare `heap::emit_rc_dec(.., None)` frees the box and STRANDS everything
/// under it. Emission: `atomic dec` → on rc→0 `fence`, load
/// `DROP_GLUE_PTR`; when it is zero, `dealloc`; otherwise hand the box to the
/// release drain with the closure discharge, so a chain of closures releases
/// at any depth (`transitive-drop-glue.md` §3.5.1).
///
/// Free-fn form because the two capture drop-glue mirrors build their bodies in
/// a SEPARATE Cranelift context, not `self.builder` (the `emit_capture_inc_into`
/// precedent). One body, two callers (Principle 7).
pub(crate) fn emit_closure_dec_into<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    closure_val: Value,
    dealloc_id: FuncId,
    span: Span,
) -> Result<(), CranelispError> {
    use cranelift_codegen::ir::AtomicRmwOp;
    use cranelisp_intrinsics::alloc::HeapClosure;
    use cranelisp_types::HeapHeader;

    let cont_block = builder.create_block();

    // Decrement RC.
    let rc_addr = builder
        .ins()
        .iadd_imm(closure_val, i64::from(HeapHeader::RC_OFFSET));
    let one = builder.ins().iconst(types::I64, 1);
    let old_rc = builder.ins().atomic_rmw(
        types::I64,
        MemFlags::trusted(),
        AtomicRmwOp::Sub,
        rc_addr,
        one,
    );

    // Branch: if old_rc == 1, free the closure.
    let cmp = builder.ins().icmp(IntCC::Equal, old_rc, one);
    let free_block = builder.create_block();
    builder.ins().brif(cmp, free_block, &[], cont_block, &[]);

    // Free path.
    builder.switch_to_block(free_block);
    builder.seal_block(free_block);
    builder.ins().fence();

    // Load drop_glue_ptr from the closure.
    let drop_glue_ptr = heap::heap_load(builder, closure_val, HeapClosure::DROP_GLUE_PTR_OFFSET);

    // If drop_glue_ptr != 0, call it.
    let zero = builder.ins().iconst(types::I64, 0);
    let has_glue = builder.ins().icmp(IntCC::NotEqual, drop_glue_ptr, zero);
    let glue_block = builder.create_block();
    let dealloc_block = builder.create_block();
    builder
        .ins()
        .brif(has_glue, glue_block, &[], dealloc_block, &[]);

    builder.switch_to_block(glue_block);
    builder.seal_block(glue_block);
    let discharge = closure_discharge(module, dealloc_id, span)?;
    crate::drop_glue::emit_defer_to_drain(builder, module, closure_val, discharge, span)?;
    builder.ins().jump(cont_block, &[]);

    // Dealloc the closure.
    builder.switch_to_block(dealloc_block);
    builder.seal_block(dealloc_block);
    let dealloc_ref = module.declare_func_in_func(dealloc_id, builder.func);
    builder.ins().call(dealloc_ref, &[closure_val]);
    builder.ins().jump(cont_block, &[]);

    // Continue.
    builder.switch_to_block(cont_block);
    builder.seal_block(cont_block);
    Ok(())
}

/// The compilation's one closure discharge, defined on first use: call the
/// box's capture glue, then free the box. Every `Fn` type shares the closure
/// layout, so one body serves every closure release.
fn closure_discharge<M: Module>(
    module: &mut M,
    dealloc_id: FuncId,
    span: Span,
) -> Result<FuncId, CranelispError> {
    use cranelift_module::{FuncOrDataId, Linkage};
    use cranelisp_intrinsics::alloc::HeapClosure;

    let name = super::local_function_name(super::LocalFunction::ClosureDischarge);
    if let Some(FuncOrDataId::Func(id)) = module.get_name(&name) {
        return Ok(id);
    }
    let refuse = |what: &str, e: cranelift_module::ModuleError| CranelispError::CodegenError {
        message: format!("failed to {what} the closure discharge: {e}"),
        location: cranelisp_types::ErrorLocation::from_span(span),
    };
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(types::I64));
    let id = module
        .declare_function(&name, Linkage::Local, &sig)
        .map_err(|e| refuse("declare", e))?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig.clone();
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let closure = builder.block_params(entry)[0];
    let glue = heap::heap_load(&mut builder, closure, HeapClosure::DROP_GLUE_PTR_OFFSET);
    let glue_sig = builder.import_signature(sig);
    builder.ins().call_indirect(glue_sig, glue, &[closure]);
    let dealloc = module.declare_func_in_func(dealloc_id, builder.func);
    builder.ins().call(dealloc, &[closure]);
    builder.ins().return_(&[]);
    builder.finalize();
    module
        .define_function(id, &mut ctx)
        .map_err(|e| refuse("define", e))?;
    Ok(id)
}

impl<'a, M: Module, C, L> FnCompiler<'a, M, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    /// **The ONE release emitter** (S118 slice S1,
    /// `design/backend/transitive-drop-glue.md` §4): classify `ty`, and for an
    /// owned heap value emit exactly ONE `call` to the canonical
    /// per-concrete-type drop glue.
    ///
    /// What is deliberately NOT here:
    ///
    /// - **No recursive field inspection.** The body the registry emits walks
    ///   the type's own owned graph, so this seam has no depth and no cutoff.
    /// - **No `needs_guard` parameter.** The tag guard is a property of the
    ///   concrete TYPE (`GlueShape::Adt`'s `tag_bound`, its case's bound) and
    ///   lives once inside the glue body. A site
    ///   parameter is the last place a *site* could disagree with a *type* about
    ///   how a value is released, which is why removing it is part of the
    ///   migration rather than a tidy.
    /// - **No fallback arm.** The type is a [`ConcreteType`], so a release site
    ///   cannot reach this emitter without one
    ///   (`non-concrete-release-contract.md` §7.4 step 2).
    ///
    /// A non-owning representation (`NeverHeap`) is a no-op — the
    /// registry's `request_if_owning` is the single membership filter.
    pub(crate) fn emit_typed_rc_dec(
        &mut self,
        val: Value,
        ty: &ConcreteType,
    ) -> Result<(), CranelispError> {
        let Some(glue_id) = self.glue.request_if_owning(
            self.module,
            self.ctx.symbol_tables,
            ty.clone(),
            self.frame_span,
        )?
        else {
            return Ok(());
        };
        let glue_ref = self.module.declare_func_in_func(glue_id, self.builder.func);
        self.builder.ins().call(glue_ref, &[val]);
        Ok(())
    }

    /// Emit RC dec for a closure value using its embedded drop glue pointer.
    ///
    /// Unlike `emit_rc_dec` which takes a compile-time `drop_glue_id`,
    /// this loads the drop glue pointer from the closure's embedded
    /// `DROP_GLUE_PTR_OFFSET` field at runtime and calls it if non-zero.
    ///
    /// Used for:
    /// - Closure parameters received from callers (type unknown at compile time)
    /// - Temporary closure expressions used as callees
    /// - Any closure variable where the static drop glue is not available
    pub(crate) fn emit_closure_dec_inline(
        &mut self,
        closure_val: Value,
        dealloc_id: FuncId,
        span: Span,
    ) -> Result<(), CranelispError> {
        emit_closure_dec_into(
            &mut self.builder,
            self.module,
            closure_val,
            dealloc_id,
            span,
        )
    }
}

// `TypedRelease` / `typed_release_kind` (FIXME 0753's per-site teardown
// classification) are DELETED at S118 slice S1: the registry's own
// `GlueShape` classification subsumes them, and the teardown now lives inside
// the generated body rather than at the site. The load-bearing half of that
// rule — Vec is classified BEFORE ADT, because a Vec IS spelled
// `Type::ADT(Vec, [t])` but its elements live behind `DATA_PTR` — is rehomed
// onto `drop_glue::GlueShape` and pinned by
// `drop_glue::tests::a_vec_shape_is_not_classified_as_a_plain_adt`.

/// S118 slice S1 — the canonical glue-call emitter (§10 row 3).
#[cfg(test)]
mod glue_call_emitter_tests;

#[cfg(test)]
mod closure_deferral_tests;
