// Vec codegen: VecLit compilation and inline vec-get/vec-set/vec-push/vec-len.
//
// compile_vec_lit: allocate a Vec via runtime/vec_new, store each element
// vec-get: the robust read, a success node holding the duplicated element or
//   the failure tag (`design/backend/backend.md` §7.2)
// vec-set: the robust copy-on-write update, the updated Vec in a success node
//   or the failure tag
// compile_vec_push: COW inline + extern fallback
// compile_vec_len: inline load of len field
//
// Element retain-adapter generation for the counted copy entries.

use cranelift::prelude::*;
use cranelift_module::{Linkage, Module};

use cranelisp_types::{
    ConcreteType, CranelispError, ErrorLocation, FQSymbol, HeapHeader, ModuleFullPath, MonoExpr,
    Span, Symbol,
};

use crate::heap::{self, HeapCategory, VEC_CAP_OFFSET, VEC_DATA_PTR_OFFSET, VEC_LEN_OFFSET};

use super::control_flow::{Construct, emit_adt_construct_into};
use super::{FnCompiler, RobustSum};
use crate::intrinsic_call::{emit_intrinsic_call, emit_intrinsic_value};

/// How a Vec teardown releases its elements: the scalar entry, or the counted
/// entry with the element type's canonical release adapter
/// (`compile-to-module.md` §18.3). A counted teardown cannot be emitted
/// without its adapter.
#[derive(Clone, Copy, Debug)]
pub(crate) enum ElementRelease {
    /// The element type owns no heap; `runtime/vec_drop_scalar`.
    Scalar,
    /// `runtime/vec_drop_counted` with the element type's release adapter.
    Counted(cranelift_module::FuncId),
}

/// How a copy-on-write Vec site treats its elements, chosen once from the
/// element type's heap category: the scalar copy entries, or the counted
/// entries with the element type's retain and release adapters.
#[derive(Clone, Copy, Debug)]
pub(crate) enum ElementPolicy {
    Scalar,
    Counted {
        retain: cranelift_module::FuncId,
        release: cranelift_module::FuncId,
    },
}

impl ElementPolicy {
    pub(crate) fn release(self) -> ElementRelease {
        match self {
            ElementPolicy::Scalar => ElementRelease::Scalar,
            ElementPolicy::Counted { release, .. } => ElementRelease::Counted(release),
        }
    }
}

/// How a robust Vec form builds its result: the constructors of the sum its
/// declaration returns, and the allocator of the success node.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RobustResult {
    pub sum: RobustSum,
    pub alloc: cranelift_module::FuncId,
}

/// Bundled operands for [`emit_vec_set_cow_core`], shared by the static site
/// and the §12.7 wrapper emission. The new element is an owned value the
/// vector takes, and the source vector is owned (`uniform-counting.md` §2,
/// rule U2): the `rc == 1` probe chooses the arm, and the copy arm releases
/// the source.
pub(crate) struct VecSetCow {
    pub vec_val: Value,
    pub idx_val: Value,
    pub new_val: Value,
    pub element: ElementPolicy,
    pub result: RobustResult,
}

/// The key of the inline primitive `name`, which lives in `primitives`.
fn primitive_key(name: &str) -> FQSymbol {
    FQSymbol {
        module: ModuleFullPath::from("primitives"),
        symbol: Symbol::from(name),
    }
}

/// A function's address, as the word an element-function parameter takes.
fn function_address<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    id: cranelift_module::FuncId,
) -> Value {
    let func_ref = module.declare_func_in_func(id, builder.func);
    builder.ins().func_addr(types::I64, func_ref)
}

impl<'a, M: Module, C, L> FnCompiler<'a, M, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    /// Compile a Vec literal `node`: its elements, evaluated as its operands,
    /// stored into a fresh Vec.
    pub(crate) fn compile_vec_lit(
        &mut self,
        node: &MonoExpr,
        span: Span,
    ) -> Result<Value, CranelispError> {
        let elem_vals = self.compile_operands(node)?.values;
        self.emit_vec_lit(&elem_vals, span)
    }

    /// Allocate a Vec holding the owned `elem_vals`, which it takes.
    pub(crate) fn emit_vec_lit(
        &mut self,
        elem_vals: &[Value],
        span: Span,
    ) -> Result<Value, CranelispError> {
        let vec_new_id = self
            .ctx
            .vec_new_func_id
            .ok_or_else(|| CranelispError::CodegenError {
                message: "runtime/vec_new not declared (need declare_intrinsics)".into(),
                location: ErrorLocation::from_span(span),
            })?;

        let len = elem_vals.len() as i64;

        // Call runtime/vec_new(len) — allocates Vec struct + data buffer with len capacity.
        let len_val = self.builder.ins().iconst(types::I64, len);
        let vec_new_ref = self
            .module
            .declare_func_in_func(vec_new_id, self.builder.func);
        let call = self.builder.ins().call(vec_new_ref, &[len_val]);
        let vec_ptr = self.builder.inst_results(call)[0];

        // Load data_ptr from the Vec struct.
        let data_ptr = heap::heap_load(&mut self.builder, vec_ptr, VEC_DATA_PTR_OFFSET); // data_ptr: i64 (ptr-width)

        // Store each owned element into the data buffer at data_ptr + i * 8;
        // the vector takes each element's reference.
        for (i, &val) in elem_vals.iter().enumerate() {
            heap::heap_store(&mut self.builder, val, data_ptr, (i * 8) as i32);
        }

        // Set len = number of elements.
        let len_i64 = self.builder.ins().iconst(types::I64, len);
        heap::heap_store(&mut self.builder, len_i64, vec_ptr, VEC_LEN_OFFSET);

        Ok(vec_ptr)
    }

    /// Compile a Vec operation inline over owned operands. Returns `Some(val)`
    /// if handled. Every operation consumes its vector: a read releases it
    /// after reading, and a copy-on-write update owns it (rule U2).
    pub(crate) fn compile_vec_op(
        &mut self,
        name: &str,
        args: &[MonoExpr],
        arg_vals: &[Value],
        span: Span,
    ) -> Result<Option<Value>, CranelispError> {
        let arity_matches = matches!(
            (name, args.len()),
            ("vec-get", 2) | ("vec-set", 3) | ("vec-push", 2) | ("vec-len", 1)
        );
        if !arity_matches {
            return Ok(None);
        }
        let elem_type = self.vec_elem_type(&args[0]);
        let vec_val = arg_vals[0];
        let result = match name {
            "vec-len" => {
                let len = heap::heap_load(&mut self.builder, vec_val, VEC_LEN_OFFSET);
                self.release_vec(vec_val, &elem_type, span)?;
                len
            }
            "vec-get" => {
                let result = self.robust_result(&primitive_key(name), span)?;
                let elem_category = self.elem_category(&elem_type, span)?;
                // The core duplicates the element before the vector is
                // released, so the element survives a last-reference teardown.
                let got = emit_vec_get_core(
                    &mut self.builder,
                    self.module,
                    result,
                    elem_category,
                    vec_val,
                    arg_vals[1],
                    span,
                )?;
                self.release_vec(vec_val, &elem_type, span)?;
                got
            }
            "vec-set" => {
                let result = self.robust_result(&primitive_key(name), span)?;
                let element = self.element_policy(&elem_type, span)?;
                emit_vec_set_cow_core(
                    &mut self.builder,
                    self.module,
                    VecSetCow {
                        vec_val,
                        idx_val: arg_vals[1],
                        new_val: arg_vals[2],
                        element,
                        result,
                    },
                    span,
                )?
            }
            _ => {
                let element = self.element_policy(&elem_type, span)?;
                emit_vec_push_cow_core(
                    &mut self.builder,
                    self.module,
                    vec_val,
                    arg_vals[1],
                    element,
                    span,
                )?
            }
        };
        Ok(Some(result))
    }

    /// The result constructors and allocator of the robust primitive at
    /// `primitive`.
    fn robust_result(
        &self,
        primitive: &FQSymbol,
        span: Span,
    ) -> Result<RobustResult, CranelispError> {
        let alloc = self
            .ctx
            .alloc_func_id
            .ok_or_else(|| CranelispError::CodegenError {
                message: "runtime/alloc not declared (need declare_intrinsics)".into(),
                location: ErrorLocation::from_span(span),
            })?;
        Ok(RobustResult {
            sum: self.ctx.robust_sum_at(primitive, span)?,
            alloc,
        })
    }

    /// Release an owned vector through its rc-checked teardown.
    fn release_vec(
        &mut self,
        vec_val: Value,
        elem_type: &Option<ConcreteType>,
        span: Span,
    ) -> Result<(), CranelispError> {
        let release = self.element_release(elem_type, span)?;
        emit_vec_rc_dec_with_drop(&mut self.builder, self.module, vec_val, release, span)
    }

    /// The element type's teardown: counted, with its canonical release
    /// adapter, exactly when the element type owns heap.
    fn element_release(
        &mut self,
        elem_type: &Option<ConcreteType>,
        span: Span,
    ) -> Result<ElementRelease, CranelispError> {
        let Some(ty) = elem_type else {
            return Err(missing_element_type("release", span));
        };
        Ok(
            match self.glue.request_vec_elem_adapter(
                self.module,
                self.ctx.symbol_tables,
                ty,
                span,
            )? {
                None => ElementRelease::Scalar,
                Some(release) => ElementRelease::Counted(release),
            },
        )
    }

    /// The element policy of a copy-on-write site. The retain adapter guards
    /// a bare nullary tag exactly when the element type's values may be one.
    fn element_policy(
        &mut self,
        elem_type: &Option<ConcreteType>,
        span: Span,
    ) -> Result<ElementPolicy, CranelispError> {
        let category = self.elem_category(elem_type, span)?;
        Ok(match self.element_release(elem_type, span)? {
            ElementRelease::Scalar => ElementPolicy::Scalar,
            ElementRelease::Counted(release) => ElementPolicy::Counted {
                retain: self.build_elem_inc_fn(matches!(category, HeapCategory::Mixed), span)?,
                release,
            },
        })
    }

    // --- Helpers ---

    /// Extract the element type from a Vec expression's concrete type.
    ///
    /// `pub(crate)`: also read by `control_flow::fn_as_value::compile_auto_curry`
    /// to recover the element type from the applied Vec argument on the
    /// curried-vec-query path (§12.7).
    pub(crate) fn vec_elem_type(&self, vec_expr: &MonoExpr) -> Option<ConcreteType> {
        if let ConcreteType::ADT(fqtn, args) = vec_expr.ty()
            && heap::AbiLayoutType::of(fqtn) == Some(heap::AbiLayoutType::Vec)
            && args.len() == 1
        {
            return Some(args[0].clone());
        }
        None
    }

    /// The heap category of the element type, which an element increment
    /// needs; a missing element type is a located refusal.
    fn elem_category(
        &self,
        elem_type: &Option<ConcreteType>,
        span: Span,
    ) -> Result<HeapCategory, CranelispError> {
        let Some(ty) = elem_type else {
            return Err(missing_element_type("increment", span));
        };
        self.heap_category(ty, span)
    }

    /// Build a standalone inc function: `(val: i64) -> i64`.
    ///
    /// If `guarded` is true, guards against bare nullary tags.
    /// Returns a cached FuncId if this function was already built.
    fn build_elem_inc_fn(
        &mut self,
        guarded: bool,
        span: Span,
    ) -> Result<cranelift_module::FuncId, CranelispError> {
        let name =
            crate::compiler::local_function_name(crate::compiler::LocalFunction::VecElemInc {
                guarded,
            });

        // Check if this function was already built (e.g., by a previous module).
        // declare_function is idempotent — it returns the existing FuncId if the
        // signature matches. We only need to skip define_function to avoid the
        // DuplicateDefinition error from Cranelift.
        if let Some(cranelift_module::FuncOrDataId::Func(existing_id)) = self.module.get_name(&name)
        {
            return Ok(existing_id);
        }

        let mut sig = self.module.make_signature();
        sig.params.push(AbiParam::new(types::I64));
        sig.returns.push(AbiParam::new(types::I64));

        let func_id = self
            .module
            .declare_function(&name, Linkage::Local, &sig)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to declare elem inc fn: {e}"),
                location: ErrorLocation::from_span(span),
            })?;

        let mut ctx = self.module.make_context();
        let mut func_ctx = FunctionBuilderContext::new();
        ctx.func.signature = sig;

        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut func_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);

        let val = builder.block_params(entry)[0];

        emit_elem_inc_body(&mut builder, self.module, val, guarded);
        builder.finalize();

        self.module
            .define_function(func_id, &mut ctx)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to define elem inc fn: {e}"),
                location: ErrorLocation::from_span(span),
            })?;

        Ok(func_id)
    }

    /// Inline-emit a vec-query op (`vec-get` / `vec-set` / `vec-push`) into a
    /// GENERATED WRAPPER body (fn-as-value / auto-curry / trait-method-value —
    /// `control_flow::fn_as_value`). These primitives-table entries are
    /// `PrimitiveBody::Inline` — inline-dispatched with **no GOT slot** by
    /// construction (S102 FIXME 0476: no extern body can exist because a single
    /// monomorphic body cannot know the element's heap category), so the wrapper
    /// MUST synthesize this inline emission rather than dispatch through a slot
    /// (`design/backend/ownership-codegen.md` §12.7 — the S100 SIGSEGV defect).
    ///
    /// Every wrapper param arrives OWNED (consuming closure protocol), the same
    /// as at a static site, so the emission is the static lowering's:
    ///
    /// - `vec-get` — the robust read, then the rc-checked release of the
    ///   consumed Vec.
    /// - `vec-len` — length load, then the same release.
    /// - `vec-set` / `vec-push` — the element transfers into the Vec and the
    ///   source is owned, so the shared cores' `rc == 1` probe decides.
    ///
    /// `primitive` is the key of the inline entry; its declaration gives the
    /// result constructors of `vec-get` and `vec-set`.
    ///
    /// `elem_type` is the per-site element type plumbed from the value-use
    /// site's concrete `Fn` type (or from the applied Vec argument on the
    /// auto-curry path). Element release refuses an absent type rather than
    /// treating it as a known scalar that needs no element disposer.
    pub(crate) fn emit_vec_query_into(
        &mut self,
        builder: &mut FunctionBuilder,
        primitive: &FQSymbol,
        params: &[Value],
        elem_type: &Option<ConcreteType>,
        span: Span,
    ) -> Result<Value, CranelispError> {
        let name = primitive.symbol.as_ref();
        match (name, params.len()) {
            ("vec-len", 1) => {
                let release = self.element_release(elem_type, span)?;
                let len = heap::heap_load(builder, params[0], VEC_LEN_OFFSET);
                emit_vec_rc_dec_with_drop(builder, self.module, params[0], release, span)?;
                Ok(len)
            }
            ("vec-get", 2) => {
                let result = self.robust_result(primitive, span)?;
                let release = self.element_release(elem_type, span)?;
                let elem_category = self.elem_category(elem_type, span)?;
                let got = emit_vec_get_core(
                    builder,
                    self.module,
                    result,
                    elem_category,
                    params[0],
                    params[1],
                    span,
                )?;
                // Release the consumed (owned) Vec — rc-checked, and AFTER the
                // element inc inside the core, so the element survives a
                // last-reference Vec teardown.
                emit_vec_rc_dec_with_drop(builder, self.module, params[0], release, span)?;
                Ok(got)
            }
            ("vec-set", 3) => {
                let result = self.robust_result(primitive, span)?;
                // Wrapper / curry body: params arrive OWNED (consuming-closure
                // protocol), so the copy branch releases the source Vec's owned
                // reference (§13.3 Ruling 2 — the FIXME-0474 cure).
                let element = self.element_policy(elem_type, span)?;
                emit_vec_set_cow_core(
                    builder,
                    self.module,
                    VecSetCow {
                        vec_val: params[0],
                        idx_val: params[1],
                        new_val: params[2],
                        element,
                        result,
                    },
                    span,
                )
            }
            ("vec-push", 2) => {
                // Wrapper / curry body: params arrive owned — release the source
                // on the copy branch (§13.3 Ruling 2).
                let element = self.element_policy(elem_type, span)?;
                emit_vec_push_cow_core(builder, self.module, params[0], params[1], element, span)
            }
            _ => Err(CranelispError::CodegenError {
                message: format!(
                    "vec-query wrapper: unexpected op/arity {name}/{}",
                    params.len()
                ),
                location: ErrorLocation::from_span(span),
            }),
        }
    }
}

// ---------------------------------------------------------------------------
// Free functions
// ---------------------------------------------------------------------------

/// A Vec element operation reached with no element type: the Vec's type
/// carries no argument, which no concrete Vec type does.
fn missing_element_type(operation: &str, span: Span) -> CranelispError {
    CranelispError::CodegenError {
        message: format!(
            "Vec element {operation} reached a missing element type; canonical drop glue \
             requires a concrete type"
        ),
        location: ErrorLocation::from_span(span),
    }
}

/// The one Vec index guard (`design/backend/backend.md` §7.2). Loads the
/// length and branches an index below zero or not below the length to the
/// returned out-of-range block, which is sealed and empty. Leaves the builder
/// in the in-range block, so everything the caller emits next is dominated by
/// the comparison.
fn emit_vec_index_guard(builder: &mut FunctionBuilder, vec_val: Value, idx_val: Value) -> Block {
    let len = heap::heap_load(builder, vec_val, VEC_LEN_OFFSET);
    let zero = builder.ins().iconst(types::I64, 0);
    let neg_check = builder.ins().icmp(IntCC::SignedLessThan, idx_val, zero);
    let bounds_check = builder
        .ins()
        .icmp(IntCC::SignedGreaterThanOrEqual, idx_val, len);
    let out_of_bounds = builder.ins().bor(neg_check, bounds_check);

    let in_range = builder.create_block();
    let out_of_range = builder.create_block();
    builder
        .ins()
        .brif(out_of_bounds, out_of_range, &[], in_range, &[]);
    builder.seal_block(out_of_range);

    builder.switch_to_block(in_range);
    builder.seal_block(in_range);
    out_of_range
}

/// Shared emission core for the robust `vec-get`: in range, the element is
/// loaded, duplicated per `elem_category` and moved into a fresh success
/// node; out of range, the failure tag. The arms join, and the builder is
/// left after the join.
///
/// Builder-parameterized (the `emit_adt_construct_into` precedent) so ONE body
/// serves both the statically-resolved inline site (`compile_vec_op`, over
/// `self.builder`) and the §12.7 fn-as-value / auto-curry wrapper bodies
/// (`emit_vec_query_into`), which build in a separate Cranelift context.
/// Consuming the Vec is the CALLER's, after the join.
pub(crate) fn emit_vec_get_core<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    result: RobustResult,
    elem_category: HeapCategory,
    vec_val: Value,
    idx_val: Value,
    span: Span,
) -> Result<Value, CranelispError> {
    let out_of_range = emit_vec_index_guard(builder, vec_val, idx_val);
    let join = builder.create_block();
    builder.append_block_param(join, types::I64);

    let data_ptr = heap::heap_load(builder, vec_val, VEC_DATA_PTR_OFFSET);
    let eight = builder.ins().iconst(types::I64, 8);
    let byte_offset = builder.ins().imul(idx_val, eight);
    let elem_addr = builder.ins().iadd(data_ptr, byte_offset);
    let elem = builder
        .ins()
        .load(types::I64, MemFlags::trusted(), elem_addr, 0);

    // The node owns its own reference to the element, independent of the
    // vector, which its reader then releases.
    match elem_category {
        HeapCategory::AlwaysHeap => {
            heap::emit_rc_inc(builder, module, elem);
        }
        HeapCategory::Mixed => {
            heap::emit_rc_inc_guarded(builder, module, elem);
        }
        HeapCategory::NeverHeap => {}
    }
    let success = emit_adt_construct_into(
        builder,
        module,
        Some(result.alloc),
        result.sum.success_tag,
        Construct::fields(&[elem]),
        span,
    )?;
    builder.ins().jump(join, &[success]);

    builder.switch_to_block(out_of_range);
    let failure = emit_failure(builder, module, result, span)?;
    builder.ins().jump(join, &[failure]);

    builder.switch_to_block(join);
    builder.seal_block(join);
    Ok(builder.block_params(join)[0])
}

/// The failure value of a robust form: its sum's field-less failure
/// constructor, built as the sum's case says.
fn emit_failure<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    result: RobustResult,
    span: Span,
) -> Result<Value, CranelispError> {
    emit_adt_construct_into(
        builder,
        module,
        Some(result.alloc),
        result.sum.failure_tag,
        Construct::fieldless(result.sum.repr),
        span,
    )
}

/// The only lowering of `vec-set`: the index guard, then, in range, the
/// `rc == 1` probe. The in-place arm releases the old element, stores the new
/// one and keeps the same Vec; the copy arm calls the element policy's copy
/// entry, which retains only the elements it keeps, then releases the source.
/// The updated Vec moves into a fresh success node. Out of range, the source
/// and the new element are released and the result is the failure tag. The
/// copy entries have no out-of-range behaviour to rely on, so the guard must
/// dominate their call.
///
/// Builder-parameterized for the static site and the §12.7 wrapper emission.
/// The new element is owned, so both in-range arms store it without an
/// increment.
pub(crate) fn emit_vec_set_cow_core<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    op: VecSetCow,
    span: Span,
) -> Result<Value, CranelispError> {
    let VecSetCow {
        vec_val,
        idx_val,
        new_val,
        element,
        result,
    } = op;

    let out_of_range = emit_vec_index_guard(builder, vec_val, idx_val);
    let done = builder.create_block();
    builder.append_block_param(done, types::I64);

    let in_place = |builder: &mut FunctionBuilder, module: &mut M| {
        emit_vec_set_in_place(
            builder,
            module,
            vec_val,
            idx_val,
            new_val,
            element.release(),
        )
    };
    let copy = |builder: &mut FunctionBuilder, module: &mut M| match element {
        ElementPolicy::Scalar => emit_intrinsic_value(
            builder,
            module,
            "vec-set-copy-scalar",
            &[vec_val, idx_val, new_val],
            span,
        ),
        ElementPolicy::Counted { retain, .. } => {
            let retain = function_address(builder, module, retain);
            emit_intrinsic_value(
                builder,
                module,
                "vec-set-copy-counted",
                &[vec_val, idx_val, new_val, retain],
                span,
            )
        }
    };

    let rc = heap::heap_load(builder, vec_val, HeapHeader::RC_OFFSET);
    let one = builder.ins().iconst(types::I64, 1);
    let is_unique = builder.ins().icmp(IntCC::Equal, rc, one);

    let mutate_block = builder.create_block();
    let copy_block = builder.create_block();
    let merge_block = builder.create_block();
    builder.append_block_param(merge_block, types::I64);

    builder
        .ins()
        .brif(is_unique, mutate_block, &[], copy_block, &[]);

    builder.switch_to_block(mutate_block);
    builder.seal_block(mutate_block);
    in_place(builder, module);
    builder.ins().jump(merge_block, &[vec_val]);

    builder.switch_to_block(copy_block);
    builder.seal_block(copy_block);
    // Increment-II reuse tally (§6.5): the copy arm cannot reuse (rc>1) — a
    // reuse MISS. Gated on `CRANELISP_RC_STATS` (off ⇒ no emitted IR).
    heap::emit_rc_stat_call_gated(builder, module, "runtime/reuse_miss");
    let copy_result = copy(builder, module)?;
    // The source is released AFTER the copy retained the elements it shares,
    // so a last-reference teardown cannot free an element the copy holds.
    emit_vec_rc_dec_with_drop(builder, module, vec_val, element.release(), span)?;
    builder.ins().jump(merge_block, &[copy_result]);

    builder.switch_to_block(merge_block);
    builder.seal_block(merge_block);
    let updated = builder.block_params(merge_block)[0];
    let success = emit_adt_construct_into(
        builder,
        module,
        Some(result.alloc),
        result.sum.success_tag,
        Construct::fields(&[updated]),
        span,
    )?;
    builder.ins().jump(done, &[success]);

    builder.switch_to_block(out_of_range);
    emit_vec_rc_dec_with_drop(builder, module, vec_val, element.release(), span)?;
    emit_element_release(builder, module, element.release(), new_val);
    let failure = emit_failure(builder, module, result, span)?;
    builder.ins().jump(done, &[failure]);

    builder.switch_to_block(done);
    builder.seal_block(done);
    Ok(builder.block_params(done)[0])
}

/// Release one element through its type's canonical release adapter; a scalar
/// element needs none.
fn emit_element_release<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    elem_release: ElementRelease,
    value: Value,
) {
    if let ElementRelease::Counted(release) = elem_release {
        let release_ref = module.declare_func_in_func(release, builder.func);
        builder.ins().call(release_ref, &[value]);
    }
}

/// The `vec-set` in-place arm: release the old element through its type's
/// canonical release and store the new one in the uniquely held buffer.
fn emit_vec_set_in_place<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    vec_val: Value,
    idx_val: Value,
    new_val: Value,
    elem_release: ElementRelease,
) {
    // Increment-II reuse tally (§6.5): the in-place arm reuses the owned buffer
    // (a reuse HIT, taken only when the caller's runtime `rc == 1` probe
    // selected this arm).
    // Runtime tally gated on the codegen-time `CRANELISP_RC_STATS` switch (off ⇒
    // no emitted IR).
    heap::emit_rc_stat_call_gated(builder, module, "runtime/reuse_hit");

    let data_ptr = heap::heap_load(builder, vec_val, VEC_DATA_PTR_OFFSET);
    let eight = builder.ins().iconst(types::I64, 8);
    let byte_off = builder.ins().imul(idx_val, eight);
    let elem_addr = builder.ins().iadd(data_ptr, byte_off);
    let old_elem = builder
        .ins()
        .load(types::I64, MemFlags::trusted(), elem_addr, 0);

    emit_element_release(builder, module, elem_release, old_elem);

    builder
        .ins()
        .store(MemFlags::trusted(), new_val, elem_addr, 0);
}

/// Shared emission core for the `vec-push` COW path: rc==1 → len<cap fast
/// store / `vec-push-grow`; rc>1 → the element policy's push-copy entry.
///
/// Builder-parameterized single source (Principle 7) for the static site and
/// the §12.7 wrapper emission. The source and the new element are owned.
pub(crate) fn emit_vec_push_cow_core<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    vec_val: Value,
    new_val: Value,
    element: ElementPolicy,
    span: Span,
) -> Result<Value, CranelispError> {
    // The runtime `rc == 1` probe is the uniqueness check (rule U2).
    let rc = heap::heap_load(builder, vec_val, HeapHeader::RC_OFFSET);
    let one = builder.ins().iconst(types::I64, 1);
    let is_unique = builder.ins().icmp(IntCC::Equal, rc, one);

    let unique_block = builder.create_block();
    let copy_block = builder.create_block();
    let merge_block = builder.create_block();
    builder.append_block_param(merge_block, types::I64);

    builder
        .ins()
        .brif(is_unique, unique_block, &[], copy_block, &[]);

    // Unique path: check if len < cap.
    builder.switch_to_block(unique_block);
    builder.seal_block(unique_block);

    // Increment-II reuse tally (§6.5): the unique (rc==1) arm reuses the owned
    // Vec struct — whether the fast in-place store or the grow realloc — a reuse
    // HIT. Gated on `CRANELISP_RC_STATS` (off ⇒ no emitted IR).
    heap::emit_rc_stat_call_gated(builder, module, "runtime/reuse_hit");

    let len = heap::heap_load(builder, vec_val, VEC_LEN_OFFSET);
    let cap = heap::heap_load(builder, vec_val, VEC_CAP_OFFSET);
    let has_capacity = builder.ins().icmp(IntCC::SignedLessThan, len, cap);

    let fast_block = builder.create_block();
    let grow_block = builder.create_block();

    builder
        .ins()
        .brif(has_capacity, fast_block, &[], grow_block, &[]);

    // Fast path: store at data[len], increment len.
    builder.switch_to_block(fast_block);
    builder.seal_block(fast_block);

    let data_ptr = heap::heap_load(builder, vec_val, VEC_DATA_PTR_OFFSET);
    let eight = builder.ins().iconst(types::I64, 8);
    let byte_off = builder.ins().imul(len, eight);
    let elem_addr = builder.ins().iadd(data_ptr, byte_off);
    builder
        .ins()
        .store(MemFlags::trusted(), new_val, elem_addr, 0);

    // Increment len.
    let new_len = builder.ins().iadd_imm(len, 1);
    heap::heap_store(builder, new_len, vec_val, VEC_LEN_OFFSET);

    builder.ins().jump(merge_block, &[vec_val]);

    // Grow path: call vec-push-grow extern.
    builder.switch_to_block(grow_block);
    builder.seal_block(grow_block);
    let grow_result =
        emit_intrinsic_value(builder, module, "vec-push-grow", &[vec_val, new_val], span)?;
    builder.ins().jump(merge_block, &[grow_result]);

    // Copy path: the element policy's push-copy entry.
    builder.switch_to_block(copy_block);
    builder.seal_block(copy_block);
    // Increment-II reuse tally (§6.5): the copy arm cannot reuse (rc>1) — a
    // reuse MISS. Gated on `CRANELISP_RC_STATS` (off ⇒ no emitted IR).
    heap::emit_rc_stat_call_gated(builder, module, "runtime/reuse_miss");
    let copy_result = match element {
        ElementPolicy::Scalar => emit_intrinsic_value(
            builder,
            module,
            "vec-push-copy-scalar",
            &[vec_val, new_val],
            span,
        )?,
        ElementPolicy::Counted { retain, .. } => {
            let retain = function_address(builder, module, retain);
            emit_intrinsic_value(
                builder,
                module,
                "vec-push-copy-counted",
                &[vec_val, new_val, retain],
                span,
            )?
        }
    };
    emit_vec_rc_dec_with_drop(builder, module, vec_val, element.release(), span)?;
    builder.ins().jump(merge_block, &[copy_result]);

    // Merge.
    builder.switch_to_block(merge_block);
    builder.seal_block(merge_block);
    Ok(builder.block_params(merge_block)[0])
}

/// Emit an RC dec on a Vec value that properly tears down the Vec on rc=0.
///
/// Unlike `heap::emit_rc_dec` (which calls `runtime/dealloc` on the Vec struct,
/// leaking the data buffer and element refs), this emits:
///
/// ```text
/// old_rc = atomic_rmw(Sub, vec + RC_OFFSET, 1, Release)
/// if old_rc == 1:
///     fence(Acquire)
///     runtime/vec_drop_scalar(vec)            // a scalar element, or
///     runtime/vec_drop_counted(vec, release)  // each element released
/// ```
///
/// The teardown entries are unconditional, so they sit behind the rc gate.
pub(crate) fn emit_vec_rc_dec_with_drop<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    vec_val: Value,
    release: ElementRelease,
    span: Span,
) -> Result<(), CranelispError> {
    use cranelift_codegen::ir::AtomicRmwOp;

    let cont_block = builder.create_block();

    // §15 row 6 (tier-3 category-B): route the Vec-aware dec through the shared
    // `CRANELISP_RC_DEC_CHECK` seam so the DEC_CHECK lane sees the COW copy-branch
    // source release + every vec teardown/scope-exit dec — not only the header-dec
    // inline. Off by default ⇒ no emitted call ⇒ byte-identical codegen.
    crate::heap::emit_rc_dec_check_gated(builder, module, vec_val);

    // Dec RC — atomic_rmw, or the plain load/isub/store arm under the
    // `CRANELISP_NONATOMIC_RC` probe, whose pre-decrement value stands in for
    // the atomic_rmw's returned old value.
    let rc_addr = builder
        .ins()
        .iadd_imm(vec_val, i64::from(HeapHeader::RC_OFFSET));
    let one = builder.ins().iconst(types::I64, 1);
    let old_rc = if crate::heap::use_nonatomic_arm() {
        let cur = builder
            .ins()
            .load(types::I64, MemFlags::trusted(), rc_addr, 0);
        let new = builder.ins().isub(cur, one);
        builder.ins().store(MemFlags::trusted(), new, rc_addr, 0);
        cur
    } else {
        builder.ins().atomic_rmw(
            types::I64,
            MemFlags::trusted(),
            AtomicRmwOp::Sub,
            rc_addr,
            one,
        )
    };

    // Branch: if old_rc == 1 (last reference), tear the vector down.
    let cmp = builder.ins().icmp(IntCC::Equal, old_rc, one);
    let drop_block = builder.create_block();
    builder.ins().brif(cmp, drop_block, &[], cont_block, &[]);

    // Drop path: Acquire fence, then the teardown entry.
    builder.switch_to_block(drop_block);
    builder.seal_block(drop_block);
    builder.ins().fence();

    match release {
        ElementRelease::Scalar => {
            emit_intrinsic_call(builder, module, "runtime/vec_drop_scalar", &[vec_val], span)?;
        }
        ElementRelease::Counted(release) => {
            let release = function_address(builder, module, release);
            emit_intrinsic_call(
                builder,
                module,
                "runtime/vec_drop_counted",
                &[vec_val, release],
                span,
            )?;
        }
    }

    builder.ins().jump(cont_block, &[]);

    builder.switch_to_block(cont_block);
    builder.seal_block(cont_block);
    Ok(())
}

/// Emit the complete `(val: i64) -> i64` Vec element-retain adapter body.
/// `build_elem_inc_fn` owns declaration and definition; this body shares the
/// canonical guarded increment with ordinary inline Vec sites.
fn emit_elem_inc_body<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    val: Value,
    guarded: bool,
) {
    if guarded {
        heap::emit_rc_inc_guarded(builder, module, val);
    } else {
        heap::emit_rc_inc(builder, module, val);
    }
    builder.ins().return_(&[val]);
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod element_release_tests;

#[cfg(test)]
mod guard_convergence_tests;

#[cfg(test)]
mod index_guard_tests;

#[cfg(test)]
mod entry_selection_tests;

#[cfg(test)]
mod robust_tests;
