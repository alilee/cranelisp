// Par-bind codegen: IO scheduling node emission.
//
// Compiles an `Expr::ParBind` into the documented IO-tree structure (a Par
// node holding N `(branch, result_disposer)` pairs, wrapped by a Bind node
// linking Par to a continuation closure). The continuation closure is built
// here and nowhere else. See `design/backend/io-scheduling.md §4`.

use cranelift::prelude::*;
use cranelift_module::{Linkage, Module};

use cranelisp_types::{ConcreteType, CranelispError, ErrorLocation, MonoExpr, Span, Symbol};

use crate::heap;
use cranelisp_intrinsics::alloc::{HeapAdt, HeapClosure};

use super::FnCompiler;
use crate::compiler::ownership_plan::{CaptureEntry, Intro};

impl<'a, M: Module, C, L> FnCompiler<'a, M, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    /// Compile an `Expr::ParBind` — emit Par node + continuation closure + Bind node.
    ///
    /// ParBind bindings are semantically independent (no binding references
    /// another). This method compiles them into an IO tree structure:
    ///
    /// 1. Compile each binding's IO expression and derive its result disposer
    /// 2. Allocate a Par node containing all `(branch, disposer)` pairs
    /// 3. Build a continuation closure that unpacks results and evaluates body
    /// 4. Allocate a Bind node linking Par → continuation
    ///
    /// The trampoline dispatches Par branches concurrently (with resource token
    /// serialization), collects results into an alloc_with_rc buffer, and calls
    /// the continuation with the buffer pointer.
    ///
    /// RC lifecycle follows constructor convention (Decision 20): ownership
    /// transfer, no inc on store. IO expressions at rc=1 transfer into Par;
    /// continuation at rc=1 transfers into Bind.
    ///
    /// See design/backend/io-scheduling.md §4 for the full algorithm.
    pub(crate) fn compile_par_bind(
        &mut self,
        node: &MonoExpr,
        bindings: &[(Symbol, MonoExpr)],
        body: &MonoExpr,
        span: Span,
    ) -> Result<Value, CranelispError> {
        let alloc_id = self
            .ctx
            .alloc_func_id
            .ok_or_else(|| CranelispError::CodegenError {
                message: "runtime/alloc not declared (need declare_intrinsics)".into(),
                location: ErrorLocation::from_span(span),
            })?;

        let n = bindings.len();
        let saved_tail = self.in_tail_position;
        self.in_tail_position = false;

        // Phase 1: each binding's result disposer, then the binding
        // expressions, evaluated as this node's operands.
        let disposers = bindings
            .iter()
            .map(|(_, val_expr)| self.result_disposer_for_io_expr(val_expr, span))
            .collect::<Result<Vec<_>, _>>()?;
        let io_vals: Vec<(Value, Value)> = self
            .compile_operands(node)?
            .values
            .into_iter()
            .zip(disposers)
            .collect();

        // Phase 2: Allocate Par node.
        // Layout: [header(16) | tag=3(8) | count(8)
        //          | (branch_0, disposer_0) | ... | (branch_N-1, disposer_N-1)]
        // Payload size = tag(8) + count(8) + N*(branch + disposer).
        let par_payload_size = (8 + 8 + n * 16) as i64;
        let par_ptr = heap::emit_alloc(&mut self.builder, self.module, alloc_id, par_payload_size);

        let tag_val = self
            .builder
            .ins()
            .iconst(types::I64, cranelisp_platform::IO_TAG_PAR);
        heap::heap_store(&mut self.builder, tag_val, par_ptr, HeapAdt::TAG_OFFSET);

        // Store count at offset 24.
        let count_val = self.builder.ins().iconst(types::I64, n as i64);
        heap::heap_store(
            &mut self.builder,
            count_val,
            par_ptr,
            HeapAdt::field_offset(0),
        );

        // Store `(branch IO pointer, result disposer)` pairs from offset 32.
        // No RC inc — ownership transfer (constructor convention, Decision 20).
        for (i, &(io_val, result_disposer)) in io_vals.iter().enumerate() {
            heap::heap_store(
                &mut self.builder,
                io_val,
                par_ptr,
                HeapAdt::field_offset(1 + i * 2),
            );
            heap::heap_store(
                &mut self.builder,
                result_disposer,
                par_ptr,
                HeapAdt::field_offset(2 + i * 2),
            );
        }

        // Phase 3: Build the continuation closure, which captures the body's
        // free names as the plan classified them at this point.
        let captures = self.plan.captures(node).map(<[_]>::to_vec).ok_or_else(|| {
            CranelispError::CodegenError {
                message: "internal invariant violation: a par-bind has no planned captures".into(),
                location: ErrorLocation::from_span(span),
            }
        })?;
        let cont_ptr = self.compile_par_bind_continuation(&captures, bindings, body, span)?;

        // Phase 4: the Par buffer is a runtime-private carrier whose per-slot
        // disposal is already owned by the Par runner, so this Bind edge has no
        // language-value disposer.
        let no_buffer_disposer = self.builder.ins().iconst(types::I64, 0);
        let bind_ptr = self.emit_bind_node(par_ptr, cont_ptr, no_buffer_disposer, span)?;

        // No RC inc on par_ptr or cont_ptr — ownership transfer (Decision 20).

        self.in_tail_position = saved_tail;
        Ok(bind_ptr)
    }

    /// Build the continuation closure for a ParBind expression.
    ///
    /// The continuation is a closure with signature:
    ///   `extern "C" fn(env_ptr: i64, results_ptr: i64) -> i64`
    ///
    /// It loads N results from results_ptr (an alloc_with_rc buffer) at
    /// offsets FIELD_0_OFFSET + i*8 (24, 32, 40, ...), binds them to the
    /// corresponding names, compiles the body, dec's the results buffer,
    /// and returns the body result (an IO tree pointer).
    ///
    /// Returns the closure base pointer (rc=1).
    fn compile_par_bind_continuation(
        &mut self,
        capture_entries: &[CaptureEntry],
        bindings: &[(Symbol, MonoExpr)],
        body: &MonoExpr,
        span: Span,
    ) -> Result<Value, CranelispError> {
        let captures: Vec<Symbol> = capture_entries.iter().map(|e| e.name.clone()).collect();

        // Declare the continuation function.
        // Signature: (env_ptr: i64, results_ptr: i64) -> i64
        // Mono-discriminated span name (FIXME 0347 defect 1).
        let disc = self.inner_fn_discriminator();
        let cont_name =
            crate::compiler::local_function_name(crate::compiler::LocalFunction::ParContinuation {
                disc: &disc,
                span,
            });
        let mut sig = self.module.make_signature();
        sig.params.push(AbiParam::new(types::I64)); // env_ptr
        sig.params.push(AbiParam::new(types::I64)); // results_ptr
        sig.returns.push(AbiParam::new(types::I64));

        let cont_func_id = self
            .module
            .declare_function(&cont_name, Linkage::Local, &sig)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to declare par-bind continuation: {e}"),
                location: ErrorLocation::from_span(span),
            })?;

        // Define the continuation function body.
        self.define_par_cont_body(cont_func_id, &captures, bindings, body, sig, span)?;

        // Allocate the continuation closure at the call site.
        self.alloc_par_cont_closure(cont_func_id, capture_entries, span)
    }

    /// Define the par-bind continuation function body in a separate Cranelift
    /// context. Loads captures from `env_ptr`, loads the N results from
    /// `results_ptr` and binds them to the binding names, compiles `body`, decs
    /// the results buffer, and returns the body result.
    fn define_par_cont_body(
        &mut self,
        cont_func_id: cranelift_module::FuncId,
        captures: &[Symbol],
        bindings: &[(Symbol, MonoExpr)],
        body: &MonoExpr,
        sig: cranelift::codegen::ir::Signature,
        span: Span,
    ) -> Result<(), CranelispError> {
        // Compile the continuation body using a separate Cranelift context.
        {
            let mut inner_ctx = self.module.make_context();
            let mut inner_func_ctx = FunctionBuilderContext::new();

            // Signature: (env_ptr, results_ptr) -> i64
            inner_ctx.func.signature = sig;

            let mut builder = FunctionBuilder::new(&mut inner_ctx.func, &mut inner_func_ctx);
            let entry_block = builder.create_block();
            builder.append_block_params_for_function_params(entry_block);
            builder.switch_to_block(entry_block);
            builder.seal_block(entry_block);

            let block_params = builder.block_params(entry_block).to_vec();
            let env_ptr = block_params[0];
            let results_ptr = block_params[1];

            // The captures' types, read from the ENCLOSING environment before
            // the inner compiler takes this compiler's module borrow.
            let capture_types: Vec<ConcreteType> = captures
                .iter()
                .map(|cap_name| self.capture_type(cap_name, span))
                .collect::<Result<_, _>>()?;

            // The binding names are the continuation's own parameters.
            let binding_names: Vec<Symbol> = bindings.iter().map(|(n, _)| n.clone()).collect();
            let plan = Self::plan_body(body, &binding_names, captures, "par-bind continuation")?;
            let mut inner = FnCompiler::inner(
                builder,
                self.module,
                self.ctx.clone(),
                self.census.clone(),
                self.frame_span,
                self.glue,
                0, // fn_param_count=0: binding names come from results buffer
                plan,
            );

            // Load captured variables from env_ptr at CAPTURES_START + i*8.
            for (i, cap_name) in captures.iter().enumerate() {
                let cap_val =
                    heap::heap_load(&mut inner.builder, env_ptr, HeapClosure::capture_offset(i));
                // The capture ENVIRONMENT, not a scope frame
                // (`binding-scope.md` §3.2) — which is also what makes a
                // capture ineligible for last-use transfer.
                inner.bind_capture(cap_name, cap_val, capture_types[i].clone());
            }

            // Load the N results from results_ptr at `HeapAdt::field_offset(i)`.
            // Each binder takes its result's reference; the buffer itself is
            // released below.
            inner.push_scope();
            for (i, (name, val_expr)) in bindings.iter().enumerate() {
                let result_val =
                    heap::heap_load(&mut inner.builder, results_ptr, HeapAdt::field_offset(i));
                // The binder's type is the IO's payload type.
                let inner_ty = match val_expr.ty() {
                    ConcreteType::ADT(fqtn, args)
                        if fqtn.name.as_ref() == "IO" && !args.is_empty() =>
                    {
                        args[0].clone()
                    }
                    other => other.clone(),
                };
                inner.bind_binder(Intro::Param(i), name, result_val, inner_ty)?;
            }

            let result = inner.compile_expr(body)?;
            inner.pop_scope();

            // Dec the results buffer. It's an alloc_with_rc allocation —
            // emit_rc_dec with no drop glue (results are plain i64 values,
            // their RC is managed by the binding variables above).
            heap::emit_rc_dec(
                &mut inner.builder,
                inner.module,
                results_ptr,
                inner.ctx.dealloc_func_id,
                None,
            );

            inner.builder.ins().return_(&[result]);
            inner.builder.seal_all_blocks();
            inner.builder.finalize();

            self.module
                .define_function(cont_func_id, &mut inner_ctx)
                .map_err(|e| CranelispError::CodegenError {
                    message: format!("failed to define par-bind continuation: {e}"),
                    location: ErrorLocation::from_span(span),
                })?;
        }

        Ok(())
    }

    /// Allocate the par-bind continuation closure at the call site, storing the
    /// code pointer, drop glue, and the captured values (inc'ing heap-typed
    /// captures). Returns the closure base pointer (rc=1).
    ///
    /// `pub(crate)` so the sibling `launch.rs` continuation builder reuses the
    /// identical closure-site emission (Principle 7) — the launch continuation is
    /// a standard bind continuation closure differing only in its body.
    pub(crate) fn alloc_par_cont_closure(
        &mut self,
        cont_func_id: cranelift_module::FuncId,
        capture_entries: &[CaptureEntry],
        span: Span,
    ) -> Result<Value, CranelispError> {
        let captures: Vec<Symbol> = capture_entries.iter().map(|e| e.name.clone()).collect();
        let alloc_id = self
            .ctx
            .alloc_func_id
            .ok_or_else(|| CranelispError::CodegenError {
                message: "runtime/alloc not declared (need declare_intrinsics)".into(),
                location: ErrorLocation::from_span(span),
            })?;

        // Allocate the continuation closure at the call site.
        // Layout: [header(16) | code_ptr(8) | drop_glue_ptr(8) | cap_0(8) | ...]
        let closure_payload_size = HeapClosure::payload_size(captures.len()) as i64;
        let closure_ptr = heap::emit_alloc(
            &mut self.builder,
            self.module,
            alloc_id,
            closure_payload_size,
        );

        // Store code_ptr.
        let cont_func_ref = self
            .module
            .declare_func_in_func(cont_func_id, self.builder.func);
        let code_ptr = self.builder.ins().func_addr(types::I64, cont_func_ref);
        heap::heap_store(
            &mut self.builder,
            code_ptr,
            closure_ptr,
            HeapClosure::CODE_PTR_OFFSET,
        );

        // Build and store drop glue for heap-typed captures.
        let drop_glue = self.build_closure_drop_glue(&captures, span)?;
        let drop_glue_val = if let Some(glue_id) = drop_glue {
            let glue_ref = self.module.declare_func_in_func(glue_id, self.builder.func);
            self.builder.ins().func_addr(types::I64, glue_ref)
        } else {
            self.builder.ins().iconst(types::I64, 0)
        };
        heap::heap_store(
            &mut self.builder,
            drop_glue_val,
            closure_ptr,
            HeapClosure::DROP_GLUE_PTR_OFFSET,
        );

        // Store captured values: each moved or duplicated as its entry says.
        for (i, entry) in capture_entries.iter().enumerate() {
            if let Some(cap_val) = self.capture_value(entry) {
                heap::heap_store(
                    &mut self.builder,
                    cap_val,
                    closure_ptr,
                    HeapClosure::capture_offset(i),
                );
            }
        }

        Ok(closure_ptr)
    }
}
