// Literal and variable reference codegen.
//
// compile_int_lit, compile_float_lit, compile_bool_lit, compile_string_lit,
// compile_var

use cranelift::prelude::*;
use cranelift_module::Module;

use cranelisp_types::{
    CranelispError, ErrorLocation, FQSymbol, ResolvedCall, Span, Symbol, Type, VarRef,
};

use super::FnCompiler;
use super::context::CtorValueShape;

impl<'a, M: Module, C, L> FnCompiler<'a, M, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    // --- Literal codegen ---

    pub(crate) fn compile_int_lit(&mut self, value: i64) -> Result<Value, CranelispError> {
        Ok(self.builder.ins().iconst(types::I64, value))
    }

    pub(crate) fn compile_float_lit(&mut self, value: f64) -> Result<Value, CranelispError> {
        // Store f64 bits as i64 -- all values are i64 at runtime.
        let bits = value.to_bits() as i64;
        Ok(self.builder.ins().iconst(types::I64, bits))
    }

    pub(crate) fn compile_bool_lit(&mut self, value: bool) -> Result<Value, CranelispError> {
        let val = if value { 1i64 } else { 0i64 };
        Ok(self.builder.ins().iconst(types::I64, val))
    }

    /// Compile a string literal.
    ///
    /// Stores the UTF-8 bytes in a Cranelift data section, then at runtime
    /// calls `runtime/alloc_string(data_ptr, len)` to allocate the HeapString.
    pub(crate) fn compile_string_lit(
        &mut self,
        value: &str,
        span: Span,
    ) -> Result<Value, CranelispError> {
        let alloc_string_id =
            self.ctx
                .alloc_string_func_id
                .ok_or_else(|| CranelispError::CodegenError {
                    message: "runtime/alloc_string not declared (need declare_intrinsics)".into(),
                    location: ErrorLocation::from_span(span),
                })?;

        let bytes = value.as_bytes();
        let len = bytes.len() as i64;

        if bytes.is_empty() {
            // Empty string: call alloc_string with null ptr and 0 length.
            let null_ptr = self.builder.ins().iconst(types::I64, 0);
            let len_val = self.builder.ins().iconst(types::I64, 0);
            let alloc_ref = self
                .module
                .declare_func_in_func(alloc_string_id, self.builder.func);
            let call = self.builder.ins().call(alloc_ref, &[null_ptr, len_val]);
            return Ok(self.builder.inst_results(call)[0]);
        }

        // Store bytes in a JIT data section.
        let data_id = self
            .module
            .declare_anonymous_data(false, false)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to declare string data: {e}"),
                location: ErrorLocation::from_span(span),
            })?;

        let mut data_desc = cranelift_module::DataDescription::new();
        data_desc.define(bytes.to_vec().into_boxed_slice());

        self.module
            .define_data(data_id, &data_desc)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to define string data: {e}"),
                location: ErrorLocation::from_span(span),
            })?;

        // Get the data pointer as a Cranelift value.
        let data_gv = self.module.declare_data_in_func(data_id, self.builder.func);
        let data_ptr = self.builder.ins().global_value(types::I64, data_gv);

        let len_val = self.builder.ins().iconst(types::I64, len);

        // Call runtime/alloc_string(data_ptr, len) to allocate the HeapString.
        let alloc_ref = self
            .module
            .declare_func_in_func(alloc_string_id, self.builder.func);
        let call = self.builder.ins().call(alloc_ref, &[data_ptr, len_val]);

        Ok(self.builder.inst_results(call)[0])
    }

    // --- Variable reference ---

    pub(crate) fn compile_var(
        &mut self,
        name: &Symbol,
        span: Span,
        resolved_call: Option<&ResolvedCall>,
        inferred_type: Option<&Type>,
        // S114 carrier flip (`typed-resolution-carrier.md` §4; the S110 W2
        // `backend-keyed-consumer.md` §4 S10–S18 seams): the Var's typed
        // resolution verdict. `VarRef::Global(storage_fq)` drives every value-seam
        // keyed read below; `VarRef::Local` is a scope-stack reference caught by
        // the scope-chain lookup first (KC-N6) — a `Local` that MISSES every
        // live binder is a hard producer/backend invariant failure carrying the binder
        // identity (§2.7.2), never the old silent "undefined variable".
        resolution: &VarRef,
    ) -> Result<Value, CranelispError> {
        // A local reference is the plan's (`compile_expr` routes every planned
        // occurrence to `compile_occurrence` first, so a shadowing local wins
        // before any keyed read — KC-N6). A local reaching here was not
        // planned, so its count cannot be known: that is an invariant breach.
        if self.binds(name) {
            return Err(CranelispError::CodegenError {
                message: format!(
                    "internal invariant violation: local reference '{name}' has no ownership \
                     plan entry"
                ),
                location: ErrorLocation::from_span(span),
            });
        }

        // Past the scope-stack read: convert the typed verdict to the keyed-read
        // target. Exhaustive on the closed `VarRef` sum. A `VarRef::Local` here
        // has no storage FQ — its keyed reads are all `None` (it can only match
        // the binding lookup, which already missed), and it resolves to the
        // hard invariant failure at the terminal below.
        let resolved_target: Option<&FQSymbol> = match resolution {
            VarRef::Global(fq) => Some(fq),
            VarRef::Local { .. } => None,
        };
        if let Some(fq) = resolved_target {
            self.ctx.ensure_language_callable_target(fq, span)?;
        }

        // Value-position trait-method reference (spec §7.6). Typecheck
        // annotates a bare `Expr::Var` that names a trait method used in value
        // position with its resolved dispatch target (`resolved_call`) and the
        // concrete `Fn` type (`inferred_type`). Emit a zero-capture
        // dispatch-wrapper closure that calls the resolved name with the right
        // arity — the zero-args-applied analogue of auto-curry. The impl is
        // typecheck's choice; the backend has no trait knowledge (Decision 43).
        if let Some(resolved) = resolved_call {
            let arity = match inferred_type {
                Some(Type::Fn(params, _)) => params.len(),
                _ => {
                    return Err(CranelispError::CodegenError {
                        message: format!(
                            "value-position trait method '{name}' has a \
                             resolved_call but no Fn inferred_type to supply \
                             arity"
                        ),
                        location: ErrorLocation::from_span(span),
                    });
                }
            };
            return self.compile_trait_method_as_value(resolved, arity, span, inferred_type);
        }

        // Nullary constructor reference (e.g. `None`, `Red`): fold to a bare
        // tag via the single core emitter (§2.6.1 Path-1 nullary fold). S110 W2
        // (S11): the recognition is now a keyed `ctor_meta_at` read off the Var's
        // carrier (the canonical `member_key` the recorder records — §1.1.2), not
        // the `lookup_constructor` chain-follow. The emission routes through
        // `emit_adt_construct(tag, &[], span)`.
        if let Some(tag) = self.nullary_constructor_tag(resolved_target, span)? {
            return self.emit_adt_construct(tag, &[], span);
        }

        // NOTE: data constructors are NO LONGER special-cased here. Per
        // `design/backend/compile-to-module.md` §2.6.1 (constructors-like-
        // primitives, Decision 48), a data-constructor reference falls through
        // to `is_known_function` → `compile_fn_as_value` over the got-slotted
        // constructor `Def` — the same GOT/fn-as-value mechanism every
        // named function takes, an operator spelling included. The bespoke
        // as-value closure was deleted in S75 W4. Backend EXPECTS the
        // constructor's GOT slot to be populated (typecheck got-slot + int
        // batch — S77 §2.6.5); it does not produce it, exactly as it assumes
        // the primitive's slot.

        // Named function as value: wrap in a zero-capture closure. The
        // inferred `Fn` type rides along so the vec-query wrapper arm can
        // recover the per-site element type (§12.7). S110 W2 (S12): the gate is
        // now a keyed `is_callable_target` read off the Var's carrier.
        if self.is_known_function(name, resolved_target) {
            return self.compile_fn_as_value(name, span, inferred_type, resolved_target);
        }

        // S110 W2 — the 0585 loud backstop (`backend-keyed-consumer.md` §7 leg 2).
        // A value-position `Var` whose carrier fetches a SLOT-LESS GENERIC
        // TEMPLATE (`UserFn` Polymorphic/Constrained) reached codegen without a
        // mono instance: the shared value-position mint walk (S109 0571.2) did
        // NOT concretise it, so no mint exists. Hard-fail LOUDLY (release builds
        // included) with a precise message, REPLACING the misleading `undefined
        // variable` leak below. (The check-side §3.11 ambiguity gate is the
        // primary cure for an indeterminate top-level generic value; this backend
        // backstop is the honest floor for any producer gap that leaks past it.)
        if let Some(fq) = resolved_target
            && self.ctx.is_slotless_template_at(fq)
        {
            return Err(CranelispError::CodegenError {
                message: format!(
                    "generic value reference '{name}' reached codegen without a \
                     mono instance"
                ),
                location: ErrorLocation::from_span(span),
            });
        }

        // Terminal. S114 carrier flip (§2.7.2, unit obligation 4): a `VarRef::Local`
        // reaching here MISSED the scope-stack read above — a hard producer/backend
        // invariant failure (Principle 18), carrying the binder identity, NOT the
        // old silent "undefined variable" (the `Local` constructor asserts typecheck
        // bound this reference to a local, so a backend scope-stack miss is a
        // contract breach). A `VarRef::Global` at the terminal is a genuinely
        // undefined table reference (unreachable post-typecheck — the located
        // `ViewBuildError::Unresolved` fires at `from_expr`) and keeps the message.
        match resolution {
            VarRef::Local {
                binder,
                binding_span,
            } => Err(CranelispError::CodegenError {
                message: format!(
                    "internal invariant violation (VarRef::Local): binder '{binder}' \
                     for reference '{name}' is absent from the backend scope stack \
                     (binding-form span {}..{})",
                    binding_span.start, binding_span.end
                ),
                location: ErrorLocation::from_span(span),
            }),
            VarRef::Global(_) => Err(CranelispError::CodegenError {
                message: format!("undefined variable: {name}"),
                location: ErrorLocation::from_span(span),
            }),
        }
    }

    /// Look up the tag value for a nullary constructor via the Var's carrier.
    ///
    /// S110 W2 (S11): a DIRECT keyed `ctor_meta_at` read off the terminal STORAGE
    /// key the recorder recorded (the canonical `member_key` for a sum ctor —
    /// §1.1.2), NO name resolution / chain-follow. Returns the tag iff the fetched
    /// entry is a fieldless (nullary) `DefKind::Constructor`. `None` carrier (a
    /// non-ctor value ref) ⇒ `None`.
    ///
    /// The fieldless test is [`crate::compiler::context::CtorMeta::value_shape`] and nothing else
    /// (FIXME 0917, §6.2.1).
    /// A short declaration is refused at `span`.
    pub(crate) fn nullary_constructor_tag(
        &self,
        resolved_target: Option<&FQSymbol>,
        span: Span,
    ) -> Result<Option<usize>, CranelispError> {
        let Some(fq) = resolved_target else {
            return Ok(None);
        };
        let Some((_fqtn, ctor_info)) = self
            .ctx
            .ctor_meta_at(fq)
            .map_err(|short| short.refusal(fq, span))?
        else {
            return Ok(None);
        };
        Ok(match ctor_info.value_shape() {
            CtorValueShape::BareTag => Some(ctor_info.tag),
            CtorValueShape::Payload => None,
        })
    }
}

#[cfg(test)]
mod operator_spelling_tests;

#[cfg(test)]
mod tests {
    // Relocated crate-root tests (FIXME 0495 step 1); harness via
    // `crate::test_support`. Verbatim bodies from the former `src/tests.rs`.
    use crate::test_support::*;

    // spec: 04-expressions §4.1.1 — integer literal codegen
    #[test]
    fn test_compile_and_run_expr() {
        let expr = Expr::IntLit {
            value: 99,
            span: Span::new(0, 2),
            inferred_type: None,
        };
        let check = empty_check();

        let value = test_compile_and_run(&expr, &check, &empty_tables()).unwrap();
        assert_eq!(value, 99);
    }

    // spec: 04-expressions §4.1.3 — boolean literal codegen
    #[test]
    fn test_compile_and_run_expr_bool() {
        let expr = Expr::BoolLit {
            value: true,
            span: Span::new(0, 4),
            inferred_type: None,
        };
        let check = empty_check();

        let value = test_compile_and_run(&expr, &check, &empty_tables()).unwrap();
        assert_eq!(value, 1);
    }

    // --- Ring 1 tests ---

    // spec: 04-expressions §4.1.4 — string literal codegen, heap allocation
    #[test]
    fn test_compile_string_literal() {
        let expr = Expr::StringLit {
            value: "hello".to_string(),
            span: Span::new(0, 7),
            inferred_type: None,
        };
        let check = empty_check();

        let result = test_compile_and_run(&expr, &check, &empty_tables());
        assert!(result.is_ok(), "string literal should compile: {result:?}");
        let ptr = result.unwrap();
        // ptr should be a heap pointer (> NULLARY_TAG_THRESHOLD)
        assert!(ptr > 1024, "expected heap pointer, got {ptr}");

        // Read back the string content via runtime API.
        let s = unsafe {
            cranelisp_intrinsics::heap_string::read_string_as_str(
                cranelisp_intrinsics::handle::Borrowed::from_abi(&ptr),
            )
        };
        assert_eq!(s, "hello");

        // Clean up the allocation.
        cranelisp_intrinsics::alloc::heap_dealloc(ptr);
    }

    // spec: 04-expressions §4.1.4 — empty string literal codegen
    #[test]
    fn test_compile_empty_string_literal() {
        let expr = Expr::StringLit {
            value: String::new(),
            span: Span::new(0, 2),
            inferred_type: None,
        };
        let check = empty_check();

        let result = test_compile_and_run(&expr, &check, &empty_tables());
        assert!(result.is_ok(), "empty string should compile: {result:?}");
        let ptr = result.unwrap();
        assert!(ptr > 1024, "expected heap pointer, got {ptr}");

        let s = unsafe {
            cranelisp_intrinsics::heap_string::read_string_as_str(
                cranelisp_intrinsics::handle::Borrowed::from_abi(&ptr),
            )
        };
        assert_eq!(s, "");

        cranelisp_intrinsics::alloc::heap_dealloc(ptr);
    }
}
