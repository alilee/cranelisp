//! Private IO-node metadata emission shared by the backend producers.

use cranelift::prelude::*;
use cranelift_module::Module;
use cranelisp_types::{ConcreteType, CranelispError, ErrorLocation, MonoExpr, Span};

use crate::heap::{self, HeapCategory};
use cranelisp_intrinsics::alloc::HeapAdt;

use super::FnCompiler;
use super::control_flow::Construct;

fn canonical_payload<'a>(
    ty: &'a ConcreteType,
    head: &str,
    span: Span,
) -> Result<&'a ConcreteType, CranelispError> {
    match ty {
        ConcreteType::ADT(name, args)
            if name.module.as_ref() == "primitives"
                && name.name.as_ref() == head
                && args.len() == 1 =>
        {
            Ok(&args[0])
        }
        _ => Err(CranelispError::CodegenError {
            message: format!(
                "IO result-disposer carrier requires (primitives/{head} a), got {ty:?}"
            ),
            location: ErrorLocation::from_span(span),
        }),
    }
}

impl<'a, M: Module, C, L> FnCompiler<'a, M, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    pub(crate) fn result_disposer_for_io_expr(
        &mut self,
        expr: &MonoExpr,
        span: Span,
    ) -> Result<Value, CranelispError> {
        self.result_disposer_for_io(expr.ty(), span)
    }

    /// The result disposer of an `(IO a)` operand of type `io`.
    pub(crate) fn result_disposer_for_io(
        &mut self,
        io: &ConcreteType,
        span: Span,
    ) -> Result<Value, CranelispError> {
        let payload = canonical_payload(io, "IO", span)?.clone();
        self.result_disposer_for_type(payload, span)
    }

    pub(crate) fn result_disposer_for_select_expr(
        &mut self,
        branches: &MonoExpr,
        span: Span,
    ) -> Result<Value, CranelispError> {
        self.result_disposer_for_select(branches.ty(), span)
    }

    /// The result disposer of a `(Vec (IO a))` branch operand of type `branches`.
    pub(crate) fn result_disposer_for_select(
        &mut self,
        branches: &ConcreteType,
        span: Span,
    ) -> Result<Value, CranelispError> {
        let branch = canonical_payload(branches, "Vec", span)?;
        let payload = canonical_payload(branch, "IO", span)?.clone();
        self.result_disposer_for_type(payload, span)
    }

    fn result_disposer_for_type(
        &mut self,
        payload: ConcreteType,
        span: Span,
    ) -> Result<Value, CranelispError> {
        let Some(glue_id) =
            self.glue
                .request_if_owning(self.module, self.ctx.symbol_tables, payload, span)?
        else {
            return Ok(self.builder.ins().iconst(types::I64, 0));
        };
        let glue_ref = self.module.declare_func_in_func(glue_id, self.builder.func);
        Ok(self.builder.ins().func_addr(types::I64, glue_ref))
    }

    /// The witness word of a `Pure` node whose payload has type `payload_ty`:
    /// `0` (`Scalar`) when the payload carries no count, its type's glue
    /// address when it is a block. The type gives both answers; for a `Mixed`
    /// type the payload's value, which `payload` emits only then, selects
    /// between them, so `Owned(glue)` always names a block
    /// (`design/backend/sum-representation.md` §7). The two writers of the
    /// word, the node emitter and the platform-return stamp, both call this.
    pub(crate) fn emit_pure_witness(
        &mut self,
        payload: impl FnOnce(&mut FunctionBuilder) -> Value,
        payload_ty: &ConcreteType,
        span: Span,
    ) -> Result<Value, CranelispError> {
        let glue = self.result_disposer_for_type(payload_ty.clone(), span)?;
        match self.heap_category(payload_ty, span)? {
            HeapCategory::Mixed => {
                let payload = payload(&mut self.builder);
                let bound = self
                    .builder
                    .ins()
                    .iconst(types::I64, heap::MIXED_TAG_BOUND as i64);
                let is_tag = self
                    .builder
                    .ins()
                    .icmp(IntCC::UnsignedLessThan, payload, bound);
                let scalar = self.builder.ins().iconst(types::I64, 0);
                Ok(self.builder.ins().select(is_tag, scalar, glue))
            }
            HeapCategory::AlwaysHeap | HeapCategory::NeverHeap => Ok(glue),
        }
    }

    /// The `Pure` node over the owned operand of `primitives/pure`, whose type
    /// is `payload_ty`, with the witness [`Self::emit_pure_witness`] derives
    /// (`non-concrete-release-contract.md` §5.3). The node takes the operand;
    /// no RC is emitted.
    pub(crate) fn emit_pure_node(
        &mut self,
        operands: &[Value],
        payload_ty: &ConcreteType,
        span: Span,
    ) -> Result<Value, CranelispError> {
        let &[payload] = operands else {
            return Err(CranelispError::CodegenError {
                message: format!("pure requires 1 argument, got {}", operands.len()),
                location: ErrorLocation::from_span(span),
            });
        };
        let witness = self.emit_pure_witness(|_| payload, payload_ty, span)?;
        self.emit_adt_construct(
            cranelisp_platform::IO_TAG_PURE as usize,
            Construct::fields(&[payload, witness]),
            span,
        )
    }

    pub(crate) fn emit_bind_node(
        &mut self,
        inner: Value,
        continuation: Value,
        input_disposer: Value,
        span: Span,
    ) -> Result<Value, CranelispError> {
        let alloc_id = self
            .ctx
            .alloc_func_id
            .ok_or_else(|| CranelispError::CodegenError {
                message: "runtime/alloc not declared (need declare_intrinsics)".into(),
                location: ErrorLocation::from_span(span),
            })?;
        let node = heap::emit_alloc(
            &mut self.builder,
            self.module,
            alloc_id,
            HeapAdt::payload_size(3) as i64,
        );
        let tag = self
            .builder
            .ins()
            .iconst(types::I64, cranelisp_platform::IO_TAG_BIND);
        heap::heap_store(&mut self.builder, tag, node, HeapAdt::TAG_OFFSET);
        heap::heap_store(&mut self.builder, inner, node, HeapAdt::field_offset(0));
        heap::heap_store(
            &mut self.builder,
            continuation,
            node,
            HeapAdt::field_offset(1),
        );
        heap::heap_store(
            &mut self.builder,
            input_disposer,
            node,
            HeapAdt::field_offset(2),
        );
        Ok(node)
    }
}

#[cfg(test)]
mod pure_witness_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use cranelisp_types::{FQTypeName, ModuleFullPath, TypeName};

    fn adt(module: &str, name: &str, args: Vec<ConcreteType>) -> ConcreteType {
        ConcreteType::ADT(
            FQTypeName::new(ModuleFullPath::from(module), TypeName::from(name)),
            args,
        )
    }

    #[test]
    fn canonical_payload_accepts_only_the_exact_unary_primitives_head() {
        let canonical = adt("primitives", "IO", vec![ConcreteType::String]);
        assert_eq!(
            canonical_payload(&canonical, "IO", Span::SYNTHETIC).expect("canonical IO"),
            &ConcreteType::String
        );

        for malformed in [
            ConcreteType::Int,
            adt("user", "IO", vec![ConcreteType::String]),
            adt("primitives", "Vec", vec![ConcreteType::String]),
            adt("primitives", "IO", vec![]),
            adt(
                "primitives",
                "IO",
                vec![ConcreteType::String, ConcreteType::Int],
            ),
        ] {
            assert!(
                canonical_payload(&malformed, "IO", Span::SYNTHETIC).is_err(),
                "non-canonical carrier must be rejected: {malformed:?}"
            );
        }
    }
}
