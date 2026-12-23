// The `select` combinator's codegen: the `IO_TAG_SELECT` node emission.
//
// Compiles the user-facing combinator `select` (name-matched at the
// backend's `BuiltinFn` apply-dispatch arm — the `bind` inline-primitive
// precedent, NOT an inferred AST marker) into the documented IO-tree structure:
// an `IO_TAG_SELECT` node whose field 0 carries a `Vec (IO a)` of the N branch
// sub-trees and whose field 1 carries the common result disposer. The
// surrounding `Bind(Select, cont)` is built by the ordinary bind codegen.
//
// See `design/backend/io-trampoline.md §16` (the select node + bake + the
// list-carrier RC contract) and `design/intrinsics/reactor.md §2.15` (the runtime race
// + cancellation = future-drop). `select` is the sole node primitive; `race` is a
// library definition over it.

use cranelift::prelude::*;
use cranelift_module::Module;

use cranelisp_types::{CranelispError, ErrorLocation, Span};

use crate::heap;
use cranelisp_intrinsics::alloc::HeapAdt;

use super::FnCompiler;

use cranelisp_platform::IO_TAG_SELECT;

impl<'a, M: Module, C, L> FnCompiler<'a, M, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    /// Compile a `(select branches)` call — `branches` is a `Vec (IO a)`.
    ///
    /// The single argument is an owned branch Vec (the `[..]` literal the test
    /// surface uses, or any runtime `Vec (IO a)`); the Select node takes its
    /// reference.
    pub(crate) fn compile_select(
        &mut self,
        arg_vals: &[Value],
        result_disposer: Value,
        span: Span,
    ) -> Result<Value, CranelispError> {
        // arg_vals = [ branch_vec ] — the Vec (IO a) carrier.
        let branches_val = arg_vals[0];
        self.compile_select_node(branches_val, result_disposer, span)
    }

    /// Build the `IO_TAG_SELECT` node (`io-trampoline.md §16.4`):
    /// `[header(16) | tag=6 | branch_vec | result_disposer]` —
    /// `HeapAdt::payload_size(2)` (40 bytes total). The branch Vec (rc=1) moves
    /// into field 0 with **no `rc_inc`** — a
    /// plain ownership transfer (identical to how `compile_launch` stores its
    /// detached sub-tree and `compile_par_bind` stores its branch pointers,
    /// Decision 20/24). The node owns the Vec for the whole tree lifetime; there
    /// is no detach and no per-force reference (select never detaches, §16.5) — the
    /// node + its branches are reclaimed uniformly by `consume_io_tree`'s
    /// `IO_TAG_SELECT` arm (`consume_vec_with(field0, consume_io_tree)`).
    fn compile_select_node(
        &mut self,
        branches_val: Value,
        result_disposer: Value,
        span: Span,
    ) -> Result<Value, CranelispError> {
        let alloc_id = self
            .ctx
            .alloc_func_id
            .ok_or_else(|| CranelispError::CodegenError {
                message: "runtime/alloc not declared (need declare_intrinsics)".into(),
                location: ErrorLocation::from_span(span),
            })?;

        // Allocate tag + one owning field + one scalar metadata word:
        // HeapAdt::payload_size(2) = 24 payload bytes (40 total).
        let payload_size = HeapAdt::payload_size(2) as i64;
        let node = heap::emit_alloc(&mut self.builder, self.module, alloc_id, payload_size);

        let tag = self.builder.ins().iconst(types::I64, IO_TAG_SELECT);
        heap::heap_store(&mut self.builder, tag, node, HeapAdt::TAG_OFFSET);
        // field 0: ownership transfer of the branch Vec (rc=1) — NO inc.
        heap::heap_store(
            &mut self.builder,
            branches_val,
            node,
            HeapAdt::field_offset(0),
        );
        heap::heap_store(
            &mut self.builder,
            result_disposer,
            node,
            HeapAdt::field_offset(1),
        );

        Ok(node)
    }
}
