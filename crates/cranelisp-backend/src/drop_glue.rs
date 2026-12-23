//! Compilation-local canonical type-drop-glue registry.

use std::collections::HashMap;

use cranelift::prelude::*;
use cranelift_codegen::ir::AtomicRmwOp;
use cranelift_module::{FuncId, Linkage, Module};
use dashmap::DashMap;

use cranelisp_types::{
    CallableOrigin, CodeStore, ConcreteType, CranelispError, ErrorLocation, FQTypeName,
    LinkerStore, LinkerSymbol, ModuleFullPath, Span, SymbolTable, Type, drop_glue_symbol_name,
    member_key,
};

use crate::compiler::vec_codegen::ElementRelease;
use crate::heap::{self, HeapCategory};
use cranelisp_intrinsics::alloc::HeapAdt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum DefinitionState {
    Declared,
    Defining,
    /// Both of the type's bodies are defined.
    Defined(Release),
}

/// What `drop<T>`'s final branch does with the block (§3.5.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Release {
    /// The block owns no child: it is freed in the branch.
    InPlace,
    /// The block owns a child: the branch hands it to the drain with
    /// `discharge<T>`, which releases the fields and frees it.
    Deferred { discharge: FuncId },
}

#[derive(Debug, Clone)]
struct RegistryEntry {
    symbol: LinkerSymbol,
    func_id: FuncId,
    state: DefinitionState,
    /// Where the glue was first requested; every error raised later for this
    /// entry, and for the glue nested inside it, is located here.
    span: Span,
}

/// The compilation-local canonical registry — **module-borrow-free state**
/// (S118 slice S0, design §3.4 D1).
///
/// The registry holds no `&mut Module` and no `&DashMap`: both are supplied per
/// call. That is what lets a live [`crate::compiler::FnCompiler`] — which itself
/// holds `module: &'a mut M` — reach the registry through a *disjoint* field
/// borrow (`self.glue.request_if_owning(self.module, self.ctx.symbol_tables,
/// ty, span)`). Holding the module inside the registry made every consumer
/// unreachable, which is why the S116 foundation had zero of them.
///
/// Mid-body definition is safe: `define` builds each body in a fresh
/// `make_context()`, exactly as `lambda.rs::emit_capture_dec_glue` already does
/// while an enclosing `FunctionBuilder` is live.
pub(crate) struct DropGlueRegistry {
    module_path: ModuleFullPath,
    dealloc_id: FuncId,
    entries: HashMap<ConcreteType, RegistryEntry>,
    /// Each body this registry defined, as CLIF text, for module cells.
    #[cfg(test)]
    bodies: HashMap<FuncId, String>,
}

/// Detection-proof plant (`transitive-drop-glue.md` §3.5.5): when set before
/// emission, a deferring final branch calls its discharge directly instead of
/// handing it to the drain, which is the recursion the drain removes.
#[cfg(test)]
pub(crate) static DIRECT_DISCHARGE_PLANT: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

impl DropGlueRegistry {
    pub(crate) fn new(module_path: ModuleFullPath, dealloc_id: FuncId) -> Self {
        Self {
            module_path,
            dealloc_id,
            entries: HashMap::new(),
            #[cfg(test)]
            bodies: HashMap::new(),
        }
    }

    /// The id of `ty`'s discharge, when its final branch defers.
    #[cfg(test)]
    pub(crate) fn discharge_of(&self, ty: &ConcreteType) -> Option<FuncId> {
        match self.entries.get(ty)?.state {
            DefinitionState::Defined(Release::Deferred { discharge }) => Some(discharge),
            _ => None,
        }
    }

    /// The CLIF of the body this registry defined as `id`.
    #[cfg(test)]
    pub(crate) fn body_clif(&self, id: FuncId) -> Option<&str> {
        self.bodies.get(&id).map(String::as_str)
    }

    /// Request canonical glue for `ty`, or `None` when the type owns nothing
    /// heap (`NeverHeap`). The single entry point for every release
    /// seam. `span` is the requester's: the reference it releases, or its
    /// frame's `Defn` when it holds no reference; a registry error is located
    /// there (`non-concrete-release-contract.md` §7.2.1 Rule 2).
    pub(crate) fn request_if_owning<M, C, L>(
        &mut self,
        module: &mut M,
        symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
        ty: ConcreteType,
        span: Span,
    ) -> Result<Option<FuncId>, CranelispError>
    where
        M: Module,
        C: CodeStore,
        L: LinkerStore,
    {
        if matches!(
            heap::classify_at(&ty, symbol_tables, span)?,
            HeapCategory::NeverHeap
        ) {
            return Ok(None);
        }
        self.request(module, symbol_tables, ty, span).map(Some)
    }

    /// The `(i64) -> i64` adapter over canonical glue for `elem`, the element
    /// function `runtime/vec_drop_counted` takes. `None` when the element type
    /// owns nothing heap, whose Vec takes the scalar teardown.
    ///
    /// This is the ONE per-element release identity (S118 slice S6): it
    /// replaces `vec_codegen::build_elem_dec_fn`, which minted a second
    /// per-instantiation named artifact under a backend-local mangle — the same
    /// `drop-glue-underkey` class with a second key scheme.
    pub(crate) fn request_vec_elem_adapter<M, C, L>(
        &mut self,
        module: &mut M,
        symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
        elem: &ConcreteType,
        span: Span,
    ) -> Result<Option<FuncId>, CranelispError>
    where
        M: Module,
        C: CodeStore,
        L: LinkerStore,
    {
        let Some(glue_id) = self.request_if_owning(module, symbol_tables, elem.clone(), span)?
        else {
            return Ok(None);
        };
        self.define_vec_elem_adapter(module, elem, glue_id, span)
            .map(Some)
    }

    fn request<M, C, L>(
        &mut self,
        module: &mut M,
        symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
        ty: ConcreteType,
        span: Span,
    ) -> Result<FuncId, CranelispError>
    where
        M: Module,
        C: CodeStore,
        L: LinkerStore,
    {
        if let Some(entry) = self.entries.get(&ty) {
            return Ok(entry.func_id);
        }
        let symbol = drop_glue_symbol_name(&self.module_path, &ty);
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(types::I64));
        let func_id = module
            .declare_function(symbol.as_ref(), Linkage::Export, &sig)
            .map_err(|e| error(span, format!("failed to declare drop glue '{symbol}': {e}")))?;
        self.entries.insert(
            ty.clone(),
            RegistryEntry {
                symbol,
                func_id,
                state: DefinitionState::Declared,
                span,
            },
        );
        self.define(module, symbol_tables, ty)?;
        Ok(func_id)
    }

    fn define<M, C, L>(
        &mut self,
        module: &mut M,
        symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
        ty: ConcreteType,
    ) -> Result<(), CranelispError>
    where
        M: Module,
        C: CodeStore,
        L: LinkerStore,
    {
        let RegistryEntry { state, span, .. } = *self.entries.get(&ty).expect("declared entry");
        if matches!(
            state,
            DefinitionState::Defining | DefinitionState::Defined(_)
        ) {
            return Ok(());
        }
        self.entries.get_mut(&ty).expect("declared entry").state = DefinitionState::Defining;

        // Resolve every child before borrowing a FunctionBuilder. Re-entry for
        // self/mutual recursion observes `Defining` and returns its declaration.
        let shape = self.shape(symbol_tables, &ty, span)?;
        let mut child_ids = HashMap::new();
        for child in shape.children() {
            if let Some(id) = self.request_if_owning(module, symbol_tables, child.clone(), span)? {
                child_ids.insert(child, id);
            }
        }
        let vec_elem_release = match &shape {
            GlueShape::Vec(elem) => match child_ids.get(elem).copied() {
                Some(id) => {
                    ElementRelease::Counted(self.define_vec_elem_adapter(module, elem, id, span)?)
                }
                None => ElementRelease::Scalar,
            },
            _ => ElementRelease::Scalar,
        };
        let release = match &shape {
            GlueShape::Adt { ctors, .. } if !child_ids.is_empty() => Release::Deferred {
                discharge: self.define_discharge(module, &ty, ctors, &child_ids, span)?,
            },
            _ => Release::InPlace,
        };

        let func_id = self.entries[&ty].func_id;
        let mut ctx = module.make_context();
        ctx.func.signature.params.push(AbiParam::new(types::I64));
        let mut fb_ctx = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let value = builder.block_params(entry)[0];

        match shape {
            GlueShape::Vec(_) => {
                // §1/§4: element discharge happens ONLY in the `old_rc == 1`
                // branch, exactly as `emit_outer_drop` does for the other
                // shapes. The Vec teardown entries are unconditional (element
                // releases + data-buffer free + dealloc), so they MUST sit
                // behind the rc gate — calling one directly would free a shared
                // Vec on every release. One body for that gate, shared with the
                // pre-existing Vec release seams (Principle 7).
                crate::compiler::vec_codegen::emit_vec_rc_dec_with_drop(
                    &mut builder,
                    module,
                    value,
                    vec_elem_release,
                    span,
                )?;
            }
            // D8 (S118 slice S4) — a closure's free path already has exactly
            // one owner: `rc_emission::emit_closure_dec_into`. The registry's
            // own arm duplicated it (dec, rc→0 fence, load `DROP_GLUE_PTR`,
            // call it when non-zero, dealloc), so it delegates instead. Zero
            // behaviour delta; **Single source of truth**.
            GlueShape::Closure => {
                crate::compiler::rc_emission::emit_closure_dec_into(
                    &mut builder,
                    module,
                    value,
                    self.dealloc_id,
                    span,
                )?;
            }
            GlueShape::Io => self.emit_io_drop(module, &mut builder, value, span)?,
            other => self.emit_outer_drop(
                module,
                &mut builder,
                value,
                &other,
                &child_ids,
                release,
                span,
            )?,
        }
        builder.ins().return_(&[]);
        builder.seal_all_blocks();
        builder.finalize();
        #[cfg(test)]
        self.bodies.insert(func_id, ctx.func.display().to_string());
        module.define_function(func_id, &mut ctx).map_err(|e| {
            error(
                span,
                format!("failed to define drop glue for '{ty:?}': {e}"),
            )
        })?;
        self.entries.get_mut(&ty).expect("declared entry").state =
            DefinitionState::Defined(release);
        Ok(())
    }

    /// Define `discharge<T>`: `drop<T>`'s final branch as its own function,
    /// which the drain runs. It releases each owning field through its glue,
    /// then frees the block; it performs no count operation on the block.
    fn define_discharge<M: Module>(
        &mut self,
        module: &mut M,
        ty: &ConcreteType,
        ctors: &[CtorShape],
        child_ids: &HashMap<ConcreteType, FuncId>,
        span: Span,
    ) -> Result<FuncId, CranelispError> {
        let glue = self.entries[ty].symbol.clone();
        let name =
            crate::compiler::local_function_name(crate::compiler::LocalFunction::Discharge {
                glue: glue.as_ref(),
            });
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(types::I64));
        let id = module
            .declare_function(&name, Linkage::Local, &sig)
            .map_err(|e| {
                error(
                    span,
                    format!("failed to declare the discharge of '{glue}': {e}"),
                )
            })?;
        let mut ctx = module.make_context();
        ctx.func.signature = sig;
        let mut fb_ctx = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let block = builder.block_params(entry)[0];
        self.emit_adt_fields(module, &mut builder, block, ctors, child_ids)?;
        let dealloc = module.declare_func_in_func(self.dealloc_id, builder.func);
        builder.ins().call(dealloc, &[block]);
        builder.ins().return_(&[]);
        builder.seal_all_blocks();
        builder.finalize();
        #[cfg(test)]
        self.bodies.insert(id, ctx.func.display().to_string());
        module.define_function(id, &mut ctx).map_err(|e| {
            error(
                span,
                format!("failed to define the discharge of '{glue}': {e}"),
            )
        })?;
        Ok(id)
    }

    /// Adapt canonical `(i64) -> ()` glue to the established Vec runtime
    /// callback ABI `(i64) -> i64`. The returned word is ignored by Vec; this
    /// adapter contains no release policy and delegates to the canonical body.
    fn define_vec_elem_adapter<M: Module>(
        &mut self,
        module: &mut M,
        elem: &ConcreteType,
        glue_id: FuncId,
        span: Span,
    ) -> Result<FuncId, CranelispError> {
        let glue_symbol = drop_glue_symbol_name(&self.module_path, elem);
        let name =
            crate::compiler::local_function_name(crate::compiler::LocalFunction::VecElemAdapter {
                glue: glue_symbol.as_ref(),
            });
        if let Some(cranelift_module::FuncOrDataId::Func(id)) = module.get_name(&name) {
            return Ok(id);
        }
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(types::I64));
        sig.returns.push(AbiParam::new(types::I64));
        let id = module
            .declare_function(&name, Linkage::Local, &sig)
            .map_err(|e| error(span, format!("failed to declare Vec glue adapter: {e}")))?;
        let mut ctx = module.make_context();
        ctx.func.signature = sig;
        let mut fb_ctx = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
        let entry = builder.create_block();
        builder.append_block_params_for_function_params(entry);
        builder.switch_to_block(entry);
        builder.seal_block(entry);
        let value = builder.block_params(entry)[0];
        let glue_ref = module.declare_func_in_func(glue_id, builder.func);
        builder.ins().call(glue_ref, &[value]);
        builder.ins().return_(&[value]);
        builder.finalize();
        module
            .define_function(id, &mut ctx)
            .map_err(|e| error(span, format!("failed to define Vec glue adapter: {e}")))?;
        Ok(id)
    }

    #[allow(clippy::too_many_arguments)] // the body's shape, children, release and span
    fn emit_outer_drop<M: Module>(
        &mut self,
        module: &mut M,
        builder: &mut FunctionBuilder,
        value: Value,
        shape: &GlueShape,
        child_ids: &HashMap<ConcreteType, FuncId>,
        release: Release,
        span: Span,
    ) -> Result<(), CranelispError> {
        let done = builder.create_block();
        if let GlueShape::Adt {
            tag_bound: Some(bound),
            ..
        } = shape
        {
            heap::emit_tag_skip_guard(builder, value, *bound, done);
        }
        heap::emit_rc_dec_check_gated(builder, module, value);
        heap::emit_rc_stat_call_gated(builder, module, "runtime/rc_stat_dec");
        let rc_addr = builder
            .ins()
            .iadd_imm(value, i64::from(cranelisp_types::HeapHeader::RC_OFFSET));
        let one = builder.ins().iconst(types::I64, 1);
        let old = builder.ins().atomic_rmw(
            types::I64,
            MemFlags::trusted(),
            AtomicRmwOp::Sub,
            rc_addr,
            one,
        );
        let final_ref = builder.ins().icmp(IntCC::Equal, old, one);
        let free = builder.create_block();
        builder.ins().brif(final_ref, free, &[], done, &[]);
        builder.switch_to_block(free);
        builder.seal_block(free);
        builder.ins().fence();

        match release {
            Release::Deferred { discharge } => {
                emit_defer_to_drain(builder, module, value, discharge, span)?
            }
            Release::InPlace => {
                match shape {
                    GlueShape::String => {}
                    GlueShape::Adt { ctors, .. } => {
                        self.emit_adt_fields(module, builder, value, ctors, child_ids)?
                    }
                    // Both handled before `emit_outer_drop`: `Vec` by the rc-gated
                    // Vec teardown seam, `Closure` by `emit_closure_dec_into` (D8).
                    GlueShape::Closure | GlueShape::Vec(_) | GlueShape::Io => unreachable!(),
                }
                let dealloc = module.declare_func_in_func(self.dealloc_id, builder.func);
                builder.ins().call(dealloc, &[value]);
            }
        }
        builder.ins().jump(done, &[]);
        builder.switch_to_block(done);
        builder.seal_block(done);
        Ok(())
    }

    /// `IO` glue: decrement and, at the last reference, free the node through
    /// the runtime. Unguarded, because every `IO` value is a node; a small word
    /// here faults rather than skipping a count
    /// (`design/backend/sum-representation.md` §6).
    fn emit_io_drop<M: Module>(
        &self,
        module: &mut M,
        builder: &mut FunctionBuilder,
        value: Value,
        span: Span,
    ) -> Result<(), CranelispError> {
        let done = builder.create_block();
        heap::emit_rc_dec_check_gated(builder, module, value);
        heap::emit_rc_stat_call_gated(builder, module, "runtime/rc_stat_dec");
        let rc_addr = builder
            .ins()
            .iadd_imm(value, i64::from(cranelisp_types::HeapHeader::RC_OFFSET));
        let one = builder.ins().iconst(types::I64, 1);
        let old = builder.ins().atomic_rmw(
            types::I64,
            MemFlags::trusted(),
            AtomicRmwOp::Sub,
            rc_addr,
            one,
        );
        let final_ref = builder.ins().icmp(IntCC::Equal, old, one);
        let free = builder.create_block();
        builder.ins().brif(final_ref, free, &[], done, &[]);
        builder.switch_to_block(free);
        builder.seal_block(free);
        builder.ins().fence();

        crate::intrinsic_call::emit_intrinsic_call(
            builder,
            module,
            "runtime/free_io_node",
            &[value],
            span,
        )?;
        builder.ins().jump(done, &[]);
        builder.switch_to_block(done);
        builder.seal_block(done);
        Ok(())
    }

    fn emit_adt_fields<M: Module>(
        &mut self,
        module: &mut M,
        builder: &mut FunctionBuilder,
        value: Value,
        ctors: &[CtorShape],
        child_ids: &HashMap<ConcreteType, FuncId>,
    ) -> Result<(), CranelispError> {
        let data: Vec<_> = ctors.iter().filter(|c| !c.fields.is_empty()).collect();
        if data.is_empty() {
            return Ok(());
        }
        let done = builder.create_block();
        let tag = heap::heap_load(builder, value, HeapAdt::TAG_OFFSET);
        for (i, ctor) in data.iter().enumerate() {
            let arm = builder.create_block();
            let next = if i + 1 == data.len() {
                done
            } else {
                builder.create_block()
            };
            let expected = builder.ins().iconst(types::I64, ctor.tag as i64);
            let matches = builder.ins().icmp(IntCC::Equal, tag, expected);
            builder.ins().brif(matches, arm, &[], next, &[]);
            builder.switch_to_block(arm);
            builder.seal_block(arm);
            // Last field first: the drain runs the last recorded pair first, so
            // a type recursing through its last field keeps a constant record
            // (§3.5.1 "Order of fields").
            for (field_index, field_ty) in ctor.fields.iter().enumerate().rev() {
                if let Some(id) = child_ids.get(field_ty) {
                    let field = heap::heap_load(builder, value, HeapAdt::field_offset(field_index));
                    let rf = module.declare_func_in_func(*id, builder.func);
                    builder.ins().call(rf, &[field]);
                }
            }
            builder.ins().jump(done, &[]);
            if i + 1 != data.len() {
                builder.switch_to_block(next);
                builder.seal_block(next);
            }
        }
        builder.switch_to_block(done);
        builder.seal_block(done);
        Ok(())
    }

    fn shape<C, L>(
        &self,
        symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
        ty: &ConcreteType,
        span: Span,
    ) -> Result<GlueShape, CranelispError>
    where
        C: CodeStore,
        L: LinkerStore,
    {
        match ty {
            ConcreteType::String => Ok(GlueShape::String),
            ConcreteType::Fn(..) => Ok(GlueShape::Closure),
            ConcreteType::ADT(name, args)
                if heap::AbiLayoutType::of(name) == Some(heap::AbiLayoutType::Vec) =>
            {
                match args.as_slice() {
                    [elem] => Ok(GlueShape::Vec(elem.clone())),
                    _ => Err(error(
                        span,
                        format!(
                            "drop glue for '{name}' requires exactly one element type, received {}: {ty:?}",
                            args.len()
                        ),
                    )),
                }
            }
            ConcreteType::ADT(name, _)
                if heap::AbiLayoutType::of(name) == Some(heap::AbiLayoutType::Io) =>
            {
                Ok(GlueShape::Io)
            }
            ConcreteType::ADT(name, args) => {
                let ctors = self.ctor_shapes(symbol_tables, name, args, span)?;
                let repr = heap::sum_repr_in(symbol_tables, name).ok_or_else(|| {
                    error(
                        span,
                        format!(
                            "internal invariant violation (keying drift): the case of '{name}' \
                             is refused for drop glue"
                        ),
                    )
                })?;
                Ok(GlueShape::Adt {
                    ctors,
                    tag_bound: repr.tag_bound(),
                })
            }
            ConcreteType::Int | ConcreteType::Bool | ConcreteType::Float => Err(error(
                span,
                format!("non-owning type requested from drop-glue registry: {ty:?}"),
            )),
        }
    }

    fn ctor_shapes<C, L>(
        &self,
        symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
        name: &FQTypeName,
        args: &[ConcreteType],
        span: Span,
    ) -> Result<Vec<CtorShape>, CranelispError>
    where
        C: CodeStore,
        L: LinkerStore,
    {
        let table = symbol_tables.get(&name.module).ok_or_else(|| {
            error(
                span,
                format!("missing module '{}' for drop glue", name.module),
            )
        })?;
        let info = table
            .get(name.name.as_ref())
            .and_then(cranelisp_types::Binding::type_def_info)
            .cloned()
            .ok_or_else(|| {
                error(
                    span,
                    format!("missing type definition '{name}' for drop glue"),
                )
            })?;
        if info.type_params.len() != args.len() {
            return Err(error(
                span,
                format!(
                    "drop glue for '{name}' received {} concrete arguments for {} declared parameters",
                    args.len(),
                    info.type_params.len()
                ),
            ));
        }
        // Every constructor must spell its result over the declared parameters,
        // in declared order and identically: the instantiation is one fact of
        // the type, so the constructors cannot disagree about it.
        let mut declared: Option<&[Type]> = None;
        let mut shapes = Vec::new();
        for ctor_name in &info.constructors {
            let canonical = member_key(&info.name.name, ctor_name.as_ref());
            let (key, entry) = match table.get(canonical.as_ref()) {
                Some(entry) => (canonical, entry),
                None => (
                    ctor_name.clone(),
                    table.get(ctor_name.as_ref()).ok_or_else(|| {
                        error(
                            span,
                            format!("missing constructor '{ctor_name}' of '{name}'"),
                        )
                    })?,
                ),
            };
            let Some(callable) = entry.callable() else {
                return Err(error(
                    span,
                    format!("constructor '{ctor_name}' is not a definition"),
                ));
            };
            let CallableOrigin::Ctor {
                tag, field_count, ..
            } = &callable.origin
            else {
                return Err(error(span, format!("'{ctor_name}' is not a constructor")));
            };
            let result_ty = match &callable.arm.scheme.ty {
                Type::Fn(_, result) => result.as_ref(),
                result => result,
            };
            let Type::ADT(result_name, declared_args) = result_ty else {
                return Err(error(
                    span,
                    format!("constructor '{ctor_name}' has non-ADT result type in drop glue"),
                ));
            };
            if *result_name != *name || declared_args.len() != info.type_params.len() {
                return Err(error(
                    span,
                    format!(
                        "constructor '{ctor_name}' result does not preserve declared parameter order for '{name}'"
                    ),
                ));
            }
            if !declared_args.iter().all(|arg| matches!(arg, Type::Var(_))) {
                return Err(error(
                    span,
                    format!(
                        "constructor '{ctor_name}' result parameter is not a declared type variable"
                    ),
                ));
            }
            match declared {
                Some(existing) if existing != declared_args.as_slice() => {
                    return Err(error(
                        span,
                        format!(
                            "constructor '{ctor_name}' disagrees on declared parameter identity for '{name}'"
                        ),
                    ));
                }
                _ => declared = Some(declared_args.as_slice()),
            }
            let fields = cranelisp_types::ctor_field_types_at(&table, &key, args)
                .map_err(|refusal| {
                    error(span, format!(
                        "constructor '{ctor_name}' of '{name}' has no field types at this instantiation: {refusal}"
                    ))
                })?;
            if fields.len() != *field_count {
                return Err(error(
                    span,
                    format!(
                        "constructor '{ctor_name}' declares {field_count} fields but its scheme has {} parameters",
                        fields.len()
                    ),
                ));
            }
            shapes.push(CtorShape { tag: *tag, fields });
        }
        Ok(shapes)
    }

    pub(crate) fn finish(
        self,
    ) -> Result<HashMap<ConcreteType, (LinkerSymbol, FuncId)>, CranelispError> {
        if let Some((ty, entry)) = self
            .entries
            .iter()
            .find(|(_, e)| !matches!(e.state, DefinitionState::Defined(_)))
        {
            return Err(error(
                entry.span,
                format!("drop glue for '{ty:?}' did not reach Defined state"),
            ));
        }
        Ok(self
            .entries
            .into_iter()
            .map(|(ty, e)| (ty, (e.symbol, e.func_id)))
            .collect())
    }
}

/// Hand `block`, whose last reference this frame has released and fenced, to
/// the release drain with `discharge`, which releases what the block owns and
/// frees it (§3.5.1). Nothing else takes a discharge's address.
pub(crate) fn emit_defer_to_drain<M: Module + ?Sized>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    block: Value,
    discharge: FuncId,
    span: Span,
) -> Result<(), CranelispError> {
    let discharge = module.declare_func_in_func(discharge, builder.func);
    #[cfg(test)]
    if DIRECT_DISCHARGE_PLANT.load(std::sync::atomic::Ordering::SeqCst) {
        builder.ins().call(discharge, &[block]);
        return Ok(());
    }
    let address = builder.ins().func_addr(types::I64, discharge);
    crate::intrinsic_call::emit_intrinsic_call(
        builder,
        module,
        "runtime/drain_discharge",
        &[block, address],
        span,
    )?;
    Ok(())
}

/// A registry refusal, located at the request it serves; there is no default
/// location.
fn error(span: Span, message: String) -> CranelispError {
    CranelispError::CodegenError {
        message,
        location: ErrorLocation::from_span(span),
    }
}

#[derive(Debug, Clone)]
enum GlueShape {
    String,
    Closure,
    Vec(ConcreteType),
    Io,
    /// A sum or product type: its constructors, and the bound below which a
    /// word of it is a tag, `None` when its case holds every value one way.
    Adt {
        ctors: Vec<CtorShape>,
        tag_bound: Option<u64>,
    },
}
impl GlueShape {
    fn children(&self) -> Vec<ConcreteType> {
        match self {
            Self::Vec(t) => vec![t.clone()],
            Self::Adt { ctors, .. } => ctors.iter().flat_map(|c| c.fields.clone()).collect(),
            _ => vec![],
        }
    }
}
#[derive(Debug, Clone)]
struct CtorShape {
    tag: usize,
    fields: Vec<ConcreteType>,
}

/// S118 W3 (FIXME 0892) — the `GlueShape::Vec` arm's rc gate, pinned by running
/// the generated body. Sibling file per the crate `AGENTS.md` convention.
#[cfg(test)]
mod vec_arm_rc_gate_tests;

#[cfg(test)]
mod sum_case_tests;

#[cfg(test)]
mod deferral_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::CodeFinalizer;
    use cranelift_module::{Module, default_libcall_names};
    use cranelift_object::{ObjectBuilder, ObjectModule};
    use cranelisp_types::{FQTypeName, TypeName};

    fn adt(module: &str, name: &str, args: Vec<ConcreteType>) -> ConcreteType {
        ConcreteType::ADT(
            FQTypeName::new(ModuleFullPath::from(module), TypeName::from(name)),
            args,
        )
    }

    fn object_module() -> ObjectModule {
        let isa = crate::cache::object::build_isa(true).unwrap();
        ObjectModule::new(
            ObjectBuilder::new(isa, "drop_glue_test", default_libcall_names()).unwrap(),
        )
    }

    /// Declare the intrinsics catalog, which glue calls into, and return
    /// `runtime/dealloc`.
    fn declare_dealloc(module: &mut ObjectModule) -> FuncId {
        crate::jit::declare_intrinsics_generic(module)
            .unwrap()
            .dealloc
            .unwrap()
    }

    use crate::test_support::install_adt_fixture as insert_type;

    // spec: appendix-c-nfr §C.1.4 — per-type drop glue recursively releases
    // heap-typed fields, including recursive type graphs.
    #[test]
    fn registry_defines_self_recursive_mutual_and_unbounded_depth_graph() {
        let module_path = ModuleFullPath::from("user");
        let tables = DashMap::new();
        let mut table = SymbolTable::new(module_path.clone());

        let list_name = FQTypeName::new(module_path.clone(), TypeName::from("List"));
        insert_type(
            &mut table,
            &module_path,
            "List",
            &[],
            vec![
                ("Nil", 0, vec![], vec![]),
                (
                    "Cons",
                    1,
                    vec![Type::String, Type::ADT(list_name.clone(), vec![])],
                    vec![],
                ),
            ],
        );
        let a_name = FQTypeName::new(module_path.clone(), TypeName::from("A"));
        let b_name = FQTypeName::new(module_path.clone(), TypeName::from("B"));
        insert_type(
            &mut table,
            &module_path,
            "A",
            &[],
            vec![("MkA", 0, vec![Type::ADT(b_name.clone(), vec![])], vec![])],
        );
        insert_type(
            &mut table,
            &module_path,
            "B",
            &[],
            vec![("MkB", 0, vec![Type::ADT(a_name.clone(), vec![])], vec![])],
        );

        let mut prior = ConcreteType::String;
        for depth in 1..=6 {
            let name = format!("D{depth}");
            let fq = FQTypeName::new(module_path.clone(), TypeName::from(name.clone()));
            insert_type(
                &mut table,
                &module_path,
                &name,
                &[],
                vec![(
                    Box::leak(format!("MkD{depth}").into_boxed_str()),
                    0,
                    vec![prior.to_type()],
                    vec![],
                )],
            );
            prior = ConcreteType::ADT(fq, vec![]);
        }
        tables.insert(module_path.clone(), table);

        let mut module = object_module();
        let dealloc = declare_dealloc(&mut module);
        let mut registry = DropGlueRegistry::new(module_path.clone(), dealloc);
        for root in [
            ConcreteType::ADT(list_name, vec![]),
            ConcreteType::ADT(a_name, vec![]),
            prior.clone(),
        ] {
            registry
                .request_if_owning(&mut module, &tables, root, Span::SYNTHETIC)
                .unwrap();
        }
        let ids = registry.finish().unwrap();
        assert!(ids.contains_key(&prior), "depth >5 root must be defined");
        assert!(
            ids.keys()
                .any(|t| matches!(t, ConcreteType::ADT(n, _) if n.name.as_ref() == "List"))
        );
        assert!(
            ids.keys()
                .any(|t| matches!(t, ConcreteType::ADT(n, _) if n.name.as_ref() == "A"))
        );
        assert!(
            ids.keys()
                .any(|t| matches!(t, ConcreteType::ADT(n, _) if n.name.as_ref() == "B"))
        );
        module.finalize_for_code_read().unwrap();
        let artifacts = crate::project_drop_glues(&module, ids);
        assert!(artifacts.values().all(|a| a.jit_address.is_none()));
        for (ty, artifact) in &artifacts {
            assert_eq!(artifact.symbol, drop_glue_symbol_name(&module_path, ty));
        }
        let bytes = module.finish().emit().unwrap();
        let object = object::File::parse(&*bytes).unwrap();
        use object::{Object, ObjectSymbol};
        for artifact in artifacts.values() {
            assert!(
                object
                    .symbols()
                    .any(|s| s.name().ok() == Some(artifact.symbol.as_ref()))
            );
        }
    }

    // spec: appendix-c-nfr §C.1.4 — drop glue depends on the concrete type's
    // declared field layout.
    #[test]
    fn substitution_uses_declared_result_order_and_preserves_phantom_parameter() {
        let module_path = ModuleFullPath::from("user");
        let tables = DashMap::new();
        let mut table = SymbolTable::new(module_path.clone());
        let fq = insert_type(
            &mut table,
            &module_path,
            "Pair",
            &["a", "b"],
            vec![(
                "PairCtor",
                0,
                vec![Type::Var(9)],
                vec![Type::Var(3), Type::Var(9)],
            )],
        );
        tables.insert(module_path.clone(), table);
        let mut module = object_module();
        let dealloc = declare_dealloc(&mut module);
        let registry = DropGlueRegistry::new(module_path, dealloc);
        let shapes = registry
            .ctor_shapes(
                &tables,
                &fq,
                &[ConcreteType::Int, ConcreteType::String],
                Span::SYNTHETIC,
            )
            .unwrap();
        assert_eq!(shapes[0].fields, vec![ConcreteType::String]);
    }

    // spec: appendix-c-nfr §C.1.4 / FIXME 0633+0640 — glue identity keys on the
    // FULL concrete instantiation and never collides. Rehomed from the deleted
    // `resolution::tests` ADT-mangle battery (S118 slice S6): the claim survives
    // its second identity scheme, and now belongs to the types-owned symbol
    // authority the registry actually uses.
    //
    // The defect the battery guarded: a per-INSTANTIATION compiled body cached
    // under a key that under-determined it, so `(Vec (Duo Int Str))` and
    // `(Vec (Duo Str Int))` shared one glue — `atomic_rmw Sub` against a raw
    // `Int` field (SIGBUS) and a leaked `Str`.
    // defect: class=drop-glue-underkey locus=cranelisp_types::drop_glue_symbol_name found=S111 owner=/dev
    #[test]
    fn glue_identity_discriminates_module_name_and_concrete_args() {
        let m = ModuleFullPath::from("user");
        let name = |t: &ConcreteType| drop_glue_symbol_name(&m, t).as_ref().to_string();

        let duo_is = adt("user", "Duo", vec![ConcreteType::Int, ConcreteType::String]);
        let duo_si = adt("user", "Duo", vec![ConcreteType::String, ConcreteType::Int]);
        let other_module = adt(
            "other",
            "Duo",
            vec![ConcreteType::Int, ConcreteType::String],
        );
        let other_name = adt("user", "Duz", vec![ConcreteType::Int, ConcreteType::String]);

        // Concrete-argument ORDER is part of the identity.
        assert_ne!(name(&duo_is), name(&duo_si));
        // So is the defining module, and the type name.
        assert_ne!(name(&duo_is), name(&other_module));
        assert_ne!(name(&duo_is), name(&other_name));
        // The same instantiation is STABLE, which is what makes the registry's
        // dedup sound.
        assert_eq!(
            name(&duo_is),
            name(&adt(
                "user",
                "Duo",
                vec![ConcreteType::Int, ConcreteType::String]
            ))
        );
        // Sanitize-equivalent spellings (`-` vs `_` vs `.`) stay distinct — the
        // FIXME 0640 collision class the deleted backend-local mangle existed to
        // avoid, now a property of the types-owned home.
        let hyphen = adt("user", "A-B", vec![]);
        let under = adt("user", "A_B", vec![]);
        let dotted = adt("a.b", "T", vec![]);
        let hyph_mod = adt("a-b", "T", vec![]);
        let names = [name(&hyphen), name(&under), name(&dotted), name(&hyph_mod)];
        let unique: std::collections::HashSet<_> = names.iter().collect();
        assert_eq!(unique.len(), names.len(), "collision in {names:?}");
    }

    // spec: appendix-c-nfr §C.1.4 — the Vec-before-ADT classification ORDER,
    // rehomed here from the deleted `rc_emission::typed_release_kind` (S118
    // slice S1). It is still load-bearing: a Vec IS spelled
    // `ConcreteType::ADT(primitives/Vec, [t])`, but its elements live behind
    // `DATA_PTR`, not in ADT field slots — classified as a plain ADT its
    // elements and data buffer would leak, and the tag load would read a
    // length word as a constructor tag.
    #[test]
    fn a_vec_shape_is_not_classified_as_a_plain_adt() {
        let module_path = ModuleFullPath::from("user");
        let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        tables.insert(module_path.clone(), SymbolTable::new(module_path.clone()));
        let mut module = object_module();
        let dealloc = declare_dealloc(&mut module);
        let registry = DropGlueRegistry::new(module_path, dealloc);

        let vec_of_string = adt("primitives", "Vec", vec![ConcreteType::String]);
        assert!(matches!(
            registry
                .shape(&tables, &vec_of_string, Span::SYNTHETIC)
                .unwrap(),
            GlueShape::Vec(ConcreteType::String)
        ));
        // The other two owning representations keep their own shapes, so the
        // ordering claim is a discrimination and not a blanket answer.
        assert!(matches!(
            registry
                .shape(&tables, &ConcreteType::String, Span::SYNTHETIC)
                .unwrap(),
            GlueShape::String
        ));
        assert!(matches!(
            registry
                .shape(
                    &tables,
                    &ConcreteType::Fn(vec![ConcreteType::Int], Box::new(ConcreteType::Int)),
                    Span::SYNTHETIC
                )
                .unwrap(),
            GlueShape::Closure
        ));
    }

    // spec: design/backend/non-concrete-release-contract.md §5.4 — IO is runtime-owned and is
    // classified before general ADT shape discovery. Empty tables are the
    // discriminating setup: reaching `ctor_shapes` would fail on a missing
    // primitives module instead of producing the IO shape.
    #[test]
    fn an_io_shape_bypasses_constructor_shape_discovery() {
        let module_path = ModuleFullPath::from("user");
        let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let mut module = object_module();
        let dealloc = declare_dealloc(&mut module);
        let registry = DropGlueRegistry::new(module_path, dealloc);

        let io_string = adt("primitives", "IO", vec![ConcreteType::String]);
        assert!(matches!(
            registry
                .shape(&tables, &io_string, Span::SYNTHETIC)
                .unwrap(),
            GlueShape::Io
        ));
    }

    // spec: design/backend/non-concrete-release-contract.md §5.4 — every concrete IO
    // instantiation keeps its canonical public glue identity, but its body
    // delegates final-node teardown to the single runtime/free_io_node import.
    // No payload-specific glue is minted by the IO body itself.
    #[test]
    fn io_drop_glue_delegates_to_the_runtime_without_minting_payload_glue() {
        let module_path = ModuleFullPath::from("user");
        let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        let mut module = object_module();
        let ids = crate::jit::declare_intrinsics_generic(&mut module).unwrap();
        let mut registry = DropGlueRegistry::new(module_path.clone(), ids.dealloc.unwrap());
        let io_string = adt("primitives", "IO", vec![ConcreteType::String]);
        let io_int = adt("primitives", "IO", vec![ConcreteType::Int]);

        let string_id = registry
            .request_if_owning(&mut module, &tables, io_string.clone(), Span::SYNTHETIC)
            .unwrap()
            .expect("IO String owns its node");
        let int_id = registry
            .request_if_owning(&mut module, &tables, io_int.clone(), Span::SYNTHETIC)
            .unwrap()
            .expect("IO Int owns its node");
        assert_ne!(string_id, int_id, "concrete IO identities remain distinct");
        assert!(matches!(
            module.get_name("runtime/free_io_node"),
            Some(cranelift_module::FuncOrDataId::Func(_))
        ));
        assert!(matches!(
            module.get_name(drop_glue_symbol_name(&module_path, &io_string).as_ref()),
            Some(cranelift_module::FuncOrDataId::Func(id)) if id == string_id
        ));
        assert!(matches!(
            module.get_name(drop_glue_symbol_name(&module_path, &io_int).as_ref()),
            Some(cranelift_module::FuncOrDataId::Func(id)) if id == int_id
        ));
        assert!(
            module
                .get_name(drop_glue_symbol_name(&module_path, &ConcreteType::String).as_ref())
                .is_none(),
            "IO teardown must not mint a payload-specific releaser",
        );

        let finished = registry.finish().expect("both IO bodies reached Defined");
        assert_eq!(finished.len(), 2, "one body per concrete IO type only");
    }

    // spec: appendix-c-nfr §C.1.4 — generated per-type drop glue is callable
    // at each concrete deallocation site.
    #[test]
    fn jit_projection_contains_finalized_address() {
        let module_path = ModuleFullPath::from("user");
        let tables = DashMap::new();
        tables.insert(module_path.clone(), SymbolTable::new(module_path.clone()));
        let mut jit = crate::jit::Jit::new_with_symbols(&[]).unwrap();
        let module = jit.jit_module();
        let mut dealloc_sig = module.make_signature();
        dealloc_sig.params.push(AbiParam::new(types::I64));
        let dealloc = module
            .declare_function("runtime/dealloc", Linkage::Import, &dealloc_sig)
            .unwrap();
        let mut registry = DropGlueRegistry::new(module_path.clone(), dealloc);
        registry
            .request_if_owning(module, &tables, ConcreteType::String, Span::SYNTHETIC)
            .unwrap();
        let ids = registry.finish().unwrap();
        module.finalize_for_code_read().unwrap();
        let artifacts = crate::project_drop_glues(module, ids);
        let artifact = artifacts.get(&ConcreteType::String).unwrap();
        assert!(artifact.jit_address.is_some());
        assert_eq!(
            artifact.symbol,
            drop_glue_symbol_name(&module_path, &ConcreteType::String)
        );
    }

    // spec: appendix-c-nfr §C.1.4 — recursive heap fields are released by
    // per-type recursive glue, not a fixed-depth expansion.
    #[test]
    fn recursive_shape_keeps_a_finite_type_key() {
        let list = adt("user", "List", vec![ConcreteType::String]);
        let shape = GlueShape::Adt {
            ctors: vec![
                CtorShape {
                    tag: 0,
                    fields: vec![],
                },
                CtorShape {
                    tag: 1,
                    fields: vec![ConcreteType::String, list.clone()],
                },
            ],
            tag_bound: None,
        };
        assert_eq!(
            shape.children(),
            vec![ConcreteType::String, list],
            "a recursive edge is one registry request, not compiler-depth expansion"
        );
    }

    // spec: appendix-c-nfr §C.1.4 — one concrete field type identifies one
    // per-type drop-glue dependency even when repeated.
    #[test]
    fn repeated_field_type_has_one_registry_identity() {
        let child = adt("user", "Child", vec![]);
        let shape = GlueShape::Adt {
            ctors: vec![CtorShape {
                tag: 0,
                fields: vec![child.clone(), child.clone()],
            }],
            tag_bound: None,
        };
        let unique: std::collections::HashSet<_> = shape.children().into_iter().collect();
        assert_eq!(unique, std::collections::HashSet::from([child]));
    }

    // spec: appendix-c-nfr §C.1.4 — per-type glue requires a concrete field
    // layout; a field over a variable that is not a declared parameter cannot
    // be emitted.
    #[test]
    fn a_field_over_an_undeclared_variable_is_refused() {
        let module_path = ModuleFullPath::from("user");
        let tables = DashMap::new();
        let mut table = SymbolTable::new(module_path.clone());
        let fq = insert_type(
            &mut table,
            &module_path,
            "Stray",
            &["a"],
            vec![("MkStray", 0, vec![Type::Var(7)], vec![Type::Var(0)])],
        );
        tables.insert(module_path.clone(), table);
        let mut module = object_module();
        let dealloc = declare_dealloc(&mut module);
        let registry = DropGlueRegistry::new(module_path, dealloc);
        let err = registry
            .ctor_shapes(&tables, &fq, &[ConcreteType::Int], Span::SYNTHETIC)
            .unwrap_err();
        assert!(
            err.to_string()
                .contains("has no field types at this instantiation"),
            "{err}"
        );
    }

    // spec: design/backend/non-concrete-release-contract.md §7.4 step 1 — glue
    // reads field types through the one types projection, so a field that
    // mentions the parameters out of declaration order takes its own
    // parameter's argument.
    #[test]
    fn glue_fields_out_of_declaration_order_take_their_own_parameters() {
        let module_path = ModuleFullPath::from("user");
        let tables = DashMap::new();
        let mut table = SymbolTable::new(module_path.clone());
        let fq = insert_type(
            &mut table,
            &module_path,
            "P",
            &["a", "b"],
            vec![(
                "MkP",
                0,
                vec![Type::Var(1), Type::Var(0)],
                vec![Type::Var(0), Type::Var(1)],
            )],
        );
        tables.insert(module_path.clone(), table);
        let mut module = object_module();
        let dealloc = declare_dealloc(&mut module);
        let registry = DropGlueRegistry::new(module_path, dealloc);
        let shapes = registry
            .ctor_shapes(
                &tables,
                &fq,
                &[ConcreteType::Int, ConcreteType::String],
                Span::SYNTHETIC,
            )
            .unwrap();
        assert_eq!(
            shapes[0].fields,
            vec![ConcreteType::String, ConcreteType::Int]
        );
    }

    // spec: design/backend/non-concrete-release-contract.md §7.4 step 1
    // (NEGATIVE) — the cross-constructor agreement check stays a precondition
    // with its diagnostic: constructors whose result parameters disagree are
    // refused even though each alone would read.
    #[test]
    fn constructors_whose_result_parameters_disagree_are_refused_neg() {
        let module_path = ModuleFullPath::from("user");
        let tables = DashMap::new();
        let mut table = SymbolTable::new(module_path.clone());
        let fq = insert_type(
            &mut table,
            &module_path,
            "Twist",
            &["a", "b"],
            vec![
                (
                    "Fwd",
                    0,
                    vec![Type::Var(0)],
                    vec![Type::Var(0), Type::Var(1)],
                ),
                (
                    "Rev",
                    1,
                    vec![Type::Var(0)],
                    vec![Type::Var(1), Type::Var(0)],
                ),
            ],
        );
        tables.insert(module_path.clone(), table);
        let mut module = object_module();
        let dealloc = declare_dealloc(&mut module);
        let registry = DropGlueRegistry::new(module_path, dealloc);
        let err = registry
            .ctor_shapes(
                &tables,
                &fq,
                &[ConcreteType::Int, ConcreteType::Int],
                Span::SYNTHETIC,
            )
            .unwrap_err();
        assert!(
            err.to_string()
                .contains("disagrees on declared parameter identity"),
            "{err}"
        );
    }

    // spec: appendix-c-nfr §C.1.4 — one named drop function per concrete owning
    // type: a repeated request returns the SAME declaration, and two distinct
    // callers requesting the same type share one body (design §3.4 D5 — request
    // eagerness makes emission ORDER input-dependent, so identity must be the
    // type and nothing else).
    #[test]
    fn repeated_request_is_idempotent_and_two_callers_share_one_body() {
        let module_path = ModuleFullPath::from("user");
        let tables = DashMap::new();
        let mut table = SymbolTable::new(module_path.clone());
        let boxed = insert_type(
            &mut table,
            &module_path,
            "Boxed",
            &[],
            vec![("MkBoxed", 0, vec![Type::String], vec![])],
        );
        tables.insert(module_path.clone(), table);

        let mut module = object_module();
        let dealloc = declare_dealloc(&mut module);
        let mut registry = DropGlueRegistry::new(module_path.clone(), dealloc);
        let ty = ConcreteType::ADT(boxed, vec![]);

        let first = registry
            .request_if_owning(&mut module, &tables, ty.clone(), Span::SYNTHETIC)
            .unwrap()
            .expect("owning type must get glue");
        // A second, independent request — the "second caller" — must NOT declare
        // or define a second body.
        let second = registry
            .request_if_owning(&mut module, &tables, ty.clone(), Span::SYNTHETIC)
            .unwrap()
            .expect("owning type must get glue");
        assert_eq!(first, second, "one concrete type ⇒ one glue FuncId");
        // The child (`String`) was requested transitively exactly once too.
        let third = registry
            .request_if_owning(&mut module, &tables, ConcreteType::String, Span::SYNTHETIC)
            .unwrap()
            .expect("String is owning");
        let ids = registry.finish().unwrap();
        assert_eq!(
            ids.len(),
            2,
            "exactly Boxed + String, no duplicates: {ids:?}"
        );
        assert_eq!(ids[&ConcreteType::String].1, third);
        assert_eq!(ids[&ty].1, first);
    }

    // spec: appendix-c-nfr §C.1.4 — glue behaviour is ORDER-INDEPENDENT (design
    // §3.4 D5). After migration the first request for a type happens mid-body of
    // whichever function reaches it first, so permuting the request order must
    // produce the same key set and the same symbols.
    #[test]
    fn permuted_request_order_yields_the_same_keys_and_symbols() {
        fn run(order: &[usize]) -> Vec<(ConcreteType, LinkerSymbol)> {
            let module_path = ModuleFullPath::from("user");
            let tables = DashMap::new();
            let mut table = SymbolTable::new(module_path.clone());
            let boxed = insert_type(
                &mut table,
                &module_path,
                "Boxed",
                &[],
                vec![("MkBoxed", 0, vec![Type::String], vec![])],
            );
            let pairish = insert_type(
                &mut table,
                &module_path,
                "Wrap",
                &[],
                vec![("MkWrap", 0, vec![Type::ADT(boxed.clone(), vec![])], vec![])],
            );
            tables.insert(module_path.clone(), table);
            let roots = [
                ConcreteType::String,
                ConcreteType::ADT(boxed, vec![]),
                ConcreteType::ADT(pairish, vec![]),
            ];
            let mut module = object_module();
            let dealloc = declare_dealloc(&mut module);
            let mut registry = DropGlueRegistry::new(module_path, dealloc);
            for i in order {
                registry
                    .request_if_owning(&mut module, &tables, roots[*i].clone(), Span::SYNTHETIC)
                    .unwrap();
            }
            let mut out: Vec<(ConcreteType, LinkerSymbol)> = registry
                .finish()
                .unwrap()
                .into_iter()
                .map(|(ty, (sym, _))| (ty, sym))
                .collect();
            out.sort_by(|a, b| a.1.as_ref().cmp(b.1.as_ref()));
            out
        }
        assert_eq!(run(&[0, 1, 2]), run(&[2, 1, 0]));
        assert_eq!(run(&[0, 1, 2]), run(&[2, 0, 1]));
    }

    // spec: appendix-c-nfr §C.1.4 (NEGATIVE) — the completeness fence. An entry
    // left `Defining` at `finish()` means a body was never emitted for a type a
    // release site can call; that is a hard compilation error, never a silently
    // missing symbol. S0 moved WHERE `finish()` runs (after body compilation);
    // this pins that WHAT it checks is unchanged.
    #[test]
    fn finish_rejects_an_entry_that_never_reached_defined_neg() {
        let module_path = ModuleFullPath::from("user");
        let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        tables.insert(module_path.clone(), SymbolTable::new(module_path.clone()));
        let mut module = object_module();
        let dealloc = declare_dealloc(&mut module);
        let mut registry = DropGlueRegistry::new(module_path.clone(), dealloc);
        registry
            .request_if_owning(&mut module, &tables, ConcreteType::String, Span::SYNTHETIC)
            .unwrap();
        // Force the state back to `Defining`, the shape a re-entrant definition
        // failure would leave behind.
        registry
            .entries
            .get_mut(&ConcreteType::String)
            .unwrap()
            .state = DefinitionState::Defining;
        let err = registry.finish().unwrap_err();
        assert!(
            err.to_string().contains("did not reach Defined state"),
            "{err}"
        );
    }

    // spec: appendix-c-nfr §C.1.4 (NEGATIVE) — a non-concrete/non-owning key is
    // rejected at the registry boundary, never served a shallow release (D2).
    #[test]
    fn a_non_owning_scalar_key_is_rejected_by_shape_neg() {
        let module_path = ModuleFullPath::from("user");
        let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        tables.insert(module_path.clone(), SymbolTable::new(module_path.clone()));
        let registry = DropGlueRegistry::new(module_path, {
            let mut module = object_module();
            declare_dealloc(&mut module)
        });
        let err = registry
            .shape(&tables, &ConcreteType::Int, Span::SYNTHETIC)
            .unwrap_err();
        assert!(
            err.to_string().contains("non-owning type requested"),
            "{err}"
        );
    }

    // spec: design/backend/non-concrete-release-contract.md §7.4 (remaining
    // narrowings, drop-glue Vec arm, NEGATIVE) — a Vec key without exactly one
    // element type is malformed and refused, never released as a `Vec Int`;
    // the well-formed key in the same registry keeps its element type.
    #[test]
    fn a_vec_key_without_one_element_type_is_refused_neg() {
        let module_path = ModuleFullPath::from("user");
        let tables: DashMap<ModuleFullPath, SymbolTable> = DashMap::new();
        tables.insert(module_path.clone(), SymbolTable::new(module_path.clone()));
        let mut module = object_module();
        let dealloc = declare_dealloc(&mut module);
        let mut registry = DropGlueRegistry::new(module_path, dealloc);

        for malformed in [
            adt("primitives", "Vec", vec![]),
            adt(
                "primitives",
                "Vec",
                vec![ConcreteType::String, ConcreteType::Int],
            ),
        ] {
            let err = registry
                .shape(&tables, &malformed, Span::SYNTHETIC)
                .unwrap_err();
            assert!(
                err.to_string()
                    .contains("requires exactly one element type"),
                "{err}"
            );
            // The refusal reaches the release seam's single entry point too.
            let err = registry
                .request_if_owning(&mut module, &tables, malformed, Span::SYNTHETIC)
                .unwrap_err();
            assert!(
                err.to_string()
                    .contains("requires exactly one element type"),
                "{err}"
            );
        }
        // A scalar element builds its shape, and the element needs no release.
        let vec_of_int = adt("primitives", "Vec", vec![ConcreteType::Int]);
        assert!(matches!(
            registry
                .shape(&tables, &vec_of_int, Span::SYNTHETIC)
                .unwrap(),
            GlueShape::Vec(ConcreteType::Int)
        ));
        assert_eq!(
            registry
                .request_if_owning(&mut module, &tables, ConcreteType::Int, Span::SYNTHETIC)
                .unwrap(),
            None
        );
    }

    // spec: appendix-c-nfr §C.1.4 — recursive decrementing is required for
    // arbitrary concrete field graphs, with no fixed nesting limit.
    #[test]
    fn no_fixed_depth_cutoff_exists_in_canonical_registry() {
        let source = include_str!("drop_glue.rs");
        assert!(!source.contains(concat!("MAX_DROP_", "GLUE_DEPTH")));
        assert!(!source.contains(concat!("drop_glue_", "depth")));
    }
}
