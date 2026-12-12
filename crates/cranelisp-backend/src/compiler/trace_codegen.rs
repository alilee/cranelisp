//! Trace form codegen: `compile_trace` method for `FnCompiler`.
//!
//! Implements `(trace body)` -- a GOT-swap wrapper around a body expression,
//! returning a `Trace` ADT representing the call tree.
//!
//! # S76 target shape (FIXME 0255, `design/arch/tracing.md` §3.3–§3.4, §5)
//!
//! Three responsibilities landed here in S76:
//!
//! 1. **Discovery-in-codegen over the covered modules** (`discover_traced_fns`).
//!    The modules int lists in the target's `trace_modules` are the covered
//!    set (`trace-codegen.md` §1.3); every entry there that claims a callable
//!    GOT slot and has a function scheme is traced (§1.1), as is an instance in
//!    the compiled module's table whose template module is covered. Primitives
//!    are covered when listed, like any other module.
//!
//! 2. **Display-descriptor baking** (`bake_descriptor_blob`). Each described
//!    param/result type is baked into a self-contained position-independent
//!    **arena blob** matching the `DisplayDescriptor` ABI owned by
//!    `cranelisp-intrinsics::trace` (FIXME 0254); the runtime walks it with
//!    zero symbol-table access. Polymorphic ADT fields are baked at the
//!    call site's type args, each field taking the argument of the declared
//!    parameter it mentions (`schema::ctor_field_types_at`, shared with the
//!    platform schema walk).
//!
//! 3. **Both-modes emission.** The blob is emitted as a read-only data symbol
//!    via `declare_anonymous_data` + `define_data`, then its address is
//!    materialised inside the wrapper via `declare_data_in_func` + `global_value`.
//!    This single path is mode-agnostic: `JITModule` patches the `global_value`
//!    to a runtime address; `ObjectModule` emits one relocation per wrapper
//!    reference against the data symbol (same family as the GOT data symbol +
//!    string-literal pools). The blob itself carries NO intra-blob relocations —
//!    every cross-link is a self-relative `i32` byte offset — so it survives
//!    `.o` caching unchanged (`tracing.md` §3.4 "arena blob with offset-relative
//!    child links").
//!
//! # The form's sequence (`trace-codegen.md` §5)
//!
//! Every form emits the same sequence, with no branch on whether it records:
//! `cranelisp_trace_begin` first, whose `TraceForm` result is passed to every
//! `cranelisp_trace_swap_got` and to the one closing
//! `cranelisp_collect_trace_<rep>`, emitted last after every restore. The
//! runtime reads from the form whether it records; a form entered while
//! another records is unrecorded (`tracing.md` §6). A wrapper hands each
//! argument and its result to the runtime once, by the entry its static type
//! selects ([`TraceRep`]).
//!
//! Every trace entry is called through the catalog's one declaration
//! (`intrinsic_call`); this file declares none.
//!
//! # Object-mode relocation discipline — every baked address is a relocation (FIXME 0275)
//!
//! A linked binary runs in a DIFFERENT process from the compiler. Any
//! compiling-process absolute address baked as an `iconst` is garbage in the
//! target process — the original symptom was a `--link` binary containing
//! `(trace …)` SIGBUSing (exit 138). The fix: every address the trace machinery
//! needs is materialised through a **relocation**, identical in JIT and object
//! mode (no mode fork), via the `declare_data{,_in_func}` + `global_value`
//! family that `apply.rs::compile_direct_call` and the descriptor blob already
//! use. JIT patches the `global_value` to a runtime address; `ObjectModule`
//! emits one relocation per reference, resolved by `ld` at link time. The four
//! addresses and how each is now sourced:
//!
//! 1. **GOT base** (per traced group). Referenced via the module's GOT **data
//!    symbol** (`got_data_symbol_name`), declared `Linkage::Import` +
//!    `global_value` — never the stale `got_base` i64. Grouping is by
//!    `ModuleFullPath` (each module has its own GOT data symbol) rather than the
//!    raw base. Object-mode existence: every user/stdlib module compiled in
//!    this build emits its `__cranelisp_got_{M}` data symbol as
//!    `Linkage::Export` with per-slot function-address relocations
//!    (`define_module_got_data`), so referencing it as `Import` resolves at
//!    link time. The synthetic `primitives` module is NO LONGER an exception
//!    (FIXME 0280, S76 Wave 3): per Decision 0048 its GOT is still a static in
//!    `cranelisp-primitives` (`PRIMITIVES_TABLE`), but that static is now an
//!    EXPORTED writable slab (`PRIMITIVES_GOT_SLAB`,
//!    `#[unsafe(export_name = "__cranelisp_got_primitives")]`) over which the
//!    `GotTable` is constructed (`GotTable::with_static_backing`). In JIT/`--run`
//!    `__cranelisp_got_primitives` is registered as a JIT symbol (`jit.rs`
//!    registers ALL modules' GOT symbols incl. primitives); in object mode the
//!    exported static IS the link symbol, so the `Import` reference resolves at
//!    `ld` time exactly like any user/stdlib module's GOT. The primitives group
//!    swaps in ALL modes — extern primitives now appear in `--link` trace trees
//!    (only inline primitives `+`, `-`, … remain invisible in all modes).
//!
//! 2. **Original callee code ptr** (per traced fn). The wrapper must call the
//!    ORIGINAL, not the swapped slot (which points at the wrapper). We do NOT
//!    bake `code_ptr`, and we do NOT `func_addr` against a per-callee linker
//!    symbol (cross-module and primitive callees have no in-`.o` symbol).
//!    Each wrapper loads its original from the site's `originals[i]`, which a
//!    recording form's swap fills from the live table before it installs any
//!    wrapper (row TR-3). The form's own code loads no slot and stores
//!    nothing (`trace-codegen.md` §5.1).
//!
//! 3. **The slots / wrappers / originals / name buffers.** No leaked `Box`
//!    (compiling-process heap, garbage in the target). Emitted as data symbols:
//!    - *slots* — read-only u32 slot indices (`emit_ro_data`).
//!    - *wrappers* — read-only, 8-byte aligned, one function-address
//!      relocation per wrapper (`emit_wrappers_data`); read by the swap.
//!    - *originals* — writable, written only by a recording form's swap and
//!      read by each wrapper after a fence.
//!    - *function name* — read-only bytes (`emit_ro_data`), referenced by the
//!      wrapper via `global_value` (passed to `cranelisp_trace_enter`).
//!
//!    The writable buffer is defined with explicit zero bytes (not
//!    `define_zeroinit`) so it stays in a regular `__DATA` section; macOS `ld`
//!    segfaults applying relocations against a BSS atom (same rationale as
//!    `define_module_got_data`).
//!
//! 4. **No mode fork.** Every case above is a uniform relocation; JIT and object
//!    differ only in how Cranelift lowers `global_value` (movz/movk vs ADRP+ADD)
//!    and who resolves the symbol (JITModule patch vs `ld`). There is no
//!    JIT-only / object-only branch in this file.

use cranelift::prelude::*;
use cranelift_module::{FuncId, Linkage, Module};

use cranelisp_intrinsics::trace::DescriptorKind;
use cranelisp_types::{
    CranelispError, ErrorLocation, FQTypeName, ModuleFullPath, MonoExpr, Span, Type,
};
use std::collections::BTreeSet;

use super::{FnCompiler, TracedFnInfo};
use crate::intrinsic_call::emit_intrinsic_call;

/// The entry a value's static type selects in the parameter, exit and collect
/// families (`trace-codegen.md` §5.2): one selection for all three. Every type
/// other than `Int`, `Float` and `Bool` is described by a baked descriptor,
/// including one that is not concrete, whose `TypeVar` descriptor renders the
/// bare word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TraceRep {
    Int,
    Float,
    Bool,
    Described,
}

/// A family's entries, in [`TraceRep`] order.
type TraceFamily = [&'static str; 4];

const PARAM_ENTRIES: TraceFamily = [
    "cranelisp_trace_param_int",
    "cranelisp_trace_param_float",
    "cranelisp_trace_param_bool",
    "cranelisp_trace_param_described",
];
const EXIT_ENTRIES: TraceFamily = [
    "cranelisp_trace_exit_int",
    "cranelisp_trace_exit_float",
    "cranelisp_trace_exit_bool",
    "cranelisp_trace_exit_described",
];
const COLLECT_ENTRIES: TraceFamily = [
    "cranelisp_collect_trace_int",
    "cranelisp_collect_trace_float",
    "cranelisp_collect_trace_bool",
    "cranelisp_collect_trace_described",
];

impl TraceRep {
    fn of(ty: &Type) -> TraceRep {
        match ty {
            Type::Int => TraceRep::Int,
            Type::Float => TraceRep::Float,
            Type::Bool => TraceRep::Bool,
            _ => TraceRep::Described,
        }
    }

    fn entry(self, family: &TraceFamily) -> &'static str {
        family[self as usize]
    }
}

/// Maximum descriptor-tree depth. Recursive/cyclic ADT types (e.g.
/// `(deftype (List a) Nil (Cons [:a head :(List a) tail]))`) would otherwise
/// recurse without bound. Beyond this depth a node is degraded to a `TypeVar`
/// descriptor — the intrinsics walker renders it as the bare value, exactly the
/// residual-type-var fallback (`tracing.md` §3.4: the walker assumes a tree, so
/// backend bounds the depth and degrades interior repeats rather than emitting
/// an infinite blob). 16 is far beyond any realistic display nesting while
/// keeping a recursive `List`/`Tree` trace terminating.
const MAX_DESCRIPTOR_DEPTH: usize = 16;
// The bound must allow real display nesting (e.g. `(Option (Vec Int))` is 3
// levels) while keeping recursive ADTs terminating.
const _: () = assert!(MAX_DESCRIPTOR_DEPTH >= 4);

// ════════════════════════════════════════════════════════════════════════════
// Arena-blob builder — mirrors the `DisplayDescriptor` ABI (intrinsics-owned).
// ════════════════════════════════════════════════════════════════════════════
//
// Encoding (the single rule, from `cranelisp_intrinsics::trace::DisplayDescriptor`
// rustdoc): a contiguous `Vec<u8>` of fixed-size 24-byte descriptor records plus
// the variable-length data they reference (BlobStr, CtorTable). Every cross-link
// is a self-relative i32 byte offset measured from the offset field's own
// address; 0 = absent. No absolute pointers, no intra-blob relocations.

/// Record size in bytes — `size_of::<DisplayDescriptor>()`. Pinned by the
/// intrinsics `const _: assert!(size_of == 24)`; mirrored here as the stride.
const DESC_SIZE: usize = 24;
// Keep the arena stride in lockstep with the intrinsics-owned `DisplayDescriptor`
// ABI — a size change on either side fails this compile-time check (FIXME 0254/0255).
const _: () =
    assert!(DESC_SIZE == std::mem::size_of::<cranelisp_intrinsics::trace::DisplayDescriptor>());

// Field byte offsets within a descriptor record (see DisplayDescriptor rustdoc).
const OFF_KIND: usize = 0;
const OFF_NAME: usize = 8; // name_off (Adt type name)
const OFF_CHILD0: usize = 12; // child0_off (Vec element)
const OFF_CTORS: usize = 16; // ctors_off (Adt ctor table)

/// A flat position-independent descriptor arena.
struct DescriptorBlob {
    buf: Vec<u8>,
}

/// Per-blob descriptor-bake memo (FIXME 0340 timing fix).
///
/// `bake_descriptor` is structurally recursive over `Type`. Without memoization
/// a recursive or DAG-shaped ADT (e.g. the `Sexp`/`SList` mutual cycle used by
/// every macro-clause wrapper) is re-baked at every depth up to
/// `MAX_DESCRIPTOR_DEPTH`, which is **exponential** in the cycle's branching
/// factor — the dominant cost in `(trace …)` codegen (~1.3s per macro-clause
/// wrapper × ~170 discovered fns ≈ 30s+). The memo collapses the recursion to
/// **linear in the number of distinct types**:
///
/// - `done` records a fully-baked type → its blob offset. A second occurrence of
///   the same type reuses the offset (DAG sharing). Sharing is sound: the blob
///   only grows, so a baked record's offset is stable, and the formatter reads
///   descriptors immutably (a tree-walker over a shared-subtree DAG visits the
///   same record from several parents — read-only, no aliasing hazard).
/// - `in_progress` holds the types currently on the bake stack. A type that
///   recurses into ITSELF (a true cycle, e.g. `SList → Sexp → SList`) is degraded
///   to `TypeVar` (bare-value render) at the back-edge — the same termination the
///   `MAX_DESCRIPTOR_DEPTH` guard provided, but reached at the cycle boundary
///   rather than after 16 exponential levels.
///
/// `Type` is only `PartialEq` (not `Hash`/`Eq` — `Float` blocks `Eq`), so the
/// memo uses linear-scan `Vec`s; the distinct-type count per wrapper is tiny
/// (a handful), so the scan is cheaper than the hashing it replaces.
struct BakeMemo {
    done: Vec<(Type, usize)>,
    in_progress: Vec<Type>,
}

impl BakeMemo {
    fn new() -> Self {
        BakeMemo {
            done: Vec::new(),
            in_progress: Vec::new(),
        }
    }

    /// Offset of an already-fully-baked identical type, if any.
    fn lookup_done(&self, ty: &Type) -> Option<usize> {
        self.done.iter().find(|(t, _)| t == ty).map(|(_, off)| *off)
    }

    /// Is this exact type currently on the bake stack (a back-edge → cycle)?
    fn is_in_progress(&self, ty: &Type) -> bool {
        self.in_progress.iter().any(|t| t == ty)
    }
}

impl DescriptorBlob {
    fn new() -> Self {
        DescriptorBlob { buf: Vec::new() }
    }

    fn align4(&mut self) {
        while !self.buf.len().is_multiple_of(4) {
            self.buf.push(0);
        }
    }

    fn pos(&self) -> usize {
        self.buf.len()
    }

    /// Reserve a 24-byte descriptor record at a 4-aligned offset; return it.
    fn reserve_desc(&mut self) -> usize {
        self.align4();
        let at = self.buf.len();
        self.buf.extend_from_slice(&[0u8; DESC_SIZE]);
        at
    }

    fn write_i32(&mut self, at: usize, v: i32) {
        self.buf[at..at + 4].copy_from_slice(&v.to_le_bytes());
    }

    fn set_kind(&mut self, desc_at: usize, kind: DescriptorKind) {
        self.write_i32(desc_at + OFF_KIND, kind as i32);
    }

    /// Set a self-relative offset stored at `field_at` to point at `target_at`.
    fn set_self_rel(&mut self, field_at: usize, target_at: usize) {
        let rel = target_at as isize - field_at as isize;
        self.write_i32(field_at, rel as i32);
    }

    /// Append a `BlobStr` (`[len:i32 | bytes]`, NOT NUL-terminated); return its
    /// offset (the `len` field).
    fn append_str(&mut self, s: &str) -> usize {
        self.align4();
        let at = self.buf.len();
        self.buf.extend_from_slice(&(s.len() as i32).to_le_bytes());
        self.buf.extend_from_slice(s.as_bytes());
        at
    }
}

// ════════════════════════════════════════════════════════════════════════════
// Discovery — the covered modules' slot claims (trace-codegen.md §1).
// ════════════════════════════════════════════════════════════════════════════

/// Compute the traced set of a trace form whose target covers `trace_modules`
/// (`trace-codegen.md` §1.3). Groups are the listed modules together with
/// `module_path`, visited in `BTreeSet` order, each ordered by table key, so
/// the result does not depend on table iteration. A listed module's table is read
/// whole. When `module_path` is not listed, its group holds only the instances
/// whose template module is listed. A group's module with no table is refused
/// at the form's `span`.
///
/// An entry is selected when it claims a callable GOT slot and its scheme is a
/// function (§1.1). The slot's contents are not read: slot layout is fixed
/// before codegen, while publication depends on compilation and load order.
/// The emitted swap installs a wrapper only over a non-zero original, so that
/// check happens at run time. Constrained-poly and overloaded base names claim
/// no slot. Arity and param/result types come from the scheme. An instance's
/// frame is named by its template's owner as typecheck recorded it (§1.4).
///
/// Free function so it is unit-testable against a hand-built `DashMap`
/// without a full `FnCompiler`.
fn discover_traced_fns_from_tables<C, L>(
    symbol_tables: &dashmap::DashMap<ModuleFullPath, cranelisp_types::SymbolTable<C, L>>,
    module_path: &ModuleFullPath,
    trace_modules: &BTreeSet<ModuleFullPath>,
    span: Span,
) -> Result<Vec<TracedFnInfo>, CranelispError>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let groups: BTreeSet<&ModuleFullPath> = trace_modules.iter().chain([module_path]).collect();
    let mut traced = Vec::new();
    for covered_module in groups {
        let read_whole = trace_modules.contains(covered_module);
        let Some(table) = symbol_tables.get(covered_module) else {
            return Err(CranelispError::CodegenError {
                message: format!(
                    "trace form in '{module_path}' covers module '{covered_module}', which has no symbol table"
                ),
                location: ErrorLocation::from_span(span),
            });
        };
        let group_start = traced.len();
        for (name, entry) in table.all_symbols() {
            let (Some(callable), Some(slot)) = (entry.callable(), entry.callable_got_slot()) else {
                continue;
            };
            let Type::Fn(params, ret) = &callable.arm.scheme.ty else {
                continue;
            };
            if !read_whole
                && !callable
                    .arm
                    .template_module()
                    .is_some_and(|template| trace_modules.contains(template))
            {
                continue;
            }
            let key = format!("{covered_module}/{name}");
            let frame_name = match callable.arm.template_owner() {
                Some(template) => template.to_string(),
                None => key.clone(),
            };
            traced.push(TracedFnInfo {
                key,
                frame_name,
                module_path: covered_module.clone(),
                got_slot: slot,
                arity: params.len(),
                param_types: params.clone(),
                result_type: ret.as_ref().clone(),
            });
        }
        // Table iteration is hash order; every group shares its module prefix,
        // so the key orders the group by table key.
        traced[group_start..].sort_by(|a, b| a.key.cmp(&b.key));
    }
    Ok(traced)
}

impl<'a, M: Module, C, L> FnCompiler<'a, M, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    /// Bake a single type's display descriptor into `blob`, returning the byte
    /// offset of the descriptor record (the blob root for that type).
    ///
    /// Termination is by `memo` (FIXME 0340): a type already on the bake stack
    /// (`in_progress`) is a cycle back-edge and degrades to `TypeVar`; a type
    /// already fully baked (`done`) reuses its offset (DAG sharing). The
    /// `MAX_DESCRIPTOR_DEPTH` guard remains as a defensive backstop for any
    /// non-cyclic-but-pathologically-deep nesting the type-identity memo would
    /// not catch (it cannot recur forever because compound types are recorded in
    /// `in_progress` before their fields are visited).
    fn bake_descriptor(
        &self,
        blob: &mut DescriptorBlob,
        memo: &mut BakeMemo,
        ty: &Type,
        depth: usize,
        span: Span,
    ) -> Result<usize, CranelispError> {
        if depth >= MAX_DESCRIPTOR_DEPTH {
            let d = blob.reserve_desc();
            blob.set_kind(d, DescriptorKind::TypeVar);
            return Ok(d);
        }
        match ty {
            Type::Int => {
                let d = blob.reserve_desc();
                blob.set_kind(d, DescriptorKind::Int);
                Ok(d)
            }
            Type::Bool => {
                let d = blob.reserve_desc();
                blob.set_kind(d, DescriptorKind::Bool);
                Ok(d)
            }
            Type::Float => {
                let d = blob.reserve_desc();
                blob.set_kind(d, DescriptorKind::Float);
                Ok(d)
            }
            Type::String => {
                let d = blob.reserve_desc();
                blob.set_kind(d, DescriptorKind::String);
                Ok(d)
            }
            Type::Fn(_, _) => {
                let d = blob.reserve_desc();
                blob.set_kind(d, DescriptorKind::Fn);
                Ok(d)
            }
            Type::Var(_) | Type::TyConApp(_, _) => {
                // Residual type variable / higher-kinded application with no
                // concrete instantiation at this site — bare-value fallback.
                let d = blob.reserve_desc();
                blob.set_kind(d, DescriptorKind::TypeVar);
                Ok(d)
            }
            Type::ADT(..) if ty.is_io() => {
                // An IO value renders as a marker: no children, no payload.
                let d = blob.reserve_desc();
                blob.set_kind(d, DescriptorKind::Io);
                Ok(d)
            }
            Type::ADT(fqtn, type_args) => {
                // Cycle back-edge: this exact ADT is already being baked higher
                // on the stack — degrade to TypeVar (bare value) to terminate.
                if memo.is_in_progress(ty) {
                    let d = blob.reserve_desc();
                    blob.set_kind(d, DescriptorKind::TypeVar);
                    return Ok(d);
                }
                // DAG sharing: an identical ADT already fully baked — reuse it.
                if let Some(off) = memo.lookup_done(ty) {
                    return Ok(off);
                }
                memo.in_progress.push(ty.clone());
                let off = if crate::heap::AbiLayoutType::of(fqtn)
                    == Some(crate::heap::AbiLayoutType::Vec)
                {
                    self.bake_vec(blob, memo, type_args.first(), depth, span)?
                } else {
                    self.bake_adt(blob, memo, fqtn, type_args, depth, span)?
                };
                memo.in_progress.retain(|t| t != ty);
                memo.done.push((ty.clone(), off));
                Ok(off)
            }
        }
    }

    /// Bake a `Vec` descriptor: kind=Vec with exactly one child (element).
    fn bake_vec(
        &self,
        blob: &mut DescriptorBlob,
        memo: &mut BakeMemo,
        elem: Option<&Type>,
        depth: usize,
        span: Span,
    ) -> Result<usize, CranelispError> {
        let root = blob.reserve_desc();
        blob.set_kind(root, DescriptorKind::Vec);
        if let Some(elem_ty) = elem {
            let child = self.bake_descriptor(blob, memo, elem_ty, depth + 1, span)?;
            blob.set_self_rel(root + OFF_CHILD0, child);
        }
        Ok(root)
    }

    /// Bake an `Adt` descriptor: kind=Adt with a type-name BlobStr + a CtorTable.
    ///
    /// CtorTable: `[n_ctors:i32 | single_match:i32 | case:i32 | CtorEntry[n]]`, where
    /// `case` is the type's `SumRepr::code`. A type with no definition is refused.
    /// CtorEntry: `[tag:i32 | n_fields:i32 | name_off:i32 | fields_off:i32]`.
    /// `fields_off` → array of `n_fields` self-relative i32 offsets, each → a
    /// field child descriptor (concrete-substituted).
    fn bake_adt(
        &self,
        blob: &mut DescriptorBlob,
        memo: &mut BakeMemo,
        fqtn: &FQTypeName,
        type_args: &[Type],
        depth: usize,
        span: Span,
    ) -> Result<usize, CranelispError> {
        let root = blob.reserve_desc();
        blob.set_kind(root, DescriptorKind::Adt);

        // The walker reads a value by its case, so a type with no definition,
        // which has none, is refused rather than baked without a table.
        let type_def = self.ctx.lookup_type_def(fqtn).ok_or_else(|| {
            super::context::keying_drift_at(
                span,
                format!("trace descriptor for type '{fqtn}': it has no type definition"),
            )
        })?;
        let metas = self.ctx.constructor_metas(&type_def, span)?;
        let case = self.ctx.sum_repr_at(fqtn, span)?;
        // single_match: exactly one constructor whose name equals the type name
        // (spec §1.5 — suppress the `Type.` prefix, e.g. `(Point 3 4)`).
        let type_name = fqtn.name.as_ref();
        let single_match = type_def.constructors.len() == 1
            && type_def
                .constructors
                .first()
                .map(|c| c.as_ref() == type_name)
                .unwrap_or(false);

        // Bake child field descriptors FIRST (so their offsets exist), tracking
        // per-constructor (tag, ctor_name, Vec<field_desc_off>).
        struct CtorBake {
            tag: i32,
            name: String,
            field_descs: Vec<usize>,
        }
        let mut ctor_bakes: Vec<CtorBake> = Vec::with_capacity(metas.len());
        for (ctor_name, meta) in type_def.constructors.iter().zip(metas.iter()) {
            let declared: Vec<Type> = meta.fields.iter().map(|f| f.ty.clone()).collect();
            let field_types = crate::schema::ctor_field_types_at(
                &declared,
                &meta.params,
                type_args,
            )
            .map_err(|refusal| {
                super::context::keying_drift_at(
                    span,
                    format!("trace descriptor for constructor '{fqtn}.{ctor_name}': {refusal}"),
                )
            })?;
            let mut field_descs = Vec::with_capacity(field_types.len());
            for field_ty in &field_types {
                let fd = self.bake_descriptor(blob, memo, field_ty, depth + 1, span)?;
                field_descs.push(fd);
            }
            ctor_bakes.push(CtorBake {
                tag: meta.tag as i32,
                name: ctor_name.as_ref().to_string(),
                field_descs,
            });
        }

        // Bake the type-name BlobStr.
        let type_name_off = blob.append_str(type_name);

        // Bake ctor-name BlobStrs and per-ctor field-offset arrays.
        // ctor_name_off[i], fields_arr_off[i] (0 if no fields).
        let mut ctor_name_offs = Vec::with_capacity(ctor_bakes.len());
        let mut fields_arr_offs = Vec::with_capacity(ctor_bakes.len());
        for cb in &ctor_bakes {
            let name_off = blob.append_str(&cb.name);
            ctor_name_offs.push(name_off);
            if cb.field_descs.is_empty() {
                fields_arr_offs.push(None);
            } else {
                // An array of n self-relative i32 offsets, each pointing at the
                // already-baked field child descriptor.
                blob.align4();
                let arr_at = blob.pos();
                // Reserve the array slots.
                for _ in &cb.field_descs {
                    blob.buf.extend_from_slice(&0i32.to_le_bytes());
                }
                for (i, &fd) in cb.field_descs.iter().enumerate() {
                    blob.set_self_rel(arr_at + i * 4, fd);
                }
                fields_arr_offs.push(Some(arr_at));
            }
        }

        // Bake the CtorTable. Header [n_ctors | single_match | case] then
        // entries; `case` is the type's `SumRepr::code`.
        blob.align4();
        let ctab = blob.pos();
        blob.buf
            .extend_from_slice(&(ctor_bakes.len() as i32).to_le_bytes());
        blob.buf
            .extend_from_slice(&(if single_match { 1i32 } else { 0i32 }).to_le_bytes());
        blob.buf
            .extend_from_slice(&i32::from(case.code()).to_le_bytes());
        let entries_at = blob.pos();
        // Reserve entry records (4 i32 = 16 bytes each).
        for _ in &ctor_bakes {
            blob.buf.extend_from_slice(&[0u8; 16]);
        }
        for (i, cb) in ctor_bakes.iter().enumerate() {
            let e = entries_at + i * 16;
            blob.write_i32(e, cb.tag); // tag
            blob.write_i32(e + 4, cb.field_descs.len() as i32); // n_fields
            blob.set_self_rel(e + 8, ctor_name_offs[i]); // name_off (self-rel)
            match fields_arr_offs[i] {
                Some(arr_at) => blob.set_self_rel(e + 12, arr_at), // fields_off
                None => blob.write_i32(e + 12, 0),
            }
        }

        // Link root.name_off + root.ctors_off (self-relative).
        blob.set_self_rel(root + OFF_NAME, type_name_off);
        blob.set_self_rel(root + OFF_CTORS, ctab);
        Ok(root)
    }

    /// Bake the descriptors one traced function's described values need —
    /// parameters in order, then the result — into one read-only data symbol
    /// (`tracing.md` §3.4). A function whose values are all scalars bakes none.
    fn bake_descriptor_blob(
        &mut self,
        tf: &TracedFnInfo,
        span: Span,
    ) -> Result<DescriptorSet, CranelispError> {
        let values: Vec<&Type> = tf
            .param_types
            .iter()
            .chain(std::iter::once(&tf.result_type))
            .collect();
        let is_described = |ty: &&Type| TraceRep::of(ty) == TraceRep::Described;
        let described: Vec<&Type> = values.iter().copied().filter(is_described).collect();
        if described.is_empty() {
            return Ok(DescriptorSet {
                data_id: None,
                roots: vec![None; values.len()],
            });
        }
        let (data_id, baked) = self.bake_descriptor_roots(&described, &tf.key, span)?;
        let mut baked = baked.into_iter();
        let roots = values
            .iter()
            .map(|ty| if is_described(ty) { baked.next() } else { None })
            .collect();
        Ok(DescriptorSet {
            data_id: Some(data_id),
            roots,
        })
    }

    /// Bake `types` into one blob, in order, and emit it as a read-only
    /// anonymous data symbol. Returns the symbol and each type's root offset,
    /// so a caller addresses a descriptor as a `global_value` against the
    /// symbol plus its root. One memo serves the blob: coinciding types share
    /// one record, and a recursive type terminates at its back-edge.
    /// `subject` names the owner in codegen errors.
    fn bake_descriptor_roots(
        &mut self,
        types: &[&Type],
        subject: &str,
        span: Span,
    ) -> Result<(cranelift_module::DataId, Vec<usize>), CranelispError> {
        let mut blob = DescriptorBlob::new();
        let mut memo = BakeMemo::new();
        let mut roots = Vec::with_capacity(types.len());
        for ty in types {
            roots.push(self.bake_descriptor(&mut blob, &mut memo, ty, 0, span)?);
        }

        let data_id = self
            .module
            .declare_anonymous_data(false, false)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to declare trace descriptor data for '{subject}': {e}"),
                location: ErrorLocation::from_span(span),
            })?;
        let mut desc = cranelift_module::DataDescription::new();
        // 4-byte alignment matches `align_of::<DisplayDescriptor>() == 4`.
        desc.set_align(4);
        desc.define(blob.buf.into_boxed_slice());
        self.module
            .define_data(data_id, &desc)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to define trace descriptor data for '{subject}': {e}"),
                location: ErrorLocation::from_span(span),
            })?;
        Ok((data_id, roots))
    }

    /// The traced set of a form in the compiled target's body, over that
    /// target's covered set; see [`discover_traced_fns_from_tables`].
    fn discover_traced_fns(&self, span: Span) -> Result<Vec<TracedFnInfo>, CranelispError> {
        discover_traced_fns_from_tables(
            self.ctx.symbol_tables,
            &self.ctx.current_module,
            self.ctx.trace_modules,
            span,
        )
    }

    /// Compile a `(trace body)` expression (`trace-codegen.md` §5.1).
    ///
    /// Returns a `Value` that is a heap pointer to a `Trace` ADT.
    pub(crate) fn compile_trace(
        &mut self,
        body: &MonoExpr,
        span: Span,
    ) -> Result<Value, CranelispError> {
        let traced = self.discover_traced_fns(span)?;

        // Group by defining module (each module has its own GOT table + GOT
        // data symbol), so each group references its own GOT **data symbol**
        // for relocation-based addressing (FIXME 0275). The `primitives` group
        // swaps in every mode like any other module: its GOT is an exported
        // static slab (FIXME 0280).
        let mut got_groups: Vec<(cranelisp_types::ModuleFullPath, Vec<&TracedFnInfo>)> = Vec::new();
        for tf in &traced {
            if let Some(grp) = got_groups.iter_mut().find(|(m, _)| *m == tf.module_path) {
                grp.1.push(tf);
            } else {
                got_groups.push((tf.module_path.clone(), vec![tf]));
            }
        }

        // The form's first call: every swap and the collect take its result.
        let form = self.emit_intrinsic_value("cranelisp_trace_begin", &[], span)?;

        // For each GOT group: compile wrappers and emit the swap. The saved
        // value carries the GOT base (a `global_value`, recomputed for
        // restore) alongside the swap's saved table. A form whose discovery
        // selects nothing has no group, and so no swap and no restore.
        let mut swap_results: Vec<(GotGroupRelocs, Value)> = Vec::new();

        for (module_path, group) in &got_groups {
            let n = group.len();

            // --- GOT base: relocation against the module's GOT data symbol ---
            // (NOT the stale compiling-process `got_base` iconst). Declared
            // `Linkage::Import`; emitted (object) / registered (JIT) elsewhere.
            // This is the same pattern `apply.rs::compile_direct_call` uses.
            let got_sym = crate::compiler::got_data_symbol_name(module_path);
            let got_data_id = self
                .module
                .declare_data(&got_sym, Linkage::Import, false, false)
                .map_err(|e| CranelispError::CodegenError {
                    message: format!("failed to declare GOT data '{got_sym}': {e}"),
                    location: ErrorLocation::from_span(span),
                })?;

            // The site's three buffers (trace-codegen.md §5.1). `slots` and
            // `wrappers` are read-only; `originals` is written only by a
            // recording form's swap and read by the site's wrappers.
            let mut slots_bytes = Vec::with_capacity(n * 4);
            for tf in group {
                slots_bytes.extend_from_slice(&(tf.got_slot as u32).to_le_bytes());
            }
            let slots_data_id = self.emit_ro_data(&slots_bytes, 4, "trace slots", span)?;
            let originals_data_id = self.emit_zero_data(n * 8, 8, true, "trace originals", span)?;
            let wrapper_ids = group
                .iter()
                .enumerate()
                .map(|(i, tf)| self.compile_trace_wrapper_fn(tf, originals_data_id, i, span))
                .collect::<Result<Vec<_>, _>>()?;
            let wrappers_data_id = self.emit_wrappers_data(&wrapper_ids, span)?;

            let got_base_val = {
                let gv = self
                    .module
                    .declare_data_in_func(got_data_id, self.builder.func);
                self.builder.ins().global_value(types::I64, gv)
            };
            let [wrappers_base, originals_base] =
                [wrappers_data_id, originals_data_id].map(|data_id| {
                    let gv = self.module.declare_data_in_func(data_id, self.builder.func);
                    self.builder.ins().global_value(types::I64, gv)
                });

            let slots_val = {
                let gv = self
                    .module
                    .declare_data_in_func(slots_data_id, self.builder.func);
                self.builder.ins().global_value(types::I64, gv)
            };
            let n_val = self.builder.ins().iconst(types::I64, n as i64);
            let saved_got_val = self.emit_intrinsic_value(
                "cranelisp_trace_swap_got",
                &[
                    form,
                    got_base_val,
                    n_val,
                    slots_val,
                    wrappers_base,
                    originals_base,
                ],
                span,
            )?;
            swap_results.push((GotGroupRelocs { got_data_id }, saved_got_val));
        }

        // Compile the body expression. Its spark sites keep the ordinary
        // create-gate, which declines while this thread records
        // (trace-codegen.md §2).
        let saved_tail = self.in_tail_position;
        self.in_tail_position = false;
        let body_result = self.compile_expr(body)?;
        self.in_tail_position = saved_tail;

        // Restore GOTs in reverse order. The GOT base is recomputed via
        // `global_value` against the same GOT data symbol — never the stale
        // compiling-process `got_base` (FIXME 0275).
        for (relocs, saved_got_val) in swap_results.iter().rev() {
            let gv = self
                .module
                .declare_data_in_func(relocs.got_data_id, self.builder.func);
            let got_base_val = self.builder.ins().global_value(types::I64, gv);
            emit_intrinsic_call(
                &mut self.builder,
                self.module,
                "cranelisp_trace_restore_got",
                &[got_base_val, *saved_got_val],
                span,
            )?;
        }

        // The form's one collect, last: it closes the form and borrows the
        // body's value, described by the body's static type when that is not
        // a scalar (§4.2).
        let body_ty = body.ty().to_type();
        let rep = TraceRep::of(&body_ty);
        let mut words = vec![form, body_result];
        if rep == TraceRep::Described {
            let (root_data_id, roots) =
                self.bake_descriptor_roots(&[&body_ty], "the trace root", span)?;
            let gv = self
                .module
                .declare_data_in_func(root_data_id, self.builder.func);
            let base = self.builder.ins().global_value(types::I64, gv);
            words.push(self.builder.ins().iadd_imm(base, roots[0] as i64));
        }
        let trace_node = self.emit_intrinsic_value(rep.entry(&COLLECT_ENTRIES), &words, span)?;

        // Every GOT is restored and the form is closed, so the release's drop
        // glue is never recorded (§4.3).
        self.emit_release(body_result, body.ty())?;
        Ok(trace_node)
    }

    /// Emit a read-only data symbol with the given bytes + alignment, returning
    /// its `DataId`. Used for compile-time-constant trace buffers (slot index
    /// array, function-name bytes) — mode-agnostic, no leak, no baked absolute.
    ///
    /// `pub(crate)` so the platform-dispatch fn-name bake (`apply.rs::stamp_platform_fn_name`,
    /// S81 / FIXME 0327) reuses the same data-symbol family per BC §3.
    pub(crate) fn emit_ro_data(
        &mut self,
        bytes: &[u8],
        align: u64,
        what: &str,
        span: Span,
    ) -> Result<cranelift_module::DataId, CranelispError> {
        let data_id = self
            .module
            .declare_anonymous_data(false, false)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to declare {what} data: {e}"),
                location: ErrorLocation::from_span(span),
            })?;
        let mut desc = cranelift_module::DataDescription::new();
        desc.set_align(align);
        desc.define(bytes.to_vec().into_boxed_slice());
        self.module
            .define_data(data_id, &desc)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to define {what} data: {e}"),
                location: ErrorLocation::from_span(span),
            })?;
        Ok(data_id)
    }

    /// Emit a zero-initialised data symbol of `len` bytes, returning its
    /// `DataId`. `writable = true` for a runtime-filled buffer (a site's
    /// originals, filled by the swap). `define` with explicit zero bytes (not
    /// `define_zeroinit`) keeps the symbol in a regular `__DATA` section so
    /// macOS `ld` does not segfault applying the wrapper's relocations against a
    /// BSS atom (same rationale as `define_module_got_data`).
    fn emit_zero_data(
        &mut self,
        len: usize,
        align: u64,
        writable: bool,
        what: &str,
        span: Span,
    ) -> Result<cranelift_module::DataId, CranelispError> {
        let data_id = self
            .module
            .declare_anonymous_data(writable, false)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to declare {what} data: {e}"),
                location: ErrorLocation::from_span(span),
            })?;
        let mut desc = cranelift_module::DataDescription::new();
        desc.set_align(align);
        desc.define(vec![0u8; len].into_boxed_slice());
        self.module
            .define_data(data_id, &desc)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to define {what} data: {e}"),
                location: ErrorLocation::from_span(span),
            })?;
        Ok(data_id)
    }

    /// Emit a site's `wrappers` buffer: read-only, 8-byte aligned data whose
    /// entry `i` is a function-address relocation against `wrappers[i]`
    /// (`trace-codegen.md` §5.1).
    fn emit_wrappers_data(
        &mut self,
        wrappers: &[FuncId],
        span: Span,
    ) -> Result<cranelift_module::DataId, CranelispError> {
        let data_id = self
            .module
            .declare_anonymous_data(false, false)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to declare trace wrappers data: {e}"),
                location: ErrorLocation::from_span(span),
            })?;
        let mut desc = cranelift_module::DataDescription::new();
        desc.set_align(8);
        desc.define(vec![0u8; wrappers.len() * 8].into_boxed_slice());
        for (i, &wrapper) in wrappers.iter().enumerate() {
            let func_ref = self.module.declare_func_in_data(wrapper, &mut desc);
            desc.write_function_addr((i * 8) as u32, func_ref);
        }
        self.module
            .define_data(data_id, &desc)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to define trace wrappers data: {e}"),
                location: ErrorLocation::from_span(span),
            })?;
        Ok(data_id)
    }

    /// Compile the trace wrapper that stands in a traced function's GOT slot
    /// while a recording form is active (`trace-codegen.md` §5.3). Its
    /// signature is the traced function's.
    fn compile_trace_wrapper_fn(
        &mut self,
        tf: &TracedFnInfo,
        originals_data_id: cranelift_module::DataId,
        originals_index: usize,
        span: Span,
    ) -> Result<FuncId, CranelispError> {
        let sig = self.trace_wrapper_signature(tf);
        let wrapper_func_id = self.module.declare_anonymous_function(&sig).map_err(|e| {
            CranelispError::CodegenError {
                message: format!("failed to declare trace wrapper for '{}': {}", tf.key, e),
                location: ErrorLocation::from_span(span),
            }
        })?;
        let wrapper_func = self.trace_wrapper_body(
            tf,
            wrapper_func_id,
            originals_data_id,
            originals_index,
            span,
        )?;
        let mut ctx = cranelift::codegen::Context::for_function(wrapper_func);
        self.module
            .define_function(wrapper_func_id, &mut ctx)
            .map_err(|e| CranelispError::CodegenError {
                message: format!("failed to define trace wrapper for '{}': {}", tf.key, e),
                location: ErrorLocation::from_span(span),
            })?;
        Ok(wrapper_func_id)
    }

    /// A wrapper's signature: the traced function's words in and out.
    fn trace_wrapper_signature(&self, tf: &TracedFnInfo) -> Signature {
        let mut sig = self.module.make_signature();
        sig.params
            .extend((0..tf.arity).map(|_| AbiParam::new(types::I64)));
        sig.returns.push(AbiParam::new(types::I64));
        sig
    }

    /// Build a wrapper's body:
    ///
    /// ```text
    /// cranelisp_trace_enter(name_ptr, name_len)
    /// per parameter:  cranelisp_trace_param_<rep>(arg[, descriptor])
    /// fence
    /// result = call_indirect(load originals[i], args)
    /// cranelisp_trace_exit_<rep>(result[, descriptor])
    /// return result
    /// ```
    ///
    /// Each value is handed to the runtime once and the wrapper holds no
    /// String: the runtime renders only on the recording thread. The
    /// parameter calls precede the original call, which consumes the
    /// arguments; the exit call borrows the result before it is returned. The
    /// original is loaded from the originals buffer, never through the
    /// swapped slot, so the wrapper does not call itself; a recursive call
    /// inside the original goes through the swapped GOT and builds the tree.
    fn trace_wrapper_body(
        &mut self,
        tf: &TracedFnInfo,
        wrapper_func_id: FuncId,
        originals_data_id: cranelift_module::DataId,
        originals_index: usize,
        span: Span,
    ) -> Result<cranelift::codegen::ir::Function, CranelispError> {
        assert_eq!(
            tf.arity,
            tf.param_types.len(),
            "trace wrapper arity mismatch for '{}': arity={} but param_types={}",
            tf.key,
            tf.arity,
            tf.param_types.len()
        );
        let desc_set = self.bake_descriptor_blob(tf, span)?;
        let name_data_id = self.emit_ro_data(tf.frame_name.as_bytes(), 1, "trace name", span)?;
        let sig = self.trace_wrapper_signature(tf);

        let mut wrapper_func = cranelift::codegen::ir::Function::with_name_signature(
            cranelift::codegen::ir::UserFuncName::user(0, wrapper_func_id.as_u32()),
            sig.clone(),
        );
        let mut wrapper_ctx = FunctionBuilderContext::new();
        let mut wb = FunctionBuilder::new(&mut wrapper_func, &mut wrapper_ctx);
        let entry = wb.create_block();
        wb.append_block_params_for_function_params(entry);
        wb.switch_to_block(entry);
        wb.seal_block(entry);
        let args: Vec<Value> = wb.block_params(entry).to_vec();

        // The descriptor blob's base, materialised once when any value is
        // described (one relocation in object mode).
        let blob_base = desc_set.data_id.map(|data_id| {
            let gv = self.module.declare_data_in_func(data_id, wb.func);
            wb.ins().global_value(types::I64, gv)
        });
        let words_of = |wb: &mut FunctionBuilder, value: Value, root: Option<usize>| {
            let mut words = vec![value];
            if let (Some(base), Some(root)) = (blob_base, root) {
                words.push(wb.ins().iadd_imm(base, root as i64));
            }
            words
        };

        // The name is a relocation against its data symbol, never a baked
        // compiling-process pointer (FIXME 0275).
        let name_gv = self.module.declare_data_in_func(name_data_id, wb.func);
        let name_ptr = wb.ins().global_value(types::I64, name_gv);
        let name_len = wb.ins().iconst(types::I64, tf.frame_name.len() as i64);
        emit_intrinsic_call(
            &mut wb,
            self.module,
            "cranelisp_trace_enter",
            &[name_ptr, name_len],
            span,
        )?;

        for (i, ty) in tf.param_types.iter().enumerate() {
            let words = words_of(&mut wb, args[i], desc_set.roots[i]);
            let entry = TraceRep::of(ty).entry(&PARAM_ENTRIES);
            emit_intrinsic_call(&mut wb, self.module, entry, &words, span)?;
        }

        let sig_ref = wb.import_signature(sig);
        let originals_gv = self.module.declare_data_in_func(originals_data_id, wb.func);
        let originals_base = wb.ins().global_value(types::I64, originals_gv);
        // Pairs with the swap's release fence: orders this load after the
        // caller's load of the GOT slot that reached this wrapper, which a
        // control dependency does not on a weakly ordered target (§5.1).
        wb.ins().fence();
        let code_ptr = wb.ins().load(
            types::I64,
            MemFlags::trusted(),
            originals_base,
            (originals_index * 8) as i32,
        );
        let original = wb.ins().call_indirect(sig_ref, code_ptr, &args);
        let result = wb.inst_results(original)[0];

        let words = words_of(&mut wb, result, desc_set.roots[tf.arity]);
        let entry = TraceRep::of(&tf.result_type).entry(&EXIT_ENTRIES);
        emit_intrinsic_call(&mut wb, self.module, entry, &words, span)?;

        wb.ins().return_(&[result]);
        wb.seal_all_blocks();
        wb.finalize();
        Ok(wrapper_func)
    }
} // impl FnCompiler — trace codegen

/// Per-GOT-group relocation handles retained across the body so the restore
/// path can recompute the GOT base via the same `global_value` relocation the
/// swap path used (FIXME 0275 — never the stale compiling-process `got_base`).
struct GotGroupRelocs {
    got_data_id: cranelift_module::DataId,
}

/// One traced function's baked descriptors: a single read-only data symbol,
/// absent when no value is described, and the blob-root byte offset of each
/// described value — parameters in order, then the result; `None` for a
/// scalar. The wrapper addresses a descriptor as `blob_base + offset`.
struct DescriptorSet {
    data_id: Option<cranelift_module::DataId>,
    roots: Vec<Option<usize>>,
}

#[cfg(test)]
mod tests;
