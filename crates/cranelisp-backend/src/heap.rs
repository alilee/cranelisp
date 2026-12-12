//! RC emit helpers and codegen heap classification.
//!
//! The heap layouts are defined once, in `cranelisp-intrinsics`
//! (`alloc::HeapAdt`, `alloc::HeapClosure`, `vec_runtime`) over the
//! types-owned `HeapHeader` (`design/intrinsics/heap-layout.md`). This module
//! holds the inline RC and allocation emitters other codegen calls rather than
//! spelling offsets, and converts the Vec offsets to codegen's `i32` once.
//!
//! [`HeapCategory`] + [`HeapCategory::classify`] are the codegen heap
//! classification, decided from a sum type's case
//! (`design/backend/sum-representation.md` §3).

use cranelift::prelude::*;
use cranelift_codegen::ir::AtomicRmwOp;
use cranelift_module::{FuncId, Module};

use dashmap::DashMap;

use cranelisp_types::{ConcreteType, FQTypeName, HeapHeader, ModuleFullPath, SumRepr, SymbolTable};

use cranelisp_intrinsics::vec_runtime;

// ---------------------------------------------------------------------------
// Vec offsets — the layouts are intrinsics' (`alloc::HeapAdt`,
// `alloc::HeapClosure`, `vec_runtime`); codegen addresses with `i32`
// ---------------------------------------------------------------------------

/// [`vec_runtime::LEN_OFFSET`] as a codegen offset.
pub(crate) const VEC_LEN_OFFSET: i32 = vec_runtime::LEN_OFFSET as i32;
/// [`vec_runtime::CAP_OFFSET`] as a codegen offset.
pub(crate) const VEC_CAP_OFFSET: i32 = vec_runtime::CAP_OFFSET as i32;
/// [`vec_runtime::DATA_PTR_OFFSET`] as a codegen offset.
pub(crate) const VEC_DATA_PTR_OFFSET: i32 = vec_runtime::DATA_PTR_OFFSET as i32;

// ---------------------------------------------------------------------------
// Generic heap access helpers — free functions
// ---------------------------------------------------------------------------

/// Load an i64 value from a heap object at the given byte offset.
///
/// The offset MUST come from a layout constant (HeapHeader::RC_OFFSET,
/// HeapAdt::field_offset(i), etc.) — never a bare numeric literal.
///
/// ptr is ptr-width (i64 on native); the returned value is data-width (i64).
// Narrowed to `pub(crate)` in S75 W3 — per-call-site codegen primitive; in-crate only.
pub(crate) fn heap_load(builder: &mut FunctionBuilder, ptr: Value, offset: i32) -> Value {
    builder
        .ins()
        .load(types::I64, MemFlags::trusted(), ptr, offset)
}

/// Store an i64 value into a heap object at the given byte offset.
/// Same offset rules as heap_load.
pub(crate) fn heap_store(builder: &mut FunctionBuilder, val: Value, ptr: Value, offset: i32) {
    builder.ins().store(MemFlags::trusted(), val, ptr, offset);
}

// ---------------------------------------------------------------------------
// RC emission helpers
// ---------------------------------------------------------------------------

/// Whether an inline RC operation takes the plain (non-atomic) arm: only when
/// the `CRANELISP_NONATOMIC_RC` probe is set (`design/backend/ownership-codegen.md`
/// §5.1). Tallies the decision, at codegen time, for `[RC_STATS]`'s
/// `rc_nonatomic`/`rc_atomic` split. Call once per emitted operation.
pub(crate) fn use_nonatomic_arm() -> bool {
    let nonatomic = nonatomic_rc_codegen_enabled();
    cranelisp_intrinsics::rc::tally_rc_emit(nonatomic);
    nonatomic
}

/// The emission tally [`use_nonatomic_arm`] writes, `(non_atomic_ops,
/// total_ops)`. Its state is `cranelisp-intrinsics::rc`'s, which also prints it
/// at exit, so these tests and the `[RC_STATS]` line read one count.
#[allow(dead_code)]
pub(crate) fn rc_emit_counts() -> (u64, u64) {
    cranelisp_intrinsics::rc::rc_emit_counts()
}

/// Emit an inline RC increment: `atomic_rmw(Add, ptr + RC_OFFSET, 1)`, or a
/// plain load/`iadd`/store under the probe ([`use_nonatomic_arm`]).
///
/// `module` is used only by the `CRANELISP_RC_STATS` gate, which emits a
/// `runtime/rc_stat_inc` call first.
pub(crate) fn emit_rc_inc<M: Module>(builder: &mut FunctionBuilder, module: &mut M, ptr: Value) {
    emit_rc_stat_call_gated(builder, module, "runtime/rc_stat_inc");
    let rc_addr = builder
        .ins()
        .iadd_imm(ptr, i64::from(HeapHeader::RC_OFFSET));
    let one = builder.ins().iconst(types::I64, 1);
    emit_rc_add(builder, rc_addr, one);
}

/// The count update shared by both increments.
fn emit_rc_add(builder: &mut FunctionBuilder, rc_addr: Value, one: Value) {
    if use_nonatomic_arm() {
        let cur = builder
            .ins()
            .load(types::I64, MemFlags::trusted(), rc_addr, 0);
        let new = builder.ins().iadd(cur, one);
        builder.ins().store(MemFlags::trusted(), new, rc_addr, 0);
    } else {
        builder.ins().atomic_rmw(
            types::I64,
            MemFlags::trusted(),
            AtomicRmwOp::Add,
            rc_addr,
            one,
        );
    }
}

/// The tag skip guard: one unsigned comparison of `word` with `bound`, a word
/// below it branching to `cont_block`, and the builder left in the block that
/// runs for a block. Shared by both guarded RC halves and the outer guard of
/// ADT glue, so a retain, a release and a glue body skip the same words.
///
/// The emitted shape is
///
/// ```text
///   is_tag = icmp ult word, bound
///   brif is_tag, cont_block, guarded_block
/// ```
///
/// One body for every guard makes a polarity gap between the inc and the dec
/// unrepresentable (invariant I-CT, `design/backend/transitive-drop-glue.md`
/// §4.1). Inverting the comparison here inverts every guard consistently;
/// that absolute polarity is pinned as control flow by
/// `compiler/vec_codegen/guard_convergence_tests.rs` (FIXME 0905).
///
/// The caller creates `cont_block` first: block creation order is CLIF block
/// numbering.
pub(crate) fn emit_tag_skip_guard(
    builder: &mut FunctionBuilder,
    word: Value,
    bound: u64,
    cont_block: Block,
) {
    let guarded_block = builder.create_block();
    let bound = builder.ins().iconst(types::I64, bound as i64);
    let is_tag = builder.ins().icmp(IntCC::UnsignedLessThan, word, bound);
    builder
        .ins()
        .brif(is_tag, cont_block, &[], guarded_block, &[]);
    builder.switch_to_block(guarded_block);
    builder.seal_block(guarded_block);
}

/// The bound a `Mixed` value is guarded with. `Mixed` is exactly a
/// `TagOrBlock` type, so the guarded helpers, which serve only `Mixed`, read
/// that case's bound.
pub(crate) const MIXED_TAG_BOUND: u64 = match SumRepr::TagOrBlock.tag_bound() {
    Some(bound) => bound,
    None => panic!("a TagOrBlock type is guarded by a bound"),
};

/// Emit an inline RC increment of a `Mixed` value, skipping a tag (a word
/// below [`MIXED_TAG_BOUND`], which has no RC header). Otherwise as
/// [`emit_rc_inc`].
pub(crate) fn emit_rc_inc_guarded<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    ptr: Value,
) {
    let cont_block = builder.create_block();
    emit_tag_skip_guard(builder, ptr, MIXED_TAG_BOUND, cont_block);

    // S99 stats: count only a real inc (a tag took the skip branch).
    emit_rc_stat_call_gated(builder, module, "runtime/rc_stat_inc");
    let rc_addr = builder
        .ins()
        .iadd_imm(ptr, i64::from(HeapHeader::RC_OFFSET));
    let one = builder.ins().iconst(types::I64, 1);
    emit_rc_add(builder, rc_addr, one);

    builder.ins().jump(cont_block, &[]);
    builder.switch_to_block(cont_block);
    builder.seal_block(cont_block);
}

/// FIXME 0494 localization gate (codegen-time, read once). When
/// `CRANELISP_RC_DEC_CHECK` is set, [`emit_rc_dec_guarded`] emits a
/// `runtime/rc_dec_check(ptr)` call before each inline dec. Off by default.
fn rc_dec_check_enabled() -> bool {
    static E: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *E.get_or_init(|| std::env::var_os("CRANELISP_RC_DEC_CHECK").is_some())
}

/// Emit `runtime/rc_dec_check(ptr)` immediately before an inline dec, gated on
/// the codegen-time `CRANELISP_RC_DEC_CHECK` switch (§15 row 6, the tier-3
/// category-B seam). A dec of an already-freed heap pointer then aborts AT the
/// stale dec (with the pointer + JIT stack) instead of silently corrupting a
/// reused chunk. Off by default ⇒ no emitted call ⇒ **byte-identical codegen**.
///
/// The ONE seam (Principle 7) every backend-emitted inline dec routes its check
/// through: the header-dec path ([`emit_rc_dec_guarded`]) AND the
/// Vec-aware dec (`vec_codegen::emit_vec_rc_dec_with_drop` — the COW
/// copy-branch source release + every vec teardown/scope-exit dec), so the
/// DEC_CHECK lane sees EVERY backend dec, not only the header-dec inline.
pub(crate) fn emit_rc_dec_check_gated<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    ptr: Value,
) {
    if rc_dec_check_enabled() {
        emit_gated_intrinsic_call(builder, module, "runtime/rc_dec_check", &[ptr]);
    }
}

/// S99 Wave 0 (arch Phase-2 ruling R4). Codegen-time gate for the NON-ATOMIC RC
/// measurement build. When `CRANELISP_NONATOMIC_RC` is set, the inline RC inc/dec
/// helpers emit a plain load-modify-store (`iadd`/`isub`) instead of an
/// `atomic_rmw`. **This build is UNSOUND above one worker** — a lost-update race
/// on the shared count corrupts the RC (use-after-free / leak). It exists ONLY to
/// isolate the atomic-*instruction* cost at a single-worker spark pool
/// (`RAYON_NUM_THREADS=1`, lenient still ON). Off by default ⇒ the exact
/// `atomic_rmw` path as before (byte-identical-off). It is **excluded from the
/// canonical `cargo nextest run`** and must NEVER ship. The intrinsic-side dec/inc
/// paths (`cranelisp-intrinsics::rc`/`::drop`) read the same env so a whole run is
/// consistently non-atomic.
fn nonatomic_rc_codegen_enabled() -> bool {
    static E: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *E.get_or_init(|| std::env::var_os("CRANELISP_NONATOMIC_RC").is_some())
}

/// S99 Wave 0. Codegen-time gate for RC-op instrumentation. When
/// `CRANELISP_RC_STATS` is set, each inline RC inc/dec emits a call to the
/// `runtime/rc_stat_inc` / `runtime/rc_stat_dec` catalog helper, which tallies the
/// op (printed with the alloc counts at process exit — see `cranelisp-intrinsics::
/// rc`). Off by default ⇒ no call emitted ⇒ byte-identical codegen.
pub(crate) fn rc_stats_codegen_enabled() -> bool {
    static E: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *E.get_or_init(|| std::env::var_os("CRANELISP_RC_STATS").is_some())
}

/// Emit a zero-arg `runtime/*` tally-helper call under the codegen-time
/// `CRANELISP_RC_STATS` gate (a no-op when the gate is off, so callers may invoke
/// unconditionally). The increment-II reuse/COW arms (`vec_codegen`) and the
/// `str-len` per-extern adaptation site (`apply`) reach the stats surface through
/// this one seam (Principle 7). Off ⇒ no emitted IR ⇒ byte-identical codegen.
pub(crate) fn emit_rc_stat_call_gated<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    symbol: &str,
) {
    if rc_stats_codegen_enabled() {
        emit_rc_stat_call(builder, module, symbol);
    }
}

/// Emit a call to a zero-arg `runtime/rc_stat_*` tally helper (S99 stats gate).
/// Emitted only when [`rc_stats_codegen_enabled`] is true.
fn emit_rc_stat_call<M: Module>(builder: &mut FunctionBuilder, module: &mut M, symbol: &str) {
    emit_gated_intrinsic_call(builder, module, symbol, &[]);
}

/// Call a gated diagnostic intrinsic through its catalog declaration. Every
/// compile declares the catalog before emitting a body, so a miss is a
/// compiler defect, not a program's error.
fn emit_gated_intrinsic_call<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    name: &str,
    words: &[Value],
) {
    if let Err(e) = crate::intrinsic_call::emit_intrinsic_call(
        builder,
        module,
        name,
        words,
        cranelisp_types::Span::SYNTHETIC,
    ) {
        panic!("invariant: a gated diagnostic call follows the catalog declaration: {e:?}");
    }
}

pub(crate) fn emit_rc_dec<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    ptr: Value,
    dealloc_func_id: FuncId,
    drop_glue_id: Option<FuncId>,
) {
    emit_rc_dec_guarded(builder, module, ptr, dealloc_func_id, drop_glue_id, false);
}

/// Emit an inline RC decrement and, at the last reference, the optional glue
/// call and `runtime/dealloc`.
///
/// When `guard_tag` is true the value is `Mixed`, and a word below
/// [`MIXED_TAG_BOUND`] is a tag with no RC header, so it is skipped.
///
/// The count update is `atomic_rmw(Sub)`, or a plain load/`isub`/store under
/// the probe ([`use_nonatomic_arm`]); the `old == 1` free path is the same in
/// both.
pub(crate) fn emit_rc_dec_guarded<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    ptr: Value,
    dealloc_func_id: FuncId,
    drop_glue_id: Option<FuncId>,
    guard_tag: bool,
) {
    let cont_block = builder.create_block();

    // A tag skips the dec: the same predicate as the inc half
    // (`emit_tag_skip_guard`).
    if guard_tag {
        emit_tag_skip_guard(builder, ptr, MIXED_TAG_BOUND, cont_block);
    }

    // FIXME 0494 localization (§15 row 6 — via the shared `emit_rc_dec_check_gated`
    // seam): when the codegen-time gate is on, emit `runtime/rc_dec_check(ptr)`
    // immediately before the inline atomic sub, so a dec of an already-freed heap
    // pointer aborts AT the stale dec instead of silently corrupting a reused
    // chunk. Off by default ⇒ no emitted call ⇒ byte-identical codegen.
    emit_rc_dec_check_gated(builder, module, ptr);

    // S99 stats: count the dec (placed after the tag skip so tags,
    // which never reach here, are not counted).
    emit_rc_stat_call_gated(builder, module, "runtime/rc_stat_dec");
    let rc_addr = builder
        .ins()
        .iadd_imm(ptr, i64::from(HeapHeader::RC_OFFSET));
    let one = builder.ins().iconst(types::I64, 1);
    let old_rc = if use_nonatomic_arm() {
        // The pre-decrement value stands in for the atomic_rmw's returned old value.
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

    // Branch: if old_rc == 1 (last reference), free the object.
    let cmp = builder.ins().icmp(IntCC::Equal, old_rc, one);
    let free_block = builder.create_block();

    builder.ins().brif(cmp, free_block, &[], cont_block, &[]);

    // Free path: Acquire fence, optional drop glue, then dealloc.
    builder.switch_to_block(free_block);
    builder.seal_block(free_block);
    builder.ins().fence();

    // Call drop glue if this type has heap-typed fields.
    if let Some(glue_id) = drop_glue_id {
        let glue_ref = module.declare_func_in_func(glue_id, builder.func);
        builder.ins().call(glue_ref, &[ptr]);
    }

    // Call runtime/dealloc.
    let dealloc_ref = module.declare_func_in_func(dealloc_func_id, builder.func);
    builder.ins().call(dealloc_ref, &[ptr]);

    builder.ins().jump(cont_block, &[]);

    // Continue path: nothing to do.
    builder.switch_to_block(cont_block);
    builder.seal_block(cont_block);
}

// ---------------------------------------------------------------------------
// Allocation helper
// ---------------------------------------------------------------------------

/// Emit a call to `runtime/alloc` with the given payload size (bytes).
/// Returns the base pointer (i64) to the new allocation (rc=1).
pub(crate) fn emit_alloc<M: Module>(
    builder: &mut FunctionBuilder,
    module: &mut M,
    alloc_func_id: FuncId,
    payload_size: i64,
) -> Value {
    let size_val = builder.ins().iconst(types::I64, payload_size);
    let alloc_ref = module.declare_func_in_func(alloc_func_id, builder.func);
    let call = builder.ins().call(alloc_ref, &[size_val]);
    builder.inst_results(call)[0]
}

// ---------------------------------------------------------------------------
// The case of a sum type, and the two types that are not sum types
// ---------------------------------------------------------------------------

/// The two ADTs whose layout intrinsics owns: every value is a block, and the
/// table records no constructor for either. Identified by full identity, so a
/// user type of the same name takes its own case
/// (`design/backend/sum-representation.md` §1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum AbiLayoutType {
    /// `primitives/Vec`.
    Vec,
    /// `primitives/IO`.
    Io,
}

impl AbiLayoutType {
    /// The ABI-layout type `name` names, if it names one.
    pub(crate) fn of(name: &FQTypeName) -> Option<Self> {
        if name.module.as_ref() != "primitives" {
            return None;
        }
        match name.name.as_ref() {
            "Vec" => Some(Self::Vec),
            "IO" => Some(Self::Io),
            _ => None,
        }
    }
}

/// How the values of the sum type `fqtn` are held, read from the table of its
/// own module. `None` is `sum_repr`'s refusal, or no table for the module; a
/// caller reports it and never chooses a case.
pub(crate) fn sum_repr_in<C, L>(
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    fqtn: &FQTypeName,
) -> Option<SumRepr>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let table = symbol_tables.get(&fqtn.module)?;
    cranelisp_types::sum_repr(table.value(), fqtn)
}

/// [`HeapCategory::classify`] for the backend's own sites: a refused case is a
/// keying-drift error located at `span`, the reference that needed the category.
pub(crate) fn classify_at<C, L>(
    ty: &ConcreteType,
    symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    span: cranelisp_types::Span,
) -> Result<HeapCategory, cranelisp_types::CranelispError>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    HeapCategory::classify(ty, symbol_tables).ok_or_else(|| {
        cranelisp_types::CranelispError::CodegenError {
            message: format!(
                "internal invariant violation (keying drift): the case of type '{ty:?}' is \
                 refused: its module's table does not record the type and each of its \
                 constructors"
            ),
            location: cranelisp_types::ErrorLocation::from_span(span),
        }
    })
}

// ---------------------------------------------------------------------------
// Heap classification
// ---------------------------------------------------------------------------

/// Whether a value of a type carries a count, decided from the type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HeapCategory {
    /// No value has a count: a scalar, or a sum type held as tags.
    NeverHeap,
    /// Every value is a counted block: `String`, a closure, `primitives/Vec`,
    /// `primitives/IO`, or a sum type held as blocks.
    AlwaysHeap,
    /// A sum type held as a tag or a block: a value is a block only when it is
    /// at or above its case's tag bound.
    Mixed,
}

impl HeapCategory {
    /// The category of every value of type `ty`, read from `symbol_tables`.
    ///
    /// Every scalar, `String` and function type has a category, and so do
    /// `primitives/Vec` and `primitives/IO`, which are `AlwaysHeap` by fully
    /// qualified identity. Any other ADT takes the category of its case, as
    /// `cranelisp_types::sum_repr` derives it from the table of the type's own
    /// module: `Tags` is `NeverHeap`, `Blocks` is `AlwaysHeap`, and
    /// `TagOrBlock` is `Mixed`, which no other type is.
    ///
    /// `None` only for an ADT whose case `sum_repr` refuses: the type, or one
    /// of its constructors, is not recorded in its module's table. The caller
    /// reports that; it must not choose a category.
    pub fn classify<C, L>(
        ty: &ConcreteType,
        symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
    ) -> Option<HeapCategory>
    where
        C: cranelisp_types::CodeStore,
        L: cranelisp_types::LinkerStore,
    {
        match ty {
            ConcreteType::Int | ConcreteType::Bool | ConcreteType::Float => {
                Some(HeapCategory::NeverHeap)
            }
            ConcreteType::String | ConcreteType::Fn(_, _) => Some(HeapCategory::AlwaysHeap),
            ConcreteType::ADT(fqtn, _) if AbiLayoutType::of(fqtn).is_some() => {
                Some(HeapCategory::AlwaysHeap)
            }
            ConcreteType::ADT(fqtn, _) => sum_repr_in(symbol_tables, fqtn).map(Self::of_case),
        }
    }

    /// The category of a sum type held as `repr`.
    fn of_case(repr: SumRepr) -> HeapCategory {
        match repr {
            SumRepr::Tags => HeapCategory::NeverHeap,
            SumRepr::Blocks => HeapCategory::AlwaysHeap,
            SumRepr::TagOrBlock => HeapCategory::Mixed,
        }
    }
}

// Heap classifier tests — rebuilt against the ctor-as-Def shape (S70). The
// retired `ConstructorInfo` struct is replaced by `ModuleEntry::Def { kind:
// DefKind::Constructor { type_name, tag, field_count, .. }, .. }` entries per
// constructor name; `TypeDefInfo.constructors` is `Vec<Symbol>` (names only).
// The classifier walks each name → its Def for the field count. See
// `design/backend/compile-to-module.md` §2.6 + `DefKind::Constructor` rustdoc.
#[cfg(test)]
mod heap_category_tests;

#[cfg(test)]
mod tests;
