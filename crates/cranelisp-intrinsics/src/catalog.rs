//! The published flat Import-catalog of this crate's backend-emitted-call
//! targets — `intrinsics_table()` + [`IntrinsicEntry`]
//! (`design/intrinsics/intrinsics-table.md`).
//!
//! BC §4b invariant 11: intrinsics self-publishes its catalog, a flat
//! `name → (register classes, ptr)` table of the backend-emitted-call targets
//! this crate owns. Backend is a reader of this table, not its owner.
//!
//! # The signature is register classes, not a `cranelisp-types` type
//!
//! Invariant 10 forbids type names at this surface. What the backend needs to
//! declare a call is where each value travels, and every value crosses in one
//! register: an [`AbiClass`] per parameter and for the result. What a word
//! means is stated by the entry's Rust signature. Each row derives its classes
//! from its function's pointer type (`signature`), so a row cannot disagree
//! with its function and still compile.
//!
//! # `pub fn` not `pub static` (S76 seam-3 ruling)
//!
//! `IntrinsicEntry` holds a `*const u8` (`!Sync`), so a `pub static` of
//! `&[IntrinsicEntry]` would need an `unsafe impl Sync` wrapper. The fn form
//! hands out a per-call shared `&'static` borrow of the slice literal instead.
//!
//! # ABI guardrail (BC §6)
//!
//! Each entry's `name` is the emitted-call ABI string — the per-module extern's
//! `#[export_name]` / `#[no_mangle]` linker symbol. This table *republishes* those
//! established names; it does NOT touch the per-module attributes or `pub` paths
//! and does NOT redefine the ABI. Three things MUST agree per name: the extern's
//! export name, this table's `name`, and the name backend emits the `Import`
//! against. A typo in a `name` is an unresolved-symbol crash at JIT-finalize or
//! `--link`, not a compile error — see the unit tests below (the durable guard).
//!
//! # Three resolution points, never codegen
//!
//! The table is consumed at three points (BC §4b invariant 11): (a) JIT construct
//! — `JITBuilder::symbol(name, ptr)` at `Jit::new(symbol_tables)` setup; (b)
//! cache-hit load — `Linker::register_symbol(name, ptr)`; (c) `--link` — names
//! resolved against the `cranelisp-intrinsics` archive (no code reads the table
//! here; the name agreement is the contract). All three register *every* entry
//! unconditionally (no conditional registration — crate-root `//!` forbidden
//! pattern 1). NEVER consumed at codegen.
//!
//! # Asymmetry vs `PRIMITIVES_TABLE`
//!
//! `cranelisp_primitives::PRIMITIVES_TABLE` is a `SymbolTable` + `Arc<GotTable>`
//! mounted into the session (primitives ride the GOT-indirect path). This catalog
//! is a flat slice, Import-dispatched, never mounted, never GOT-slotted — because
//! intrinsics are not a module (invariant 9).
//!
//! # Scope — what is NOT here
//!
//! The int-owned host-promised externs (`discover-tests`) and the GOT-dispatched
//! primitives (`add-i64`, `str-concat`, `vec-len`, …) are deliberately absent.
//! This catalog is the `cranelisp-intrinsics` crate's contribution only, not the
//! complete JIT symbol universe. The exact name set, and so the entry count, is
//! owned by this module's test list `EXPECTED_NAMES`, pinned by
//! `name_set_is_exactly_the_expected_names`; it is not restated here.

mod signature;
use cranelisp_platform::PollFn;
use signature::{AbiParam, catalog_row, poll_leaf_row};

use crate::handle::{Borrowed, Owned};
use crate::trace::{DisplayDescriptor, SavedGot, TraceForm};
use crate::vec_runtime::ElemFn;
use std::ptr::NonNull;

/// The register an emitted call passes a parameter or result in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AbiClass {
    /// A 64-bit integer register: an integer, a pointer or a runtime value word.
    Word,
    /// A 64-bit float register.
    Float,
    /// A truth value, 0 or 1, in an integer register. The emitting site
    /// produces it from a comparison, never by truncating a word.
    Bool,
}

// The crate's word types cross as their word in every profile: `Owned`'s
// debug-only `Drop` changes who releases a value, not how it is passed.
impl AbiParam for Owned {
    const CLASS: AbiClass = AbiClass::Word;
}
impl AbiParam for Borrowed<'_> {
    const CLASS: AbiClass = AbiClass::Word;
}
impl AbiParam for SavedGot {
    const CLASS: AbiClass = AbiClass::Word;
}
impl AbiParam for TraceForm {
    const CLASS: AbiClass = AbiClass::Word;
}
const _: () = assert!(size_of::<Owned>() == 8 && align_of::<Owned>() == 8);
const _: () = assert!(size_of::<Borrowed<'_>>() == 8 && align_of::<Borrowed<'_>>() == 8);
const _: () = assert!(size_of::<SavedGot>() == 8 && align_of::<SavedGot>() == 8);
const _: () = assert!(size_of::<TraceForm>() == 8 && align_of::<TraceForm>() == 8);

/// One backend-emitted-call target in the published intrinsics catalog.
pub struct IntrinsicEntry {
    /// Emitted-call ABI string (the `#[export_name]` / `#[no_mangle]` linker
    /// symbol the backend emits `Linkage::Import` against). LOAD-BEARING — this
    /// MUST equal the per-module extern's export name (BC §6 guardrail).
    pub name: &'static str,
    /// Function pointer to the Rust implementation in this crate.
    pub ptr: *const u8,
    /// Each parameter's register class, in order.
    pub params: &'static [AbiClass],
    /// The result's register class, or `None` for no result.
    pub result: Option<AbiClass>,
}

/// The published flat Import-catalog of this crate's backend-emitted-call
/// targets (BC §4b invariant 11). See this module's `//!` for the consumer
/// contract, the ABI guardrail and the scope boundary.
///
/// Every call-target row's `params` and `result` exactly describe its
/// function's register use. The address-only `runtime/sleep_pollfn` row is
/// never called; its classes are the declaration its address is taken from.
pub fn intrinsics_table() -> &'static [IntrinsicEntry] {
    &[
        // Runtime infrastructure (internal, not user-callable).
        catalog_row!(
            "runtime/alloc",
            crate::alloc::heap_alloc,
            extern "C" fn(i64) -> i64,
        ),
        catalog_row!(
            "runtime/dealloc",
            crate::alloc::heap_dealloc,
            extern "C" fn(i64) -> i64,
        ),
        // Emitted before each inline dec only under the codegen-time
        // `CRANELISP_RC_DEC_CHECK` gate; registered unconditionally so the symbol
        // resolves when the gate is on (`design/intrinsics/diagnostic-modes.md` §5).
        catalog_row!(
            "runtime/rc_dec_check",
            crate::rc::rc_dec_check,
            extern "C" fn(i64) -> i64,
        ),
        // RC-stats tally helpers, emitted only under the backend's codegen-time
        // `CRANELISP_RC_STATS` gate (inert off); registered unconditionally.
        catalog_row!(
            "runtime/rc_stat_inc",
            crate::rc::rc_stat_inc,
            extern "C" fn() -> i64,
        ),
        catalog_row!(
            "runtime/rc_stat_dec",
            crate::rc::rc_stat_dec,
            extern "C" fn() -> i64,
        ),
        catalog_row!(
            "runtime/reuse_hit",
            crate::rc::reuse_hit_stat,
            extern "C" fn() -> i64,
        ),
        catalog_row!(
            "runtime/reuse_miss",
            crate::rc::reuse_miss_stat,
            extern "C" fn() -> i64,
        ),
        catalog_row!(
            "runtime/extern_adapt_str_len",
            crate::rc::extern_adapt_str_len_stat,
            extern "C" fn() -> i64,
        ),
        catalog_row!(
            "runtime/alloc_string",
            crate::heap_string::heap_alloc_string,
            extern "C" fn(*const u8, usize) -> Owned,
        ),
        catalog_row!(
            "runtime/vec_new",
            crate::vec_runtime::vec_new,
            extern "C" fn(usize) -> Owned,
        ),
        catalog_row!(
            "runtime/vec_drop_scalar",
            crate::vec_runtime::vec_drop_scalar,
            extern "C" fn(i64),
        ),
        catalog_row!(
            "runtime/vec_drop_counted",
            crate::vec_runtime::vec_drop_counted,
            extern "C" fn(i64, ElemFn),
        ),
        catalog_row!(
            "runtime/free_io_node",
            crate::drop::free_io_node,
            extern "C" fn(i64),
        ),
        catalog_row!(
            "runtime/drain_discharge",
            crate::drop::drain_discharge,
            extern "C" fn(i64, extern "C" fn(i64)),
        ),
        catalog_row!(
            "runtime/run_io",
            crate::io::cranelisp_run_io,
            extern "C" fn(Owned) -> i64,
        ),
        // `sleep`'s timer poll-fn: an address-only row whose pointer the backend
        // bakes as a poll-node `code_ptr` (`intrinsics-table.md` §2.2).
        poll_leaf_row!("runtime/sleep_pollfn", crate::reactor::sleep_pollfn),
        // IVar intrinsics for lenient evaluation (spec §12.4.3).
        catalog_row!(
            "cranelisp_ivar_create",
            crate::ivar::ivar_create,
            extern "C" fn(Owned) -> Owned,
        ),
        catalog_row!(
            "cranelisp_ivar_spark",
            crate::ivar::ivar_spark,
            extern "C" fn(Borrowed<'static>) -> i64,
        ),
        catalog_row!(
            "cranelisp_ivar_force",
            crate::ivar::ivar_force,
            extern "C" fn(Borrowed<'static>) -> i64,
        ),
        catalog_row!(
            "cranelisp_ivar_dealloc",
            crate::ivar::ivar_dealloc,
            extern "C" fn(i64) -> i64,
        ),
        // The backend create-gate's reservation primitive (lenient-eval.md §3.6.1).
        catalog_row!(
            "cranelisp_spark_budget_try_reserve",
            crate::ivar::spark_budget_try_reserve,
            extern "C" fn(usize) -> bool,
        ),
        // Vec COW targets the backend emits; not user-callable.
        catalog_row!(
            "vec-set-copy-scalar",
            crate::vec_runtime::vec_set_copy_scalar,
            extern "C" fn(Borrowed<'static>, usize, i64) -> Owned,
        ),
        catalog_row!(
            "vec-set-copy-counted",
            crate::vec_runtime::vec_set_copy_counted,
            extern "C" fn(Borrowed<'static>, usize, Owned, ElemFn) -> Owned,
        ),
        catalog_row!(
            "vec-push-copy-scalar",
            crate::vec_runtime::vec_push_copy_scalar,
            extern "C" fn(Borrowed<'static>, i64) -> Owned,
        ),
        catalog_row!(
            "vec-push-copy-counted",
            crate::vec_runtime::vec_push_copy_counted,
            extern "C" fn(Borrowed<'static>, Owned, ElemFn) -> Owned,
        ),
        catalog_row!(
            "vec-push-grow",
            crate::vec_runtime::vec_push_grow,
            extern "C" fn(Owned, i64) -> Owned,
        ),
        // The `(trace ...)` runtime family (BC §4b invariant 12; `design/arch/tracing.md`).
        catalog_row!(
            "cranelisp_trace_begin",
            crate::trace::cranelisp_trace_begin,
            extern "C" fn() -> TraceForm,
        ),
        catalog_row!(
            "cranelisp_trace_swap_got",
            crate::trace::cranelisp_trace_swap_got,
            extern "C" fn(
                TraceForm,
                *mut *const u8,
                usize,
                *const u32,
                *const *const u8,
                *mut *const u8,
            ) -> SavedGot,
        ),
        catalog_row!(
            "cranelisp_trace_restore_got",
            crate::trace::cranelisp_trace_restore_got,
            extern "C" fn(*mut *const u8, SavedGot),
        ),
        catalog_row!(
            "cranelisp_trace_enter",
            crate::trace::cranelisp_trace_enter,
            extern "C" fn(*const u8, usize),
        ),
        catalog_row!(
            "cranelisp_trace_param_int",
            crate::trace::cranelisp_trace_param_int,
            extern "C" fn(i64),
        ),
        catalog_row!(
            "cranelisp_trace_param_float",
            crate::trace::cranelisp_trace_param_float,
            extern "C" fn(f64),
        ),
        catalog_row!(
            "cranelisp_trace_param_bool",
            crate::trace::cranelisp_trace_param_bool,
            extern "C" fn(bool),
        ),
        catalog_row!(
            "cranelisp_trace_param_described",
            crate::trace::cranelisp_trace_param_described,
            extern "C" fn(Borrowed<'static>, NonNull<DisplayDescriptor>),
        ),
        catalog_row!(
            "cranelisp_trace_exit_int",
            crate::trace::cranelisp_trace_exit_int,
            extern "C" fn(i64),
        ),
        catalog_row!(
            "cranelisp_trace_exit_float",
            crate::trace::cranelisp_trace_exit_float,
            extern "C" fn(f64),
        ),
        catalog_row!(
            "cranelisp_trace_exit_bool",
            crate::trace::cranelisp_trace_exit_bool,
            extern "C" fn(bool),
        ),
        catalog_row!(
            "cranelisp_trace_exit_described",
            crate::trace::cranelisp_trace_exit_described,
            extern "C" fn(Borrowed<'static>, NonNull<DisplayDescriptor>),
        ),
        catalog_row!(
            "cranelisp_collect_trace_int",
            crate::trace::cranelisp_collect_trace_int,
            extern "C" fn(TraceForm, i64) -> Owned,
        ),
        catalog_row!(
            "cranelisp_collect_trace_float",
            crate::trace::cranelisp_collect_trace_float,
            extern "C" fn(TraceForm, f64) -> Owned,
        ),
        catalog_row!(
            "cranelisp_collect_trace_bool",
            crate::trace::cranelisp_collect_trace_bool,
            extern "C" fn(TraceForm, bool) -> Owned,
        ),
        catalog_row!(
            "cranelisp_collect_trace_described",
            crate::trace::cranelisp_collect_trace_described,
            extern "C" fn(TraceForm, Borrowed<'static>, NonNull<DisplayDescriptor>) -> Owned,
        ),
        catalog_row!(
            "cranelisp_trace_name",
            crate::trace::cranelisp_trace_name,
            extern "C" fn(Owned) -> Owned,
        ),
        catalog_row!(
            "cranelisp_trace_params",
            crate::trace::cranelisp_trace_params,
            extern "C" fn(Owned) -> Owned,
        ),
        catalog_row!(
            "cranelisp_trace_result",
            crate::trace::cranelisp_trace_result,
            extern "C" fn(Owned) -> Owned,
        ),
        catalog_row!(
            "cranelisp_trace_children",
            crate::trace::cranelisp_trace_children,
            extern "C" fn(Owned) -> Owned,
        ),
        catalog_row!(
            "cranelisp_trace_nanos",
            crate::trace::cranelisp_trace_nanos,
            extern "C" fn(Owned) -> i64,
        ),
    ]
}

#[cfg(test)]
mod tests;
