use serde::{Deserialize, Serialize};

use crate::ModuleFullPath;

/// Which codegen queues receive work from `compile_unit`.
///
/// See design/arch/pipeline-v3.md §4 for the full design rationale.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CodegenBehaviour {
    /// Enqueue to both in-memory (JIT) and object (.o) queues.
    /// Used by REPL and --run. In-mem produces live function pointers
    /// in the GOT; object queue writes .o files in the background.
    InMemoryAndObject,

    /// Enqueue to object queue only. No JIT, no execution.
    /// Used by --link. Compiles directly to relocatable .o files.
    ObjectOnly,
}

// `CompileResult` DELETED (S119, FIXME 0918 — the S87 dead-surface class): a
// zero-consumer public type; the binary's pipeline returns its own internal
// shapes. The call-graph cluster (`CallEdge`/`CallInfo`/`CallGraph`) is
// likewise deleted — the LIVE call-graph mechanism is the per-entry
// callable lifecycle's `callees: Vec<FQSymbol>` field (Decision 21), not a
// parallel map.

/// Slot count of every module's GOT table.
///
/// It cannot be raised alone, for two reasons. Every producer of a GOT —
/// the backend's tables and the platform's exported tables — sizes its slot
/// array from this one constant, so they change together. And it must not
/// exceed [`NULLARY_TAG_THRESHOLD`], which a compile-time assertion beside
/// this constant enforces. The assertion is an arithmetic fence between the
/// two constants. It does not bound constructor tags: a constructor of a type
/// with a parameter takes no slot.
pub const GOT_TABLE_SIZE: usize = 1024;

/// The word that separates a field-less variant's tag from a block's base.
///
/// A word below the threshold is a field-less variant's tag; a word at or
/// above it is the base of a heap block. Its readers are emitted code,
/// intrinsics, primitives, the binary's display and the platform wrapper.
///
/// Readers rely on every field-less variant's tag being below the threshold.
/// Nothing establishes that. Tags are assigned by position with no bound
/// (`build_adt_entries`), so a field-less constructor at position 1,024 or
/// later of a type with a parameter is emitted as a word that every reader
/// takes for a block's base: a known defect, held failing by
/// `tests/generic_ctor_tag_threshold.rs`. A type without a parameter stays
/// below the threshold only because each of its constructors takes a slot of
/// one module's table, which the assertion below fences. Safety register row
/// R25 (`design/arch/safety-invariants.md`) carries the open correction.
pub const NULLARY_TAG_THRESHOLD: usize = 1024;

const _: () = assert!(GOT_TABLE_SIZE <= NULLARY_TAG_THRESHOLD);

// --- Module strategy and compile context ---

/// How definitions from a compilation unit integrate with existing module state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ModuleStrategy {
    /// REPL mode: add to existing module state (definitions accumulate).
    Additive,
    /// File load mode: these forms ARE the module (replace prior state).
    Replace,
}

/// Context for a compilation unit — tells the pipeline which module definitions
/// land in and what codegen behaviour to use.
///
/// Per pipeline-v3.md §4, `ModuleStrategy` is a parameter on `compile_unit`,
/// not a field here, because the same context (same module, same codegen
/// behaviour) may be used with different strategies.
#[derive(Debug, Clone)]
pub struct CompileContext {
    /// Target module for definitions.
    pub module: ModuleFullPath,
    /// Which codegen queues receive work (in-mem+object vs object-only).
    pub codegen: CodegenBehaviour,
}
