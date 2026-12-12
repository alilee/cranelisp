use serde::{Deserialize, Serialize};

use crate::ModuleFullPath;

/// Which code a compile produces: live JIT code with object files, or object
/// files only.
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


/// Slot count of every module's GOT table.
///
/// It cannot be raised alone: every producer of a GOT — the backend's tables
/// and the platform's exported tables — sizes its slot array from this one
/// constant, so they change together.
pub const GOT_TABLE_SIZE: usize = 1024;

// --- Module strategy and compile context ---

/// How definitions from a compilation unit integrate with existing module state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ModuleStrategy {
    /// REPL mode: add to existing module state (definitions accumulate).
    Additive,
    /// File load mode: these forms ARE the module (replace prior state).
    Replace,
}

/// Context for a compilation unit: which module definitions land in and what
/// codegen behaviour to use.
///
/// `ModuleStrategy` is not a field here, because one context (the same
/// module and codegen behaviour) is used with different strategies.
#[derive(Debug, Clone)]
pub struct CompileContext {
    /// Target module for definitions.
    pub module: ModuleFullPath,
    /// Which codegen queues receive work (in-mem+object vs object-only).
    pub codegen: CodegenBehaviour,
}
