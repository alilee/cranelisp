use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[cfg(test)]
mod tests;

use crate::{
    ApplyRef, CallableTarget, Defn, FQSymbol, FQTraitName, FQTypeName, JitSymbol, ModuleFullPath,
    Scheme, Span, Symbol, TraitHead, TraitMethodSig, TraitName, Type, VarRef,
};

/// Per-Span resolved-stage data produced by typecheck, consumed by backend.
///
/// Each field maps an AST-node span to the resolved-stage information that
/// typecheck materialised for that node: call-site resolution, the
/// constructor a `match` pattern names, and the typed verdict for each `Var`
/// and `Apply`. The syntactic-stage spelling stays on the AST; the
/// resolved-stage identity lives here, keyed by the node's span.
///
/// A data record: each field is the public contract. It is a
/// `#[non_exhaustive]` struct, not an alias of a map, so a field can be
/// added without breaking consumers. Not JSON-safe: the maps are
/// `Span`-keyed.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[non_exhaustive]
pub struct MethodResolutions {
    /// Per-`Apply`-span resolution: how typecheck resolved each call site.
    pub resolved_calls: HashMap<Span, ResolvedCall>,
    /// Per-`Pattern::Constructor`-span FQ resolution: the constructor's
    /// fully-qualified symbol (module-defining-the-ADT-constructor +
    /// constructor name) as resolved by typecheck against the scrutinee
    /// type. The syntactic-stage `Pattern::Constructor.name: SymbolRef`
    /// stays on the AST; the view builder carries this identity onto
    /// `MonoMatchArm.resolved_ctor` for tag and layout lookup (Decision 47:
    /// pattern matching is a resolved-stage boundary).
    pub pattern_ctors: HashMap<Span, FQSymbol>,
    /// Per-`Var`-span typed resolution verdict
    /// (`design/arch/interfaces.md` §"Method Resolutions") — TOTAL over the
    /// check-run's `Var` references: typecheck's `infer_var` chokepoint
    /// records a [`VarRef`] for **every** successfully-typed `Var` — locals
    /// get `VarRef::Local { binder, binding_span }` (binder identity from the
    /// scope frame's binding-form provenance), table references get
    /// `VarRef::Global(storage_fq)` ("whichever storage key HIT", NOT a
    /// written spelling). "Unresolved" has no representation: a missing entry
    /// for a real-span `Var` fails [`crate::MonoExpr::from_expr`] as the located
    /// [`crate::ViewBuildError::Unresolved`] typecheck-phase error.
    pub var_refs: HashMap<Span, VarRef>,
    /// Per-`Apply`-span typed dispatch verdict — TOTAL over the check-run's
    /// `Apply` nodes: a dispatch selection (trait-method / sig-dispatch /
    /// builtin) records [`ApplyRef::Dispatch`] with the SELECTED entry's
    /// storage FQ; **every other checked `Apply`** records the POSITIVE
    /// [`ApplyRef::ViaCallee`] verdict (the identity rides the callee
    /// expression). `Var` and `Apply` spans are two key populations and have
    /// two typed maps, so their keys cannot collide.
    pub apply_refs: HashMap<Span, ApplyRef>,
}

impl MethodResolutions {
    pub fn new() -> Self {
        Self::default()
    }
}

/// How a function call was resolved by the typechecker.
///
/// `#[non_exhaustive]` under the crate-root policy: a variant can be added
/// without breaking consumers. `TraitMethod` carries fully qualified names
/// (Decision 47; `design/arch/bounded-contexts.md` §7 "FQTypeName binding").
#[derive(Debug, Clone, Serialize, Deserialize)]
#[non_exhaustive]
pub enum ResolvedCall {
    /// Resolved to a trait method implementation (Ring 2)
    TraitMethod {
        trait_name: FQTraitName,
        method_name: Symbol,
        impl_type: FQTypeName,
        mangled_name: JitSymbol,
        /// The module whose table stores the selected mangled method `Def`
        /// (the impl-WRITER's module,
        /// `design/arch/backend-keyed-consumer.md` §1.1.1). This is the
        /// resolution PRODUCT: `try_resolve_trait_method` reads it off the
        /// `Decl::ImplShell` that grounds the selected mangle, so
        /// the storage-module carrier (`apply_refs`) and the `callees`
        /// edge derive the method entry's true home — never `current_module`,
        /// which is wrong for a cross-module trait call (impl written in B,
        /// called from A). Downstream consumers READ this field, never
        /// re-derive. REQUIRED (no `#[serde(default)]`, Principles 18/20).
        impl_module: ModuleFullPath,
    },
    /// Resolved to a specific callable body selected during type checking.
    SigDispatch {
        /// Typed storage identity of the selected binding or declaration arm.
        target: CallableTarget,
    },
    /// Resolved to an auto-curried partial application (Ring 2)
    AutoCurry {
        target_name: Symbol,
        applied_count: usize,
        total_count: usize,
        /// When the auto-curried target is a trait method or builtin,
        /// this holds the concrete resolution (e.g., TraitMethod → "add-i64").
        /// The wrapper function uses this to call the resolved target
        /// instead of the abstract trait method name.
        trait_resolution: Option<Box<ResolvedCall>>,
    },
    /// Resolved to a builtin function (inline IR emission).
    /// The name uniquely identifies the Cranelift instruction — e.g. `add-i64` → `iadd`.
    /// No `operand_type` needed: each primitive is monomorphic (name encodes types).
    BuiltinFn { name: Symbol },
}

/// A monomorphised function definition — a thin wrapper over a fully-annotated
/// `Defn`.
///
/// It carries no side maps: every typed expression of `defn` holds its
/// `inferred_type`, and every `Expr::Apply` and `Expr::Var` its
/// `resolved_call`, on the AST (Principle 7). Typecheck's mono collection
/// produces it.
#[derive(Debug, Clone)]
pub struct MonoDefn {
    pub defn: Defn,
}

/// Display information for REPL output (inferred type and optional scheme).
#[derive(Debug, Clone)]
pub struct DisplayInfo {
    /// Inferred type of the expression or definition
    pub ty: Type,
    /// Generalized scheme for defn display (None for bare expressions)
    pub scheme: Option<Scheme>,
}

/// Information about a user-defined type.
///
/// `constructors: Vec<Symbol>` carries only the constructor NAMES. The
/// per-constructor metadata (tag, field count, type_name)
/// lives uniquely on each constructor's own `CallableOrigin::Ctor`. Field
/// names live on the callable's `param_names`; field types fold into its `scheme` (the constructor's
/// polymorphic function-type signature, e.g., `Some : ∀a. a → Option a`).
///
/// Consumers needing per-ctor metadata walk each name → look up the binding →
/// read the origin and scheme. No parallel storage; single source
/// of truth.
///
/// The docstring lives on the wrapping `TypeRecord::Defined.docstring`
/// (Principle 7); this record carries only the type's structural metadata.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TypeDefInfo {
    pub name: FQTypeName,
    pub type_params: Vec<Symbol>,
    pub constructors: Vec<Symbol>,
}

/// Symbol-table-stage trait metadata — the slimmed payload of `TraitRecord`.
///
/// `docstring` and `visibility` live on the wrapping entry, not here
/// (Principle 7). The frontend AST `TraitDecl` keeps its own
/// `visibility`/`docstring`/`span`: those record what the user wrote.
///
/// `methods: Vec<TraitMethodSig>` carries classified per-method signatures — the symbol table
/// needs these to resolve trait-method references and typecheck impls against
/// each declared signature (spec §5.4.5).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraitDeclInfo {
    // FQTypeName exception 2 (receiver-pinned: payload of TraitRecord, keyed local-to-home-module; FQ = FQTraitName::new(home, name))
    pub name: TraitName,
    /// The head as the declaration wrote it. A reader matches the variant for
    /// the head's role; the binder's spelling is not part of the interface.
    pub head: TraitHead,
    pub methods: Vec<TraitMethodSig>,
}

/// A constructor field's name and resolved type, as typecheck's ADT
/// registration builds it.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FieldInfo {
    pub name: Symbol,
    pub ty: Type,
}
