//! TypeCheckEnv: borrowed references to shared state for type inference.
//!
//! Scope operations, fresh variable generation, and expr_type recording.
//! Other modules extend TypeCheckEnv via `impl TypeCheckEnv<'_>` blocks.
//!
//! ## State model (Sprint 51)
//!
//! State is split between:
//! - **`TypeCheckEnv<'a>`** — borrowed references to session-owned shared state
//!   (module symbol tables, TypeId counter). Trivially constructible, `Send + Sync`.
//! - **`CheckState`** — per-check transient state created/consumed by each
//!   `check()` invocation (substitution, scope stack, resolutions, warnings).
//!   The caller owns this and passes `&mut CheckState` to methods that need it.
//!
//! All type definitions, trait declarations, trait implementations, and
//! constructor mappings are stored on per-module `SymbolTable` entries
//! (within the `modules` DashMap). The old `TypeDefRegistry`, `TraitRegistry`,
//! and `ImplRegistry` global caches have been eliminated — all lookups go
//! through the module system.
//!
//! `next_id: &AtomicU32` enables lock-free TypeId allocation for concurrent
//! `check()` calls. Module compilation locks are a scheduling concern owned
//! by the caller, not by the typechecker.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::atomic::{AtomicU32, Ordering};

use dashmap::DashMap;

use cranelisp_types::{
    Binding, CallableOrigin, CranelispError, Decl, ErrorLocation, FQSymbol, JitSymbol,
    MethodResolutions, ModuleAliases, ModuleFullPath, ReferenceScope, ResolutionGap,
    ResolutionScope, ResolveError, ResolvedCall, Scheme, Span, Subst, Symbol, SymbolTable,
    TraitBound, TraitHead, TraitName, Type, TypeDefInfo, TypeId, TypeName, VarRef, Warning, apply,
};

// Per single-pair invariant (`facades/typecheck.md` §"Single-pair invariant"):
// `SymbolTableRead` / `SymbolTableMut` are defined ONCE in `cluster.rs` and
// reused at the `TypeCheckEnv` interior accessor surface. No parallel
// `pub(crate)` pair lives in this file.
pub(crate) use crate::cluster::{SymbolTableMut, SymbolTableRead};

use crate::candidate_selection::{PendingNameUse, PendingPatternUse};
use crate::scheme;
use crate::scope::ScopeStack;
use crate::traits::ActiveConstraints;

/// Maximum depth for following Import/Reexport chains (spec §8.6.2).
/// Session-level per-module prelude-fallback flags (S78 §2.7; S108 Wave G).
///
/// `module_path → true` ⇒ a bare-name inner-miss in that module falls back to
/// the `prelude` module's own table. The prelude is **just an implicit
/// `(import [prelude [*]])`** — a prelude-provided name is in scope on
/// identical terms to an explicit import (spec §8.6.4 / §8.8.1); the fallback
/// is a resolution-mechanism detail, NOT an "outer scope" as a language
/// concept. Absent OR `false` ⇒ no fallback (the module refuses or explicitly
/// references prelude, or is a synthetic / the `prelude` module itself). `int`
/// populates this map in `inject_prelude_if_needed`; typecheck reads it
/// **read-only** at the two scope constructors.
///
/// This is the session-side companion to [`cranelisp_types::ModuleAliases`] —
/// identical key space (`ModuleFullPath`), identical threading channel
/// (`TypeCheckEnv` + `check_forms`'s parameter list). It is **session-side and
/// unserialized** (recomputed per session from source via `sexps_reference_prelude`),
/// so it carries no data on the cached `SymbolTable` shape. Per the S78 §2.7.2
/// realization fork the alias lives **here** in `cranelisp-typecheck` (option b),
/// leaving `cranelisp-types` untouched.
pub type PreludeFallback = dashmap::DashMap<ModuleFullPath, bool>;

/// The canonical name of the implicit-prelude fallback module.
///
/// A module whose [`PreludeFallback`] bit is ON resolves bare-name inner-misses
/// against this module's own table (chain-following its `(export [primitives [*]])`
/// re-export edges to canonical primitive entries, Decision 0048).
pub(crate) const PRELUDE_MODULE: &str = "prelude";

/// The **type-def view** of a resolved binding — the single "entry as a type"
/// reader.
///
/// A type name resolves to one of two shapes:
/// - a `Decl::Type(TypeRecord::Defined { .. })` binding — the **sum/enum**
///   case, type name distinct from every ctor name; or
/// - a constructor callable whose `CallableOrigin::Ctor { type_def: Some(td), .. }`
///   carries the type facet — the **single-ctor product** case, where the
///   constructor binding is its own type (type-name == ctor-name).
///
/// This accessor yields `Some(&TypeDefInfo)` for either shape, so every site
/// that needs an entry *as a type* (resolution, arity validation, exhaustiveness,
/// introspection) reads it uniformly without caring which facet survived under
/// the `"Rectangle"` key.
pub(crate) fn type_def_view_of<C: cranelisp_types::CodeStore>(
    entry: &Binding<C>,
) -> Option<&TypeDefInfo> {
    entry.type_def_info()
}

/// A declaration that can occur in a type position (spec §8.6.5 rule 2).
pub(crate) fn is_type_candidate<C: cranelisp_types::CodeStore>(entry: &Binding<C>) -> bool {
    matches!(entry.declaration, Decl::Type(_)) || type_def_view_of(entry).is_some()
}

/// A bare dotted `Parent.member` spelling (spec §8.5.2): exactly one `.`,
/// both sides non-empty, no `/`. Only [`DottedMember::parse`] constructs one,
/// so every consumer asks "is this dotted?" the same way. A qualified
/// `m/Parent.member` belongs to the qualified walk, and a punctuation name
/// such as `.` has an empty side, so neither parses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DottedMember<'a> {
    parent: &'a str,
    member: &'a str,
}

impl<'a> DottedMember<'a> {
    pub(crate) fn parse(name: &'a str) -> Option<Self> {
        if name.contains('/') {
            return None;
        }
        let (parent, member) = name.split_once('.')?;
        (!parent.is_empty() && !member.is_empty() && !member.contains('.'))
            .then_some(Self { parent, member })
    }
}

/// What a free (not lexically bound) value spelling may denote in a module's
/// scope: [`TypeCheckEnv::free_value_terminals`], the one resolution both
/// inference and the body-check order read.
pub(crate) enum FreeValueTerminals<C: cranelisp_types::CodeStore> {
    /// A dotted `Parent.member` (spec §8.5.2): its one member, or none.
    Dotted(Option<Box<(FQSymbol, Binding<C>)>>),
    /// Every terminal the scope holds for the spelling, in any role.
    Candidates(Vec<cranelisp_types::Resolved<C>>),
}

/// A qualified walk's outcome: the winner, if any, and the gap a missing
/// module leaves ([`TypeCheckEnv::resolve_qualified_walk`]).
type QualifiedWalk<T> = (Option<T>, Option<ResolutionGap>);

impl<C: cranelisp_types::CodeStore> FreeValueTerminals<C> {
    /// Every terminal's canonical identity.
    pub(crate) fn identities(&self) -> Vec<FQSymbol> {
        match self {
            Self::Dotted(member) => member.iter().map(|member| member.0.clone()).collect(),
            Self::Candidates(candidates) => candidates
                .iter()
                .map(|candidate| candidate.canonical.clone())
                .collect(),
        }
    }

    /// The value declarations among a spelling's candidates. A dotted member is
    /// never contested, so it gives none.
    pub(crate) fn value_candidates(&self) -> Vec<crate::candidate_selection::ValueDeclaration<'_>> {
        match self {
            Self::Dotted(_) => Vec::new(),
            Self::Candidates(candidates) => candidates
                .iter()
                .filter_map(|candidate| {
                    crate::candidate_selection::ValueDeclaration::of(&candidate.entry)
                })
                .collect(),
        }
    }

    /// The canonical identities of the trait methods among the terminals.
    pub(crate) fn trait_methods(&self) -> Vec<FQSymbol> {
        match self {
            Self::Dotted(Some(member)) if matches!(member.1.declaration, Decl::TraitMethod(_)) => {
                vec![member.0.clone()]
            }
            Self::Dotted(_) => Vec::new(),
            Self::Candidates(candidates) => candidates
                .iter()
                .filter(|candidate| matches!(candidate.entry.declaration, Decl::TraitMethod(_)))
                .map(|candidate| candidate.canonical.clone())
                .collect(),
        }
    }
}

/// How a value or callee spelling is checked: the outcome of
/// [`TypeCheckEnv::normalize_self_qualified`] (typecheck §3.7). Only
/// `Written` and `Recursion` may be answered by the lexical environment, so a
/// binder has no route to capture an own-module qualified name (spec §8.6.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ValueSpelling<'n> {
    /// Not an own-module qualified spelling: checked as written.
    Written(&'n str),
    /// `cur/f` inside `f`'s own body where the innermost `f` is the recursion
    /// binding: that binding, under the bare name.
    Recursion(&'n str),
    /// `cur/f` naming an overload family checked in this unit: its bare
    /// family-queue key.
    SameUnitFamily(&'n str),
    /// Every other own-module spelling, shadowed or not, a dotted `cur/T.m`
    /// included: the qualified chain.
    Qualified(&'n str),
    /// A reference a macro template wrote (`ReferenceScope::Module`), read as
    /// written at that module's top level (typecheck §3.10). No binder
    /// answers it and it is never the recursion binding.
    Scoped(&'n str, &'n ModuleFullPath),
}

impl<'n> ValueSpelling<'n> {
    /// The spelling the downstream reads key on.
    pub(crate) fn name(self) -> &'n str {
        match self {
            Self::Written(name)
            | Self::Recursion(name)
            | Self::SameUnitFamily(name)
            | Self::Qualified(name)
            | Self::Scoped(name, _) => name,
        }
    }

    /// The module a `Scoped` spelling is read at.
    pub(crate) fn referring_module(self) -> Option<&'n ModuleFullPath> {
        match self {
            Self::Scoped(_, module) => Some(module),
            _ => None,
        }
    }

    /// Whether a lexical binder answers this spelling.
    pub(crate) fn is_local(self, state: &CheckState) -> bool {
        match self {
            Self::Written(name) | Self::Recursion(name) => state.env.lookup(name).is_some(),
            Self::SameUnitFamily(_) | Self::Qualified(_) | Self::Scoped(..) => false,
        }
    }

    /// [`CheckState::resolves_to_carrier_identity`] for this spelling.
    pub(crate) fn resolves_to_carrier_identity(self, state: &CheckState) -> bool {
        match self {
            Self::Written(name) | Self::Recursion(name) => state.resolves_to_carrier_identity(name),
            Self::SameUnitFamily(_) | Self::Qualified(_) | Self::Scoped(..) => true,
        }
    }

    /// The dotted member this spelling names, if it is dotted.
    pub(crate) fn dotted(self) -> Option<DottedMember<'n>> {
        match self {
            Self::Written(name) | Self::Scoped(name, _) => DottedMember::parse(name),
            Self::Recursion(_) | Self::SameUnitFamily(_) | Self::Qualified(_) => None,
        }
    }

    /// Where the spelling is read.
    pub(crate) fn scope(self) -> ReferenceScope {
        match self.referring_module() {
            Some(referring) => ReferenceScope::Module(referring.clone()),
            None => ReferenceScope::Enclosing,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct ResolvedBuiltin {
    pub(crate) jit_name: Symbol,
    pub(crate) storage_fq: FQSymbol,
}

/// One deferred auto-curry site: `(call_span, function_name, applied_arg_count,
/// total_param_count, callee_type, target_resolution, callee_var_span)`.
///
/// `target_resolution` is settled: whichever seam selected it met the callee
/// type with the selected method's (`settle_dispatch`), which refines the
/// closure's type through the variables the two share.
///
/// `callee_var_span` (S110 W0.1b, §1.1.1) is the span of the callee `Var`, used
/// at drain time to transport the callee's already-recorded `var_refs` (S114
/// carrier flip — was `resolved_targets`) storage carrier for a PLAIN-fn curry
/// (resolve-once, shadow-correct — `infer_var` recorded the target's
/// `VarRef::Global` terminal storage FQ, or a `VarRef::Local` for a local
/// binding). `None` when the callee is not a `Var` (auto-curry requires a `Var`
/// callee, so this is always `Some` in practice).
/// An overloaded call whose clause the drain selects.
#[derive(Clone, Debug)]
pub(crate) struct PendingOverload {
    pub(crate) span: Span,
    pub(crate) base_name: Symbol,
    pub(crate) arg_types: Vec<Type>,
    pub(crate) result: Type,
    /// The call is in one of the family's own clause bodies: monomorphic
    /// recursion in the mutually recursive group, so the selected clause's
    /// parameters unify with the arguments (spec §5.1.2). Any other call to
    /// a template clause reaches an instance.
    pub(crate) is_self_call: bool,
    /// The callee reference's span, which the drain retypes to the selected
    /// clause's signature from settled state (FIXME 0719).
    pub(crate) callee_span: Span,
    /// The selected template clause has typed the call, and the call waits
    /// only for its instance. A fresh copy of the clause would add nothing.
    pub(crate) typed: bool,
}

/// A trait-method use with no resolution yet (`design/typecheck/traits.md`
/// §7.0.3). Its callee's carrier and type are the ones recorded at
/// `reference`.
#[derive(Clone, Debug)]
pub(crate) struct WaitingTraitUse {
    pub(crate) name: Symbol,
    /// Where the resolution is recorded: the `Apply` of a saturated call, or
    /// the reference itself of a method used as a value.
    pub(crate) site: Span,
    pub(crate) reference: Span,
}

/// A checked member of an open binding group: its name, its function type,
/// and its body's spans, which name its queued drain work.
pub(crate) struct GroupMember {
    pub(crate) name: Symbol,
    pub(crate) fn_type: Type,
    pub(crate) body_spans: HashSet<Span>,
}

/// The drain work a checked body queued (inference §3, "Writeback withholds
/// what the drain decides").
pub(crate) struct QueuedDrainWork {
    /// The variables the cluster's drain can still decide, the parameters'
    /// included: the scheme leaves them unquantified until it has.
    pub(crate) withheld: HashSet<TypeId>,
    /// Whether the body queued any item, closed or open.
    pub(crate) any: bool,
}

/// A use of a withheld variable's owner, waiting for the drain (inference §3,
/// "Uses copy a withheld variable"): each withheld variable the use copied,
/// with its copy, discharged against the owner's settled image.
#[derive(Clone, Debug)]
pub(crate) struct UseObligation {
    pub(crate) span: Span,
    /// The forms whose bodies owe it (traits §7.0.11 rule 8, point 3): not
    /// the span, which for an inherited default is the trait's text.
    pub(crate) by: Vec<Span>,
    /// The bound whose read of a binding made it, by its constraint variable
    /// and trait (traits §7.0.11, R2): a bound reads a binding once.
    pub(crate) bound: Option<(TypeId, cranelisp_types::FQTraitName)>,
    /// Each withheld variable of the owner and the use's copy of it.
    pub(crate) copies: Vec<(TypeId, TypeId)>,
    /// The use's renaming of the owner's variables: the quantified variables
    /// of a scheme, a pending binding's target variables. Discharge renames
    /// an image through it, so the copies stay tied to the rest of the use.
    pub(crate) renaming: Subst,
}

pub(crate) type PendingAutoCurry = (
    Span,
    Symbol,
    usize,
    usize,
    Type,
    Option<ResolvedCall>,
    Option<Span>,
);

#[derive(Clone, Debug, PartialEq)]
pub(crate) struct RecursionBinding {
    pub(crate) name: Symbol,
    pub(crate) frame: usize,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub(crate) struct BodyFrame {
    pub(crate) rigid_vars: HashSet<TypeId>,
    /// The impl's target variables, by written name: rigid, and merged with
    /// no other variable (traits §3.3.2, "Target variables are held
    /// abstract").
    pub(crate) held_vars: HashMap<TypeId, Symbol>,
    pub(crate) written_var_scope: Option<HashMap<Symbol, TypeId>>,
    pub(crate) recursion: Option<RecursionBinding>,
    /// The enclosing `defn`'s own identity, set even when a parameter takes
    /// its name. A reference resolving to it is a self-reference and records
    /// no `callees` edge, shadowed or not.
    pub(crate) definition: Option<FQSymbol>,
    pub(crate) pending_name_uses: Vec<PendingNameUse>,
    pub(crate) pending_pattern_uses: Vec<PendingPatternUse>,
    pub(crate) user_fn_refs: HashMap<Span, FQSymbol>,
    /// The implementation method this body is, whose nonconformance a
    /// refusal at settlement reports.
    pub(crate) conformance: Option<ImplMethodIdentity>,
}

pub(crate) struct MonoRecursionContext {
    pub(crate) base: Symbol,
    pub(crate) instance: JitSymbol,
    pub(crate) params: Vec<Type>,
    pub(crate) ret: Type,
}

impl BodyFrame {
    pub(crate) fn explicit_types() -> Self {
        Self::default()
    }
}

/// The one rigid set every unification of the cluster reads (traits §3.3.2,
/// "Target variables are held abstract"): the current body's frame together
/// with every pending impl's target variables and the cluster's
/// implementation methods' own ([`CheckState::abstract_vars`]). Built only by
/// [`rigidity`].
pub(crate) struct Rigidity<'a> {
    frame: &'a BodyFrame,
    pending: &'a [crate::traits::PendingImpl],
    abstract_vars: &'a HashSet<TypeId>,
}

/// The rigid set over a state's frame and pending impls, taken field by field
/// so a caller may hold the substitution mutably beside it.
pub(crate) fn rigidity<'a>(
    frame: &'a BodyFrame,
    pending: &'a [crate::traits::PendingImpl],
    abstract_vars: &'a HashSet<TypeId>,
) -> Rigidity<'a> {
    Rigidity {
        frame,
        pending,
        abstract_vars,
    }
}

impl crate::unify::RigidVars for Rigidity<'_> {
    fn is_rigid(&self, id: TypeId) -> bool {
        self.frame.rigid_vars.contains(&id)
            || self.abstract_vars.contains(&id)
            || self.held(id).is_some()
    }

    fn held(&self, id: TypeId) -> Option<&Symbol> {
        self.frame.held_vars.get(&id).or_else(|| {
            self.pending
                .iter()
                .find_map(|pending| pending.held().get(&id))
        })
    }
}

/// Per-check transient state for type inference.
///
/// Created or reused by each `check()` call. Contains all state that is
/// accumulated during checking and either drained into `CheckResult` or
/// carried forward for the next REPL evaluation.
///
/// In the future parallel model, each concurrent `check()` will have its own
/// `CheckState` on the stack, enabling `&self` on `TypeChecker`.
pub struct CheckState {
    /// Global substitution (unification bindings).
    pub(crate) subst: crate::unify::ClusterSubst,
    /// Lexical scope stack.
    pub(crate) env: ScopeStack,
    /// Type of every expression, keyed by span.
    pub(crate) expr_types: HashMap<Span, Type>,
    /// How each call site was resolved (builtin operators in Ring 0).
    pub(crate) method_resolutions: MethodResolutions,
    /// State whose lifetime is exactly one body check. The frame is installed
    /// and removed together with that body's lexical scope.
    pub(crate) body_frame: BodyFrame,
    /// Non-fatal warnings accumulated during checking.
    pub(crate) warnings: Vec<Warning>,
    /// Active type variable constraints during body checking (Ring 2).
    pub(crate) active_constraints: ActiveConstraints,
    /// Each checked body's own scheme constraints, recorded at its body
    /// boundary and kept for the cluster's life. The per-body reset of
    /// `active_constraints` (FIXME 0354 Bug A) discards another body's
    /// instantiation residue; it must not discard a definition's own
    /// inferred bound, which finalize's generalisation publishes (S127).
    pub(crate) body_constraints: ActiveConstraints,
    /// The open recursive binding group, when Pass 2 is inside one (spec
    /// §3.5.2, §3.10): each checked member's name and function type, waiting
    /// for the group's last member, with its body's spans. `None` outside a
    /// group of two or more.
    pub(crate) binding_group: Option<Vec<GroupMember>>,
    /// The cluster's withheld set (inference §3; traits §7.0.7): variables
    /// the drain can still decide, joined as each binding group closes and as
    /// each implementation method is written back. Every generalisation
    /// excludes their free variables under the current substitution. The
    /// drain releases each once nothing can decide it.
    pub(crate) drain_withheld: HashSet<TypeId>,
    /// The impl-fixed binding of each implementation of the binding group
    /// whose methods are not all written back (traits §7.0.11): withheld with
    /// [`Self::drain_withheld`], since any of those methods can decide it.
    pub(crate) open_bindings: HashSet<TypeId>,
    /// The parameter and result variables that the definitions of an open
    /// group share with its implementations (traits §7.0.11). Nothing
    /// quantifies one or judges it while the group is open, and no use copies
    /// one: uses inside a recursive group are monomorphic (spec §3.10).
    pub(crate) group_shared: HashSet<TypeId>,
    /// Every use that copied a withheld variable, discharged by the drain
    /// (inference §3; traits §7.0.7).
    pub(crate) use_obligations: Vec<UseObligation>,
    /// The variables of the cluster's implementation targets and the own
    /// variables of their methods: no body and no drain decision may fix one,
    /// so they are rigid for the rest of the cluster (traits §7.0.7).
    pub(crate) abstract_vars: HashSet<TypeId>,
    /// Set only in the state that reads an unannotated default (traits §2,
    /// "One reading"): what it holds, what it found unknown, and that no
    /// implementation is consulted.
    pub(crate) reading: Option<crate::traits::DefaultReading>,
    /// Set only in the state of a trial of a live inheritor (traits §3.10):
    /// the implementation whose inherited default is made again.
    pub(crate) inheritance_trial: Option<crate::traits::InheritanceTrial>,
    /// The variables rigid where each expression of a checked body was
    /// written: the bounded parameters of its definition and of each lambda
    /// around it. Work queued at the expression is decided under them
    /// ([`CheckState::rigid_where_written`]).
    pub(crate) rigid_at: HashMap<Span, HashSet<TypeId>>,
    /// The declared type of each implementation method of the binding group
    /// being checked that has no scheme yet, by the method's identity
    /// (`design/typecheck/traits.md` §7.0.2, "A cycle reads the declared
    /// type"). Installed as the group opens; an entry goes when its method's
    /// scheme is written back. A use reads it before the table, which may
    /// still hold the method being replaced.
    pub(crate) declared_impl_methods: HashMap<FQSymbol, crate::traits::DeclaredImplMethod>,
    /// A concrete implementation method whose body still has work queued
    /// for the cluster's drain (defect 1074): declared, its checked body and
    /// callees held here, by mangled name. Finalize builds its view and
    /// publishes it from settled state (Principle 26).
    pub(crate) pending_impl_views: HashMap<Symbol, PendingImplView>,
    /// Each implementation of the cluster whose bodies have checked, in
    /// staging order, waiting for the settlement point to publish its
    /// writer-side record (`design/typecheck/traits.md` §3.3.3, "Inside the
    /// cluster: the pending entry"). Discarded with the state.
    pub(crate) pending_impls: Vec<crate::traits::PendingImpl>,
    /// Every implementation of the cluster's target and binding, open from
    /// staging, so that each body reads an undecided binding (traits
    /// §7.0.11 rule 8, point 1).
    pub(crate) staged_bindings: Vec<crate::traits::StagedBinding>,
    /// Each implementation's helpers, by its ordinal, with their forms'
    /// spans (rule 8, point 4): what they owe at its target, its close takes.
    pub(crate) impl_helpers: HashMap<usize, Vec<(Symbol, Span)>>,
    /// The forms whose bodies are being checked: one, or a recursive group's
    /// members as it closes. An obligation names them (rule 8, point 3).
    pub(crate) checking: Vec<Span>,
    /// The implementations of the open group with a helper in it (rule 8,
    /// point 6), by ordinal.
    pub(crate) helped_in_group: HashSet<usize>,
    /// The implementations whose verdict waits for their group to close.
    pub(crate) waiting_impls: Vec<crate::traits::WaitingImpl>,
    /// Each checked body's forms ([`Self::checking`]) with the references
    /// FD1's writer recorded from it: the resolved references, from which a
    /// binding's helpers are read (traits §7.0.11 rule 8, R1).
    pub(crate) body_references: Vec<(Vec<Span>, Vec<FQSymbol>)>,
    /// The cluster's definitions, by name, with their forms' spans.
    pub(crate) cluster_definitions: HashMap<Symbol, Span>,
    /// The target of each implementation of the cluster, from its staging to
    /// the cluster's end (traits §3.11, "Where the target is read").
    pub(crate) cluster_targets: Vec<crate::traits::ClusterTarget>,
    /// Each written bound that is judged again when the cluster's types are
    /// settled, or at the end of the instance whose body holds it (inference
    /// §4.6; traits §3.11). Written claims, so not reset per body.
    pub(crate) recorded_bounds: Vec<crate::program::RecordedBound>,
    /// Each span of an inherited default's copy, against the template span
    /// it replaced (`design/typecheck/traits.md` §4.2): a diagnostic at a
    /// copy span is reported where the default is written.
    pub(crate) default_copy_spans: HashMap<cranelisp_types::Span, cranelisp_types::Span>,
    /// Pending cross-module resolution gap, recorded by the `&mut`-holding
    /// resolution caller (`infer_var` / `infer_pattern_constructor`) when a
    /// qualified-name `lookup` fails AND reported a gap in-band (an
    /// alias-resolved target module absent from the session symbol tables),
    /// or by [`TypePositionFailure::into_form_error`] for a type position
    /// naming an absent module.
    /// `check_forms` reads this after the per-form dispatcher returns an
    /// error and lifts the resulting `TypeError` to `CheckError::Gap`.
    ///
    /// The gap rides the `lookup` return value (`(Option<Scheme>,
    /// Option<ResolutionGap>)`) rather than a `&CheckState` side-channel, so
    /// this is a plain owned field written only from `&mut CheckState`
    /// contexts — no interior mutability, keeping `CheckState: Sync + Freeze`.
    /// Carries the alias-resolved target module (not the bare alias prefix).
    pub(crate) pending_gap: Option<ResolutionGap>,
    /// Transient flag: set true during `infer_apply` when inferring the callee.
    /// Used to suppress the "constrained fn as value" error for direct calls.
    pub(crate) in_call_position: bool,
    /// Pending auto-curry resolutions for single-arity functions
    /// ([`PendingAutoCurry`]).
    pub(crate) pending_auto_curry: Vec<PendingAutoCurry>,
    /// Auto-curry entries HELD BACK by a deferrable drain because the only
    /// carrier available at that (pre-settlement) moment was a **trait-method
    /// DECLARATION** FQ (`prelude/=`) — an unslotted dispatch-table key, never a
    /// callable. Transporting it is the S115 fn-as-value `'='` carrier-loss
    /// defect (`design/backend/s115-carrier-and-rc-sweep.md` §1.3); the boundary
    /// rule is **never transport a trait-method-decl FQ as a dispatch carrier**.
    /// Every drain round retries them, since an overloaded call, a dispatch or
    /// a discharged obligation may pin the operand type
    /// (`design/typecheck/traits.md` §7.0.3). An instance's recheck has its own
    /// queue, as its resolution maps and module scope are swapped.
    pub(crate) deferred_auto_curry: Vec<PendingAutoCurry>,
    /// Multi-sig overload table: base name → [(internal_name, arity)].
    /// Populated during pass 1 when a `Defn` has multiple variants.
    pub(crate) overloads: HashMap<Symbol, Vec<(Symbol, usize)>>,
    /// Resolved overloads: base name → [(parameter types, return type, private work label)].
    /// Built during overload resolution after pass 2.
    pub(crate) resolved_overloads: HashMap<Symbol, Vec<(Vec<Type>, Type, Symbol)>>,
    /// The HOME module of each overload base name (MC-X2, W2-close). For a
    /// LOCALLY-defined base the home is `current_module` and no entry is recorded
    /// (the default). For an IMPORTED multi-sig base (`(import [mlib [h]])`), the
    /// base's `Overloaded` entry + its concrete mangled clause `Def`s live in the
    /// DEFINING module (mlib), so its dispatch carrier's `resolved_target` module
    /// must be that home — NOT `current_module` (the 0621 canonical-identity lesson,
    /// P24: key by the base's storage identity, not the caller's). Populated when
    /// an imported base is rehydrated into `overloads`/`resolved_overloads`
    /// (`form.rs`); read at the drain's carrier-write to home-qualify the target.
    pub(crate) overload_homes: HashMap<Symbol, FQSymbol>,
    /// The instantiating module while a body is checked in another module's
    /// resolution scope (`monomorphisation.md` §3.7 fact 1, defect 1071).
    /// `current_module` names where names resolve; this names where every
    /// write and instance goes. Set only by
    /// [`TypeCheckEnv::enter_resolution_scope`]; `None` outside such a check,
    /// when the two coincide. Read through [`CheckState::write_module`].
    instantiating_module: Option<ModuleFullPath>,
    /// Overloaded calls waiting for a clause ([`PendingOverload`]).
    pub(crate) pending_overload_resolutions: Vec<PendingOverload>,
    /// Trait-method uses, of every checked body, whose receiver their own
    /// body did not decide. The cluster's drain settles them
    /// (`design/typecheck/traits.md` §7.0.3); those it leaves belong to
    /// generic templates or to the ambiguity scan.
    pub(crate) waiting_trait_uses: Vec<WaitingTraitUse>,
    /// Each use of a trait method with an unannotated default whose receiver
    /// was a variable when its body settled: the drain gives it what the
    /// default fixes, if nothing else decides the receiver (traits §3.8).
    pub(crate) default_result_uses: Vec<WaitingTraitUse>,
    /// Deferred self-call dispatch worklist (S112 leg a §11.3.2, the B1 fix).
    /// `(self_call_span, base_name, selected_variant_index)`.
    ///
    /// A pass-1 self-call in the drain UNIFIES (the §5.1.2 back-flow) but records
    /// **no** `SigDispatch` — its dispatch name is order-dependent mid-drain (a
    /// ≥2-hop delegation chain leaves a later clause's params still `Var` when an
    /// earlier clause's self-call drains). Each self-call site is deferred here and
    /// its `SigDispatch` is derived ONCE, post-drain, in
    /// `finalize_multi_sig_variant_types` from the SAME `mangle_sig` over the
    /// finalised (subst-applied) clause params that keys the clause's `Concrete`
    /// entry — order-independence by construction (Principle 24).
    pub(crate) deferred_self_call_dispatch: Vec<(Span, Symbol, usize)>,
    /// Exact same-cluster template bodies and optional monomorphic-recursion
    /// identity active during one mono recheck.
    ///
    /// During the recheck of a `$Var` template clause instantiated at concrete
    /// args, an inner self-call to the overloaded base (`(g x)` inside `g`'s poly
    /// clause) classifies as *external* under the textual `current_defn` tag
    /// (which is the template mangle `g$Var`, not `g`/`g__vN`), so it would defer a
    /// pending entry the sole drain has already taken — never resolved. When the
    /// call's args match `instance_params`, `infer_apply` resolves it inline as
    /// monomorphic recursion to THIS instance (unify + dispatch to
    /// `instance_mangled`), exactly as the standalone-function twin's self-call
    /// resolves. Stack-saved/restored per mint.
    pub(crate) mono_recheck_self: Option<MonoRecursionContext>,
    /// The cluster's checked templates for the settlement window being driven
    /// (`design/typecheck/monomorphisation.md` §3.10.2). Same-cluster
    /// templates stay `Life::Declared` until final settlement, so the table
    /// cannot say they are templates; this set does. Installed by the window,
    /// read by every successor step, keyed by canonical identity.
    pub(crate) mono_window: Option<crate::traits::MonoWindow>,
    /// The demands being minted, outermost first (§3.10.3). The mint pushes
    /// its demand before its recheck and pops it after, on every arm.
    pub(crate) mono_chain: Vec<crate::traits::ChainLink>,
    /// Per bare field spelling → the product types whose accessors were
    /// synthesised under it in this cluster. When a bare use of the spelling
    /// stays ambiguous, these supply the canonical alternatives (`Box.v`,
    /// `Cup.v`) listed in the error (spec §5.2.6). A later REPL cluster, with a
    /// fresh `CheckState`, re-derives them through
    /// `reconstruct_accessor_alternatives`.
    pub(crate) accessor_owning_types: HashMap<Symbol, Vec<cranelisp_types::FQTypeName>>,
    /// The currently active module path for this check.
    pub(crate) current_module: ModuleFullPath,
}

/// The type a site requires — a return or value annotation, `Bool` for a
/// condition, the callee's parameter, a constructor's field — in a
/// unification (`inference.md` §2.1, defect 1080).
#[derive(Clone, Copy)]
pub(crate) struct Expected<'a>(pub(crate) &'a Type);

/// The type an expression produced, unified against an [`Expected`].
#[derive(Clone, Copy)]
pub(crate) struct Actual<'a>(pub(crate) &'a Type);

/// An implementation method held for the cluster's drain, which settles it
/// ([`CheckState::pending_impl_views`]; `design/typecheck/traits.md` §3 step 8).
#[derive(Clone, Debug)]
pub(crate) struct PendingImplView {
    pub(crate) scheme: Scheme,
    pub(crate) ast: cranelisp_types::DefnVariant,
    pub(crate) callees: Vec<FQSymbol>,
    /// The implementation the body belongs to, so a drain refusal inside it
    /// is reported as that method's nonconformance (spec §7.1.5).
    pub(crate) conformance: ImplMethodIdentity,
}

/// The trait, method and implementing type a conformance refusal names.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct ImplMethodIdentity {
    pub(crate) trait_name: cranelisp_types::TraitName,
    pub(crate) method: Symbol,
    pub(crate) impl_type: cranelisp_types::FQTypeName,
}

/// The scope a body check in another module replaced
/// ([`TypeCheckEnv::enter_resolution_scope`]).
pub(crate) struct SavedResolutionScope {
    current_module: ModuleFullPath,
    instantiating_module: Option<ModuleFullPath>,
}

impl CheckState {
    /// A fresh state over the definitions of `cluster` as they are settled:
    /// its substitution, its overload families, the live ones and its own,
    /// and its accessors. Nothing else of the cluster reaches it, and nothing
    /// of it reaches the cluster. Every isolated reading in the cluster's own
    /// module starts here: a default's reading, a caller's reading of what a
    /// default fixes, and a trial of a live inheritor (traits §2, §3.8,
    /// §3.10).
    pub(crate) fn over_cluster(cluster: &CheckState) -> Self {
        let mut state = CheckState::new(cluster.current_module.clone());
        state.subst = cluster.subst.clone();
        state.overloads = cluster.overloads.clone();
        state.resolved_overloads = cluster.resolved_overloads.clone();
        state.overload_homes = cluster.overload_homes.clone();
        state.accessor_owning_types = cluster.accessor_owning_types.clone();
        state
    }

    /// Record `rigid` as rigid throughout `body`.
    pub(crate) fn hold_rigid_in(&mut self, body: &cranelisp_types::Expr, rigid: &HashSet<TypeId>) {
        if rigid.is_empty() {
            return;
        }
        let mut spans = HashSet::new();
        crate::program::collect_expr_spans(body, &mut spans);
        for span in spans {
            self.rigid_at.entry(span).or_default().extend(rigid);
        }
    }

    /// Decide the work queued at `span` under the variables rigid where it
    /// was written as well as those rigid now (traits §7.0.7).
    pub(crate) fn rigid_where_written<T>(
        &mut self,
        span: Span,
        decide: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let Some(written) = self.rigid_at.get(&span).cloned() else {
            return decide(self);
        };
        let now = self.body_frame.rigid_vars.clone();
        self.body_frame.rigid_vars.extend(written);
        let decided = decide(self);
        self.body_frame.rigid_vars = now;
        decided
    }

    /// The one rigid set ([`Rigidity`]).
    pub(crate) fn rigidity(&self) -> Rigidity<'_> {
        rigidity(&self.body_frame, &self.pending_impls, &self.abstract_vars)
    }

    /// Where writes and instances go: the instantiating module during a body
    /// check in another module's resolution scope, else `current_module`.
    pub(crate) fn write_module(&self) -> &ModuleFullPath {
        self.instantiating_module
            .as_ref()
            .unwrap_or(&self.current_module)
    }

    /// Create a new empty CheckState for the given module.
    pub fn new(module: ModuleFullPath) -> Self {
        CheckState {
            subst: crate::unify::ClusterSubst::new(),
            env: ScopeStack::new(),
            expr_types: HashMap::new(),
            method_resolutions: MethodResolutions::new(),
            body_frame: BodyFrame::default(),
            warnings: Vec::new(),
            active_constraints: ActiveConstraints::default(),
            body_constraints: ActiveConstraints::default(),
            binding_group: None,
            drain_withheld: HashSet::new(),
            open_bindings: HashSet::new(),
            group_shared: HashSet::new(),
            use_obligations: Vec::new(),
            abstract_vars: HashSet::new(),
            reading: None,
            inheritance_trial: None,
            rigid_at: HashMap::new(),
            declared_impl_methods: HashMap::new(),
            pending_impl_views: HashMap::new(),
            pending_impls: Vec::new(),
            staged_bindings: Vec::new(),
            impl_helpers: HashMap::new(),
            checking: Vec::new(),
            helped_in_group: HashSet::new(),
            waiting_impls: Vec::new(),
            body_references: Vec::new(),
            cluster_definitions: HashMap::new(),
            cluster_targets: Vec::new(),
            recorded_bounds: Vec::new(),
            default_copy_spans: HashMap::new(),
            pending_gap: None,
            in_call_position: false,
            pending_auto_curry: Vec::new(),
            deferred_auto_curry: Vec::new(),
            overloads: HashMap::new(),
            resolved_overloads: HashMap::new(),
            overload_homes: HashMap::new(),
            instantiating_module: None,
            pending_overload_resolutions: Vec::new(),
            waiting_trait_uses: Vec::new(),
            default_result_uses: Vec::new(),
            deferred_self_call_dispatch: Vec::new(),
            mono_recheck_self: None,
            mono_window: None,
            mono_chain: Vec::new(),
            accessor_owning_types: HashMap::new(),
            current_module: module,
        }
    }

    /// Currently active module path for this check state.
    ///
    /// Exposed for callers that carry a `CheckState` across module
    /// boundaries (e.g., the REPL's `repl_check_state` mutex) and need to
    /// decide whether a preserved state is valid for the module about to
    /// be checked.
    pub fn current_module(&self) -> &ModuleFullPath {
        &self.current_module
    }

    /// Is `name` the GENUINE self-recursive reference to the enclosing defn —
    /// its own recursion binding, resolving at `current_defn_frame` — as opposed
    /// to a `let`/`fn`/param binding that shadows it at a deeper frame?
    ///
    /// The ONE discriminator (Principle 7): the same test the
    /// [`TypeCheckEnv::record_reference_target`] self-recursion carve-out uses
    /// (FIXME 0619 item 2). TRUE iff `name` is `current_defn` AND resolves at the
    /// recursion-binding frame `check_defn_body` captured; FALSE for a `let`/`fn`
    /// binding at a deeper frame or a param of a differently-named enclosing defn.
    /// Consumed both there and by the `infer.rs:604` overload-gate
    /// local-scope-first guard (§11.8.7 ruling 5), so a let-shadowed multi-sig
    /// base skips the overload path while a genuine self-recursive multi-sig
    /// self-call (the §5.1.2 back-flow) still enters it.
    pub(crate) fn is_recursion_self_ref(&self, name: &str) -> bool {
        self.body_frame.recursion.as_ref().is_some_and(|binding| {
            binding.name.as_ref() == name && self.env.lookup_frame(name) == Some(binding.frame)
        })
    }

    /// The §11.8.7 Ruling-5 / §11.8.8 ("name is TRIGGER, carrier is IDENTITY")
    /// discriminator — the ONE home (Principle 7 / P24 "resolve once") for the
    /// five resolution sites that keyed the local-shadow decision (W3-review
    /// Important-3: the predicate was 3× copy-pasted at the value-position gates
    /// and the overload gate, and TWO resolution blocks — the post-unify
    /// trait/primitive resolver and the auto-curry filler — omitted it entirely,
    /// mis-dispatching a shadowing local through the carrier, Important-1).
    ///
    /// TRUE iff `name` must resolve to its TABLE/carrier IDENTITY (trait dispatch,
    /// overload dispatch, primitive resolution, the value-position base reject):
    /// it is NOT locally bound at all, OR it is the genuine recursion
    /// self-reference (whose recursion binding is a local at `current_defn_frame`
    /// but genuinely refers to the multi-sig/constrained base — the §5.1.2
    /// back-flow self-call). FALSE iff `name` is a §4.6 LOCAL SHADOW (a
    /// `let`/`fn`/param binding at a deeper frame) — which MUST resolve to the
    /// local binding, never the global table: `(let [+ (fn [a b] 0)] (+ 1 2))`
    /// is the shadowing closure returning 0, NOT the `Num.+` trait method (3).
    pub(crate) fn resolves_to_carrier_identity(&self, name: &str) -> bool {
        self.env.lookup(name).is_none() || self.is_recursion_self_ref(name)
    }
}

/// Borrowed references to session-owned shared state for type inference.
///
/// No owned mutable state — all mutation goes through `CheckState`
/// (passed as `&mut CheckState` to methods) or DashMap / AtomicU32
/// interior mutability.
///
/// Fields are pub(crate) so that `impl TypeCheckEnv<'_>` blocks in other
/// modules can access them directly (borrow-splitting pattern).
///
/// Multiple workers can hold `TypeCheckEnv` references concurrently
/// (it is `Send + Sync`). Each worker has its own `CheckState` on the stack.
// Sprint 58 Wave 3b (Decision 35 / 32): generic over `C: CodeStore` and
// `L: LinkerStore`. Defaults to `<(), ()>` so existing call sites within
// typecheck need no change; the integration layer instantiates with
// `<Code, ()>` (its `SessionSymbolTable` flavour). Typecheck's own code
// never reads or writes the `code` field — the parameters propagate as
// opaque type variables.
pub struct TypeCheckEnv<'a, C = (), L = ()>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    /// Monotonic counter for fresh type variable IDs.
    ///
    /// `AtomicU32` enables lock-free allocation from concurrent `check()` calls.
    pub(crate) next_id: &'a AtomicU32,
    /// Per-module symbol tables, keyed by module full path.
    ///
    /// Behind `DashMap` for concurrent access from multiple worker threads.
    /// Each worker typechecks a different module — DashMap's per-shard locking
    /// allows concurrent reads/writes to different modules without contention.
    pub(crate) modules: &'a DashMap<ModuleFullPath, SymbolTable<C, L>>,
    /// Optional cluster-mode staging table for the current cluster's writes.
    ///
    /// When `Some(staging)` and a write targets `staging.module`, the write
    /// is redirected to the orchestrator-handed staging table via the
    /// `RefCell` interior mutability. When `None` (or when the write targets
    /// a different module), writes flow to the per-module live table via
    /// `DashMap`. Per Decision 44 amendments: this is the Wave 3a-α
    /// write-redirection plumbing that makes `SymbolTableAccess::Cluster`
    /// staging effective from within `check_forms`.
    ///
    /// Holding a `RefCell` means a `TypeCheckEnv` carrying staging is
    /// **not `Sync`** — a single cluster is processed by a single thread
    /// (the orchestrator's `check_forms` call frame). Concurrent workers
    /// construct their own non-staging `TypeCheckEnv` instances via the
    /// `new` constructor; the staging variant is constructed only by
    /// `check_forms` for the duration of one cluster.
    ///
    /// The `TypeCheckStaging` carries two lifetimes — `'a` is the env's
    /// borrow lifetime (the outer `&RefCell` borrow), and `'a` also names
    /// the inner `&mut SymbolTable` reborrow held inside the cell, since
    /// the env's lifetime parameter is the call-frame lifetime of
    /// `check_forms` and both the outer borrow and the inner mut originate
    /// in that same frame (the env is constructed with the cell borrowed
    /// out of `SymbolTableAccess`; the cell's inner `&mut` originates from
    /// the orchestrator and lives at least as long as `check_forms`'s
    /// frame). We keep them as distinct lifetime parameters on
    /// `TypeCheckStaging` (the inner mut is invariant) but collapse them
    /// to `'a` here — the env's `'a` is shrunk to the shorter of the two
    /// when this Option is constructed.
    pub(crate) staging: Option<TypeCheckStaging<'a, 'a, C, L>>,
    /// Session-level module-alias table for §8.6.6 qualified-name
    /// resolution (longest-prefix substitution of the queried module path).
    ///
    /// Borrowed from the orchestrator's session state. Carried on the env
    /// (rather than threaded through every `resolve_qualified`/`lookup`
    /// call). The real session table always arrives caller-supplied via
    /// `new` or `new_with_staging` — there is no empty default.
    pub(crate) module_aliases: &'a ModuleAliases,
    /// Session-level per-module prelude-fallback flags (S78 §2.7; S108 Wave G).
    ///
    /// Read-only here: `int` populates the map in `inject_prelude_if_needed`,
    /// typecheck consults it at the single scope-construction seam
    /// (`scope_resolve` / `scope_resolve_in`, S108 Wave-G).
    /// When the bit for `state.current_module` is `true`, a bare-name miss in
    /// the inner (current-module) scope falls back to the `prelude` module's
    /// table. Threaded identically to `module_aliases` — borrowed from the
    /// orchestrator's session state, carried on the env. See [`PreludeFallback`].
    pub(crate) prelude_fallback: &'a PreludeFallback,
}

/// Per-cluster staging override carried on `TypeCheckEnv`.
///
/// `module` identifies which symbol-table the staging redirect applies to;
/// writes targeting any other module fall through to live as usual. `cell`
/// holds a `RefCell` wrapping the orchestrator-handed staging table by
/// mutable reference, providing interior mutability so the `&self`-flavoured
/// `current_symbol_table_mut` accessor can hand out a writable guard.
///
/// Two lifetimes: `'a` is the borrow of the `RefCell` (lives for the env's
/// lifetime); `'b` is the lifetime of the `&mut SymbolTable` inside the cell
/// (the orchestrator's mutable borrow of staging — outlives `'a`).
///
/// `lookup_dependencies` collects, apart from the staging table, the modules
/// whose tables answered a qualified reference during this entry call
/// (`design/typecheck/typecheck.md` §3.4). It is separate because a resolution
/// may run while the caller holds a shared staging borrow; the entry writes it
/// to staging once, on success. It is held by reference so the env's public
/// auto-traits do not change.
pub(crate) struct TypeCheckStaging<'a, 'b, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    pub(crate) module: ModuleFullPath,
    pub(crate) cell: &'a RefCell<&'b mut SymbolTable<C, L>>,
    pub(crate) lookup_dependencies: &'a LookupDependencyCollector,
}

/// The per-entry-call collector of lookup dependencies (see
/// [`TypeCheckStaging`]).
pub(crate) type LookupDependencyCollector = RefCell<BTreeSet<ModuleFullPath>>;

/// A scope-seam answer, whose successful candidates name the module that
/// answered a qualified reference, if any.
trait ScopeAnswer {
    fn lookup_modules(&self) -> impl Iterator<Item = &ModuleFullPath>;
}

impl<C: cranelisp_types::CodeStore> ScopeAnswer
    for Result<cranelisp_types::Resolved<C>, ResolveError>
{
    fn lookup_modules(&self) -> impl Iterator<Item = &ModuleFullPath> {
        self.iter()
            .filter_map(|resolved| resolved.lookup_module.as_ref())
    }
}

impl<C: cranelisp_types::CodeStore> ScopeAnswer
    for Result<Vec<cranelisp_types::Resolved<C>>, ResolveError>
{
    fn lookup_modules(&self) -> impl Iterator<Item = &ModuleFullPath> {
        self.iter()
            .flatten()
            .filter_map(|resolved| resolved.lookup_module.as_ref())
    }
}

// SAFETY: `TypeCheckStaging`'s fields do not automatically implement the
// required `Send + Sync` pair because it carries a `&RefCell<&mut SymbolTable>`
// and a `&RefCell` lookup-dependency collector.
// The staging variant is constructed only by `check_forms` on the
// orchestrator's single thread (the entire `check_forms` call frame is a
// per-cluster, single-threaded ownership of staging). Concurrent workers
// in other parts of the codebase construct their own `TypeCheckEnv`
// instances via `new` without staging — they never share an env carrying
// staging across threads.
//
// We assert `Send + Sync` so that `TypeCheckEnv` preserves its pre-S66
// auto-impl guarantee (concurrent workers continue to construct and use
// independent envs across threads). Sharing a single env across threads
// while it carries staging is a single-cluster correctness violation that
// the public-API contract prohibits — staging mode is internal to
// `check_forms`'s call frame and not exposed to concurrent paths.
unsafe impl<'a, 'b, C, L> Send for TypeCheckStaging<'a, 'b, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
}
unsafe impl<'a, 'b, C, L> Sync for TypeCheckStaging<'a, 'b, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
}

/// A read-only view over a single module's symbol table.
///
/// This is the single home for the per-module scan/probe logic that the
/// kind-specific lookup helpers on [`TypeCheckEnv`] share (type-def
/// enumeration, single-name type-def / trait-decl probes, impl existence).
/// Each helper opens a view via [`TypeCheckEnv::read_view`] and routes through
/// the methods here, so the staging-aware enumeration (`for_each_in_module`)
/// and chain-follow discipline (Principle 17, FIXME 0179) live in one place
/// rather than being re-derived per helper.
pub(crate) struct ModuleReadView<'v, 'a, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    env: &'v TypeCheckEnv<'a, C, L>,
    module_path: &'v ModuleFullPath,
}

impl<'v, 'a, C, L> ModuleReadView<'v, 'a, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    /// Resolve the bare spelling `name` as a type through this module's scope
    /// ([`TypeCheckEnv::resolve_entry_in_module`]). `None` when the spelling is
    /// unbound, is contested by several candidates, or names something other
    /// than a type.
    ///
    /// The entry is read through [`type_def_view_of`], so a product type, whose
    /// type-name entry is its constructor carrying `type_def: Some(..)`,
    /// resolves as a type just as a sum's `TypeDef` does.
    pub(crate) fn lookup_type_def(&self, name: &TypeName) -> Option<TypeDefInfo> {
        let entry = self
            .env
            .resolve_entry_in_module(self.module_path, name.as_ref())?;
        type_def_view_of(&entry).cloned()
    }

    /// Probe this module for a `TraitDecl` named `trait_name`, chain-following
    /// `Import`/`Reexport` entries to their terminal `TraitDecl`. Reached via
    /// `lookup_trait_decl_in_module` (test-only post S108 Wave-G).
    #[allow(dead_code)] // delegated to by the test-exercised `lookup_trait_decl_in_module`.
    pub(crate) fn lookup_trait_decl(
        &self,
        trait_name: &TraitName,
    ) -> Option<cranelisp_types::TraitDeclInfo> {
        match self
            .env
            .resolve_entry_in_module(self.module_path, trait_name.as_ref())?
        {
            Binding {
                declaration: Decl::Trait(record),
                ..
            } => Some(record.info),
            _ => None,
        }
    }
}

impl<'a, C, L> TypeCheckEnv<'a, C, L>
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    /// Create a new TypeCheckEnv from borrowed shared state.
    ///
    /// The caller owns the `DashMap` and `AtomicU32`; this struct just
    /// borrows them. The caller is responsible for seeding the modules map
    /// (primitives + synthetic modules) before constructing the env; typecheck
    /// no longer assembles those (FIXME 0242 — mounted by `int` at session
    /// init).
    pub fn new(
        modules: &'a DashMap<ModuleFullPath, SymbolTable<C, L>>,
        next_id: &'a AtomicU32,
        module_aliases: &'a ModuleAliases,
        prelude_fallback: &'a PreludeFallback,
    ) -> Self {
        TypeCheckEnv {
            modules,
            next_id,
            staging: None,
            module_aliases,
            prelude_fallback,
        }
    }

    /// Create a `TypeCheckEnv` whose writes targeting `staging_module` flow
    /// to the orchestrator-handed staging `SymbolTable` instead of to the
    /// per-module live table.
    ///
    /// Used by `check_forms` when invoked with
    /// `SymbolTableAccess::Cluster { staging, current_module, .. }`. The caller
    /// constructs a `RefCell` wrapping the cluster's `&mut SymbolTable`
    /// staging reference and passes it here; writes targeting
    /// `staging_module` route through `RefCell::borrow_mut`. Writes to other
    /// modules (the rare cross-module impl write per Decision 0045) fall
    /// through to live unchanged — `symbol_table_mut_in` is unaffected by
    /// staging.
    ///
    /// The unsafe implementation above preserves `TypeCheckEnv`'s `Send + Sync`
    /// bounds despite the `RefCell` references. Cluster mode remains
    /// single-threaded by construction: sharing this staging env would violate
    /// the safety precondition. Concurrent workers use `new` without staging.
    ///
    /// `lookup_dependencies` is the entry call's collector; the entry writes it
    /// to staging through [`Self::record_lookup_dependencies`] on success.
    pub(crate) fn new_with_staging(
        modules: &'a DashMap<ModuleFullPath, SymbolTable<C, L>>,
        next_id: &'a AtomicU32,
        staging_module: ModuleFullPath,
        staging_cell: &'a RefCell<&'a mut SymbolTable<C, L>>,
        lookup_dependencies: &'a LookupDependencyCollector,
        module_aliases: &'a ModuleAliases,
        prelude_fallback: &'a PreludeFallback,
    ) -> Self {
        TypeCheckEnv {
            modules,
            next_id,
            staging: Some(TypeCheckStaging {
                module: staging_module,
                cell: staging_cell,
                lookup_dependencies,
            }),
            module_aliases,
            prelude_fallback,
        }
    }

    // --- Module-scoped symbol table accessors ---

    /// Get a read wrapper for the current module's symbol table.
    ///
    /// Returns a [`SymbolTableRead`] that exposes a `view()` method producing
    /// a `View<'_, C, L>` over the held references:
    /// - In `Live` mode (no staging or staging targets another module): the
    ///   wrapper holds a DashMap `Ref` for the per-module live table; `view()`
    ///   returns `View::single(live)`.
    /// - In `Cluster` mode (staging targets the current module): the wrapper
    ///   holds the staging `RefCell::borrow()` guard plus the DashMap `Ref`;
    ///   `view()` returns `View::union(staging, live)` — staging-first.
    ///
    /// Per FIXME 0179 / Decision 44: cluster-mode reads must see in-cluster
    /// writes that landed in staging. The 9 read sites in
    /// `program.rs`/`adt.rs`/`infer.rs`/`traits.rs`/`checker.rs` go through
    /// this accessor and dispatch lookups via `view().lookup(...)` or
    /// `view().iter()`.
    ///
    /// The wrapper holds a per-shard read lock (Live mode) or a `RefCell`
    /// runtime borrow (Cluster mode) — drop it before acquiring another guard
    /// to avoid deadlocks (see design/typecheck/typecheck.md §7.5) or
    /// `RefCell` borrow-check panics.
    pub(crate) fn current_symbol_table<'b>(
        &'b self,
        state: &CheckState,
    ) -> SymbolTableRead<'b, 'a, C, L> {
        let live = self.modules.get(&state.current_module).unwrap_or_else(|| {
            unreachable!("invariant: current_module always exists in modules map")
        });
        match &self.staging {
            Some(staging) if staging.module == state.current_module => SymbolTableRead::Cluster {
                staging: staging.cell.borrow(),
                live,
            },
            _ => SymbolTableRead::Live(live),
        }
    }

    /// Read the write module's table (`CheckState::write_module`): where
    /// instances are installed, and so where an instance already minted is
    /// found. Name resolution reads [`Self::current_symbol_table`].
    pub(crate) fn instance_table<'b>(
        &'b self,
        state: &CheckState,
    ) -> SymbolTableRead<'b, 'a, C, L> {
        let module = state.write_module();
        let live = self.modules.get(module).unwrap_or_else(|| {
            unreachable!("invariant: the write module always exists in modules map")
        });
        match &self.staging {
            Some(staging) if &staging.module == module => SymbolTableRead::Cluster {
                staging: staging.cell.borrow(),
                live,
            },
            _ => SymbolTableRead::Live(live),
        }
    }

    /// Check a body in `home`'s resolution scope while every write still
    /// goes to the instantiating module (`monomorphisation.md` §3.7 fact 1,
    /// defect 1071). `None` leaves both unchanged. Pair with
    /// [`Self::leave_resolution_scope`], unconditionally.
    pub(crate) fn enter_resolution_scope(
        &self,
        state: &mut CheckState,
        home: Option<&ModuleFullPath>,
    ) -> Option<SavedResolutionScope> {
        let home = home?;
        let saved = SavedResolutionScope {
            current_module: state.current_module.clone(),
            instantiating_module: state.instantiating_module.clone(),
        };
        if state.instantiating_module.is_none() {
            state.instantiating_module = Some(state.current_module.clone());
        }
        state.current_module = home.clone();
        Some(saved)
    }

    /// Restore the scope [`Self::enter_resolution_scope`] replaced.
    pub(crate) fn leave_resolution_scope(
        &self,
        state: &mut CheckState,
        saved: Option<SavedResolutionScope>,
    ) {
        if let Some(saved) = saved {
            state.current_module = saved.current_module;
            state.instantiating_module = saved.instantiating_module;
        }
    }

    /// Get a write guard for the current module's symbol table.
    ///
    /// Returns a `SymbolTableMut<'_, C, L>` wrapper that derefs mutably to
    /// `SymbolTable<C, L>`. In cluster mode (when `self.staging` is `Some`
    /// for the current module), the guard wraps the orchestrator-handed
    /// staging table via `RefCell::borrow_mut`. Otherwise it wraps the
    /// per-module live `DashMap` `RefMut`. Drop the guard before acquiring
    /// another one (DashMap deadlock; `RefCell` runtime borrow check).
    ///
    /// The 91 register-call sites in `program.rs` and the in-checker write
    /// sites continue to use this accessor uniformly — staging-vs-live is
    /// absorbed in the wrapper's `Deref`/`DerefMut` impls.
    ///
    /// The guard is the write module's (`CheckState::write_module`): a body
    /// checked in another module's resolution scope still writes to the
    /// instantiating module (`monomorphisation.md` §3.7 fact 1).
    pub(crate) fn current_symbol_table_mut<'b>(
        &'b self,
        state: &CheckState,
    ) -> SymbolTableMut<'b, 'a, C, L> {
        let module = state.write_module();
        if let Some(staging) = &self.staging
            && &staging.module == module
        {
            return SymbolTableMut::Staging(staging.cell.borrow_mut());
        }
        SymbolTableMut::Live(self.modules.get_mut(module).unwrap_or_else(|| {
            unreachable!("invariant: current_module always exists in modules map")
        }))
    }

    /// Get a write guard for an explicitly named module's symbol table.
    ///
    /// Used by Pattern B impl-write retargeting (Decision 45 / α15): the
    /// orchestrator selects the trait's defining module as the write target,
    /// not the writer's lexical module. Caller must ensure the module exists
    /// (typecheck invariant: `ensure_module_exists` precedes any write).
    pub(crate) fn symbol_table_mut_in(
        &self,
        module_path: &ModuleFullPath,
    ) -> dashmap::mapref::one::RefMut<'_, ModuleFullPath, SymbolTable<C, L>> {
        self.modules.get_mut(module_path).unwrap_or_else(|| {
            unreachable!(
                "invariant: target module '{}' must exist before write",
                module_path
            )
        })
    }

    /// Ensure a module's symbol table exists, creating it if needed.
    ///
    /// Uses DashMap interior mutation — safe with `&self`. Creates an empty
    /// `SymbolTable` if the module does not exist. Does NOT seed special
    /// forms (per Principle 17 + FIXME 0193 amendment — special-form
    /// metadata lives once at root `""`; other modules start empty).
    /// Does NOT set `self.state.current_module` — callers set the module
    /// on their own `CheckState`.
    ///
    /// **Sprint 67 hack-back (FIXME 0192 + 0193)**: thin shim for backwards
    /// compatibility — atomic create-if-absent via
    /// `cranelisp-types::ensure_module_exists`. Per Principle 17 amendment
    /// (FIXME 0193), regular modules start empty; special-form metadata
    /// lives once at root `""` and is NOT seeded into other modules.
    /// Internal typecheck callers continue to use this shim; cross-crate
    /// callers should call the cranelisp-types free fn directly.
    pub(crate) fn ensure_module_exists(&self, path: &ModuleFullPath) {
        let outcome = cranelisp_types::ensure_module_exists(self.modules, path);
        let trace_outcome = match outcome {
            cranelisp_types::EnsureOutcome::AlreadyPresent => {
                crate::trace::SymbolTableEnsureOutcome::AlreadyPresent
            }
            cranelisp_types::EnsureOutcome::Created => {
                crate::trace::SymbolTableEnsureOutcome::Created
            }
        };
        crate::trace::emit_symbol_table_ensure(path, trace_outcome);
    }

    /// Resolve the bare spelling `name` as a type through `module_path`'s scope
    /// ([`Self::scope_resolve_in`]). `None` when the spelling is unbound, is
    /// contested by several candidates, or names something other than a type.
    /// A reader that already holds the type's identity uses
    /// [`Self::type_def_by_identity`] instead.
    pub(crate) fn lookup_type_def_in_module(
        &self,
        module_path: &ModuleFullPath,
        name: &TypeName,
    ) -> Option<TypeDefInfo> {
        self.read_view(module_path).lookup_type_def(name)
    }

    /// The type definition stored under a resolved type identity's key in its
    /// home module, or `None` when that key holds no type.
    ///
    /// A reader that already holds an `FQTypeName` reads here rather than
    /// re-resolving the type's bare spelling through scope (Principle 24): the
    /// spelling may be contested by another type's constructor (spec §8.6.4),
    /// which a scope resolve reports as ambiguous although the identity is
    /// settled.
    pub(crate) fn type_def_by_identity(
        &self,
        identity: &cranelisp_types::FQTypeName,
    ) -> Option<TypeDefInfo> {
        let binding = self.probe_module_entry_owned(&identity.module, identity.name.as_ref())?;
        type_def_view_of(&binding).cloned()
    }

    /// The terminal entry of [`Self::resolve_terminal_entry_and_home`], without
    /// its home module.
    pub(crate) fn resolve_entry_in_module(
        &self,
        module_path: &ModuleFullPath,
        name: &str,
    ) -> Option<Binding<C>> {
        self.resolve_terminal_entry_and_home(module_path, name)
            .map(|(e, _home)| e)
    }

    /// Look up the parent type name for a constructor, rooted in
    /// `module_path` (Principle 17: current-module lookup, following
    /// candidate references to their terminal). Returns the bare name from the
    /// terminal's `CallableOrigin::Ctor`; a product constructor resolves like a
    /// sum constructor, through its callable binding under the type's name.
    /// The only caller is the `test_support.rs` convenience wrapper.
    #[cfg(test)]
    pub(crate) fn lookup_constructor_type_in_module(
        &self,
        module_path: &ModuleFullPath,
        ctor_name: &str,
    ) -> Option<TypeName> {
        let entry = self.resolve_entry_in_module(module_path, ctor_name)?;
        entry
            .callable()
            .and_then(|callable| match &callable.origin {
                CallableOrigin::Ctor { type_name, .. } => Some(type_name.name.clone()),
                _ => None,
            })
    }

    /// State-rooted constructor→parent-type resolve (S108 Wave-G §3.3 collapse
    /// — a thin `CallableOrigin::Ctor` projection over [`Self::scope_resolve`]).
    /// The prelude fallback (a primitives ADT ctor re-exported via the prelude
    /// resolving as a bare ctor) and the I-1 public-only filter are intrinsic to
    /// the scope resolve; a private prelude ctor does not leak.
    ///
    /// The production caller (the `infer.rs` pattern-ctor `exists` gate) was
    /// retired when the product-fallback leg was deleted (S79 Option 3a — product
    /// ctors now resolve through their own `Def` like sum ctors); the
    /// prelude-fallback behaviour remains exercised by the `#[cfg(test)]`
    /// chokepoint regressions in `checker/tests.rs`.
    #[allow(dead_code)] // prelude-fallback chokepoint; exercised via TestFixture in `#[cfg(test)]`.
    pub(crate) fn lookup_constructor_type_with_state(
        &self,
        state: &CheckState,
        ctor_name: &str,
    ) -> Option<TypeName> {
        let resolved = self.scope_resolve(state, ctor_name, Span::default()).ok()?;
        resolved
            .entry
            .callable()
            .and_then(|callable| match &callable.origin {
                CallableOrigin::Ctor { type_name, .. } => Some(type_name.name.clone()),
                _ => None,
            })
    }

    /// Open a single-module read view rooted at `module_path`.
    ///
    /// The read view ([`ModuleReadView`]) is the single home for the
    /// per-module symbol-table probe logic that the kind-specific lookup
    /// helpers (`lookup_type_def_in_module`, `lookup_trait_decl_in_module`)
    /// share. Each helper routes through this view so the
    /// staging-aware chain-follow discipline (Principle 17, FIXME 0179) lives in
    /// one place.
    pub(crate) fn read_view<'v>(
        &'v self,
        module_path: &'v ModuleFullPath,
    ) -> ModuleReadView<'v, 'a, C, L> {
        ModuleReadView {
            env: self,
            module_path,
        }
    }

    /// Access the per-module symbol tables (for display, introspection).
    #[allow(dead_code)] // accessor pair; exercised via TestFixture in `#[cfg(test)]`.
    pub(crate) fn modules(&self) -> &DashMap<ModuleFullPath, SymbolTable<C, L>> {
        self.modules
    }

    /// Look up a specific module's symbol table by path.
    /// Returns a DashMap read guard that derefs to `SymbolTable`.
    ///
    /// Sprint 67 hack-back (FIXME 0187 partial close — /dev (int)): narrowed
    /// to `pub(crate)`. No external consumers: REPL introspection paths in
    /// `src/session_v4.rs` read `self.shared.symbol_tables.get(path)`
    /// directly via the `CompilerSession::module_table` accessor, which is
    /// the facade-aligned shape per `design/arch/facades/int.md` §"introspection
    /// accessors".
    ///
    /// Kept for potential internal use by future typecheck code paths;
    /// `#[allow(dead_code)]` while no callers exist.
    #[allow(dead_code)]
    pub(crate) fn module_table(
        &self,
        path: &ModuleFullPath,
    ) -> Option<dashmap::mapref::one::Ref<'_, ModuleFullPath, SymbolTable<C, L>>> {
        self.modules.get(path)
    }

    /// Look up a specific module's symbol table by path, returning an owned clone.
    /// Used by callers that need to own the symbol table (e.g., serialization).
    #[allow(dead_code)] // accessor pair; exercised via TestFixture in `#[cfg(test)]`.
    pub(crate) fn module_table_cloned(&self, path: &ModuleFullPath) -> Option<SymbolTable<C, L>> {
        self.modules.get(path).map(|guard| guard.clone())
    }

    /// Look up a symbol's GOT slot in a specific module's symbol table.
    #[allow(dead_code)] // accessor pair; exercised via TestFixture in `#[cfg(test)]`.
    pub(crate) fn get_got_slot(&self, module: &ModuleFullPath, name: &Symbol) -> Option<usize> {
        let guard = self.modules.get(module)?;
        // S83 (Principle 20): the GOT slot rides on the callable `DefKind`
        // variant, read through the single `callable_got_slot()` accessor.
        guard.get(name.as_ref())?.callable_got_slot()
    }

    /// Get a reference to the underlying modules DashMap.
    /// Used by the integration layer to construct a `CompilationEnv` that
    /// resolves GOT slots by reading symbol tables directly.
    #[allow(dead_code)] // accessor pair; exercised via TestFixture in `#[cfg(test)]`.
    pub(crate) fn modules_ref(&self) -> &dashmap::DashMap<ModuleFullPath, SymbolTable<C, L>> {
        self.modules
    }

    /// The prelude module to consult as the **fallback** when a bare-name
    /// lookup misses in `current_module`, or `None` when no fallback should fire
    /// (S78 §2.7 — the one per-module ON/OFF condition, single source of truth
    /// for every bare-name resolution chokepoint). The prelude is an implicit
    /// `(import [prelude [*]])`, not an "outer scope" (spec §8.6.4 / §8.8.1).
    ///
    /// Returns `Some(prelude_path)` iff the [`PreludeFallback`] bit is ON for
    /// `current_module` **and** `current_module` is not the prelude module
    /// itself (a module never falls back onto itself). Absent/`false` ⇒ `None`
    /// (§2.7.1 absence-is-OFF). Post-S108-Wave-G this is consulted only at the
    /// two scope constructors [`Self::scope_resolve`] / [`Self::scope_resolve_in`]
    /// (the single bit-consult per surface; the I-1 public-only filter and the
    /// prelude retry are now intrinsic to `ResolutionScope::resolve`).
    pub(crate) fn prelude_fallback_target(
        &self,
        current_module: &ModuleFullPath,
    ) -> Option<ModuleFullPath> {
        if current_module.as_ref() != PRELUDE_MODULE
            && self
                .prelude_fallback
                .get(current_module)
                .map(|b| *b)
                .unwrap_or(false)
        {
            Some(ModuleFullPath::from(PRELUDE_MODULE))
        } else {
            None
        }
    }

    /// Single-source the scope-construction glue shared by the two resolution
    /// seams — [`Self::scope_resolve`] and [`Self::scope_resolve_in`] (S108 Wave-G §3.2; the
    /// 0564/0565 divergent-duplication category applied to this crate's own new
    /// code). Each seam differs only in which module's (staging-aware) first-hop
    /// table it resolves against; the `view()` + prelude-bit consult +
    /// `ResolutionScope::new` construction is otherwise identical, and the
    /// prelude fallback is decided ONCE here, at scope construction. The scope is
    /// passed INTO `f` rather than returned: its `first_hop` borrows the `View`
    /// guard, which must outlive the scope — a `ResolutionScope` cannot escape
    /// the borrow of the table it views.
    ///
    /// It is also the one lookup-dependency recording point
    /// (`design/typecheck/typecheck.md` §3.4): every successful answer's
    /// `lookup_module` is collected, whichever wrapper asked and whatever the
    /// caller then does with it. A failure records nothing.
    fn with_scope<R: ScopeAnswer>(
        &self,
        read: &SymbolTableRead<'_, '_, C, L>,
        module: &ModuleFullPath,
        f: impl FnOnce(&ResolutionScope<'_, C, L>) -> R,
    ) -> R {
        let view = read.view();
        let prelude = self.prelude_fallback_target(module);
        let scope = ResolutionScope::new(
            self.modules,
            self.module_aliases,
            &view,
            module,
            prelude.as_ref(),
        );
        let answer = f(&scope);
        if let Some(staging) = &self.staging {
            let mut collected = staging.lookup_dependencies.borrow_mut();
            for lookup_module in answer.lookup_modules() {
                if !collected.contains(lookup_module) {
                    collected.insert(lookup_module.clone());
                }
            }
        }
        answer
    }

    /// Run `read`, whose lookups are not the cluster's: it records no lookup
    /// dependency.
    pub(crate) fn without_lookup_dependencies<T>(&self, read: impl FnOnce() -> T) -> T {
        let collected = self
            .staging
            .as_ref()
            .map(|staging| staging.lookup_dependencies.borrow().clone());
        let answer = read();
        if let (Some(staging), Some(collected)) = (&self.staging, collected) {
            staging.lookup_dependencies.replace(collected);
        }
        answer
    }

    /// Whether publishing this check's staging table replaces the live
    /// declaration `terminal`. Without staging nothing is replaced later.
    pub(crate) fn replaces_live(&self, terminal: &FQSymbol) -> bool {
        self.staging.as_ref().is_some_and(|staging| {
            staging.module == terminal.module
                && self
                    .modules
                    .get(&terminal.module)
                    .is_some_and(|live| live.get(terminal.symbol.as_ref()).is_some())
        })
    }

    /// Write the lookup dependencies this entry call collected into the
    /// cluster's staging table (`design/typecheck/typecheck.md` §3.4). An entry
    /// calls it once, when it succeeds; on an error or gap the collection is
    /// discarded with the call. Without staging there is no sink.
    pub(crate) fn record_lookup_dependencies(&self) {
        if let Some(staging) = &self.staging {
            let collected = staging.lookup_dependencies.take();
            let mut table = staging.cell.borrow_mut();
            for module in collected {
                table.record_lookup_dependency(module);
            }
        }
    }

    /// THE typecheck reference lookup for a bare (unqualified) `name` against
    /// the current module (S108 Wave-G convergence §3.2 — the ONE scope
    /// constructor for the current module). Every bare-name resolution that
    /// used the retired per-site prelude-fallback resolver family (the six
    /// bare-name chokepoints of the S78 census) now routes through this one
    /// seam (`resolve_type`, `resolve_trait`, the `resolve_constructor` family,
    /// `resolve_type_expr_in_module`).
    ///
    /// The prelude fallback is **intrinsic to the scope**: it is decided ONCE
    /// at scope construction ([`Self::with_scope`] reads the prelude-fallback
    /// bit via [`Self::prelude_fallback_target`] and hands the prelude root to
    /// `ResolutionScope::new`), never at a call site — there is no caller-side
    /// retry and no per-call fallback flag. On a bare-name inner miss under an
    /// ON bit, `ResolutionScope::resolve` chain-follows prelude's
    /// `(export [primitives [*]])` re-export edges to the canonical entry, so
    /// primitives-via-prelude resolve through the fallback (not a name-key).
    /// The prelude is **just an implicit `(import [prelude [*]])`** — a
    /// prelude-provided name is in scope on identical terms to an explicit
    /// import (spec §8.6.4 / §8.8.1), NOT an "outer scope" as a language
    /// concept.
    ///
    /// The I-1 public-only filter (a private prelude entry must not leak or
    /// shadow) and the qualified-name-never-retries guard (a `mod/sym`
    /// reference names its module directly) are likewise intrinsic to
    /// `ResolutionScope::resolve`; `cranelisp-types` owns them (see
    /// `crates/cranelisp-types/src/resolve/mod.rs`). The staging∪live first-hop
    /// view selection also lives here (`current_symbol_table(state).view()`).
    ///
    /// The scope (and its borrowed guard/view) cannot be returned as a value —
    /// the `View` borrows a per-shard DashMap guard that must outlive it — so
    /// the construct-and-resolve is a single method (via [`Self::with_scope`])
    /// rather than a returned `ResolutionScope`; it is nonetheless the single
    /// scope-construction seam.
    pub(crate) fn scope_resolve(
        &self,
        state: &CheckState,
        name: &str,
        span: Span,
    ) -> Result<cranelisp_types::Resolved<C>, ResolveError> {
        let read = self.current_symbol_table(state);
        self.with_scope(&read, &state.current_module, |scope| {
            scope.resolve(name, span)
        })
    }

    /// Resolve every terminal declaration exposed under one spelling. Unlike
    /// [`Self::scope_resolve`], this does not reject a multi-candidate spelling;
    /// inference callers can inspect the complete set before selecting one.
    pub(crate) fn scope_resolve_candidates(
        &self,
        state: &CheckState,
        name: &str,
        span: Span,
    ) -> Result<Vec<cranelisp_types::Resolved<C>>, ResolveError> {
        let read = self.current_symbol_table(state);
        self.with_scope(&read, &state.current_module, |scope| {
            scope.resolve_candidates(name, span)
        })
    }

    /// Arbitrary-root scope resolve (S108 Wave-G §3.2 — collapses the former
    /// `resolve_type_expr_in_module` inline leaf-resolver copy). The first hop
    /// is a staging-aware view over `module_path`; the prelude bit is consulted
    /// for `module_path`. A qualified name inside `name` never takes the prelude
    /// retry (intrinsic to `ResolutionScope::resolve`). An absent `module_path`
    /// yields a not-found (mirroring the prior chain-follow's graceful `None`).
    pub(crate) fn scope_resolve_in(
        &self,
        module_path: &ModuleFullPath,
        name: &str,
        span: Span,
    ) -> Result<cranelisp_types::Resolved<C>, ResolveError> {
        let live = match self.modules.get(module_path) {
            Some(g) => g,
            None => {
                return Err(ResolveError::TypeNotFound {
                    name: TypeName::from(name),
                    from_module: module_path.clone(),
                    span,
                });
            }
        };
        let read = match &self.staging {
            Some(staging) if staging.module == *module_path => SymbolTableRead::Cluster {
                staging: staging.cell.borrow(),
                live,
            },
            _ => SymbolTableRead::Live(live),
        };
        self.with_scope(&read, module_path, |scope| scope.resolve(name, span))
    }

    /// Arbitrary-root variant of [`Self::scope_resolve_candidates`]. Type
    /// syntax uses this to discard non-type declarations before deciding
    /// whether a spelling is unique.
    pub(crate) fn scope_resolve_candidates_in(
        &self,
        module_path: &ModuleFullPath,
        name: &str,
        span: Span,
    ) -> Result<Vec<cranelisp_types::Resolved<C>>, ResolveError> {
        let live = match self.modules.get(module_path) {
            Some(g) => g,
            None => {
                return Err(ResolveError::TypeNotFound {
                    name: TypeName::from(name),
                    from_module: module_path.clone(),
                    span,
                });
            }
        };
        let read = match &self.staging {
            Some(staging) if staging.module == *module_path => SymbolTableRead::Cluster {
                staging: staging.cell.borrow(),
                live,
            },
            _ => SymbolTableRead::Live(live),
        };
        self.with_scope(&read, module_path, |scope| {
            scope.resolve_candidates(name, span)
        })
    }

    /// Every terminal a reference with `scope` exposes under `name`
    /// (typecheck §3.10). An `Enclosing` reference is
    /// [`Self::scope_resolve_candidates`]. A `Module(m)` reference is read as
    /// written at `m`'s top level, through the same scope seam, and each
    /// answer's access is then judged from the module being checked
    /// ([`Self::admit_from_checked_module`]).
    pub(crate) fn scope_resolve_candidates_at(
        &self,
        state: &CheckState,
        scope: &ReferenceScope,
        name: &str,
        span: Span,
    ) -> Result<Vec<cranelisp_types::Resolved<C>>, ResolveError> {
        match scope {
            ReferenceScope::Enclosing => self.scope_resolve_candidates(state, name, span),
            ReferenceScope::Module(referring) => {
                self.scope_resolve_candidates_from(state, referring, name, span)
            }
        }
    }

    /// Every terminal `name` exposes read as written at `referring`'s top
    /// level, each admitted from the module being checked.
    pub(crate) fn scope_resolve_candidates_from(
        &self,
        state: &CheckState,
        referring: &ModuleFullPath,
        name: &str,
        span: Span,
    ) -> Result<Vec<cranelisp_types::Resolved<C>>, ResolveError> {
        let candidates = self.scope_resolve_candidates_in(referring, name, span)?;
        self.admit_from_checked_module(state, referring, candidates, span)
    }

    /// The one answer a value spelling names: a `Scoped` spelling at its
    /// module, any other through [`Self::scope_resolve`].
    pub(crate) fn resolve_spelling(
        &self,
        state: &CheckState,
        spelling: ValueSpelling<'_>,
        span: Span,
    ) -> Result<cranelisp_types::Resolved<C>, ResolveError> {
        match spelling.referring_module() {
            Some(referring) => self.scope_resolve_at(
                state,
                &ReferenceScope::Module(referring.clone()),
                spelling.name(),
                span,
            ),
            None => self.scope_resolve(state, spelling.name(), span),
        }
    }

    /// [`Self::scope_resolve_candidates_at`] with one answer required: more
    /// than one is [`ResolveError::Ambiguous`].
    pub(crate) fn scope_resolve_at(
        &self,
        state: &CheckState,
        scope: &ReferenceScope,
        name: &str,
        span: Span,
    ) -> Result<cranelisp_types::Resolved<C>, ResolveError> {
        let ReferenceScope::Module(referring) = scope else {
            return self.scope_resolve(state, name, span);
        };
        let mut candidates = self.scope_resolve_candidates_at(state, scope, name, span)?;
        if candidates.len() == 1 {
            return Ok(candidates.pop().expect("one candidate"));
        }
        Err(ResolveError::Ambiguous {
            name: Symbol::from(name),
            from_module: referring.clone(),
            candidates: candidates.into_iter().map(|c| c.canonical).collect(),
            span,
        })
    }

    /// Judge answers read at `referring` from the module being checked,
    /// `state.current_module` (spec §9.3.4; typecheck §3.10 "Access"). Under
    /// a resolution-scope switch that module is the home the body was written
    /// in. An answer is kept when [`cranelisp_types::exposed_terminals`]
    /// exposes it to that module at its home; a private refusal drops it. With
    /// every answer refused, the first refusal is the error, attributed to
    /// `span`.
    fn admit_from_checked_module(
        &self,
        state: &CheckState,
        referring: &ModuleFullPath,
        candidates: Vec<cranelisp_types::Resolved<C>>,
        span: Span,
    ) -> Result<Vec<cranelisp_types::Resolved<C>>, ResolveError> {
        self.admit_from_module(&state.current_module, referring, candidates, span)
    }

    /// [`Self::admit_from_checked_module`] for an explicit accessor: the
    /// module whose source is checked.
    fn admit_from_module(
        &self,
        accessor: &ModuleFullPath,
        referring: &ModuleFullPath,
        candidates: Vec<cranelisp_types::Resolved<C>>,
        span: Span,
    ) -> Result<Vec<cranelisp_types::Resolved<C>>, ResolveError> {
        if referring == accessor {
            return Ok(candidates);
        }
        let mut refusal = None;
        let admitted: Vec<_> = candidates
            .into_iter()
            .filter(|candidate| {
                let home = &candidate.canonical.module;
                if home == accessor {
                    return true;
                }
                match cranelisp_types::exposed_terminals(
                    self.modules,
                    home,
                    &candidate.canonical.symbol,
                    accessor,
                    span,
                ) {
                    Err(
                        error @ (ResolveError::PrivateInaccessible { .. }
                        | ResolveError::PrivateSubmodule { .. }),
                    ) => {
                        refusal.get_or_insert(error);
                        false
                    }
                    _ => true,
                }
            })
            .collect();
        match (admitted.is_empty(), refusal) {
            (true, Some(error)) => Err(error),
            _ => Ok(admitted),
        }
    }

    /// Resolve a type name (bare, or `module/name`) to its `FQTypeName` via
    /// symbol-table chain-follow from `state.current_module`. It never silently
    /// falls back to `current_module` or a hard-coded `primitives` map; a
    /// failure is a type-position failure, so an absent qualified module can
    /// become the form's `Type` gap.
    ///
    /// Both `TypeDef` and `IntrinsicType` terminals resolve successfully —
    /// the FQ identity for the latter is its canonical `(home, name)`, where
    /// `home` is the terminal module (typically `primitives`).
    pub(crate) fn resolve_type(
        &self,
        state: &CheckState,
        type_name: &TypeName,
        span: Span,
    ) -> Result<cranelisp_types::FQTypeName, TypePositionFailure> {
        let type_not_found = || ResolveError::TypeNotFound {
            name: type_name.clone(),
            from_module: state.current_module.clone(),
            span,
        };
        let resolved = self
            .scope_resolve(state, type_name.as_ref(), span)
            .map_err(|e| TypePositionFailure(project_not_found(e, type_not_found).into()))?;
        if let Some(info) = type_def_view_of(&resolved.entry) {
            return Ok(info.name.clone());
        }
        match resolved.entry {
            Binding {
                declaration: Decl::Type(cranelisp_types::TypeRecord::Intrinsic { .. }),
                ..
            } => Ok(cranelisp_types::FQTypeName::new(
                resolved.canonical.module,
                TypeName::from(resolved.canonical.symbol.as_ref()),
            )),
            _ => Err(TypePositionFailure(type_not_found().into())),
        }
    }

    /// Resolve a written type head (an impl target's, or an applied
    /// annotation's) once, as written and filtered to type
    /// candidates (spec §8.6.5 rule 2; `traits.md` §3 step 2, T-0985). The
    /// higher-kinded gate and the conventional arity gate classify the head by
    /// this one declaration, never by its spelling, and
    /// [`Self::type_head_identity`] takes its identity from it. The head is
    /// read where it was written: a template's head at its module (typecheck
    /// §3.10, MH-1). A spelling with no single type candidate takes the scope
    /// resolve's own result and error.
    pub(crate) fn resolve_type_head(
        &self,
        state: &CheckState,
        head: &cranelisp_types::TypeRef,
        span: Span,
    ) -> Result<cranelisp_types::Resolved<C>, ResolveError> {
        let referring = match &head.scope {
            ReferenceScope::Module(referring) => referring,
            ReferenceScope::Enclosing => &state.current_module,
        };
        let spelling = crate::traits::impl_target_head_spelling(head, referring);
        let mut types: Vec<_> = self
            .scope_resolve_candidates_at(state, &head.scope, spelling.as_ref(), span)
            .unwrap_or_default()
            .into_iter()
            .filter(|candidate| is_type_candidate(&candidate.entry))
            .collect();
        if types.len() == 1 {
            return Ok(types.remove(0));
        }
        self.scope_resolve_at(state, &head.scope, spelling.as_ref(), span)
    }

    /// The identity of the type a written head reference selects through
    /// [`Self::resolve_type_head`]: a declared type's own name, or an
    /// intrinsic's canonical `(home, name)`. For an impl target, preparation
    /// resolves it once and
    /// carries it into method checking (Principle 24), so a constructor that
    /// shares the spelling is never a rival afterwards.
    pub(crate) fn type_head_identity(
        &self,
        state: &CheckState,
        head: &cranelisp_types::TypeRef,
        span: Span,
    ) -> Result<cranelisp_types::FQTypeName, TypePositionFailure> {
        let type_not_found = || ResolveError::TypeNotFound {
            name: head.name.clone(),
            from_module: match &head.scope {
                ReferenceScope::Module(referring) => referring.clone(),
                ReferenceScope::Enclosing => state.current_module.clone(),
            },
            span,
        };
        let absent = |error: ResolveError| {
            TypePositionFailure(
                match self.qualified_type_home(&state.current_module, head) {
                    Some(module) => crate::resolve::TypeExprError::MemberAbsent(Box::new(
                        crate::resolve::MemberAbsent {
                            gap: cranelisp_types::FQTypeName::new(module, head.name.clone()),
                            error,
                        },
                    )),
                    None => error.into(),
                },
            )
        };
        let resolved = self.resolve_type_head(state, head, span).map_err(|e| {
            match project_not_found(e, type_not_found) {
                error @ ResolveError::TypeNotFound { .. } => absent(error),
                error => TypePositionFailure(error.into()),
            }
        })?;
        if let Some(info) = type_def_view_of(&resolved.entry) {
            return Ok(info.name.clone());
        }
        match resolved.entry.declaration {
            Decl::Type(cranelisp_types::TypeRecord::Intrinsic { .. }) => {
                Ok(cranelisp_types::FQTypeName::new(
                    resolved.canonical.module,
                    TypeName::from(resolved.canonical.symbol.as_ref()),
                ))
            }
            _ => Err(TypePositionFailure(type_not_found().into())),
        }
    }

    /// The module a qualified type spelling names, by the walk (§9.8), when it
    /// is not `current`: a member it lacks is a `Type` gap (typecheck §7.3.1).
    /// `None` for a bare spelling and for one the walk answers with `current`.
    pub(crate) fn qualified_type_home(
        &self,
        current: &ModuleFullPath,
        tref: &cranelisp_types::TypeRef,
    ) -> Option<ModuleFullPath> {
        let written = tref.module.as_ref()?;
        let referring = match &tref.scope {
            ReferenceScope::Module(referring) => referring,
            ReferenceScope::Enclosing => current,
        };
        cranelisp_types::substitute_module_alias(self.module_aliases, referring, written)
            .filter(|walked| walked != current)
    }

    /// The concrete `Type` of the impl target whose identity preparation
    /// selected: `Type::Int` (etc.) for an intrinsic scalar, and
    /// `Type::ADT(target, type_args)` for an ADT-shaped type. It reads the
    /// declaration at that identity and never resolves the spelling again.
    ///
    /// `type_args` is the resolved type-arg vector to embed in the ADT case
    /// (empty for HKT pre-unification, populated for concrete parameterised
    /// impls like `(impl Showable (Option Int) …)`).
    pub(crate) fn concrete_type_for_impl_target(
        &self,
        state: &CheckState,
        target: &cranelisp_types::FQTypeName,
        type_args: Vec<Type>,
        span: Span,
    ) -> Result<Type, TypePositionFailure> {
        let not_found = || {
            TypePositionFailure(
                ResolveError::TypeNotFound {
                    name: target.name.clone(),
                    from_module: state.current_module.clone(),
                    span,
                }
                .into(),
            )
        };
        let entry = self
            .probe_module_entry_owned(&target.module, target.name.as_ref())
            .ok_or_else(not_found)?;
        if let Some(info) = type_def_view_of(&entry) {
            return Ok(Type::ADT(info.name.clone(), type_args));
        }
        match entry.declaration {
            Decl::Type(cranelisp_types::TypeRecord::Intrinsic { ty, .. }) => Ok(ty),
            _ => Err(not_found()),
        }
    }

    /// Resolve a trait reference as written (`design/typecheck/typecheck.md`
    /// §7.3.2 step R, §3.5): a qualifier names the module that decides it,
    /// after alias substitution, and the result is the declaration's identity:
    /// the resolved terminal's canonical module paired with the `TraitRecord`'s
    /// own name, never the spelling, so a renamed import
    /// (`(import [lib [(Size Sz)]])`) yields `lib/Size`. A reference scoped to a module is read
    /// there (§3.10). Shared by the type-or-trait annotation and every member
    /// of a stacked bound, so the two cannot diverge. The declared head comes
    /// with the identity, so no caller looks it up and meets a miss.
    ///
    /// The failure records nothing until its caller makes it the form's
    /// failure through [`TypePositionFailure::into_form_error`].
    pub(crate) fn resolve_trait_as_written(
        &self,
        state: &CheckState,
        written: &cranelisp_types::TraitRef,
        span: Span,
    ) -> Result<(cranelisp_types::FQTraitName, TraitHead), TypePositionFailure> {
        let spelled = written.to_string();
        let trait_not_found = || ResolveError::TraitNotFound {
            name: TraitName::from(spelled.as_str()),
            from_module: state.current_module.clone(),
            span,
        };
        let resolved = self
            .scope_resolve_at(state, &written.scope, &spelled, span)
            .map_err(|e| TypePositionFailure(project_not_found(e, trait_not_found).into()))?;
        match resolved.entry {
            Binding {
                declaration: Decl::Trait(cranelisp_types::TraitRecord { info, .. }),
                ..
            } => Ok((
                cranelisp_types::FQTraitName::new(resolved.canonical.module, info.name),
                info.head,
            )),
            _ => Err(TypePositionFailure(trait_not_found().into())),
        }
    }

    /// The trait reading of a single parameter or value annotation whose type
    /// reading failed (spec §3.9.3; `design/typecheck/typecheck.md` §7.3.2
    /// step R): a name, or an application whose head resolves as a trait,
    /// read as a bound with the arguments written (traits §3.3.4).
    ///
    /// `None` when the annotation is neither or its head does not resolve to
    /// a trait; the caller then projects its type failure. The trait failure is
    /// dropped, so an absent module becomes the type attempt's gap.
    pub(crate) fn resolve_annotation_trait(
        &self,
        state: &CheckState,
        annotation: &cranelisp_types::TypeExpr,
        span: Span,
    ) -> Option<cranelisp_types::BoundRef> {
        let (tref, args) = match annotation {
            cranelisp_types::TypeExpr::Named(tref) => (tref, Vec::new()),
            cranelisp_types::TypeExpr::Applied(tref, args) => (tref, args.clone()),
            _ => return None,
        };
        let trait_ref = cranelisp_types::TraitRef::new(
            tref.module.clone(),
            TraitName::from(tref.name.as_ref()),
            tref.scope.clone(),
        );
        self.resolve_trait_as_written(state, &trait_ref, span)
            .ok()
            .map(|_| cranelisp_types::BoundRef { trait_ref, args })
    }

    /// The one bound resolver (traits §3.3.4): a written bound to the
    /// [`TraitBound`] it denotes, in the written-variable scope `var_map` of
    /// the site, with annotation types read in `module`.
    ///
    /// The trait's head decides the arguments, so every position that admits
    /// a bound has one verdict (§3.3.9). A `Plain` head takes none. An
    /// `ImplFixed` head takes exactly one, which resolves as an annotation in
    /// the same scope, so `a` in `:(Lookup a)` co-refers with a written `a`
    /// beside it. A `Constructor` head is no written bound: a requirement on
    /// a constructor variable is inferred.
    pub(crate) fn resolve_bound(
        &self,
        state: &mut CheckState,
        bound: &cranelisp_types::BoundRef,
        var_map: &mut HashMap<Symbol, TypeId>,
        module: &ModuleFullPath,
        span: Span,
    ) -> Result<TraitBound, CranelispError> {
        let (trait_name, head) = self
            .resolve_trait_as_written(state, &bound.trait_ref, span)
            .map_err(|failure| failure.into_form_error(state))?;
        let written = &bound.trait_ref;
        let refuse = |message: String| CranelispError::TypeError {
            message,
            location: ErrorLocation::from_span(span),
        };
        let binding = match (&head, bound.args.as_slice()) {
            (TraitHead::Plain, []) => None,
            (TraitHead::Plain, arguments) => {
                return Err(refuse(format!(
                    "trait `{trait_name}` takes no argument, but the bound `{written}` writes {}",
                    arguments.len()
                )));
            }
            (TraitHead::ImplFixed(_), [argument]) => Some(
                self.resolve_annotation_type_expr_in_module(argument, var_map, module, span)
                    .map_err(|failure| failure.into_form_error(state))?,
            ),
            (TraitHead::ImplFixed(parameter), _) => {
                return Err(refuse(format!(
                    "trait `{trait_name}` is declared `({} [{parameter}])`, so a bound on it \
                     names its parameter: write `:({written} {parameter})`, or a type in place \
                     of `{parameter}`",
                    trait_name.name
                )));
            }
            (TraitHead::Constructor(parameter), _) => {
                return Err(refuse(format!(
                    "trait `{trait_name}` is declared `({} {parameter})` and has no written \
                     bound: the requirement is inferred from use, so remove the annotation",
                    trait_name.name
                )));
            }
        };
        Ok(TraitBound {
            trait_name,
            binding,
        })
    }

    /// The one parameter-annotation path (inference §4.6, traits §3.3.5): a
    /// parameter's written annotation to its type and the bounds it writes,
    /// each on its subject, resolved in the written-variable scope `var_map`
    /// of `state.current_module`.
    ///
    /// A stacked run, or a single annotation whose type reading fails and
    /// whose head resolves as a trait (spec §3.9.3), is a fresh variable
    /// carrying the bounds. Otherwise the annotation is a type, and a bound
    /// type variable inside it is returned with the rest. `self_type` substitutes
    /// `self` in a trait or implementation method's signature. The caller
    /// gives the bounds the site's meaning: declared or checked.
    pub(crate) fn resolve_param_annotation(
        &self,
        state: &mut CheckState,
        annotation: &cranelisp_types::TypeExpr,
        var_map: &mut HashMap<Symbol, TypeId>,
        self_type: Option<&Type>,
        span: Span,
    ) -> Result<ParamAnnotation, CranelispError> {
        let module = state.current_module.clone();
        let bounded = |state: &mut CheckState,
                       written: &[cranelisp_types::BoundRef],
                       var_map: &mut HashMap<Symbol, TypeId>|
         -> Result<ParamAnnotation, CranelispError> {
            let (ty, subject) = self.fresh_var_id();
            let bounds = written
                .iter()
                .map(|bound| {
                    self.resolve_bound(state, bound, var_map, &module, span)
                        .map(|bound| (subject, bound))
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(ParamAnnotation { ty, bounds })
        };
        if let cranelisp_types::TypeExpr::Bounds(written) = annotation {
            return bounded(state, written, var_map);
        }
        let written_inner = std::cell::RefCell::new(Vec::new());
        // Every parameter site admits a bound type variable and gives it the
        // site's meaning (traits §3.3.4).
        let policy = crate::resolve::BoundPolicy::Admitted(&written_inner);
        let mint = || self.fresh_var_id().1;
        let typed = self.resolve_type_expr_ctx(
            annotation,
            var_map,
            &module,
            Some(&mint),
            self_type.cloned(),
            &[],
            crate::resolve::ConVars::None,
            policy,
            span,
        );
        match typed {
            Ok(ty) => {
                let bounds = written_inner
                    .into_inner()
                    .into_iter()
                    .map(|written| {
                        self.resolve_bound(state, &written.bound, var_map, &module, span)
                            .map(|bound| (written.subject_var, bound))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(ParamAnnotation { ty, bounds })
            }
            Err(type_failure) => match self.resolve_annotation_trait(state, annotation, span) {
                Some(bound) => bounded(state, std::slice::from_ref(&bound), var_map),
                None => Err(TypePositionFailure(type_failure).into_form_error(state)),
            },
        }
    }

    /// Best-effort fully-qualified render of a bare `TypeName` for a diagnostic
    /// message. Resolves `type_name` to its `FQTypeName` (`module/name`) so a
    /// "no impl" message disambiguates two same-named ADTs from different
    /// modules; falls back to the bare name when resolution fails — a
    /// diagnostic must never itself error. Read-only (routes through
    /// `scope_resolve`).
    pub(crate) fn fq_type_name_for_diagnostics(
        &self,
        state: &CheckState,
        type_name: &TypeName,
        span: Span,
    ) -> String {
        self.resolve_type(state, type_name, span)
            .map(|fq| fq.to_string())
            .unwrap_or_else(|_| type_name.to_string())
    }

    /// Resolve a constructor name to its parent type's `FQTypeName` via
    /// chain-follow from `state.current_module`. Phase B Part 5 successor
    /// to the `lookup_constructor_type[_in_module/_with_state]` triple.
    ///
    /// The old triple is retained while ~7 test fixtures and the
    /// `infer.rs:818/821` production sites still depend on it; the rename
    /// sweep for those sites is deferred per the plan §5.5 "minimum" form.
    #[allow(dead_code)]
    ///
    /// Returns `(parent_fqtn, parent_type_bare_name)`. The bare parent name
    /// is retained because some callers index `TypeDefInfo.constructors`
    /// using it after the resolve. Keeping the deferred `ConstructorIdx`
    /// augmentation for a later sprint per the plan's "minimum" variant.
    pub(crate) fn resolve_constructor(
        &self,
        state: &CheckState,
        ctor_name: &str,
        span: Span,
    ) -> Result<TypeName, ResolveError> {
        let module_path = &state.current_module;
        let ctor_not_found = || ResolveError::ConstructorNotFound {
            name: Symbol::from(ctor_name),
            from_module: module_path.clone(),
            span,
        };
        let resolved = self
            .scope_resolve(state, ctor_name, span)
            .map_err(|e| project_not_found(e, ctor_not_found))?;
        match resolved.entry.callable().map(|callable| &callable.origin) {
            Some(CallableOrigin::Ctor { type_name, .. }) => Ok(type_name.name.clone()),
            _ => Err(ctor_not_found()),
        }
    }

    // --- Scope operations (delegate to CheckState.env) ---

    /// Push a new scope frame introduced by the binding form at `binding_span`
    /// (the `let`/`fn`/`defn`/match-arm node) — its span becomes the
    /// `VarRef::Local` binding-form provenance for every binder bound into the
    /// frame (S114 carrier flip; `design/typecheck/ast-annotation.md`
    /// §2.1).
    pub(crate) fn push_scope(&self, state: &mut CheckState, binding_span: Span) {
        state.env.push_scope(binding_span);
    }

    /// Pop the topmost scope frame.
    pub(crate) fn pop_scope(&self, state: &mut CheckState) {
        state.env.pop_scope();
    }

    /// Bind a name in the current scope with a type scheme.
    pub(crate) fn bind_local(&self, state: &mut CheckState, name: Symbol, scheme: Scheme) {
        state.env.bind(name, scheme);
    }

    /// The one decision how a value or callee spelling is checked
    /// (typecheck §3.7; spec §8.6.1). Called from `infer_var` and
    /// `infer_apply` before any lookup. A spelling whose qualifier names the
    /// current module, after §8.6.6 alias substitution, always means that
    /// module's declaration; no `let`, `fn` or `match` binder captures it.
    ///
    /// The environment is read only to recognise the enclosing definition's
    /// recursion binding. A cross-module or submodule-child qualifier and the
    /// Principle-16 literal names (bare `/`, `foo/`, `/bar`) are `Written`.
    pub(crate) fn normalize_self_qualified<'n>(
        &self,
        state: &CheckState,
        name: &'n str,
        scope: &'n ReferenceScope,
    ) -> ValueSpelling<'n> {
        match scope {
            ReferenceScope::Enclosing => self.normalize_enclosing(state, name),
            // Read at the module being checked: today's decision, except that
            // no binder answers it and it is never the recursion binding.
            ReferenceScope::Module(module) if *module == state.current_module => {
                match self.normalize_enclosing(state, name) {
                    ValueSpelling::Written(name) => ValueSpelling::Scoped(name, module),
                    ValueSpelling::Recursion(_) => ValueSpelling::Qualified(name),
                    other => other,
                }
            }
            ReferenceScope::Module(module) => ValueSpelling::Scoped(name, module),
        }
    }

    fn normalize_enclosing<'n>(&self, state: &CheckState, name: &'n str) -> ValueSpelling<'n> {
        if qualified_candidate_module(name).is_none() {
            return ValueSpelling::Written(name);
        }
        let Some(member) = self.own_member(&state.current_module, &state.current_module, name)
        else {
            return ValueSpelling::Written(name);
        };
        let symbol = Symbol::from(member);
        if state.is_recursion_self_ref(member) {
            ValueSpelling::Recursion(member)
        } else if state.overloads.contains_key(&symbol)
            && !state.overload_homes.contains_key(&symbol)
        {
            ValueSpelling::SameUnitFamily(member)
        } else {
            ValueSpelling::Qualified(name)
        }
    }

    /// The member of `current` that `spelling`, read from `referring`, names
    /// (typecheck §5.5): a spelling with no module qualifier, a Principle-16
    /// literal name included, when `referring` is `current`; the member after
    /// the `/` when the walk from `referring` answers `current`; otherwise
    /// none. A walk that answers no module (`super` in a top-level module)
    /// names no member. The own-module decision and the dependency order both
    /// read this, so the two cannot drift.
    pub(crate) fn own_member<'n>(
        &self,
        current: &ModuleFullPath,
        referring: &ModuleFullPath,
        spelling: &'n str,
    ) -> Option<&'n str> {
        match qualified_candidate_module(spelling) {
            None => (referring == current).then_some(spelling),
            Some((module_part, member)) => {
                let walked = cranelisp_types::substitute_module_alias(
                    self.module_aliases,
                    referring,
                    &module_part,
                )?;
                (walked == *current).then_some(member)
            }
        }
    }

    /// Refuse a module-qualified reference whose recorded verdict is a lexical
    /// binder. No [`ValueSpelling`] outcome produces one; this catches any
    /// future path that answers a qualified spelling from the environment
    /// (typecheck §3.7, "The binder check").
    pub(crate) fn refuse_qualified_local_verdict(
        &self,
        state: &CheckState,
        written: &str,
        scope: &ReferenceScope,
        span: Span,
    ) -> Result<(), CranelispError> {
        match state.method_resolutions.var_refs.get(&span) {
            Some(VarRef::Local { binder, .. }) if qualified_candidate_module(written).is_some() => {
                Err(CranelispError::TypeError {
                    message: format!(
                        "internal: module-qualified name '{written}' resolved to the \
                         local binder '{binder}'; a qualified name never names a local \
                         binding (spec §8.6.1)"
                    ),
                    location: ErrorLocation::from_span(span),
                })
            }
            Some(VarRef::Local { binder, .. }) if matches!(scope, ReferenceScope::Module(_)) => {
                Err(CranelispError::TypeError {
                    message: format!(
                        "internal: the macro template's reference '{written}' resolved to \
                         the local binder '{binder}'; a template's reference is read at \
                         its module and no binder binds it (spec §9.8)"
                    ),
                    location: ErrorLocation::from_span(span),
                })
            }
            _ => Ok(()),
        }
    }

    /// Resolution order per spec §8.6.1:
    /// 1. Local environment (let bindings, fn params, match vars)
    /// 2. A dotted `Parent.member` spelling ([`DottedMember`]) is answered by
    ///    the dotted core alone (spec §8.5.2): its literal key is never read
    ///    through scope, and a rejected or missing member yields no scheme.
    /// 3. Module scope (current module's defs + imports, following chains)
    /// 4. Qualified name resolution: `module/name` splits on `/` and resolves
    ///    via `resolve_qualified` (spec §8.6.6)
    ///
    /// Returns `(scheme, gap)`: the resolved scheme (or `None`), plus an
    /// optional cross-module resolution gap reported in-band by qualified-name
    /// resolution. On a successful resolution the gap is always `None` (a
    /// winning candidate never carries a stale gap from a non-winning earlier
    /// probe). On failure the gap, if any, is the precise cross-module cause —
    /// the `&mut`-holding caller stores it for `check_forms`/`lift_error` to
    /// promote to `CheckError::Gap`.
    pub(crate) fn lookup(
        &self,
        state: &CheckState,
        name: &str,
    ) -> Result<(Option<Scheme>, Option<ResolutionGap>), ResolveError> {
        // Check local scope stack first
        if let Some(scheme) = state.env.lookup(name) {
            return Ok((Some(scheme.clone()), None));
        }
        self.lookup_declared(state, name)
    }

    /// [`Self::lookup`] without the local environment: steps 2–4, for a
    /// spelling no binder may answer ([`ValueSpelling::is_local`]).
    pub(crate) fn lookup_declared(
        &self,
        state: &CheckState,
        name: &str,
    ) -> Result<(Option<Scheme>, Option<ResolutionGap>), ResolveError> {
        if let Some(dotted) = DottedMember::parse(name) {
            let scheme = self
                .dotted_member_identity(state, &ReferenceScope::Enclosing, dotted, Span::default())
                .ok()
                .flatten()
                .and_then(|(_, entry)| self.extract_scheme_from_entry_owned(&entry));
            return Ok((scheme, None));
        }

        // Fall back to current module's symbol table (following import chains)
        if let Some(scheme) = self.lookup_in_current_module(state, name) {
            return Ok((Some(scheme), None));
        }

        // Qualified name resolution: "module/name" through the one qualified
        // walk a qualified constructor pattern also takes (§3.5).
        Ok(self
            .resolve_qualified_walk(state, &ReferenceScope::Enclosing, name, |resolved| {
                self.extract_scheme_from_entry_owned(&resolved.entry)
            })?
            .unwrap_or((None, None)))
    }

    /// The qualified walk for a two-part `module/name` reference (spec §8.6.6;
    /// `design/typecheck/typecheck.md` §3.5–§3.6). Value position
    /// ([`Self::lookup`]) and a qualified constructor pattern
    /// ([`Self::resolve_constructor_entry`]) both take it, so they cannot
    /// diverge in module choice, alias handling, visibility or gap choice.
    /// `winner` projects the resolved terminal to the caller's result — a
    /// scheme for a value, a constructor for a pattern — or rejects it.
    ///
    /// Returns `Ok(None)` when `name` is not a two-part qualified form;
    /// otherwise `(winner, gap)`, where a winning candidate carries no gap.
    /// A refusal (a private name or a private submodule, spec §8.2.3, §8.7.3)
    /// is not a member-absent verdict: it requests no load and is the `Err`.
    pub(crate) fn resolve_qualified_walk<T>(
        &self,
        state: &CheckState,
        scope: &ReferenceScope,
        name: &str,
        winner: impl Fn(&cranelisp_types::Resolved<C>) -> Option<T>,
    ) -> Result<Option<QualifiedWalk<T>>, ResolveError> {
        let Some((module, name_part)) = qualified_candidate_module(name) else {
            return Ok(None);
        };
        let (resolved, gap) = self.resolve_qualified(state, scope, &module, name_part)?;
        Ok(Some(match resolved.as_ref().and_then(winner) {
            Some(found) => (Some(found), None),
            None => (None, gap),
        }))
    }

    /// Record a bare/qualified reference's storage identity into the two
    /// reference-recording feeds, resolving the name EXACTLY ONCE (Principle 24
    /// — the "Resolve once" consolidation folded in by the W0.1 top-up, 0616).
    /// Called from `infer_var` for every successfully-typed non-dotted
    /// `Expr::Var`.
    ///
    /// - **`var_refs`** (S114 carrier flip — was `resolved_targets`) — the total,
    ///   typed backend keyed-consumer carrier (S110 0583 →
    ///   `design/arch/backend-keyed-consumer.md`
    ///   §1.1/§1.1.2). Keyed at the referencing `Var` span, the value is a
    ///   `VarRef` VERDICT — no longer a bare `Option<FQSymbol>`. A table-resolved
    ///   reference records `VarRef::Global(resolved.canonical)` — the TERMINAL
    ///   STORAGE key the walk surfaced, "whichever storage key HIT", for EVERY
    ///   table-resolved kind (user fn, primitive, constructor, platform effect,
    ///   host-promised extern, mangled/mono variants a chain-follow lands on —
    ///   any terminal `ModuleEntry::Def`); a §4.6 LOCAL records
    ///   `VarRef::Local { binder, binding_span }` (the positive local verdict with
    ///   binder identity). `resolved.canonical` carries the terminal table key
    ///   the backend's `entry_at`
    ///   reads directly (FIXME 0620). Totality holds by construction: every
    ///   successfully-typed reference records exactly one `VarRef` — "unresolved"
    ///   has no constructor, so a dropped carrier fails LOUD at the view-build
    ///   gate (`from_expr` → `ViewBuildError::Unresolved`), never as a codegen
    ///   keyed miss. The backend consumes it via an exhaustive `VarRef` match.
    /// - **`user_fn_refs`** — the `Def.callees` edge feed (FIXME 0470, S101).
    ///   Records `resolved.canonical` — the terminal storage key the walk
    ///   surfaced (FIXME 0621, S111 CS-5): for a renamed import `[(foo bar)]`
    ///   or a bare accessor, this is `{m, foo}`/`{m, Box.v}`, the identity the
    ///   reverse index must key on;
    ///   a persisted-`.meta.json` meaning change riding the schema-19→20 bump).
    ///   Kept only when the terminal is a `DefKind::UserFn`
    ///   `Def` (a `UserFn`-filtered PROJECTION of the single resolution).
    ///   `BuiltinFn` is always available (no codegen dependency); non-`UserFn`
    ///   redefinition falls back to module-grain reload
    ///   (session-transaction §10 trigger T1).
    ///
    /// This single resolution replaces the former THREE probes of one name
    /// (`lookup` + `resolve_user_fn_ref_fq` + `resolved_target_fq`) — the F1
    /// chokepoint the S101 `record_user_fn_ref` established, now widened + made
    /// resolve-once.
    ///
    /// Gates: a LOCAL binding (fn param, `let`, `match`, lambda param) shadows
    /// module scope. Under the S114 totality flip a shadowed name still records
    /// NO `callees` edge, but it DOES record a `var_refs` verdict —
    /// `VarRef::Local` (the retired "record nothing for a local" license is what
    /// the flip closed) — with ONE carve-out: the enclosing defn's own recursion
    /// binding records `VarRef::Global` instead (a GOT-slot self-call is a table
    /// reference; see below). Self-edges stay OUT of `callees` (the documented
    /// cheap disposition — `save.rs::dependency_sort` filters them). Dotted
    /// `Type.member` references are recorded by `infer_var` from its one
    /// [`Self::dotted_member_identity`] outcome (they never resolve through
    /// `scope_resolve`) and, per the S101 residue, feed only
    /// `var_refs` (as `VarRef::Global`), never `callees`.
    /// The one body-check writer of a resolved global's marker: it writes
    /// `VarRef::Global(identity)` at `span` and, when the identity's binding
    /// is a dependency and is not the definition being checked, its edge
    /// (`design/typecheck/typecheck.md` §12, FD1). A clause's edge to its own
    /// family is skipped at finalize.
    pub(crate) fn record_global_reference(
        &self,
        state: &mut CheckState,
        span: Span,
        identity: FQSymbol,
    ) {
        // A family this check is still registering has no binding yet; the
        // state's family records name it.
        let checked_family = (identity.module == *state.write_module()
            && state.overloads.contains_key(&identity.symbol))
            || state.overload_homes.values().any(|home| *home == identity);
        let edge = state.body_frame.definition.as_ref() != Some(&identity)
            && (checked_family
                || self
                    .read_module_entry(
                        &identity.module,
                        identity.symbol.as_ref(),
                        crate::candidate_selection::is_dependency,
                    )
                    .unwrap_or(false));
        if edge {
            state.body_frame.user_fn_refs.insert(span, identity.clone());
        }
        state
            .method_resolutions
            .var_refs
            .insert(span, VarRef::Global(identity));
    }

    pub(crate) fn record_reference_target(
        &self,
        state: &mut CheckState,
        spelling: ValueSpelling<'_>,
        span: Span,
    ) {
        let name = spelling.name();
        // Local scope shadows module scope (spec §8.6.1 resolution order); an
        // own-module qualified spelling is never local.
        if spelling.is_local(state) {
            // Self-recursion carve-out (S110 0583 leg 2, FIXME 0616):
            // `check_defn_body` binds the enclosing defn's OWN name as a
            // recursion LOCAL, so the env-shadow gate fires — but the backend
            // compiles a non-tail self-call through `resolve_got_target` on the
            // fn's own name (the recursion local is NOT a backend local). So
            // record the enclosing defn's own storage FQ as a `VarRef::Global`
            // carrier, EXPLICITLY diverging from the `callees` self-edge skip:
            // the two feeds' gates are semantically different — a self-edge is
            // unwanted in the call graph, yet the self-call IS a table reference
            // the backend keys. `var_refs` only; never `callees`.
            //
            // CONSUMER back-pointer (FIXME 0653): the carrier verdict this
            // carve-out records IS what the mono-recheck self-call classifier
            // (`record_self_recursion_dispatch`) and the name-scan collectors
            // (`collect_local_parametric_calls` & siblings) read — the frames
            // are dead at those seams, so they consume this record rather than
            // re-evaluating `is_recursion_self_ref`. Under the S114 flip totality
            // is exact: a genuine self-call records `VarRef::Global`, every other
            // local records `VarRef::Local` (binder identity), so
            // `callee_identity` discriminates `Global` from `Local`
            // (contains-key no longer suffices — every local now carries an
            // entry).
            //
            // The carve-out fires ONLY for a GENUINE self-recursive reference —
            // the enclosing defn's OWN recursion binding, which resolves at
            // `current_defn_frame` (`check_defn_body`'s frame). A same-named
            // nested USER binding — a `let`/`fn` rebinding `f` (resolving in a
            // DEEPER frame), or a param named `f` (which suppresses
            // `current_defn` at `check_defn_body`) — is a LOCAL reference:
            // nothing table-resolved HIT (§1.1 "whichever storage key HIT"), so
            // `VarRef::Local` (the backend's local-`variables` check handles it).
            if state.is_recursion_self_ref(name) {
                let fq = FQSymbol {
                    module: state.current_module.clone(),
                    symbol: Symbol::from(name),
                };
                self.record_global_reference(state, span, fq);
            } else {
                // §4.6 LOCAL — a fn/let/match/lambda binding. The producer
                // totality contract (S114): record the POSITIVE local verdict
                // with its binder identity (the bound name + the span of the
                // binding FORM that introduced it, read from the scope frame's
                // provenance). The former "record nothing for a local" license
                // is retired — "unresolved" now has no representation, so every
                // successfully-typed reference records a typed verdict.
                let binding_span = state.env.binding_form_span(name).unwrap_or(Span::SYNTHETIC);
                state.method_resolutions.var_refs.insert(
                    span,
                    VarRef::Local {
                        binder: Symbol::from(name),
                        binding_span,
                    },
                );
            }
            return;
        }
        // Ordinary bare/qualified language-value reference: resolve ONCE,
        // record its carrier, then project user functions into `callees`.
        if let Some(resolved) = self.def_resolved(state, spelling, span) {
            self.record_global_reference(state, span, resolved.canonical);
        } else {
            // A non-value terminal or miss records nothing. If a scheme was
            // nonetheless found upstream, the view-build gate raises the
            // located carrier-miss error rather than silently defaulting.
        }
    }

    /// One chain-follow + prelude-fallback resolution of a spelling through the
    /// scope seam, kept only when it terminates at a language-value
    /// declaration. A qualified spelling takes the same chain as value
    /// position's first probe, so a recorded reference and its scheme name one
    /// declaration (`design/typecheck/typecheck.md` §3.6). Expansion-only macro
    /// parents and clauses never acquire a backend reference carrier through
    /// this path.
    pub(crate) fn def_resolved(
        &self,
        state: &CheckState,
        spelling: ValueSpelling<'_>,
        span: Span,
    ) -> Option<cranelisp_types::Resolved<C>> {
        let resolved = self.resolve_spelling(state, spelling, span).ok()?;
        crate::candidate_selection::is_value_candidate(&resolved.entry).then_some(resolved)
    }

    /// What a free value spelling denotes in `state.current_module`, decided
    /// as `infer_var` decides it (spec §8.5.2, §8.6): a dotted
    /// `Parent.member` through [`Self::dotted_member_identity`], whatever the
    /// parent's import or rename; any other spelling as every candidate the
    /// scope holds. The caller has already excluded a lexical binding. The
    /// body-check order reads the same answer, so an edge exists exactly
    /// where inference reaches a trait method (Principle 24).
    pub(crate) fn free_value_terminals(
        &self,
        state: &CheckState,
        spelling: ValueSpelling<'_>,
        span: Span,
    ) -> Result<FreeValueTerminals<C>, ResolveError> {
        if let Some(dotted) = spelling.dotted() {
            return Ok(FreeValueTerminals::Dotted(
                self.dotted_member_identity(state, &spelling.scope(), dotted, span)?
                    .map(Box::new),
            ));
        }
        if let Some(referring) = spelling.referring_module() {
            return match self.scope_resolve_candidates_from(state, referring, spelling.name(), span)
            {
                Ok(candidates) => Ok(FreeValueTerminals::Candidates(candidates)),
                Err(
                    error @ (ResolveError::PrivateInaccessible { .. }
                    | ResolveError::PrivateSubmodule { .. }
                    | ResolveError::NoParentModule { .. }
                    | ResolveError::Ambiguous { .. }),
                ) => Err(error),
                Err(_) => Ok(FreeValueTerminals::Candidates(Vec::new())),
            };
        }
        Ok(FreeValueTerminals::Candidates(
            self.scope_resolve_candidates(state, spelling.name(), span)
                .unwrap_or_default(),
        ))
    }

    /// The one resolver of a bare dotted spelling (spec §8.5.2;
    /// `design/typecheck/dotted-ctor-registration.md` §3.1): value position
    /// ([`Self::lookup`], `infer_var`), pattern position
    /// ([`Self::resolve_constructor_entry`]) and trait dispatch
    /// (`try_resolve_trait_method`) all answer a [`DottedMember`] here, and
    /// none of them reads the literal `Parent.member` key through scope.
    ///
    /// The parent's bare-scope candidates are filtered to types
    /// ([`is_type_candidate`]) and traits before they are counted (spec §8.6.5
    /// rule 2), so a same-spelled value neither contests nor hides the parent.
    /// The member is probed under the canonical `member_key(Parent, member)`
    /// in the parent's home module (staging then live), so the dotted form
    /// works cross-module and whatever candidates the bare member spelling
    /// has. The identity is `(parent home, member_key(Parent, member))`; the
    /// entry is that binding, the single source of the member's scheme.
    ///
    /// Outcomes:
    /// - `Ok(Some(..))` — **Member**: the one type or trait candidate owns the
    ///   member (accessor or constructor of the type, per
    ///   `adt::committed_member_owner`; method of the trait, per the record's
    ///   owning trait).
    /// - `Ok(None)` — **Miss**: the parent is not found, has no type or trait
    ///   candidate, or does not own the member (a degenerate product
    ///   `Point.Point` has no such key; an intrinsic type owns no members).
    /// - `Err(..)` — **Rejected**: several type or trait candidates (the error
    ///   lists them; spec §8.6.5), or a walk error other than not-found.
    ///
    /// Like `ResolutionScope::resolve_macro_head`, the core filters by role
    /// before counting and transports not-found as a Miss and every other
    /// walk error as Rejected.
    ///
    /// The parent is read at `scope` (typecheck §3.10): a template's
    /// `Alias.C` resolves `Alias` at its module, and the parent's access is
    /// judged from the module being checked.
    pub(crate) fn dotted_member_identity(
        &self,
        state: &CheckState,
        scope: &ReferenceScope,
        dotted: DottedMember<'_>,
        span: Span,
    ) -> Result<Option<(FQSymbol, Binding<C>)>, ResolveError> {
        let candidates = match self.scope_resolve_candidates_at(state, scope, dotted.parent, span) {
            Ok(candidates) => candidates,
            Err(
                ResolveError::TraitNotFound { .. }
                | ResolveError::TypeNotFound { .. }
                | ResolveError::ConstructorNotFound { .. },
            ) => return Ok(None),
            Err(rejected) => return Err(rejected),
        };
        let mut parents: Vec<_> = candidates
            .into_iter()
            .filter(|candidate| {
                is_type_candidate(&candidate.entry)
                    || matches!(candidate.entry.declaration, Decl::Trait(_))
            })
            .collect();
        let parent = match parents.len() {
            0 => return Ok(None),
            1 => parents.pop().expect("one parent"),
            _ => {
                let from_module = match scope {
                    ReferenceScope::Module(referring) => referring.clone(),
                    ReferenceScope::Enclosing => state.current_module.clone(),
                };
                return Err(ResolveError::Ambiguous {
                    name: Symbol::from(dotted.parent),
                    from_module,
                    candidates: parents
                        .into_iter()
                        .map(|candidate| candidate.canonical)
                        .collect(),
                    span,
                });
            }
        };

        let (home, key, entry, owned) = match &parent.entry.declaration {
            Decl::Trait(record) => {
                let fq_trait = cranelisp_types::FQTraitName::new(
                    parent.canonical.module.clone(),
                    record.info.name.clone(),
                );
                let key = cranelisp_types::member_key(fq_trait.name.as_ref(), dotted.member);
                let Some(entry) = self.probe_module_entry_owned(&fq_trait.module, key.as_ref())
                else {
                    return Ok(None);
                };
                let owned = entry
                    .trait_method()
                    .is_some_and(|method| method.trait_name == fq_trait);
                (fq_trait.module, key, entry, owned)
            }
            _ => {
                let Some(view) = type_def_view_of(&parent.entry) else {
                    return Ok(None);
                };
                let fqtn = view.name.clone();
                let key = cranelisp_types::member_key(&fqtn.name, dotted.member);
                let Some(entry) = self.probe_module_entry_owned(&fqtn.module, key.as_ref()) else {
                    return Ok(None);
                };
                let owned = crate::adt::committed_member_owner(&entry).as_ref() == Some(&fqtn);
                (fqtn.module, key, entry, owned)
            }
        };
        Ok(owned.then_some((
            FQSymbol {
                module: home,
                symbol: key,
            },
            entry,
        )))
    }

    /// Look up a name in the current module's symbol table, following
    /// Import/Reexport chains to their source definitions.
    ///
    /// Clone-and-drop discipline: clone the entry from the guard, drop the
    /// guard, then follow import chains (which may access other modules).
    ///
    /// In cluster mode (FIXME 0179): consults staging first via
    /// [`Self::probe_module_entry_owned`], so in-cluster writes are visible
    /// to downstream resolution.
    fn lookup_in_current_module(&self, state: &CheckState, name: &str) -> Option<Scheme> {
        // The scope resolve returns the chain-followed terminal entry;
        // `extract_scheme_from_entry_owned`'s own re-follow of a terminal `Def`
        // is idempotent, so projecting `.entry` is behaviour-identical to
        // returning the head and following downstream.
        let entry = self.scope_resolve(state, name, Span::default()).ok()?.entry;
        self.extract_scheme_from_entry_owned(&entry)
    }

    /// Probe a name in `module_path`'s symbol table, returning an owned
    /// clone of the `ModuleEntry`. Staging-aware: in cluster mode, when
    /// `module_path == staging.module`, staging entries shadow live.
    ///
    /// Clone-and-drop discipline: clones the entry while the guard is
    /// held, then drops the guard before returning. The orchestrator's
    /// staging is borrowed via `RefCell::borrow()` for the duration of
    /// the probe.
    pub(crate) fn probe_module_entry_owned(
        &self,
        module_path: &ModuleFullPath,
        name: &str,
    ) -> Option<Binding<C>> {
        self.read_module_entry(module_path, name, Binding::clone)
    }

    /// [`Self::probe_module_entry_owned`] for a reader that needs part of the
    /// entry: `read` runs while the guard is held, so it must not read a table.
    pub(crate) fn read_module_entry<T>(
        &self,
        module_path: &ModuleFullPath,
        name: &str,
        read: impl FnOnce(&Binding<C>) -> T,
    ) -> Option<T> {
        // Staging-first when applicable. The borrow ends with `read`.
        if let Some(staging) = &self.staging
            && staging.module == *module_path
        {
            let borrow = staging.cell.borrow();
            if let Some(entry) = borrow.get(name) {
                return Some(read(entry));
            }
        }
        let guard = self.modules.get(module_path)?;
        guard.get(name).map(read)
    }

    /// Whether the table this check writes for the current module holds
    /// `name`: the staging table in cluster mode, else the live table.
    pub(crate) fn written_table_declares(&self, state: &CheckState, name: &str) -> bool {
        self.written_table_declares_in(&state.current_module, name)
    }

    /// Whether the table this check writes for `module` holds `name`: the
    /// staging table when it is `module`'s, else the live one.
    pub(crate) fn written_table_declares_in(&self, module: &ModuleFullPath, name: &str) -> bool {
        match &self.staging {
            Some(staging) if staging.module == *module => staging.cell.borrow().get(name).is_some(),
            _ => self
                .modules
                .get(module)
                .is_some_and(|table| table.get(name).is_some()),
        }
    }

    /// Iterate over the union of staging + live for `module_path`,
    /// invoking `f` for each (name, entry) pair. Staging entries shadow
    /// live entries with the same key.
    ///
    /// Staging-aware (FIXME 0179): in cluster mode, when
    /// `module_path == staging.module`, the iteration covers staging
    /// first then live entries not shadowed by staging keys. The closure
    /// receives owned clones of the names/entries to avoid borrow
    /// entanglement between staging (RefCell::borrow) and live (DashMap
    /// Ref).
    /// Every spelling with a candidate in `module_path`'s table, staging
    /// first: its own declarations and its import exposures alike.
    pub(crate) fn spellings_in_module(&self, module_path: &ModuleFullPath) -> HashSet<Symbol> {
        let mut spellings: HashSet<Symbol> = HashSet::new();
        if let Some(staging) = &self.staging
            && staging.module == *module_path
        {
            let borrow = staging.cell.borrow();
            spellings.extend(borrow.all_name_candidates().map(|(name, _)| name.clone()));
        }
        if let Some(guard) = self.modules.get(module_path) {
            spellings.extend(guard.all_name_candidates().map(|(name, _)| name.clone()));
        }
        spellings
    }

    pub(crate) fn for_each_in_module<F>(&self, module_path: &ModuleFullPath, mut f: F)
    where
        F: FnMut(&Symbol, &Binding<C>),
    {
        // Snapshot staging entries first (if applicable). Drop the
        // staging borrow before acquiring the DashMap read guard to
        // avoid simultaneous-guard pitfalls.
        let mut staging_keys: HashSet<Symbol> = HashSet::new();
        if let Some(staging) = &self.staging
            && staging.module == *module_path
        {
            let borrow = staging.cell.borrow();
            for (k, v) in borrow.all_symbols() {
                staging_keys.insert(k.clone());
                f(k, v);
            }
        }
        if let Some(guard) = self.modules.get(module_path) {
            for (k, v) in guard.all_symbols() {
                if !staging_keys.contains(k) {
                    f(k, v);
                }
            }
        }
    }

    /// Extract a scheme from an already-resolved terminal binding. A family
    /// has none: its call takes the overload queue in `infer_apply`, and
    /// `infer_var` refuses it as a value.
    fn extract_scheme_from_entry_owned(&self, entry: &Binding<C>) -> Option<Scheme> {
        crate::candidate_selection::single_value_scheme(entry).cloned()
    }

    /// Resolve a bare `name` in the current-module SCOPE to its terminal
    /// `ModuleEntry`, following Import/Reexport chains. Returns an owned clone.
    ///
    /// `_scoped`, not `_in_current_module`: the resolve is a projection over
    /// [`Self::scope_resolve`], so the implicit-prelude **fallback** is intrinsic
    /// (an inner miss under an ON [`PreludeFallback`] bit resolves against the
    /// prelude's table; the prelude is an implicit `(import [prelude [*]])`, spec
    /// §8.6.4 / §8.8.1) — the lookup is NOT current-module-only. The I-1
    /// public-only filter is likewise intrinsic. Sibling of the `_scoped` family
    /// ([`Self::resolve_terminal_entry_scoped`] / [`Self::resolve_terminal_fq_scoped`]).
    ///
    /// Staging-aware (FIXME 0179): consults staging first via
    /// [`Self::probe_module_entry_owned`].
    pub(crate) fn resolve_entry_scoped(
        &self,
        state: &CheckState,
        name: &str,
    ) -> Option<Binding<C>> {
        // Terminal-entry projection over the single scope resolve. The
        // same-cluster, same-module hop from a bare ctor/field-accessor
        // candidate to its canonical `Type.member` binding is a property of the
        // types resolver (`dotted-ctor-canonical-keys.md` §3, reader 5), not
        // this crate.
        self.scope_resolve(state, name, Span::default())
            .ok()
            .map(|resolved| resolved.entry)
    }

    /// Resolve a **constructor reference** in a pattern to its terminal
    /// binding, dispatching on whether the name is dotted, bare or
    /// module-qualified. The caller keeps the result only when it is a
    /// `CallableOrigin::Ctor` callable.
    ///
    /// - **Dotted** (`Maybe.Some`): the member core shared with value position
    ///   ([`Self::dotted_member_identity`]).
    /// - **Bare** (`SCons`): rooted at `state.current_module` with the
    ///   implicit-prelude fallback (Principle 17) —
    ///   [`Self::resolve_entry_scoped`]. A spelling with several candidates
    ///   resolves to none here; the caller then selects among them.
    /// - **Qualified** (`macros/SCons`, `m/T.C`): the qualified walk value
    ///   position takes ([`Self::resolve_qualified_walk`]; spec §8.6.5,
    ///   `design/typecheck/typecheck.md` §3.5), winning only on a constructor.
    ///   Quasiquote macros lower their templates into qualified
    ///   `macros/SCons`/`macros/SNil` patterns, so this arm is load-bearing for
    ///   every macro.
    ///
    /// Returns the constructor-candidate binding (dotted and bare arms: the
    /// terminal whatever its kind) and, for a qualified miss, the walk's
    /// in-band gap. Only a caller that makes the miss the form's failure
    /// records the gap. `Err` is a dotted reference whose parent spelling is
    /// rejected (ambiguous or inaccessible), located at `span`.
    ///
    /// No product special-case: a product constructor's binding carries
    /// `type_name`/`tag` on its `CallableOrigin::Ctor` like a sum
    /// constructor's.
    pub(crate) fn resolve_constructor_entry(
        &self,
        state: &CheckState,
        name: &str,
        span: Span,
    ) -> Result<(Option<Binding<C>>, Option<ResolutionGap>), ResolveError> {
        if let Some(dotted) = DottedMember::parse(name) {
            let member =
                self.dotted_member_identity(state, &ReferenceScope::Enclosing, dotted, span)?;
            return Ok((member.map(|(_, entry)| entry), None));
        }
        if name.contains('/') {
            let is_constructor = |resolved: &cranelisp_types::Resolved<C>| {
                resolved
                    .entry
                    .callable()
                    .is_some_and(|callable| matches!(callable.origin, CallableOrigin::Ctor { .. }))
                    .then(|| resolved.entry.clone())
            };
            Ok(self
                .resolve_qualified_walk(state, &ReferenceScope::Enclosing, name, is_constructor)?
                .unwrap_or((None, None)))
        } else {
            Ok((self.resolve_entry_scoped(state, name), None))
        }
    }

    /// Resolve a bare name to its terminal `(entry, home)` against the current
    /// module, with the implicit-prelude **fallback** on an inner
    /// miss when the module's [`PreludeFallback`] bit is ON (S78 §2.7.5 —
    /// Chokepoint 1, trait-method/impl-discovery extension for FIXME 0315).
    /// The prelude is an implicit `(import [prelude [*]])`, not an "outer
    /// scope" as a language concept (spec §8.6.4 / §8.8.1).
    ///
    /// This is the `(entry, home)`-returning sibling of
    /// [`Self::resolve_entry_scoped`]. The trait-method dispatch path
    /// (`method_to_trait_with_state`) roots the method reference at
    /// `state.current_module` and chain-follows per Decision 45 Pattern B;
    /// when the trait lives in the prelude (the current module misses, bit
    /// ON), the chain-follow head must be sought in the prelude's own table
    /// first. Routing through this helper mirrors the value/type/constructor
    /// fallback the other chokepoints already perform — a bare operator (`+`,
    /// `==`, …) backed by a prelude `deftrait` resolves through the fallback,
    /// not a name-key.
    ///
    /// The recorded `home` is the module that hosts the **terminal** entry:
    /// the trait's true defining module, where its impl shells are keyed
    /// ([`Self::impl_shell`]), whichever scope supplied the head reference.
    pub(crate) fn resolve_terminal_entry_scoped(
        &self,
        state: &CheckState,
        name: &str,
    ) -> Option<(Binding<C>, ModuleFullPath)> {
        // Project the fq-carrying resolver's `Resolved` to (terminal entry, home).
        self.resolve_terminal_fq_scoped(state, name)
            .map(|resolved| {
                let home = resolved.canonical.module;
                (resolved.entry, home)
            })
    }

    /// Like [`Self::resolve_terminal_entry_scoped`] but returns the full
    /// [`Resolved`] triple so the caller can read the canonical **terminal**
    /// symbol (`resolved.canonical.symbol`) — the storage key in the home module,
    /// with any `module/symbol` qualifier and module alias already resolved away.
    ///
    /// FIXME 0488 (sig a/b): the pass-4 monomorphisation collectors record the
    /// callee's *reference* name and re-use it downstream as a symbol-table key
    /// (`get_constrained_fn`'s home-probe, the mangled-name builder). For an FQ
    /// reference (`gen/iden2`, `user/iden`) that reference name is the raw
    /// qualified string, which is never a table key — so no mono is minted.
    /// Canonicalising at collection to the terminal symbol + home makes the FQ
    /// reference mint/dispatch under the same bare-mangled name as the bare call.
    ///
    /// [`Resolved`]: cranelisp_types::Resolved
    pub(crate) fn resolve_terminal_fq_scoped(
        &self,
        state: &CheckState,
        name: &str,
    ) -> Option<cranelisp_types::Resolved<C>> {
        // The terminal binding and canonical identity from one scope resolve.
        self.scope_resolve(state, name, Span::default()).ok()
    }

    /// Resolve the bare spelling `name` through `module_path`'s scope
    /// ([`Self::scope_resolve_in`]) to its terminal entry and home module, the
    /// module of its canonical identity. `None` on any resolve error, including
    /// a spelling contested by several candidates. A reader that already holds
    /// an identity reads its key instead.
    pub(crate) fn resolve_terminal_entry_and_home(
        &self,
        module_path: &ModuleFullPath,
        name: &str,
    ) -> Option<(Binding<C>, ModuleFullPath)> {
        self.scope_resolve_in(module_path, name, Span::SYNTHETIC)
            .ok()
            .map(|resolved| {
                let home = resolved.canonical.module;
                (resolved.entry, home)
            })
    }

    /// The same scope resolve as [`Self::resolve_terminal_entry_and_home`],
    /// called by the ownership fact lookups in `ownership/fixpoint.rs`.
    ///
    /// Those lookups depend on the scope's implicit-prelude fallback: without
    /// it, a primitive reached through the prelude misses, its declared
    /// ownership fact is lost, and the analysis defaults to an
    /// anti-conservative `Fresh`.
    pub(crate) fn resolve_terminal_entry_and_home_scoped(
        &self,
        module_path: &ModuleFullPath,
        name: &str,
    ) -> Option<(Binding<C>, ModuleFullPath)> {
        self.scope_resolve_in(module_path, name, Span::SYNTHETIC)
            .ok()
            .map(|resolved| {
                let home = resolved.canonical.module;
                (resolved.entry, home)
            })
    }

    /// Resolve a qualified name `module_path/name` (spec §8.6.6).
    ///
    /// Bypasses local scope. Checks visibility — private names are inaccessible
    /// from outside the defining module's subtree (spec §8.7.3).
    ///
    /// Returns `(resolved, gap)`: `resolved` is the terminal candidate (or
    /// `None` if not found), whatever its kind; the caller projects the kind it
    /// needs. `gap` is `Some(..)` when the alias-resolved
    /// target module is absent from the session symbol tables — a cross-module
    /// resolution gap. The gap is reported in-band (not via a `&CheckState`
    /// side-slot) so the `lookup` fallback chain can still satisfy the name
    /// via another candidate; only the `&mut`-holding caller promotes a
    /// surviving gap to `CheckError::Gap` once the chain is exhausted.
    ///
    /// `scope` is where the reference is read (typecheck §3.10): a
    /// `Module(m)` reference walks `module_path` from `m`, so its gap names
    /// the module `m`'s reading reaches.
    pub(crate) fn resolve_qualified(
        &self,
        state: &CheckState,
        scope: &ReferenceScope,
        module_path: &ModuleFullPath,
        name: &str,
    ) -> Result<(Option<cranelisp_types::Resolved<C>>, Option<ResolutionGap>), ResolveError> {
        // Compose the qualified `module/symbol` form the scope resolve consumes;
        // it applies §8.6.6 longest-prefix alias substitution to the module part,
        // chain-follows the symbol within the resolved module, and runs the
        // §8.7.3 visibility filter. A qualified name names its module directly
        // and never takes the prelude retry (intrinsic to the scope resolve), so
        // routing it through `scope_resolve` is behaviour-identical to the former
        // bare `cranelisp_types::resolve` call.
        let qualified = format!("{module_path}/{name}");
        let referring = match scope {
            ReferenceScope::Enclosing => &state.current_module,
            ReferenceScope::Module(referring) => referring,
        };
        match self.scope_resolve_at(state, scope, &qualified, Span::SYNTHETIC) {
            Ok(resolved) => Ok((Some(resolved), None)),
            // Module present, symbol absent (S109 0571 B4/B5). Yield the gap
            // UNCONDITIONALLY (supersedes FIXME 0513's gap-less arm): typecheck
            // reports "the qualified reference `module/name` did not resolve"
            // and stays scheduler-free; INT decides from the module's live state
            // (Principle 3/17) — module present-but-non-terminal ⇒ park (a genuine
            // FQ cycle then converts to the honest circular-dependency error via
            // `block_for_typecheck`'s acyclicity check), terminal ⇒ the honest
            // "module X has no member Y" diagnostic. The gap carries the referenced
            // `module/name` so INT need not re-probe. A qualified spelling
            // probes only its written module (§3.6), so no
            // `<current>.<qualifier>` child gap exists to compete with it.
            //
            // The current module is never a load target: its own qualified miss
            // is a plain `undefined variable`, exactly as the bare spelling's.
            Err(ResolveError::TypeNotFound { .. })
            | Err(ResolveError::TraitNotFound { .. })
            | Err(ResolveError::ConstructorNotFound { .. }) => {
                // One substitution, bound once: the own-module test and the
                // gap's module are the module resolution probed (§7.3, defect
                // 1082), as the unknown-module arm below already reports.
                // A walk answering no module (`super` with no parent) is
                // refused by the scope resolve before this arm; the `Option`
                // keeps the arm total and adds no gap (§3.9).
                let probed = cranelisp_types::substitute_module_alias(
                    self.module_aliases,
                    referring,
                    module_path,
                );
                let gap = probed
                    .filter(|probed| *probed != state.current_module)
                    .map(|probed| {
                        ResolutionGap::SymbolTypechecked(FQSymbol {
                            module: probed,
                            symbol: Symbol::from(name),
                        })
                    });
                Ok((None, gap))
            }
            // Alias-resolved target module absent from the session tables: the
            // precise cross-module resolution gap. Reported in-band so the
            // fallback chain is not short-circuited; the `&mut`-holding caller
            // promotes a surviving gap to `CheckError::Gap`.
            Err(ResolveError::QualifiedModuleUnknown {
                module, name: sym, ..
            }) => Ok((
                None,
                Some(ResolutionGap::SymbolTypechecked(FQSymbol {
                    module,
                    symbol: sym,
                })),
            )),
            // Visibility violation: a hard error. The symbol exists but is
            // private to a module outside the accessor's subtree, or the module
            // is a private submodule the accessor may not reach (spec §8.2.3).
            Err(
                e @ (ResolveError::PrivateInaccessible { .. }
                | ResolveError::PrivateSubmodule { .. }
                | ResolveError::NoParentModule { .. }),
            ) => Err(e),
            // `ResolveError` is `#[non_exhaustive]`: a future variant is
            // treated as a non-recoverable not-found (no gap), matching the
            // conservative "the fallback chain may still satisfy it" default.
            Err(_) => Ok((None, None)),
        }
    }

    // --- Fresh variable generation ---

    /// Allocate the next fresh `TypeId`, advancing the monotonic atomic counter.
    ///
    /// Per `design/arch/facades/typecheck.md` §"Cluster check scaffolding" —
    /// one of the two facade-prescribed `TypeCheckEnv` public methods (the
    /// other being `new`). External callers use this when threading the
    /// shared `next_id` atomic into their own driver state.
    ///
    /// Uses `fetch_add` on the atomic counter — safe for `&self`. The
    /// `&mut self` receiver in the facade text is the as-designed
    /// signature; the implementation uses interior mutability for the
    /// atomic so the receiver discipline doesn't actually require
    /// exclusive borrow. Kept `&mut self` for consistency with the facade
    /// API ledger.
    pub fn next_type_id(&mut self) -> TypeId {
        self.next_id.fetch_add(1, Ordering::Relaxed)
    }

    /// Generate a fresh type variable.
    ///
    /// Uses `fetch_add` on the atomic counter — safe for `&self`.
    pub(crate) fn fresh_var(&self) -> Type {
        let id = self.next_id.fetch_add(1, Ordering::Relaxed);
        Type::Var(id)
    }

    /// Generate a fresh type variable and return both the type and ID.
    /// Used by ADT registration to allocate type parameter variables.
    ///
    /// Uses `fetch_add` on the atomic counter — safe for `&self`.
    pub(crate) fn fresh_var_id(&self) -> (Type, TypeId) {
        let id = self.next_id.fetch_add(1, Ordering::Relaxed);
        (Type::Var(id), id)
    }

    // --- Unification (delegate to unify module, borrow-splitting) ---

    /// Unify what a site requires with what an expression produced. Wraps the
    /// free function with state's subst; `span` is used for error context.
    /// The two roles are distinct types, so each call site names them and a
    /// mismatch renders `expected <E>, got <A>` (`inference.md` §2.1).
    pub(crate) fn unify(
        &self,
        state: &mut CheckState,
        expected: Expected<'_>,
        actual: Actual<'_>,
        span: Span,
    ) -> Result<(), CranelispError> {
        if state.reading.is_some() {
            // In a default's reading a mismatch that a held type takes part in,
            // anywhere but where a value is required, leaves the whole result
            // unknown (traits §2).
            if self.unify_read(state, expected.0, actual.0, span)?
                && let Some(reading) = state.reading.as_mut()
            {
                reading.leave_whole_unknown();
            }
            return Ok(());
        }
        crate::unify::unify_in(
            &mut state.subst,
            &rigidity(
                &state.body_frame,
                &state.pending_impls,
                &state.abstract_vars,
            ),
            expected.0,
            actual.0,
        )
        .map_err(|error| crate::unify::located(error, span))
    }

    /// Unify in a default's reading; returns whether a mismatch with a held
    /// type was dropped.
    fn unify_read(
        &self,
        state: &mut CheckState,
        expected: &Type,
        actual: &Type,
        span: Span,
    ) -> Result<bool, CranelispError> {
        let Some(reading) = state.reading.as_ref() else {
            return Ok(false);
        };
        let mut dropped = false;
        crate::unify::unify_reading(
            &mut state.subst,
            &rigidity(
                &state.body_frame,
                &state.pending_impls,
                &state.abstract_vars,
            ),
            &|id| reading.holds(id),
            expected,
            actual,
            &mut dropped,
        )
        .map_err(|error| crate::unify::located(error, span))?;
        Ok(dropped)
    }

    /// Unify where a value is required: an argument with its parameter, a
    /// value with its annotation (traits §2, "One reading"). Outside a
    /// default's reading this is [`Self::unify`]. In one, a mismatch with a
    /// held type is dropped, and what `required`'s own variables would have
    /// decided is unknown from then on.
    pub(crate) fn unify_required(
        &self,
        state: &mut CheckState,
        required: &Type,
        value: &Type,
        span: Span,
        why: crate::traits::Unknown,
    ) -> Result<(), CranelispError> {
        self.unify_owning(
            state,
            Expected(required),
            Actual(value),
            required,
            span,
            why,
        )
    }

    /// [`Self::unify_required`] where the side whose variables become
    /// unknown is not the expected one: a pattern, whose `match` scrutinee is
    /// the requirement every arm conforms to (`inference.md` §2.1), and whose
    /// own variables are what a dropped pair leaves unknown.
    pub(crate) fn unify_owning(
        &self,
        state: &mut CheckState,
        expected: Expected<'_>,
        actual: Actual<'_>,
        owned: &Type,
        span: Span,
        why: crate::traits::Unknown,
    ) -> Result<(), CranelispError> {
        if state.reading.is_none() {
            return self.unify(state, expected, actual, span);
        }
        if !self.unify_read(state, expected.0, actual.0, span)? {
            return Ok(());
        }
        let owned: Vec<TypeId> = cranelisp_types::free_vars(owned)
            .into_iter()
            .filter(|var| !state.reading.as_ref().is_some_and(|r| r.holds(*var)))
            .collect();
        for var in owned {
            let (unknown, id) = self.fresh_var_id();
            state.subst.rebind(var, unknown);
            state.abstract_vars.insert(id);
            if let Some(reading) = state.reading.as_mut() {
                reading.unknown.insert(id, why.clone());
            }
        }
        Ok(())
    }

    // --- Scheme operations ---

    /// Instantiate a scheme with fresh variables.
    ///
    /// If the scheme has constraints, they are tracked on the fresh variables
    /// in `self.active_constraints` for later propagation during generalize,
    /// introduced at `span`, the reference's (traits §1.5).
    pub(crate) fn instantiate(&self, state: &mut CheckState, s: &Scheme, span: Span) -> Type {
        if s.constraints.is_empty() {
            self.instantiate_scheme(s)
        } else {
            self.instantiate_constrained(state, s, span)
        }
    }

    /// The one instantiation step for a use of a definition or an
    /// implementation method (inference §3, "Uses copy a withheld
    /// variable"). Each quantified variable is renamed fresh, and each
    /// withheld variable the owner's complete scheme reaches, in its type or
    /// in a constraint's binding, is copied: both the type and the
    /// constraints installed at `span` are built through that one map. A
    /// local binding shares its body's variables and is instantiated
    /// directly.
    pub(crate) fn instantiate_use(&self, state: &mut CheckState, s: &Scheme, span: Span) -> Type {
        let (renaming, used) = self.use_substitution(state, s);
        let ty = apply(&used, &s.ty);
        let mut bounds: Vec<(TypeId, cranelisp_types::TraitBound)> = Vec::new();
        for (old, traits) in &s.constraints {
            if let Some(Type::Var(new)) = renaming.get(old) {
                for bound in traits {
                    bounds.push((*new, scheme::instantiate_bound(&used, bound)));
                }
            }
        }
        let reached = std::iter::once(&ty).chain(
            bounds
                .iter()
                .filter_map(|(_, bound)| bound.binding.as_ref()),
        );
        let copies = self.copy_undecided(state, reached, renaming, span);
        for (new, bound) in bounds {
            state
                .active_constraints
                .add(new, scheme::instantiate_bound(&copies, &bound), span);
        }
        apply(&copies, &ty)
    }

    /// The renaming of a use of `s`, and the one map that gives the scheme's
    /// types at that use (traits §7.0.11). A quantified variable becomes its
    /// fresh one and nothing else, whatever this cluster has bound under its
    /// number: an imported scheme was numbered in its own module. Any other
    /// variable is one a held scheme stores undecided, and becomes what it is
    /// now, renamed as the scheme's own: it may have become one `s` quantifies.
    pub(crate) fn use_substitution(&self, state: &CheckState, s: &Scheme) -> (Subst, Subst) {
        let renaming = self.fresh_instantiation_subst(&s.type_vars);
        let bindings = s
            .constraints
            .values()
            .flatten()
            .filter_map(|bound| bound.binding.as_ref());
        let mut used = renaming.clone();
        for var in std::iter::once(&s.ty)
            .chain(bindings)
            .flat_map(cranelisp_types::free_vars)
        {
            let image = apply(&state.subst, &Type::Var(var));
            if !renaming.contains_key(&var) && image != Type::Var(var) {
                used.insert(var, apply(&renaming, &image));
            }
        }
        (renaming, used)
    }

    /// Build a collision-free instantiation substitution mapping each
    /// quantified variable in `quantified` to a genuinely fresh variable.
    ///
    /// Each fresh var is guaranteed NOT to equal any var in `quantified`.
    /// This is the soundness contract of HM instantiation: instantiating a
    /// scheme must rename its bound variables apart from any live variable,
    /// in particular apart from the scheme's own bound variables.
    ///
    /// A collision arises across module boundaries when the per-session
    /// `next_id` counter has not been advanced past an imported scheme's
    /// quantified TypeIds (e.g. a polymorphic identity `(Fn [a] a)` with
    /// `type_vars: [1]` instantiated while `next_id` is still ≤ 1). Without
    /// this guard `fresh_var()` returns `Var(1)`, the substitution becomes the
    /// identity self-map `{1 -> Var(1)}`, and `apply` chases `1 -> Var(1) ->
    /// Var(1) -> …` forever (FIXME 0279/0295 — the compiler stack overflow).
    /// Re-rolling fresh ids on collision makes instantiation correct
    /// regardless of the counter's state.
    pub(crate) fn fresh_instantiation_subst(&self, quantified: &[TypeId]) -> Subst {
        let bound: std::collections::HashSet<TypeId> = quantified.iter().copied().collect();
        let mut inst_subst = Subst::new();
        for &var_id in quantified {
            // Allocate a fresh var that does not collide with any of the
            // scheme's own quantified vars — re-roll if the counter has not
            // been advanced past them.
            let fresh = loop {
                let (fresh_ty, fresh_id) = self.fresh_var_id();
                if !bound.contains(&fresh_id) {
                    break fresh_ty;
                }
            };
            inst_subst.insert(var_id, fresh);
        }
        inst_subst
    }

    /// Instantiate a scheme by replacing each quantified variable with a fresh variable.
    /// Uses atomic `fresh_var()` — safe for `&self`.
    pub(crate) fn instantiate_scheme(&self, scheme: &Scheme) -> Type {
        if scheme.type_vars.is_empty() {
            return scheme.ty.clone();
        }
        let inst_subst = self.fresh_instantiation_subst(&scheme.type_vars);
        apply(&inst_subst, &scheme.ty)
    }

    /// Generalize a type relative to the current environment,
    /// propagating any active constraints on the quantified variables.
    ///
    /// Constraints are resolved through the substitution: if a constraint
    /// was recorded on var X, and X is unified with var Y (the scheme var),
    /// the constraint attaches to Y. This handles the case where
    /// `instantiate_constrained` records a constraint on a fresh var that
    /// gets unified with a different var during type checking.
    pub(crate) fn generalize(&self, state: &mut CheckState, ty: &Type) -> Scheme {
        self.generalize_withholding(state, ty, &HashSet::new())
    }

    /// [`Self::generalize`], also leaving `withheld` unquantified, as a
    /// variable free in the environment is. Every generalisation also
    /// excludes the cluster's withheld set ([`CheckState::drain_withheld`])
    /// and what an open group shares ([`CheckState::group_shared`]).
    pub(crate) fn generalize_withholding(
        &self,
        state: &mut CheckState,
        ty: &Type,
        withheld: &HashSet<TypeId>,
    ) -> Scheme {
        let mut env_fv = state.env.free_vars_in_env();
        env_fv.extend(withheld.iter().copied());
        env_fv.extend(self.drain_withheld_vars(state));
        env_fv.extend(self.group_shared_vars(state));
        let mut scheme = state.subst.quantify(ty, &env_fv);
        let binding_vars = self.attach_constraints(state, &mut scheme);
        // A binding's variables are quantified with the type's, except those
        // free in the environment, so the equations between a receiver's
        // binding and the other types survive (spec §3.5.1; traits §3.3.4).
        state.subst.quantify_bindings(
            &mut scheme,
            binding_vars.into_iter().filter(|var| !env_fv.contains(var)),
        );
        scheme
    }

    /// The scheme of a checked body as it stands, settling nothing: it
    /// quantifies the variables already settled. One that is neither settled
    /// nor rigid is still the drain's to decide (traits §7.0.7).
    pub(crate) fn settled_scheme(&self, state: &CheckState, ty: &Type) -> Scheme {
        let ty = apply(&state.subst, ty);
        let mut type_vars: Vec<TypeId> = cranelisp_types::free_vars(&ty)
            .into_iter()
            .filter(|var| state.subst.is_settled(*var))
            .collect();
        type_vars.sort_unstable();
        let mut scheme = Scheme {
            type_vars,
            constraints: HashMap::new(),
            ty,
        };
        let binding_vars = self.attach_constraints(state, &mut scheme);
        scheme.type_vars.extend(
            binding_vars
                .into_iter()
                .filter(|var| state.subst.is_settled(*var)),
        );
        scheme.type_vars.sort_unstable();
        scheme
    }

    /// Give `scheme` the bounds held on the variables it quantifies. Returns
    /// the variables of their bindings that it does not quantify.
    fn attach_constraints(
        &self,
        state: &CheckState,
        scheme: &mut Scheme,
    ) -> std::collections::BTreeSet<TypeId> {
        // Build a set of scheme vars for fast lookup
        let scheme_var_set: std::collections::HashSet<TypeId> =
            scheme.type_vars.iter().copied().collect();

        // Propagate constraints from active_constraints to the scheme,
        // resolving through the substitution.
        let mut constraints: std::collections::HashMap<TypeId, Vec<_>> =
            std::collections::HashMap::new();

        for (constrained_var, traits) in state
            .active_constraints
            .all()
            .chain(state.body_constraints.all())
        {
            // Resolve the constrained var through the substitution
            let resolved = apply(&state.subst, &Type::Var(*constrained_var));
            if let Type::Var(resolved_id) = resolved
                && scheme_var_set.contains(&resolved_id)
            {
                // Multiple `constrained_var`s can `apply`-resolve onto the SAME
                // scheme var; a plain `.extend(...)` then concatenates without
                // dedup, yielding garbled runs like `[Eq, Display, Display]`
                // (FIXME 0354 Bug A). Dedup the extend so a stacked-bound binder
                // gets a clean witness layout (`[Eq, Display]`).
                let bucket = constraints.entry(resolved_id).or_default();
                for bound in traits {
                    let bound = scheme::instantiate_bound(&state.subst, bound);
                    if !bucket.contains(&bound) {
                        bucket.push(bound);
                    }
                }
            }
        }

        let binding_vars: std::collections::BTreeSet<TypeId> = constraints
            .values()
            .flatten()
            .filter_map(|bound| bound.binding.as_ref())
            .flat_map(cranelisp_types::free_vars)
            .filter(|var| !scheme_var_set.contains(var))
            .collect();

        if !constraints.is_empty() {
            scheme.constraints = constraints;
        }
        binding_vars
    }

    // --- Expression type recording ---

    /// Record the inferred type for an expression (keyed by span).
    pub(crate) fn record_expr_type(&self, state: &mut CheckState, span: Span, ty: Type) {
        state.expr_types.insert(span, ty);
    }

    /// Clear transient inference state (expr_types, method_resolutions,
    /// active_constraints) accumulated during type-checking.
    ///
    /// Called after inline trait registration (e.g., from test setup) to
    /// prevent stale entries from leaking into subsequent program checking.
    /// Does NOT clear `subst` because unification results from registration
    /// are harmless (all concrete).
    #[cfg(test)]
    pub(crate) fn clear_transient_state(state: &mut CheckState) {
        state.expr_types.clear();
        state.method_resolutions.resolved_calls.clear();
        state.body_frame.user_fn_refs.clear();
        state.active_constraints = ActiveConstraints::default();
    }

    /// Apply the current substitution to a type.
    pub(crate) fn apply_subst(&self, state: &CheckState, ty: &Type) -> Type {
        apply(&state.subst, ty)
    }

    // --- REPL query methods for output formatting ---

    /// Look up the FQTypeName for a bare type name via SymbolTables.
    /// Used for display formatting and diagnostics.
    #[allow(dead_code)] // accessor pair; exercised via TestFixture in `#[cfg(test)]`.
    pub(crate) fn fqtn_for_type(
        &self,
        type_name: &TypeName,
    ) -> Option<cranelisp_types::FQTypeName> {
        let user_path = ModuleFullPath::from("user");
        self.lookup_type_def_in_module(&user_path, type_name)
            .map(|info| info.name)
    }

    /// Module-rooted variant of trait-impl enumeration.
    pub(crate) fn get_impls_for_type_in_module(
        &self,
        module_path: &ModuleFullPath,
        type_name: &TypeName,
    ) -> Vec<TraitName> {
        let mut traits: Vec<TraitName> = Vec::new();
        // Collect candidate trait names from the current module (shape 4 —
        // bulk current-module-only introspection). Each candidate is then
        // chain-followed (shape 3) per Decision 45.
        // Staging-aware (FIXME 0179): iterate the union of staging + live
        // for `module_path`.
        let candidates: Vec<TraitName> = {
            let mut acc = Vec::new();
            self.for_each_in_module(module_path, |name, entry| match &entry.declaration {
                Decl::Trait(_) => {
                    acc.push(TraitName::from(name.as_ref()));
                }
                _ => {}
            });
            acc
        };
        // Track visited trait homes so we don't double-scan.
        let mut visited_homes: std::collections::HashSet<ModuleFullPath> =
            std::collections::HashSet::new();
        for candidate in candidates {
            let trait_home =
                match self.resolve_terminal_entry_and_home(module_path, candidate.as_ref()) {
                    Some((
                        Binding {
                            declaration: Decl::Trait(_),
                            ..
                        },
                        home,
                    )) => home,
                    _ => continue,
                };
            if !visited_homes.insert(trait_home.clone()) {
                continue;
            }
            // Staging-aware (FIXME 0179): trait_home may equal
            // staging.module when the trait + impl are both in-cluster.
            self.for_each_in_module(&trait_home, |_key, entry| {
                if let Decl::ImplShell(shell) = &entry.declaration
                    && &shell.impl_type.name == type_name
                    && !traits.contains(&shell.trait_name.name)
                {
                    traits.push(shell.trait_name.name.clone());
                }
            });
        }
        traits.sort();
        traits
    }

    /// State-rooted variant of [`Self::get_impls_for_type_in_module`], rooted
    /// at `state.current_module`. Reserved for future internal callers; the
    /// REPL formatter enumerates impls through
    /// [`cranelisp_types::get_impls_for_type_chain`] instead.
    #[allow(dead_code)]
    pub(crate) fn get_impls_for_type_with_state(
        &self,
        state: &CheckState,
        type_name: &TypeName,
    ) -> Vec<TraitName> {
        self.get_impls_for_type_in_module(&state.current_module, type_name)
    }

    /// Module-rooted lookup of a `TraitDecl` by bare `TraitName`.
    ///
    /// The state-rooted `lookup_trait_decl_with_state` caller was retired at the
    /// S108 Wave-G convergence (the `deftrait` duplicate check became a raw
    /// same-module `probe_module_entry_owned` probe); this module-rooted variant
    /// (and the `ModuleReadView::lookup_trait_decl` it delegates to) now serves
    /// the unit suite (`builtins.rs`, `test_support.rs`, `registry/tests.rs`).
    #[allow(dead_code)] // accessor pair; exercised via TestFixture in `#[cfg(test)]`.
    pub(crate) fn lookup_trait_decl_in_module(
        &self,
        module_path: &ModuleFullPath,
        trait_name: &TraitName,
    ) -> Option<cranelisp_types::TraitDeclInfo> {
        self.read_view(module_path).lookup_trait_decl(trait_name)
    }

    /// Resolve a trait reference to its `TraitDeclInfo` — a thin `TraitDecl`
    /// kind-projection over [`Self::resolve_terminal_entry_scoped`], the single
    /// scope resolve (S108 Wave-G §3.3; the fallback is intrinsic, not
    /// advertised in the name). Used by the `(impl <trait> <type> …)` form's
    /// `trait_name` so a prelude-globbed trait (reachable at `user` only via
    /// the implicit prelude glob, no `Import` edge) resolves exactly as a bare
    /// `Display` resolves in a lookup position; a genuinely-unknown name yields
    /// `None` (the impl site still raises `unknown trait`).
    #[cfg(test)]
    pub(crate) fn resolve_trait_decl(
        &self,
        state: &CheckState,
        trait_name: &TraitName,
    ) -> Option<cranelisp_types::TraitDeclInfo> {
        let (terminal, _home) = self.resolve_terminal_entry_scoped(state, trait_name.as_ref())?;
        match terminal.declaration {
            Decl::Trait(record) => Some(record.info),
            _ => None,
        }
    }

    /// Look up which trait a method name belongs to.
    ///
    /// Per Principle 17 — current-module-only short-name lookup with
    /// per-symbol chain-follow on `Import`/`Reexport` entries. Probes the
    /// (default `user`) module for `method_name`; if it resolves to a
    /// canonical `ModuleEntry::Def` carrying `trait_origin`, returns the
    /// bare trait name. No universe scan.
    pub(crate) fn method_to_trait(&self, method_name: &Symbol) -> Option<TraitName> {
        let user_path = ModuleFullPath::from("user");
        self.method_to_trait_in_module(&user_path, method_name)
    }

    /// Module-rooted variant of [`Self::method_to_trait`].
    pub(crate) fn method_to_trait_in_module(
        &self,
        module_path: &ModuleFullPath,
        method_name: &Symbol,
    ) -> Option<TraitName> {
        let entry = self.resolve_entry_in_module(module_path, method_name.as_ref())?;
        entry
            .trait_method()
            .map(|record| record.trait_name.name.clone())
    }

    /// State-rooted variant of [`Self::method_to_trait`].
    ///
    /// Roots the method-name probe at `state.current_module` and, on an inner
    /// miss, consults the implicit-prelude fallback when the module's
    /// fallback bit is ON (S78 §2.7.5 / FIXME 0315) — so a bare operator backed
    /// by a prelude `deftrait` (e.g. `(+ a b)` against a prelude `Num`) is
    /// recognised as a trait method.
    /// D2 (§7.0.1) — returns the method's owning trait AND that trait's HOME
    /// module, both read off `trait_origin`'s full `FQTypeName`. The home was
    /// discarded pre-D2 (the P24 "resolve once then throw the home away"
    /// anti-pattern): `try_resolve_trait_method` then re-resolved the BARE trait
    /// name in current scope, which fails when only the METHOD is imported. A
    /// method reference carries its FQ identity, which names the one trait that
    /// declares it and hence the trait's home (§7.11.2 ¶2); reaching the method
    /// reaches the home reaches the impl by keyed lookup, no re-resolution.
    pub(crate) fn method_to_trait_with_state(
        &self,
        state: &CheckState,
        method_name: &Symbol,
    ) -> Option<(TraitName, ModuleFullPath)> {
        let (entry, _home) = self.resolve_terminal_entry_scoped(state, method_name.as_ref())?;
        entry.trait_method().map(|record| {
            (
                record.trait_name.name.clone(),
                record.trait_name.module.clone(),
            )
        })
    }

    /// Check if a method belongs to a specific trait, via trait_origin on ModuleEntry::Def.
    #[allow(dead_code)] // accessor pair; exercised via TestFixture in `#[cfg(test)]`.
    pub(crate) fn method_belongs_to_trait(&self, method: &Symbol, trait_name: &TraitName) -> bool {
        self.method_to_trait(method).as_ref() == Some(trait_name)
    }

    /// Module-rooted variant of trait-impl-type enumeration (Decision 45 Pattern B).
    pub(crate) fn get_implementing_types_in_module(
        &self,
        module_path: &ModuleFullPath,
        trait_name: &TraitName,
    ) -> Vec<TypeName> {
        let mut types: Vec<TypeName> = Vec::new();
        // Chain-follow trait reference to its defining module.
        let trait_home =
            match self.resolve_terminal_entry_and_home(module_path, trait_name.as_ref()) {
                Some((
                    Binding {
                        declaration: Decl::Trait(_),
                        ..
                    },
                    home,
                )) => home,
                _ => return types, // trait not reachable from this module
            };
        // Enumerate impls in the trait's home only. Staging-aware (FIXME 0179).
        self.for_each_in_module(&trait_home, |_name, entry| {
            if let Decl::ImplShell(shell) = &entry.declaration
                && &shell.trait_name.name == trait_name
                && !types.contains(&shell.impl_type.name)
            {
                types.push(shell.impl_type.name.clone());
            }
        });
        types.sort();
        types
    }

    /// State-rooted variant of [`Self::get_implementing_types_in_module`],
    /// rooted at `state.current_module`. Reserved for future internal callers.
    #[allow(dead_code)]
    pub(crate) fn get_implementing_types_with_state(
        &self,
        state: &CheckState,
        trait_name: &TraitName,
    ) -> Vec<TypeName> {
        self.get_implementing_types_in_module(&state.current_module, trait_name)
    }

    // --- Module state management ---

    /// Unregister a trait.
    ///
    /// The trait declaration and methods are on the module's SymbolTable,
    /// which is removed by `remove_module`. TraitImpl entries are also on
    /// module SymbolTables, so removing the module removes them too.
    /// This method is now a no-op but kept for API compatibility.
    ///
    /// Used during module hot-reload (repl/spec.md §14.2).
    #[allow(dead_code)] // no-op kept for symmetry with remove_module; exercised via TestFixture.
    pub(crate) fn unregister_trait(&self, _trait_name: &TraitName) {
        // TraitImpl entries live on module SymbolTables — removing the module
        // (done by remove_module before this is called) removes them.
    }

    /// Remove a module's symbol table and unregister its types and traits.
    ///
    /// Removes the CompiledModule from the modules map and cleans up:
    /// - Trait declarations (from trait_registry)
    ///
    /// Type definitions and constructor-to-type mappings are stored on the
    /// module's SymbolTable, so removing the module implicitly removes them.
    ///
    /// Returns the removed symbol table, or None if the module was not found.
    /// Used during module hot-reload (repl/spec.md §14.2).
    #[allow(dead_code)] // reserved for REPL `/reload` cache invalidation path.
    pub(crate) fn remove_module(&self, module_path: &ModuleFullPath) -> Option<SymbolTable<C, L>> {
        let (_, table) = self.modules.remove(module_path)?;

        // Unregister traits defined by this module.
        let traits_to_remove: Vec<TraitName> = table
            .all_symbols()
            .filter_map(|(_, entry)| match &entry.declaration {
                Decl::Trait(record) => Some(record.info.name.clone()),
                _ => None,
            })
            .collect();
        for trait_name in &traits_to_remove {
            self.unregister_trait(trait_name);
        }

        // Type definitions and constructor mappings are on the SymbolTable,
        // so removing the module from self.modules is sufficient.

        Some(table)
    }

    /// Insert a fresh (empty) module symbol table.
    ///
    /// Used after `remove_module` to re-establish the module path before
    /// recompilation populates it with fresh definitions.
    #[allow(dead_code)] // reserved for REPL `/reload` cache invalidation path.
    pub(crate) fn insert_module(&self, table: SymbolTable<C, L>) {
        self.modules.insert(table.path.clone(), table);
    }

    // --- Cache restoration ---
    //
    // Sprint 67 hack-back (FIXME 0192 method 11 split): `restore_cached_module`
    // and `restore_cached_impls` are deleted. Callers (currently
    // `CompilerSession::introduce_module`'s cache-hit branch in
    // `src/session_v4.rs`) compose primitives directly:
    //   1. `cranelisp_typecheck::advance_next_id_past_table(next_id, &table)`
    //      to preserve the TypeId-consistency invariant.
    //   2. `cranelisp_types::install_module(modules, path, table)` to atomically
    //      install the decoded `SymbolTable`.
    // `restore_cached_impls` was a no-op (trait impls live on the cached
    // `SymbolTable` and arrive with it) — deleted with no replacement.

    // --- Type-expression resolution (for source annotations) ---

    /// Resolve a source `TypeExpr` against `module_path`'s import scope.
    ///
    /// Replaces the deleted `known_type_names*` snapshot builders + the
    /// `resolve.rs` free-function-over-map convention. Resolution matches
    /// directly on the terminal [`Binding`] candidates returned by scoped
    /// candidate resolution (`scope_resolve_candidates_in`) — no intermediate
    /// map is materialised. Bare references resolve in `module_path`; qualified
    /// `module/Name` references (`TypeRef.module = Some(m)`) resolve in `m`.
    ///
    /// Per Principle 17 — resolution is import-scoped to the calling module's
    /// own symbol table + chain-follow; no other modules are consulted for a
    /// bare name.
    pub(crate) fn resolve_type_expr_in_module(
        &self,
        texpr: &cranelisp_types::TypeExpr,
        var_map: &std::collections::HashMap<Symbol, TypeId>,
        module_path: &ModuleFullPath,
        span: Span,
    ) -> Result<Type, TypePositionFailure> {
        // Type-definition context (`deftype` field, platform sig): a `TypeVar`
        // that is not a declared parameter is an unbound reference and a miss is
        // an error (`mint_free_var: None`). The caller's `var_map` is read-only
        // here, so clone into a scratch map — no minting means the clone is
        // never mutated.
        let mut scratch = var_map.clone();
        self.resolve_type_expr_ctx(
            texpr,
            &mut scratch,
            module_path,
            None,
            None,
            &[],
            crate::resolve::ConVars::None,
            crate::resolve::BoundPolicy::Refused(
                crate::resolve::RefusedBoundPosition::TypeDefinitionField,
            ),
            span,
        )
        .map_err(TypePositionFailure)
    }

    /// Resolve an **annotation** type expression (`defn`/`fn` parameter, a value
    /// annotation `:a form`, or a type var nested in an applied annotation
    /// `:(Box a)`) to its [`Type`], **minting a fresh type variable** for each
    /// free lowercase type-var name the source author writes (spec §3.3; S109).
    ///
    /// The minted var is bound in `var_map`, so repeated names within one
    /// resolution — and across the whole definition when the caller threads ONE
    /// shared scope (the `written_var_scope`) — co-refer (`[:a x :a y]` shares
    /// `a`; a body `:a` co-refers to a param `:a`). A name already in `var_map`
    /// is REUSED (not re-minted).
    ///
    /// **A minted bare var is FLEXIBLE — it carries only a display name (spec
    /// §3.3.1 [S109 W6.3]).** Rigidity is NOT a property of the written var; it
    /// lives on the CONSTRAINT path (`check_defn_body` seeds
    /// `CheckState::rigid_vars` from asserted-constraint param vars only). A
    /// `defn`/`fn` parameter, a body/value annotation, and a nested-`fn`
    /// parameter all mint flexible ids — the body MAY pin one to a concrete type
    /// (never an error, §3.3.1 MUST (a)), and a nested `fn` that leaves a written
    /// var polymorphic is a legitimate rank-1 poly value (W6.3 ruling — no eager
    /// escape check; the genuine restrictions are enforced by the value
    /// restriction + unification + the §3.11 gate).
    pub(crate) fn resolve_annotation_type_expr_in_module(
        &self,
        texpr: &cranelisp_types::TypeExpr,
        var_map: &mut std::collections::HashMap<Symbol, TypeId>,
        module_path: &ModuleFullPath,
        span: Span,
    ) -> Result<Type, TypePositionFailure> {
        self.resolve_annotation_type_expr_with_bounds(
            texpr,
            var_map,
            module_path,
            crate::resolve::BoundPolicy::Refused(crate::resolve::RefusedBoundPosition::Unadmitted),
            span,
        )
    }

    /// An annotation read for the names it writes: a bound type variable as
    /// its bare variable, its bound discarded (monomorphisation §3.7.1).
    pub(crate) fn resolve_annotation_names_in_module(
        &self,
        texpr: &cranelisp_types::TypeExpr,
        var_map: &mut std::collections::HashMap<Symbol, TypeId>,
        module_path: &ModuleFullPath,
        span: Span,
    ) -> Result<Type, TypePositionFailure> {
        self.resolve_annotation_type_expr_with_bounds(
            texpr,
            var_map,
            module_path,
            crate::resolve::BoundPolicy::NameOnly,
            span,
        )
    }

    /// [`Self::resolve_annotation_type_expr_in_module`] with the site's
    /// policy for a bound type variable (traits §3.3.4).
    pub(crate) fn resolve_annotation_type_expr_with_bounds(
        &self,
        texpr: &cranelisp_types::TypeExpr,
        var_map: &mut std::collections::HashMap<Symbol, TypeId>,
        module_path: &ModuleFullPath,
        bounds: crate::resolve::BoundPolicy,
        span: Span,
    ) -> Result<Type, TypePositionFailure> {
        let mint = || self.fresh_var_id().1;
        self.resolve_type_expr_ctx(
            texpr,
            var_map,
            module_path,
            Some(&mint),
            None,
            &[],
            crate::resolve::ConVars::None,
            bounds,
            span,
        )
        .map_err(TypePositionFailure)
    }

    /// Resolve a **trait/impl-method signature** type expression (FIXME 0590,
    /// former `resolve_trait_type_expr` mirror). `Self` — and every trait
    /// type-parameter name in `self_params` — substitutes `self_type` (a var
    /// `Type::Var(self_id)` in the decl context; a concrete ADT in the impl
    /// context). Free lowercase names mint into `var_map` for co-reference,
    /// exactly as an annotation does. A bound written inside the signature
    /// goes to `bounds` for the caller's site meaning (traits §3.3.4).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn resolve_trait_sig_type_expr(
        &self,
        texpr: &cranelisp_types::TypeExpr,
        var_map: &mut std::collections::HashMap<Symbol, TypeId>,
        module_path: &ModuleFullPath,
        self_type: &Type,
        self_params: &[Symbol],
        bounds: &std::cell::RefCell<Vec<crate::resolve::WrittenTypeBound>>,
        span: Span,
    ) -> Result<Type, TypePositionFailure> {
        let mint = || self.fresh_var_id().1;
        self.resolve_type_expr_ctx(
            texpr,
            var_map,
            module_path,
            Some(&mint),
            Some(self_type.clone()),
            self_params,
            crate::resolve::ConVars::None,
            crate::resolve::BoundPolicy::Admitted(bounds),
            span,
        )
        .map_err(TypePositionFailure)
    }

    /// Non-publishing trait-tail recognizer for spec §7.1 classification.
    ///
    /// This runs the canonical [`crate::resolve::resolve_type_expr`] walk with
    /// transaction-local IDs. Parameter types are resolved first to establish
    /// method-local type variables; the tail then uses that same local map.
    /// No shared fresh ID, constraint, side map, or diagnostic is mutated.
    pub(crate) fn probe_trait_sig_type_expr(
        &self,
        params: &[(Symbol, cranelisp_types::TypeExpr)],
        tail: &cranelisp_types::TypeExpr,
        module_path: &ModuleFullPath,
        head: &TraitHead,
        span: Span,
    ) -> bool {
        let next_local = std::cell::Cell::new(0_u32);
        let mint = || {
            let id = next_local.get();
            next_local.set(id + 1);
            id
        };
        let mut var_map = std::collections::HashMap::new();
        // An impl-fixed binder is in scope throughout the signature.
        if let TraitHead::ImplFixed(binder) = head {
            var_map.insert(binder.clone(), mint());
        }
        let trait_type_params = crate::traits::constructor_params(head);
        let trait_type_params = trait_type_params.as_slice();
        let scratch = std::cell::RefCell::new(Vec::new());

        if trait_type_params.is_empty() {
            let self_type = Type::Var(mint());
            for (_, param) in params {
                // Parameter errors are diagnosed by final signature
                // resolution.  They must not decide whether the independent
                // trailing element resolves as a type (§7.1).
                let _ = self.resolve_type_expr_ctx(
                    param,
                    &mut var_map,
                    module_path,
                    Some(&mint),
                    Some(self_type.clone()),
                    trait_type_params,
                    crate::resolve::ConVars::None,
                    crate::resolve::BoundPolicy::Admitted(&scratch),
                    span,
                );
            }

            if let cranelisp_types::TypeExpr::TypeVar(name) = tail
                && !var_map.contains_key(name)
            {
                return false;
            }
            self.resolve_type_expr_ctx(
                tail,
                &mut var_map,
                module_path,
                Some(&mint),
                Some(self_type),
                trait_type_params,
                crate::resolve::ConVars::None,
                crate::resolve::BoundPolicy::Admitted(&scratch),
                span,
            )
            .is_ok()
        } else {
            let con_vars: std::collections::HashMap<Symbol, TypeId> = trait_type_params
                .iter()
                .map(|name| (name.clone(), mint()))
                .collect();
            for (_, param) in params {
                // As above, preserve any method-local variables discovered
                // before a parameter error, but classify the tail on its own
                // resolution result.
                let _ = self.resolve_type_expr_ctx(
                    param,
                    &mut var_map,
                    module_path,
                    Some(&mint),
                    None,
                    &[],
                    crate::resolve::ConVars::Decl(&con_vars),
                    crate::resolve::BoundPolicy::Admitted(&scratch),
                    span,
                );
            }

            if let cranelisp_types::TypeExpr::TypeVar(name) = tail
                && !var_map.contains_key(name)
                && !con_vars.contains_key(name)
            {
                return false;
            }
            self.resolve_type_expr_ctx(
                tail,
                &mut var_map,
                module_path,
                Some(&mint),
                None,
                &[],
                crate::resolve::ConVars::Decl(&con_vars),
                crate::resolve::BoundPolicy::Admitted(&scratch),
                span,
            )
            .is_ok()
        }
    }

    /// Resolve an **HKT trait-decl** signature type expression (FIXME 0590,
    /// former `resolve_type_expr_hkt` mirror). A constructor variable named in
    /// `con_var_map` produces `Type::Var(id)` bare and `Type::TyConApp(id, args)`
    /// applied; every other free lowercase name mints into `var_map`.
    pub(crate) fn resolve_hkt_sig_type_expr(
        &self,
        texpr: &cranelisp_types::TypeExpr,
        var_map: &mut std::collections::HashMap<Symbol, TypeId>,
        module_path: &ModuleFullPath,
        con_var_map: &std::collections::HashMap<Symbol, TypeId>,
        span: Span,
    ) -> Result<Type, TypePositionFailure> {
        let mint = || self.fresh_var_id().1;
        self.resolve_type_expr_ctx(
            texpr,
            var_map,
            module_path,
            Some(&mint),
            None,
            &[],
            crate::resolve::ConVars::Decl(con_var_map),
            crate::resolve::BoundPolicy::Refused(crate::resolve::RefusedBoundPosition::Unadmitted),
            span,
        )
        .map_err(TypePositionFailure)
    }

    /// Resolve an **HKT impl-method** signature type expression (FIXME 0590,
    /// former `resolve_type_expr_hkt_impl` mirror). A constructor-variable head
    /// `(f a)` (name in `con_var_names`) substitutes the impl target ADT
    /// `Type::ADT(target, args)`; every other free lowercase name mints.
    pub(crate) fn resolve_hkt_impl_type_expr(
        &self,
        texpr: &cranelisp_types::TypeExpr,
        var_map: &mut std::collections::HashMap<Symbol, TypeId>,
        module_path: &ModuleFullPath,
        con_var_names: &[Symbol],
        target: &cranelisp_types::FQTypeName,
        span: Span,
    ) -> Result<Type, TypePositionFailure> {
        let mint = || self.fresh_var_id().1;
        self.resolve_type_expr_ctx(
            texpr,
            var_map,
            module_path,
            Some(&mint),
            None,
            &[],
            crate::resolve::ConVars::Impl {
                names: con_var_names,
                target,
            },
            crate::resolve::BoundPolicy::Refused(crate::resolve::RefusedBoundPosition::Unadmitted),
            span,
        )
        .map_err(TypePositionFailure)
    }

    /// Shared resolution core: build the symbol-table `resolve_terminal` closure
    /// and the [`crate::resolve::TypeExprCtx`], then call the ONE resolver. All
    /// five entry points (deftype/platform, annotation, trait sig, HKT sig, HKT
    /// impl sig) differ only in the head-binding *data* they pass — there is no
    /// second `TypeExpr` recursion (FIXME 0590 §5 fifth-mirror invariant).
    #[allow(clippy::too_many_arguments)]
    fn resolve_type_expr_ctx(
        &self,
        texpr: &cranelisp_types::TypeExpr,
        var_map: &mut std::collections::HashMap<Symbol, TypeId>,
        module_path: &ModuleFullPath,
        mint_free_var: Option<&dyn Fn() -> TypeId>,
        self_type: Option<Type>,
        self_params: &[Symbol],
        con_vars: crate::resolve::ConVars,
        bounds: crate::resolve::BoundPolicy,
        span: Span,
    ) -> Result<Type, crate::resolve::TypeExprError> {
        // Leaf-name resolution routes through the arbitrary-root scope resolve
        // (S108 Wave-G §3.3 — this inline leaf-resolver copy collapses onto
        // `scope_resolve_in`). The prelude fallback for a bare `TypeRef`, the
        // I-1 public-only filter, the qualified-name-never-retries guard, and
        // the staging-aware first hop are ALL intrinsic to the scope resolve.
        // The structural `TypeExpr` recursion (arity validation, type-var
        // allocation) stays in `crate::resolve::resolve_type_expr`.
        let resolve_candidates = |tref: &cranelisp_types::TypeRef| {
            // A self-qualified ref (`:t/Box` from inside module `t`) names the
            // requester's OWN module by FQ name. It must resolve against the
            // in-progress cluster staging exactly as a bare `:Box` does — the
            // qualified path reads only COMMITTED tables, so during
            // cluster-atomic typecheck the in-cluster `Box` (still in staging,
            // not yet committed) is invisible to it (FIXME 0362). Collapse
            // `module == current_module` to the bare path: the composed `name`
            // becomes just the leaf, and the staging-aware first-hop view in
            // `scope_resolve_in` carries the in-progress definition. A genuinely
            // cross-module qualified ref keeps the `module/name` form and
            // resolves against the committed home (Principle 17 — only the SELF
            // case changes).
            //
            // The collapse is taken only when the walk also answers the
            // written module, so `:super/T` in a top-level module named
            // `super` is refused as the walk refuses it (typecheck §3.9). A
            // reference a macro template wrote is read at its module, with
            // each answer admitted from the module being checked (§3.10).
            let referring = match &tref.scope {
                ReferenceScope::Enclosing => module_path,
                ReferenceScope::Module(module) => module,
            };
            let is_self_qualified = tref.module.as_ref() == Some(referring)
                && cranelisp_types::substitute_module_alias(
                    self.module_aliases,
                    referring,
                    referring,
                )
                .as_ref()
                    == Some(referring);
            let name: String = match &tref.module {
                Some(m) if !is_self_qualified => format!("{m}/{}", tref.name),
                _ => tref.name.to_string(),
            };
            self.scope_resolve_candidates_in(referring, &name, span)
                .and_then(|candidates| {
                    self.admit_from_module(module_path, referring, candidates, span)
                })
                .map(|candidates| {
                    candidates
                        .into_iter()
                        .map(|candidate| (candidate.entry, candidate.canonical))
                        .collect()
                })
        };
        let qualified_home =
            |tref: &cranelisp_types::TypeRef| self.qualified_type_home(module_path, tref);
        let ctx = crate::resolve::TypeExprCtx {
            resolve_candidates: &resolve_candidates,
            module: module_path,
            qualified_home: &qualified_home,
            mint_free_var,
            self_type,
            self_params,
            con_vars,
            bounds,
        };
        crate::resolve::resolve_type_expr(texpr, var_map, &ctx, span)
    }
}

/// A parameter annotation's type and the bounds it writes, each on its
/// subject variable ([`TypeCheckEnv::resolve_param_annotation`]).
pub(crate) struct ParamAnnotation {
    pub(crate) ty: Type,
    pub(crate) bounds: Vec<(TypeId, TraitBound)>,
}

/// A failed type-position resolution (`design/typecheck/typecheck.md` §7.3.1).
///
/// It has no `From` conversion, so `?` cannot turn it into a per-form error.
/// [`Self::into_form_error`] is the conversion for a failure that becomes the
/// form's failure; a caller that tries a type and then something else simply
/// drops the value, so a discarded attempt never records a gap.
#[derive(Debug)]
pub(crate) struct TypePositionFailure(crate::resolve::TypeExprError);

impl TypePositionFailure {
    /// Make this the form's failure. A qualified reference whose module is
    /// absent from the session tables records the `Type` gap that
    /// `check_forms` lifts; every failure returns the located type error that
    /// `From<ResolveError>` produces.
    pub(crate) fn into_form_error(self, state: &mut CheckState) -> CranelispError {
        match &self.0 {
            crate::resolve::TypeExprError::Resolve(ResolveError::QualifiedModuleUnknown {
                module,
                name,
                ..
            }) => {
                state.pending_gap = Some(ResolutionGap::Type(cranelisp_types::FQTypeName::new(
                    module.clone(),
                    TypeName::from(name.as_ref()),
                )));
            }
            crate::resolve::TypeExprError::MemberAbsent(absent) => {
                state.pending_gap = Some(ResolutionGap::Type(absent.gap.clone()));
            }
            _ => {}
        }
        self.0.into_cranelisp_error()
    }

    /// The located error for a caller outside any gap loop (a platform
    /// signature or REPL search through `check_type_expr`), where an absent
    /// module is terminal.
    pub(crate) fn into_error_outside_gap_loop(self) -> CranelispError {
        self.0.into_cranelisp_error()
    }
}

/// Re-project a `ResolveError` from the general primitive into a kind-specific
/// not-found, preserving the richer failures.
///
/// The primitive uses `TypeNotFound`-shaped messaging as its neutral
/// fallback for an unreachable bare name (it does not know the caller's kind).
/// The kind-specific `resolve_*` wrappers re-label that neutral not-found with
/// the kind they expected (so a missing trait reads "unknown trait", a missing
/// constructor reads "unknown constructor", etc.). The discriminating failures
/// — `PrivateInaccessible`, `PrivateSubmodule` and `QualifiedModuleUnknown` — carry diagnostic
/// context the wrapper cannot improve on, so they pass through unchanged
/// (`QualifiedModuleUnknown` in particular is the gap signal `resolve_qualified`
/// promotes to a load-and-retry).
fn project_not_found(
    err: ResolveError,
    kind_specific: impl FnOnce() -> ResolveError,
) -> ResolveError {
    match err {
        ResolveError::PrivateInaccessible { .. }
        | ResolveError::PrivateSubmodule { .. }
        | ResolveError::QualifiedModuleUnknown { .. }
        | ResolveError::NoParentModule { .. } => err,
        // Every not-found-shaped variant (and any future `#[non_exhaustive]`
        // addition) re-labels with the caller's kind-specific not-found.
        _ => kind_specific(),
    }
}

/// The one module a two-part `module/name` reference names: the written
/// module path, to which the downstream resolver applies alias substitution
/// (spec §8.6.6; `design/typecheck/typecheck.md` §3.6). A declared child
/// `(mod q)` is reached through the alias it installs; a registered child the
/// current module never declared is not a reading of `q` (§8.11.2 item 1).
/// Returns `(module, name_part)`, or `None` when `name` is not a two-part
/// qualified form (a bare name, or a Principle-16 literal `/`-name).
pub(crate) fn qualified_candidate_module(name: &str) -> Option<(ModuleFullPath, &str)> {
    let (module_part, name_part) = name.split_once('/')?;
    if module_part.is_empty() || name_part.is_empty() {
        return None;
    }
    Some((ModuleFullPath::from(module_part), name_part))
}

/// Advance `next_id` past the maximum TypeId found in `table`'s schemes.
///
/// Sprint 67 hack-back (FIXME 0192 method 11 split): the cache-hit branch
/// of `CompilerSession::introduce_module` calls this free fn against the
/// shared `next_id` atomic before `cranelisp_types::install_module` is
/// invoked. The TypeId-consistency invariant is typecheck-internal (it
/// prevents fresh vars from colliding with cached vars during
/// `apply_subst`), so the work stays in this crate; the orchestration is
/// hoisted to `int` per the FIXME 0192 disposition.
pub fn advance_next_id_past_table<C, L>(next_id: &AtomicU32, table: &SymbolTable<C, L>)
where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    let mut max_id: Option<TypeId> = None;
    for (_name, entry) in table.all_symbols() {
        // Every arm of a family: an arm's scheme holds variables its siblings'
        // do not.
        let schemes: Vec<&Scheme> = match &entry.declaration {
            Decl::Overloaded(declaration) => declaration
                .arms
                .iter()
                .map(|arm| &arm.callable.scheme)
                .collect(),
            Decl::TraitMethod(method) => vec![&method.scheme],
            _ => entry
                .callable()
                .map(|callable| &callable.arm.scheme)
                .into_iter()
                .collect(),
        };
        for s in schemes {
            if let Some(id) = cranelisp_types::max_type_var_id(&s.ty) {
                max_id = Some(max_id.map_or(id, |m: TypeId| m.max(id)));
            }
            for &v in &s.type_vars {
                max_id = Some(max_id.map_or(v, |m| m.max(v)));
            }
            for &v in s.constraints.keys() {
                max_id = Some(max_id.map_or(v, |m| m.max(v)));
            }
        }
    }
    if let Some(id) = max_id {
        next_id.fetch_max(id + 1, Ordering::Relaxed);
    }
}

/// [`advance_next_id_past_table`] over every table a cluster can read. A
/// cluster's counter starts at zero and an imported template's stored types
/// carry its own module's ids, so numbering past the current module alone
/// lets a fresh variable share an id with an imported type: a recheck of the
/// imported body then reads one instance's binding in another.
pub(crate) fn advance_next_id_past_tables<C, L>(
    next_id: &AtomicU32,
    tables: &cranelisp_types::SymbolTables<C, L>,
) where
    C: cranelisp_types::CodeStore,
    L: cranelisp_types::LinkerStore,
{
    for table in tables.iter() {
        advance_next_id_past_table(next_id, table.value());
    }
}

// ---------------------------------------------------------------------------
// Test fixture + test module (extracted to sibling submodule files)
// ---------------------------------------------------------------------------

#[cfg(test)]
pub(crate) mod test_support;
#[cfg(test)]
pub(crate) use test_support::TestFixture;

#[cfg(test)]
mod tests;
