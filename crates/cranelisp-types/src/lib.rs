//! `cranelisp-types` — the universal data substrate for the Cranelisp compiler pipeline.
//!
//! This crate is the **single home for everything that crosses a crate
//! boundary** in the Cranelisp workspace. It depends on nothing inside the
//! workspace, and nothing outside is allowed to invert that direction
//! (Principle 3). Every other compiler crate depends on `cranelisp-types`;
//! `cranelisp-types` depends only on `serde`, `dashmap`, and `std`. The
//! cross-crate bounded context is documented at
//! `design/arch/bounded-contexts.md` §7.
//!
//! # Major surface areas
//!
//! - **Identifier newtypes** ([`Symbol`], [`ModuleName`], [`ModuleFullPath`],
//!   [`TypeName`], [`TraitName`], [`JitSymbol`], [`LinkerSymbol`]) — opaque
//!   string wrappers; the hard rule per `design/arch/AGENTS.md` §"String
//!   Newtypes" is "never pass bare `String` where any of these is expected".
//! - **Fully-qualified references** ([`FQSymbol`], [`FQTypeName`],
//!   [`FQTraitName`]) — resolved-stage cross-module references. **Binding**
//!   as the cross-crate boundary type for resolved-stage type identifiers,
//!   with two narrow exceptions (syntactic-lift sites at `check_form`;
//!   receiver-pinned helpers where `&self` is the module context).
//! - **Syntactic-stage references** ([`TraitRef`], [`TypeRef`], [`SymbolRef`])
//!   — the `Option<ModuleFullPath>` counterparts to `FQTraitName` /
//!   `FQTypeName` / `FQSymbol` capturing **as-written** qualification before
//!   typecheck lifts to the FQ form. `SymbolRef` is the syntactic-stage
//!   payload for `Pattern::Constructor.name`; resolved-stage `FQSymbol` for
//!   the constructor is recorded in `MethodResolutions.pattern_ctors`. Each
//!   carries a [`ReferenceScope`], as [`Sexp::Symbol`] and [`Expr::Var`] do:
//!   where the reference is read, so a macro template's name binds where the
//!   macro is defined (spec §9.8).
//! - **AST** ([`Sexp`], [`Expr`], [`Pattern`], [`MatchArm`], [`Defn`],
//!   [`DefnVariant`], [`FieldDef`], [`ConstructorDef`], [`TraitDecl`],
//!   [`TraitHead`], [`BoundRef`], [`TraitImpl`], [`UnresolvedTraitMethodSig`], [`TraitMethodSig`],
//!   [`TraitMethodKind`], [`TypeExpr`], [`TopLevel`],
//!   [`Program`], [`Visibility`]) — frontend's structured output;
//!   annotated in-place by typecheck; lowered by backend.
//! - **Resolved type system** ([`Type`], [`Scheme`], [`TraitBound`], [`Subst`],
//!   [`TypeId`])
//!   — output of typecheck; consumed by backend.
//! - **Type rendering** ([`render_type`], [`PrimitiveNaming`], [`VarNaming`],
//!   [`type_var_names`]) — the single parameterized `Type`-to-string walk,
//!   beside `Type`'s `Display` impl. Every renderer in the workspace
//!   delegates to `render_type`; the two config enums select the output
//!   convention (`PrimitiveNaming::{Bare, Qualified}`,
//!   `VarNaming::{Numbered, Lettered}`), so a new variant or rendering change
//!   edits one walk (Principles 7 + 15). See `design/arch/interfaces.md`
//!   §"Type rendering".
//! - **Symbol table** ([`SymbolTable`], [`SymbolTables`], [`Binding`],
//!   [`NameCandidate`], [`Decl`], [`Callable`], [`CallableArm`],
//!   [`OverloadedCallable`], [`MacroDeclaration`], [`MacroClause`],
//!   [`CallableTarget`], [`Life`], [`CallableOrigin`], [`Realization`], [`MacroParam`],
//!   [`ImportSpec`], [`ExportSpec`], [`ModuleReference`], [`ImportNames`],
//!   [`PlatformSpec`], [`ModDecl`], [`WrittenTraitImpl`], [`ImplBinding`],
//!   [`ensure_module_exists`], [`install_module`],
//!   [`EnsureOutcome`], the chain-follow primitives) — THE per-module
//!   store. Each private per-spelling entry contains an optional canonical
//!   binding and terminal candidate references. Callable lifecycle transitions
//!   are enforced by `SymbolTable` funnels. The symbols map
//!   is private; free reads use lookup and iterator projections. Structural
//!   declaration Vec fields (`imports`/`exports`/`platforms`/
//!   `submodules`) are `pub` and ARE the append contract (direct push,
//!   source/authorship order, no dedup). [`SymbolTables<C, L>`] is the
//!   session-level collection threaded across frontend, typecheck, and the
//!   integration layer.
//!   Generic over `C: CodeStore` (per-function
//!   code carrier) and `L: LinkerStore` (per-module linker carrier);
//!   both default to `()` so crates that don't handle compiled code work
//!   with `SymbolTable<(), ()>` and never see the parameters.
//!   **Callability is structural:** only [`Life::Concrete`] carries a
//!   [`CallableSlot`]; [`Life::Template`],
//!   [`Life::Declared`], [`Life::Inline`] and [`Life::HostPromised`] cannot.
//!   Allocation derives from live claims plus [`RetiredSlot`] tombstones, and
//!   [`SymbolTable::validate_lifecycle`] rechecks restored state.
//! - **Module aliases** ([`ModuleAliasEntry`], [`ModuleAliases`]) — the
//!   parallel session-level alias table introduced by spec §8.3.4
//!   (import alias) and §8.4.4 (export mount). Lives at session scope
//!   alongside [`SymbolTables`], keyed by the alias's full path; §8.6.6
//!   qualified-name resolution walks this table with scoped keyed probes.
//!   See `design/arch/bounded-contexts.md` §7 ("Module aliases live at
//!   session level").
//! - **Marker traits** ([`CodeStore`], [`LinkerStore`]) — empty public
//!   bounds with blanket impls (Decision 32), so this crate never names a
//!   code-generation type. Any `Clone + Send + Sync + 'static` type
//!   satisfies them; they are not sealed and have no method surface.
//! - **Ownership-inference contract** ([`Mode`], [`ModeSummary`],
//!   [`ResultMode`], [`ParamFlow`],
//!   [`ownership_analysis_off`]) — the memory-model carrier typecheck
//!   produces: the mode lattice plus the per-callable summary on
//!   [`Life::Concrete`] (read via [`Binding::mode_summary`]; the ⊤-on-absence
//!   accessors on `ModeSummary` are the one home for conservative reads),
//!   advisory site facts on [`MonoExpr`] alloc/capture/projection nodes, the
//!   per-entry value-use mark, and the read-once `CRANELISP_NO_OWNERSHIP`
//!   master toggle. Carrier only — no analysis logic. Typecheck writes the
//!   site facts and no backend emission reads them or a summary's mode half
//!   today; ignoring them is always sound. No comparison of two summaries
//!   is offered. See
//!   `design/arch/ownership-inference.md` §3.
//! - **GOT** ([`GotTable`], [`GOT_TABLE_SIZE`]) — per-module Global Offset
//!   Table. Pure data — boxed array of `AtomicPtr<u8>` — with no backend-
//!   specific dependencies. The single source of truth for callable
//!   addresses.
//! - **Typecheck output** ([`MethodResolutions`], [`ResolvedCall`],
//!   [`MonoDefn`], [`TypeDefInfo`], [`TraitDeclInfo`], [`FieldInfo`],
//!   [`DisplayInfo`]) — produced by typecheck (in addition to in-place AST
//!   annotations); consumed by backend.
//! - **Parse-time transients** ([`ParsedEntry`], [`DefmacroInfo`],
//!   [`MacroClause`]) — `cranelisp_frontend::build_form` output consumed
//!   by `cranelisp_typecheck::check_forms`. NEVER lands in `SymbolTable`.
//! - **Heap layout** ([`HeapHeader`]) — the
//!   `#[repr(C)]` header `(alloc_size, rc)` shared between backend codegen
//!   and the intrinsics runtime; offsets are compile-time constants. Plus the
//!   Copy/value-layout predicate ([`value_layout`],
//!   [`value_layout_with_lookup`], [`ValueLayout`],
//!   [`VALUE_LAYOUT_MAX_WORDS`]) — a release-tier fact whose one consumer is
//!   typecheck's `Copy` mode classification; no lowering reads it, and one
//!   that does must delegate to it. It takes a lookup input for staged
//!   declarations or a table adapter for published tables.
//!   [`type_ctor_names`] and the layout walk share one constructor-key
//!   projection, also consumed by the backend's heap classification. The
//!   instantiation-substituting ctor-field projection
//!   ([`ctor_field_types_at`], [`CtorFieldsAtError`]) — concrete-or-refuse,
//!   never fabricating.
//! - **Sum-type representation** ([`SumRepr`], [`SumWord`], [`sum_repr`],
//!   [`SLIST_REPR`], [`OPTION_REPR`]) — whether a sum type's values are
//!   tags, blocks or either, derived from the type's constructors in one
//!   place. [`TAG_NONE`] and [`TAG_SOME`] are `primitives/Option`'s tags.
//! - **Errors and warnings** ([`CranelispError`], [`PlatformError`],
//!   [`ErrorLocation`], [`LineCol`], [`LineColRange`], [`ResolutionGap`],
//!   [`Warning`], [`WarningKind`]) — every error carries an
//!   `ErrorLocation` per Decision 39; coordinates as data, formatted
//!   downstream by `int`'s display layer.
//! - **Pipeline / orchestration** ([`CodegenBehaviour`],
//!   [`ModuleStrategy`], [`CompileContext`]) — discrimination + carrier
//!   types threaded between int and backend. The call graph is the
//!   per-callable lifecycle `callees` field (Decision 21).
//! - **Marshal tags** ([`TAG_SNIL`], [`TAG_SCONS`], [`TAG_SEXP_INT`] …)
//!   — fixed runtime tag layout for the `Sexp` / `SList` ADTs used by the
//!   macro system. Authoritative constructor order in
//!   `register_macros_module()` in `cranelisp-typecheck::builtins`.
//! - **Scheduling** ([`SchedulingClass`]) — platform-fn classification
//!   used by the IO trampoline and the `bind!` chain compiler.
//! - **View** ([`View`]) — read-only newtype that wraps either two
//!   `&SymbolTable` references (staging + live, cluster mode) or one
//!   (committed mode) per Decision 44; typecheck reads through it.
//! - **Resolution primitive** ([`ResolutionScope`] with its intrinsic prelude
//!   fallback + [`ResolutionScope::resolve_candidates`]/[`ResolutionScope::resolve`]/
//!   [`ResolutionScope::resolve_macro_head`],
//!   [`substitute_module_alias`],
//!   [`Resolved`], [`ResolveError`]) — the one query that turns a name into a
//!   terminal candidate set, applying §8.6.6 module-path aliases and
//!   visibility. Pure
//!   over `SymbolTables` + `ModuleAliases`; generic over `<C, L>`; no
//!   inference state. The caller supplies the first-hop [`View`] (committed
//!   for int's Pass-1 macro recognition; staging ∪ live for typecheck's
//!   Pass-2/3 body resolution). See `bounded-contexts.md` §7 +
//!   `interfaces.md` §"Resolution primitive".
//! - **Span** ([`Span`]) — byte range in source text; carried on every
//!   AST node and every error.
//!
//! # Cross-cutting invariants
//!
//! - **Exhaustiveness policy** — extensible public payload records are
//!   `#[non_exhaustive]`; in particular, lifecycle records are constructed
//!   through their role-specific constructors or [`SymbolTable`] funnels.
//!   [`NameCandidate`] is a read-only DTO: consumers inspect its fields but
//!   author exposures only through the table facade.
//!   Deliberately closed vocabulary sums remain exhaustive so a new state
//!   breaks every consumer match: [`Decl`],
//!   [`TypeRecord`], [`Life`], [`TemplateBody`], [`TemplateKind`],
//!   [`CallableOrigin`], [`Realization`], [`RetireReason`], [`AdtEntrySpec`],
//!   [`QuoteHead`], [`VarRef`], [`ApplyRef`], [`ViewBuildError`],
//!   [`SumRepr`], [`SumWord`], [`TraitHead`], [`ReferenceScope`] and
//!   [`ModuleReference`]. The
//!   ownership-mode vocabulary and `#[repr(C)]`/`#[repr(u32)]` ABI types are
//!   likewise closed because exhaustive matching and stable layout are their
//!   safety contracts. String newtypes and [`View`] need no
//!   `#[non_exhaustive]`: their fields are already private.
//! - **Newtype discipline** — no bare `String` for anything that names
//!   something in the language. The only bare `String` fields allowed
//!   are error messages, documentation strings, source text, and
//!   user-visible descriptions.
//! - **Module structure** — every submodule is declared `pub(crate)`
//!   (Principles 13 + 18). The crate-root re-exports below
//!   are the sole public surface; deep paths
//!   (`cranelisp_types::module::SymbolTable`) are not reachable for
//!   consumers.
//! - **Per-entry visibility** — `Visibility` lives once, on the entry.
//!   Every [`Binding`] carries `visibility: Visibility`; there
//!   is no parallel exports-set sidecar. Cross-module slot lookups
//!   consult the per-entry field directly. Same pattern at adjacent
//!   layers: `ModuleAliasEntry`, form-level `Defn` / `TraitDecl` /
//!   `ModDecl` / `ImportSpec` / `ExportSpec`. See
//!   `design/arch/bounded-contexts.md` §7.
//! - **Cache shape is versioned** — per Decision 34, `SymbolTable.schema_version: u32`
//!   is the canonical version field; cache load checks it before
//!   accepting deserialised state.
//!
//! # Authoritative surface enumeration
//!
//! The full public surface is enumerated at
//! `crates/cranelisp-types/public-api.txt`, regenerated at each phase
//! checkpoint and compared by the public-API guard
//! (`design/arch/AGENTS.md` §"Baseline-diff discipline").
//!
//! # See also
//!
//! - `design/arch/bounded-contexts.md` §7 — cross-crate types BC statement
//! - `design/arch/principles.md` — architectural principles
//! - `design/arch/AGENTS.md` — `/arch` operational rules (String Newtypes,
//!   `#[non_exhaustive]` policy, baseline-diff discipline)
//! - `src/AGENTS.md` — cross-cutting source conventions

pub(crate) mod adt_build;
pub(crate) mod ast;
pub(crate) mod check;
pub(crate) mod concrete;
pub(crate) mod error;
pub(crate) mod got;
pub(crate) mod heap;
pub(crate) mod lifecycle;
pub(crate) mod marshal;
pub(crate) mod module;
pub(crate) mod mono_expr;
pub(crate) mod newtype;
pub(crate) mod ownership;
pub(crate) mod parsed;
pub(crate) mod pipeline;
pub(crate) mod resolve;
pub(crate) mod scheduling;
pub(crate) mod sexp;
pub(crate) mod span;
pub(crate) mod sum_repr;
pub(crate) mod types;
pub(crate) mod view;

// Tier-2 test-support helpers: the symbol-table builder and the lenient
// typed-view builder. Feature-gated so
// they are visible to OTHER crates' test suites (`cranelisp-typecheck`'s unit
// suite) without entering the production contract: the `public-api.txt`
// baseline is generated WITHOUT `--features test-support`, so `test_support`
// stays out of the frozen edge. Pure `#[cfg(test)]` would be crate-local and
// invisible downstream — hence the feature gate. See
// `design/arch/bounded-contexts.md` §7.
#[cfg(any(test, feature = "test-support"))]
pub mod test_support;

// Re-export key types at crate root for convenience.
pub use ast::{
    BoundRef, ConstructorDef, Defn, DefnVariant, Expr, FieldDef, MatchArm, Pattern, Program,
    TopLevel, TraitDecl, TraitHead, TraitImpl, TraitMethodKind, TraitMethodSig, TypeExpr,
    UnresolvedTraitMethodSig, Visibility, free_vars_expr,
};
pub use error::{
    CranelispError, ErrorLocation, LineCol, LineColRange, PlatformError, ResolutionGap, Warning,
    WarningKind,
};
pub use parsed::{DefmacroInfo, MacroClause as ParsedMacroClause, ParsedEntry};
pub use sexp::{QuoteHead, Sexp, quote_head};
pub use span::Span;
pub use types::{
    PrimitiveNaming, Scheme, Subst, TraitBound, Type, TypeId, VarNaming, apply,
    collect_var_ids_ordered, free_vars, max_type_var_id, render_type, type_var_names,
};
// The concrete-only codegen-boundary type: no `Var`/`TyConApp` variant, so a
// generic is unrepresentable at the typecheck→backend boundary
// (design/arch/concrete-boundary-type.md).
pub use check::{
    DisplayInfo, FieldInfo, MethodResolutions, MonoDefn, ResolvedCall, TraitDeclInfo, TypeDefInfo,
};
pub use concrete::{ConcreteType, NotConcrete};
pub use lifecycle::{
    Binding, Callable, CallableArm, CallableArmDraft, CallableArmId, CallableArmSettlement,
    CallableOrigin, CallableTarget, Decl, ImplShell, InstanceKeyError, InstanceLink, Life,
    LifecycleError, MacroClause, MacroClauseDraft, MacroDeclaration, MonoDemand, NameCandidate,
    OverloadArm, OverloadedCallable, Realization, RetireReason, RetiredSlot, SpecialFormRecord,
    SynthSpec, TemplateBody, TemplateKind, TraitMethodRecord, TraitRecord, TypeRecord,
    concrete_callable_key,
};
pub use module::{
    CHAIN_FOLLOW_DEPTH_LIMIT, CallablePublicationRecord, CallableSlot, CodeStore,
    CompiledOwnerRejection, CompiledPublicationRejection, EnrolOutcome, EnsureOutcome, ExportSpec,
    GotExhausted, ImplBinding, ImplMethod, ImplMethodSource, ImportEntry, ImportNames, ImportSpec,
    LinkerStore, MacroParam, ModDecl, ModuleAliasEntry, ModuleAliases, ModuleReference,
    PlatformSpec, PublicationRecord, RetainedCallables, SlotMintError, StagedImplShell,
    StagedPublicationDecision, SymbolTable, SymbolTables, WrittenTraitImpl, drop_glue_symbol_name,
    enrol_written_trait_impl, ensure_module_exists, for_each_in_module,
    get_implementing_types_chain, get_impls_for_type_chain, install_module,
    lookup_trait_decl_chain, lookup_type_def_chain, resolve_terminal_entry_and_home,
};
pub use mono_expr::{
    ApplyRef, MonoDefnVariant, MonoExpr, MonoMatchArm, VarRef, ViewBuildError,
    is_strict_type_concrete,
};
pub use scheduling::SchedulingClass;
pub use scheduling::{Acquire, ConcurrencyDescriptor, Poll, PollFn, ResourceRole};
// The one derivation of the entry set an ADT registration produces
// (Principle 24). Pure and slotless: callers settle the callable recipes
// through the table funnels (`symbol-table-lifecycle.md` §5.8).
pub use adt_build::{AdtCallableSpec, AdtCtorSpec, AdtEntrySpec, build_adt_entries};
pub use got::GotTable;
pub use heap::HeapHeader;
pub use ownership::{Mode, ModeSummary, ParamFlow, ResultMode, ownership_analysis_off};
// The Copy/value-layout predicate: consumed by typecheck's `Copy` mode
// classification and by no lowering. See `design/arch/interfaces.md`
// §"R5 value-representation flattening".
pub use heap::{
    VALUE_LAYOUT_MAX_WORDS, ValueLayout, type_ctor_names, value_layout, value_layout_with_lookup,
};
// Field types of a constructor at a concrete instantiation, or a refusal: the
// only legal derivation of instantiated constructor-field types.
pub use heap::{CtorFieldsAtError, ctor_field_types_at};
pub use marshal::{
    TAG_SCONS, TAG_SEXP_ANNOTATED, TAG_SEXP_BOOL, TAG_SEXP_BRACKET, TAG_SEXP_FLOAT, TAG_SEXP_INT,
    TAG_SEXP_LIST, TAG_SEXP_STR, TAG_SEXP_SYM, TAG_SNIL,
};
pub use pipeline::{CodegenBehaviour, CompileContext, GOT_TABLE_SIZE, ModuleStrategy};
pub use resolve::{
    EXPRESSION_WRAPPER, ResolutionScope, ResolveError, Resolved, bare_member_name,
    check_module_reachable, exposed_terminals, is_macro_clause_name, macro_clause_name, member_key,
    module_alias_key, substitute_module_alias, trait_impl_key,
};
// How a sum type's values are held: the one derivation producers and readers
// ask.
pub use sum_repr::{OPTION_REPR, SLIST_REPR, SumRepr, SumWord, TAG_NONE, TAG_SOME, sum_repr};
pub use view::View;

// String newtypes and fully-qualified name types
pub use newtype::{
    FQSymbol, FQTraitName, FQTypeName, JitSymbol, LinkerSymbol, ModuleFullPath, ModuleName,
    ReferenceScope, Symbol, SymbolRef, TraitName, TraitRef, TypeName, TypeRef,
};
