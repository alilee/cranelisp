# cranelisp-types — local conventions

Contract gotchas for consumers of the cross-crate substrate. Owned by `arch`;
other roles file shape changes to `arch`. The boundary narrative is
[interfaces](../../design/arch/interfaces.md) and
[bounded contexts](../../design/arch/bounded-contexts.md) §7; exact promises
are the rustdoc. This memory records only what rustdoc does not say, or says
in a place a contributor would not look first.

## The serde shape is the cache contract

`SymbolTable` and its `Binding`/`Decl`/`Callable`/`Life` tree serialise into
the backend's `.meta.json` sidecars.

- **Any serde-visible change — a field added, deleted or retyped, or a change
  to what an existing field means — bumps `CACHE_SCHEMA_VERSION` in
  `crates/cranelisp-backend/src/cache/mod.rs` in the same change-set.** The
  constant lives in the backend, so an edit here is incomplete without that
  cross-crate bump. Read the constant for its current value.
- The one exempt class is a `#[serde(default)]` addition whose default equals
  the fresh-build value; the rule is stated on `CACHE_SCHEMA_VERSION` and on
  `SymbolTable.schema_version`.
- `SymbolTable.lookup_dependencies` is not in that exempt class although a
  fresh table's set is empty: a defaulted pre-carrier sidecar would under-key
  cache validity, so absence is a decode error. The set is insert-only; write
  it only through `record_lookup_dependency` into staging, which both publish
  funnels union into the live table
  ([qualified lookup dependencies](../../design/arch/interfaces.md#qualified-lookup-dependencies)).
- `SymbolTable.written_origins` is not in that exempt class either: a defaulted
  pre-carrier sidecar would locate a restored definition at its declaration
  span, so absence is a decode error. Write it only through
  `record_written_origin`, into staging for a cluster; both publish funnels
  carry it into the live table, a later record replacing an earlier one
  ([each definition's written origin](../../design/arch/interfaces.md#each-definitions-written-origin-row-wo-1)).
- `#[serde(skip)]` runtime fields: `got`, `linker`, `retired_slots` and
  `Realization::Body.code`. Caches deserialise as `SymbolTable<(), ()>`; int
  rehydrates through `SymbolTable::into_concrete`, which leaves every `code`
  as `None`.
- **A retired slot lasts for its table, not for its file.** A decoded table
  holds no retirement, so a serialised form does not show one. A test of a
  refusal's atomicity compares the serialised form together with
  `retired_slots()`.
- **Two records decode through their constructors.** `TraitMethodRecord` and
  `ImplBinding` use `#[serde(try_from)]`, so a stored value that breaks the
  record's rule is a decode error. Do not replace either with a derived
  decode, and add no second constructor.
- The `#[serde(bound = "")]` on `SymbolTable` and the generic lifecycle
  carriers is load-bearing: without it the derives demand `C: Serialize` even
  for skipped fields, and the `()` instantiation stops compiling.
- **`GotTable::clone()` returns a fresh, all-null table**, matching
  `#[serde(default)]`. Sharing happens only through the `Arc` on
  `SymbolTable.got`; cloning never copies pointers.
- `MethodResolutions` derives `Serialize` but is not JSON-safe: its maps are
  `Span`-keyed. Never serialise it to JSON.

## Callability is structural — read through the accessors

A callable GOT slot exists only on `Life::Concrete` beneath a
`Decl::Callable`; templates, inline primitives and host-promised callables
have no slot field, and a `Life::Declared` prior claim is not callable
([Principle 20](../../design/arch/principles/20-model-invariants-by-representation.md)).
Use the read-throughs; never re-pattern the lifecycle set:

- `Binding::callable_got_slot()` is the one callable-address read.
- `Binding::is_callable_target()` is the resolution stop condition. It covers
  slot-less inline and host-promised callables and the unslotted
  `Decl::TraitMethod`. Probing `callable_got_slot().is_some()` at a resolution
  seam instead lets a slotless callable be shadowed.
- `SymbolTable::codegen_targets()` is the codegen projection: directly named
  callables, overload arms and macro clauses whose lifecycle is exactly
  `Life::Concrete` with `Realization::Body`. `Binding::codegen_view()` uses
  the same shape, so a codegen target cannot exist without its view.
- `Binding::type_def_info()` is the one "does this binding answer as a type"
  reader: `Decl::Type(TypeRecord::Defined)` or a product constructor
  carrying `CallableOrigin::Ctor { type_def: Some(..) }`. Matching only
  `Decl::Type` silently skips product types. `type_ctor_names` is the
  constructor-name projection over the same switch.
- `CallableOrigin::PlatformEffect.poll_shape` is inverted from the C-ABI
  `blocking` flag: `false` means blocking.

## Lifecycle writes go through funnels

- **The `SymbolTable` lifecycle funnels are the only fresh-slot authority.**
  `declare` + `settle_checked_concrete` and the born-settled installers pair a
  concrete scheme with the opaque `CallableSlot` in one act; raw allocation and
  publication are private. `settle_template` and `settle_concrete` are
  `#[cfg(test)]` module-test entries, not a surface. `CallableSlot::rebind` is the checked reuse path.
  `validate_lifecycle` re-derives every live and retired claim after
  construction, clone or deserialisation. The reasons are the
  [symbol-table lifecycle](../../design/arch/symbol-table-lifecycle.md).
- **Instance identity is authored once.** `install_instance(link, …)` derives
  the storage key from the settled scheme and the link's owner through
  `concrete_callable_key`, and returns `(key, slot)`. A key inconsistent with
  that derivation is `LifecycleError::InstanceKeyMismatch`, both at install
  and after deserialisation, where it reads as cache-stale. Ordinary
  `settle_checked_concrete`/`install_concrete` do not accept `minted_from`.
- **`callees`, `ast`, the concrete view, realization and slot enter together.**
  Checked bodies use `settle_checked_template`/`settle_checked_concrete`;
  a later callee harvest uses `replace_callees`. Ownership publishes its
  annotated view through `publish_body_ownership`, which stamps the view and
  its summary twin in one act; there is no one-sided summary setter.
  `value_use` is written only through `SymbolTable::set_value_use`.
- **`callees` completeness is consumed silently.** The redefinition reverse
  index starves without error when a body-check seam omits the harvest; the
  completeness contract is in the
  [typecheck memory](../cranelisp-typecheck/AGENTS.md).
- **Public non-exhaustive lifecycle records have explicit authoring paths.**
  Construct `Callable`, `CallableArm`, `OverloadedCallable`,
  `MacroDeclaration`, `MacroClause`, `TraitRecord`, `TraitMethodRecord`,
  `SpecialFormRecord` and `SynthSpec` through their role-specific `new`
  functions or the `SymbolTable` installers. `TraitMethodRecord::new` takes
  the receiver and answers `None` unless the scheme quantifies it and bounds
  it by the record's trait; a fixture passes a scheme that does.
  Do not add raw field-literal or lifecycle-state escape hatches. `RetiredSlot`
  stays private; `ImplShell` is authored only through
  `enrol_written_trait_impl`. `NameCandidate` is read-only to consumers; only
  the exposure funnels construct it. The external compile-pass under
  `crates/cranelisp-types/tests/` constructs every published record, because
  in-crate unit tests cannot detect E0639.
- **Trait method declarations are not executable entries.** A `deftrait`
  member is `Decl::TraitMethod(TraitMethodRecord)` at canonical
  `member_key(Trait, method)`, installed by `install_trait_method` and read by
  `Binding::trait_method`. Bare reachability is a `NameCandidate` exposure of
  that FQ through `expose_candidate`. Never leave it `Life::Declared`, store it
  only at the bare key, keep a parallel map, scan `TraitRecord`s by method
  name, fabricate an impl-method origin or invent a body.
- **Trait-implementation persistence.** `SymbolTable.written_trait_impls`,
  `WrittenTraitImpl`, `enrol_written_trait_impl` and `trait_impl_key` are the
  writer-side carrier ([trait-implementation persistence](../../design/arch/trait-impl-cache-carrier.md)).
  The field deliberately has no `#[serde(default)]`: absence is a hard serde
  error. `trait_impl_key` is the one `impl$` key mint. Fresh registration uses
  `stage_trait_impl_shell` with `RetainedCallables`, upserting the writer
  record only after every method settles; failure leaves the prior record
  untouched.
- **A staging table holds impl-shell tokens until the binary takes them.**
  `hold_staged_impl_shell` deposits a `StagedImplShell` and
  `take_staged_impl_shells` hands every held token to whoever publishes or
  discards the table. The holder clones to empty, is not serialised, and its
  `Drop` asserts in debug builds that no token is left, except while
  unwinding ([row SH-1](../../design/arch/interfaces.md#an-impl-shell-is-published-with-its-cluster-row-sh-1)).
- **A rollback whose home is held is parked with the home.**
  `StagedImplShell::defer` parks it in the home table's transaction registry
  and keeps the key reserved. Every writer of a shell key calls the private
  `apply_parked_shell_rollback` before writing the key, as
  `stage_trait_impl_shell`, `enrol_written_trait_impl`, both publication
  entry points, `install_binding` and `remove_non_callable` do. The other
  writers refuse a shell-occupied key by precondition. A new writer that
  can reach a shell key and skips the call reopens the refusal row SH-2
  closed. A parked rollback holds no `Arc` to its registry, which would leak
  the table's transactions, and owns the key's reservation: the deferred
  token's drop never releases it.
- **ADT construction is slotless until settlement.** `build_adt_entries`
  returns `AdtCallableSpec` recipes and `Binding<C>` values; callers submit
  each recipe to the table funnel.
- **A re-established trait publishes; an install does not replace.**
  `publish_staged` admits a staged trait-method record over a live one of the
  same visibility and language type, and a staged trait record over a live
  one naming the same methods. `install_trait_method` still accepts a second
  record only when it is identical, receiver included, and `install_binding`
  still refuses to displace a trait with projected methods.
- **A synthesized member keeps its scheme across publication.**
  `validate_publication_collision` refuses a staged constructor or accessor
  whose scheme is not alpha-equivalent to the live member's, because values
  built under the prior layout stay live. Do not relax it to admit a type
  redefinition: the §18.5 structural policy is integration's redefinition
  guard ([symbol-table lifecycle §5.8](../../design/arch/symbol-table-lifecycle.md#58-constructors-and-accessors)).
- **Cleanup is state-specific.** `remove_non_callable` is the ADT pre-seed
  rollback; `discard_declared` accepts only `Declared { prior: None }`. A live
  table has no generic callable remove, rename, mutable binding projection or
  caller-side slot reclamation.
- **A decoded table has no release operation.** `release_callable` left with
  its one consumer, the entry module's slot preload (row RC-1). Do not add a
  callable remove on a live table: tombstones protect published code.

## Resolution primitive traps

- **`Resolved` carries one identity.** `canonical` is the terminal `FQSymbol`
  that direct-probes its table; `entry` is that binding. Never compose a
  storage identity from the written spelling. `lookup_module` is provenance:
  the table probed after alias substitution, possibly a re-exporter rather
  than `canonical.module`. Never key storage on it.
  `ResolutionScope::resolve_candidates` returns the complete set; `resolve` is
  the unique-candidate convenience and the sole public resolution entry.
- **The prelude fallback is decided at scope construction.** `resolve` retries
  the prelude only on the not-found class; `PrivateInaccessible` and
  `QualifiedModuleUnknown` return as-is. The retry admits only a **public
  prelude head binding** — the entry in prelude's own table — and a private
  head or terminal reports the original current-module not-found. Controls:
  `prelude_fallback_remains_public_head_only` and
  `prelude_alias_head_visibility_controls_public_terminal_fallback` in
  `crates/cranelisp-types/src/resolve/tests.rs`.
- `split_qualified` requires both `/`-parts non-empty: `/`, `//`, `foo/` and
  `/bar` are literal names
  ([Principle 16](../../design/arch/principles/16-punctuation-symbols-are-not-special.md)).
  Fix a mis-resolving `/`-named operator here, never with a checker-side
  literal shortcut.
- `member_key` is the one mint for canonical dotted `Parent.member` keys:
  field accessors, constructor keys and trait-method terminals.
  `bare_member_name` is its inverse projection, the one terminal-segment
  grammar for comparing storage keys with bare display names. Never hand-roll
  either.
- The scoped module-alias walk (`substitute_module_alias`) stops at
  `CHAIN_FOLLOW_DEPTH_LIMIT` traversed aliases and returns the path
  unsubstituted: a degenerate alias cycle is a not-found miss, never a stack
  overflow
  (`alias_walk_refuses_more_than_the_shared_depth_limit` in
  `crates/cranelisp-types/src/resolve/tests.rs`).
- **`super` has one reader, `ModuleReference::read`.** The walk answers the
  parent with no alias applied, and `None` in a top-level module. A caller
  handles `None` with no path in hand: never look up, load or report a module
  named `super` from it. `resolve` reports `ResolveError::NoParentModule`,
  which is not the load-and-retry signal `QualifiedModuleUnknown` is.
- **A spec's module is a `ModuleReference`, with no path accessor.** A reader
  of `ImportSpec::module` or `ExportSpec::module` decides both arms: `Parent`
  names the module itself, and only `Path` is read through aliases.
- The generic miss from `not_found` in `crates/cranelisp-types/src/resolve.rs`
  is `TypeNotFound`-shaped whatever the entry kind; never infer entry kind
  from the error variant.

## Single-source predicates coupled to soundness

- `value_layout`/`value_layout_with_lookup` (`heap.rs`) is the Copy and
  value-layout verdict. Its one consumer is typecheck's `Copy` classifier; no
  lowering reads it, and one that does must delegate to it, because divergence
  is a use-after-free.
  Single-field-only is a soundness rule, not a size bound; changing
  `VALUE_LAYOUT_MAX_WORDS` is a cache-schema bump. Each lookup releases its
  table or staging guard before returning, and the walk drops metadata before
  recursing: two guards on one shard deadlock.
- `heap::ctor_field_types_at` is the only legal derivation of constructor
  field types at a concrete instantiation
  ([total concreteness](../../design/arch/total-concreteness.md) §2.1). The
  backend's glue and binder paths and the binary's display read it; a
  refusal is reported, never replaced by a guessed field type.
- `sum_repr` is the one derivation of how a sum type's values are held
  ([sum-type representation](../../design/arch/interfaces.md#sum-type-representation)).
  - Ask it, or `SLIST_REPR`/`OPTION_REPR` where no table is in reach. Never
    compare a word with a number: the floor and the inline limit are private
    to `sum_repr.rs`.
  - `None` is a refusal. Report it; do not choose a case.
  - Pass the table of the type's own module. Another module's table is a
    refusal, not a miss to retry elsewhere.
  - The rustdoc on the two private constants says what a change to each
    steps (`ABI_VERSION`, `CACHE_SCHEMA_VERSION`, the runtime archive).
- `ConcreteType::result_root()` is the one IO-head strip (one hop,
  `primitives/IO` only), shared by backend `result_roots` and int's release
  key.
- `is_strict_type_concrete` (`mono_expr.rs`) is the pure-type half of the
  `from_expr` gate and the ownership fixpoint's universe pin. Ask it rather
  than re-walking the gate; probing through `from_expr` with empty maps
  answers `Unresolved`, not the type question. A concrete declaration's
  synthesised constructor body is stamped by `build_adt_entries` and answers
  `true`; select synthesised bodies by `CallableOrigin`, not by this
  predicate.
- `Type::is_concrete()` is the GOT-slot eligibility gate: strictly stronger
  than "no constraints", and `TyConApp` counts as non-concrete.
- `render_type` is the single `Type`-to-string walk. `apply` carries a direct
  self-map cycle guard that debug-asserts and treats the variable as unbound
  in release.
- `SymbolTable::got_data_symbol` is the one answer to a module's GOT symbol.
  A table over an exported slab answers the symbol given to
  `GotTable::with_static_backing`; every other table answers an injective
  escape of its path, in which alphanumeric paths are fixed points and no
  image begins `platform_`. `module/got_symbol_tests.rs` holds the round-trip
  battery. Changing the scheme renames cached objects' relocations, so it is a
  schema event
  ([row GS-1](../../design/arch/interfaces.md#a-table-names-its-own-got-symbol-row-gs-1)).

## Ownership vocabulary

- **Never index `ModeSummary` vectors.** `param_mode`, `param_flow` and
  `spark_op` are the one home for ⊤-on-absence.
- **There is no ABI comparison of summaries.** A compiled slot's contract does
  not depend on its summary, so nothing compares two summaries' mode halves
  ([ownership inference §5](../../design/arch/ownership-inference.md#5-mode-summaries-module-caching-and-the-r3-redefinition-model-part-4)).
  Do not reintroduce one for a dev-tier consumer.
- **`ResultMode::Fresh` is the `Default` but the result axis's strongest
  claim**, not its conservative point. The axis's ⊤ is `MayAliasAny`, and the
  conservative whole summary is `None`. `ModeSummary::default()` is not a
  substitute for absence, and no producer may mint a summary as a fallback.
  `ownership.rs` module rustdoc §Monotone defaults is the one home; read it
  before touching a `result` arm.
- `ownership_analysis_off()` is read once per process and is a backend cache
  global key.
- **`ViewBuildError` routing is load-bearing.** `NotConcrete` is the caller's
  to retry or report; `Unresolved` — a real-span `Var`/`Apply` with no typed
  verdict — is a located typecheck error and must never take that route.
- **No production build fabricates a node type.** `MonoExpr::from_expr` is
  the one production view builder; a synthesised constructor or accessor body
  carries its declaration's types and is built by it with empty resolution
  maps. The lenient builder is compiled only under `test` or `test-support`
  and reaches other crates' tests through `test_support::lenient_from_expr`.
  Never call it from an ungated function: the suite's build enables
  `test-support` for the binary under test, so the call compiles there and
  fails only in a build without tests. The concrete-boundary census reports
  an ungated mention.
- **A resolved variable has no name.** `MonoExpr::Var` holds its `VarRef` and
  no spelling: `Local { binder, .. }` or `Global(fq)`. Do not add a name back
  for a reader's convenience; a reader that needs a global's written spelling
  returns to `arch`.

## Errors

- **`CranelispError` stays under 128 bytes**, clippy's `result_large_err`
  limit, because it is the error of every typecheck signature.
  `ErrorLocation` is its span and one pointer; its `file`, `fq`, `line_col`
  and `context` are read and set through methods. `PlatformError`'s largest
  variant sets the size: one more string-sized field there brings the lint
  back in four crates. `error/tests.rs` holds the bound.
- **`GotExhausted::definition` is a table key, not text.** Use it for a typed
  read such as `written_origin`; it may be a generated key, and neither
  rendering prints it. Both private mints take the key; a new mint caller
  passes the key it mints for.
- `CranelispError::ModuleCapacity` renders no position while its location is
  synthetic. The binary locates it.

## Reference scope

- **`ReferenceScope` is read only where a symbol is a reference.** `Sexp`
  carries one on every symbol because a macro handles a form as data; the
  syntax tree carries one only on `Expr::Var`, `SymbolRef`, `TypeRef` and
  `TraitRef`. A binder, a declaration name, a syntax head, a type variable
  and quoted data ignore it.
- `Expr::var(name, span)` and a compiler-synthesised reference are
  `Enclosing`. A reference built from a source symbol copies that symbol's
  scope.
- The scope is part of `Sexp`'s and each reference type's `PartialEq`, and
  no part of `format_flat` or `Display`. A comparison that must ignore it
  compares the spelling.

## Known asymmetries that look like bugs

- `Pattern::Constructor.name` is a `SymbolRef` holding the qualified spelling
  verbatim (`option/Some` has `module: None`); the resolved FQ lives in the
  span-keyed `MethodResolutions.pattern_ctors` sidecar.
- `PlatformSpec.name` is still a bare `String`; its rustdoc records the
  `ModuleName` narrowing target and its trigger.
- The marshal tags' constructor order is authored by typecheck's
  `builtins::register_macros_module`, which this crate cannot assert
  (dependency direction). The local marshal tests guard only the constants.
- `TAG_NONE` and `TAG_SOME` are numbered by the binary's
  `register_option_type`, which this crate cannot assert either; the binary's
  bootstrap tests compare its registration with them and with `OPTION_REPR`.

## Public-surface mechanics

- Submodules are `pub(crate)`; the crate-root re-export list in `lib.rs` is the
  sole surface. A surface change takes the root
  [inter-crate public-API gate](../../AGENTS.md#roles) before implementation;
  `public-api.txt` is regenerated once per phase, at its checkpoint, with the
  [canonical command](../../design/arch/AGENTS.md#baseline-diff-discipline-sprint-67-close)
  and without `--features test-support`, which keeps the `test_support`
  module off the frozen surface. The implementing role does not regenerate it.
- Every public lifecycle item, constructor, enum variant and public field has
  its own `///` contract; a type-level summary does not substitute for
  variant and field documentation.
- `#[non_exhaustive]` is policy on every public struct and enum except:
  - string newtypes and `View` (private fields);
  - the `#[repr(C)]`/`#[repr(u32)]` ABI types `SchedulingClass`,
    `ConcurrencyDescriptor`, `Poll` and `HeapHeader`, governed by
    `cranelisp_platform::ABI_VERSION` bumps
    ([Principle 14](../../design/arch/principles/14-ffi-layout-discipline.md))
    and pinned by const asserts and layout tests;
  - closed sums whose exhaustive consumer matches are the safety contract, so
    a new variant must break every match rather than hide behind `_`
    ([Principle 18](../../design/arch/principles/18-enforce-invariants-structurally.md)):
    the ownership vocabulary (`Mode`, `ResultMode`, `ParamFlow`, and the
    literally constructed `ModeSummary`); the lifecycle sums (`Decl`,
    `TypeRecord`, `Life`, `TemplateBody`, `TemplateKind`, `CallableOrigin`,
    `Realization`, `RetireReason`); `AdtEntrySpec`; `QuoteHead`; the typed
    resolution sums `VarRef`/`ApplyRef`, for which "unresolved" has no
    constructor; `ViewBuildError`; the sum-type representation
    `SumRepr`/`SumWord`; and the written-form sums `TraitHead`,
    `ReferenceScope` and `ModuleReference`.
  - `TraitHead` derives no `PartialEq`, on purpose: a binder's spelling is
    not part of a trait's interface, so `==` on two heads does not compile.
    Match the variant.
- Payload structs of those sums remain non-exhaustive, and cross-crate
  construction goes through the sanctioned constructors and funnels.
- A variant added to `ResultMode` re-runs the `_ =>` and `== Fresh` escape
  search (`ownership.rs` rustdoc §Exhaustiveness discipline); no production
  equality read exists.

## Tests

- Unit tests sit beside their module as `{module}/tests.rs` or an inline
  `#[cfg(test)]` module
  ([Principle 23](../../design/arch/principles/23-tests-mirror-module-composition.md)).
  Modules without local tests are pinned by consumer-crate suites.
- The external compile-pass under `crates/cranelisp-types/tests/` is the only
  place a non-exhaustive construction bug is observable.
