# Interfaces — boundary types

**Owner:** `arch`. A family-by-family guide to the values that cross a crate boundary.

- **Authority.** Source rustdoc is the exact contract; each crate's `public-api.txt` is the
  surface evidence. This guide copies no Rust definitions. It states what each family is for,
  who produces and consumes it, and the cross-boundary rules a signature cannot express.
- **Scope.** Boundary types live in `cranelisp-types` unless a section says otherwise.
  [Bounded contexts](bounded-contexts.md) owns each context's responsibilities and
  invariants; the focused contracts linked below own their subjects. The crate-root rustdoc in
  `crates/cranelisp-types/src/lib.rs` lists every exported family.
- **Data flow.** Source text → `Sexp` → extracted module declarations plus remaining forms →
  expanded `Sexp` → `ParsedEntry` → checked declarations on `SymbolTable` → executable code.
- **Audit rule** ([Principle 13](principles/13-interfaces-md-is-auditable.md), with
  Principles 11 and 12). No two structurally identical types exist at a pipeline boundary. No
  adapter function converts one boundary type into another. Each stage has one entry point
  per crate. A mode difference is a parameter, never a second type or function.
- A proposal is labelled as one where it appears. Everything else describes delivered source.

---

## Foundation Types

### Source Location

`Span` is a byte range carried on every AST node and every error. `Span::SYNTHETIC` marks
compiler-synthesised nodes; span-keyed carriers treat it as outside their transport (see
[Method Resolutions](#method-resolutions)).

### String Newtypes

- Every identifier crossing a boundary uses a newtype, never a bare `String`: `Symbol` (local
  name), `ModuleName` (one path component), `ModuleFullPath` (dotted path), `TypeName`,
  `TraitName`, `JitSymbol` (mangled JIT name) and `LinkerSymbol` (linker-level name).
- Syntactic-stage references keep as-written qualification: `SymbolRef`, `TypeRef` and
  `TraitRef`. Each carries a `ReferenceScope`, as `Expr::Var` and `Sexp::Symbol` do: the
  module at whose top level the name is read, or `Enclosing`
  ([row MH-1](#a-macro-templates-references-row-mh-1)). Resolved-stage references are fully qualified: `FQSymbol`, `FQTypeName` and
  `FQTraitName`. [Type System](#type-system) states where the lift happens.
- Plain strings remain for messages, documentation, source text and descriptions.

### Errors

`CranelispError` is the one error sum; every variant carries a `Span`. `Warning` and
`WarningKind` are the non-fatal diagnostics. A context must not export an error a consumer
can only forward.

---

## Reader Output

`Sexp` is produced by the frontend reader, consumed by the frontend AST builder and the
binary's expander, and retained for introspection.

- `Sexp::Annotated` is the one Rust carrier for read-time annotation folding. Its named slots
  prevent annotation/subject transposition, and `span()` returns the outer binding span while
  each child keeps its own. The macro-visible `macros/Sexp` ADT appends the annotated case at
  `TAG_SEXP_ANNOTATED`; earlier tags are stable.
  [Annotated S-expressions](annotated-sexp-node.md) owns folding, printing, quasiquote and
  persistence; it defines no second carrier.

### Reader-quote structural predicate

- `QuoteHead` and `quote_head` live beside `Sexp` (`crates/cranelisp-types/src/sexp.rs`). The
  test is purely syntactic — a bare-symbol head and two children — and consults no shadow set
  or resolver, which is why it belongs with the datum rather than in a consumer
  (Principles 7 and 15).
- Every consumer classifies quotes through this one predicate: the frontend quasiquote fold,
  and the binary's scope-aware expansion shields (`src/expander.rs`), qualification shields
  (`src/process_form/macro_resolution.rs`) and written-qualifier dependency walk
  (`src/process_form/dependency.rs`). No consumer keeps a local classifier. If their notions
  of "is a quote" diverged, a quoted subtree would be double-desugared, mis-qualified or
  mis-recorded as a dependency.
- The reader still lowers the quote sugars to list forms; the predicate only classifies them.

---

## Module Declarations

The frontend's `extract_module_declarations` separates module-structure forms from the
remaining forms. The extracted `ImportSpec`, `ExportSpec`, platform and submodule
declarations live on the module's `SymbolTable` in its public structural vectors. Those
vectors are the append contract: direct push, source order, no deduplication.

### Import and export entries

Spec §8.3 and §8.3.11 classify each entry of a names list independently, and §8.4 applies the
same grammar to exports with a mount alias. Exact promises: the rustdoc on `ImportEntry`,
`ImportNames` and `ExportSpec` (`crates/cranelisp-types/src/module.rs`).

- **One entry type serves imports and exports.** `ImportEntry` is `Name { source, local }`
  or `MemberGlob(parent)`, and `ImportNames::Specific` holds a vector of entries. A mixed
  list is representable; a list-level member glob is not.
- **`source`** is the name in the source module and may be dotted. **`local`** is the bare
  name the entry binds and is always present: the written name of a plain entry, the member
  of a dotted entry, or the second symbol of a rename.
- **The frontend derives `local` once; no consumer re-derives it**
  ([Principle 24](principles/24-resolve-once.md)). The installer binds `local` to `source`
  and never reads a written spelling, so binding a dotted entry under its dotted spelling
  has no representation.
- **The member of a dotted entry is read by the frontend's own dotted splitter.** The
  frontend must split a written entry to classify and validate it, so the member falls out
  of that one read. `cranelisp_types::bare_member_name` is not called there: it also strips
  a `/` qualifier, which an entry source may not carry. The installer's member-glob
  projection keeps `bare_member_name`, over canonical member keys. *Falsifier:* a dotted
  entry and the member glob of its parent binding different local names for one member.
- **`ExportSpec::alias`** is the §8.4.4 mount, mirroring `ImportSpec::alias`. Its storage,
  writer and lookup are the [alias contract](module-alias-scoped-lookup.md) §2.1 and §5.1.
- **`ImportNames` carries no `#[non_exhaustive]`.** Its consumers match it exhaustively on
  purpose, so a new list shape forces every installer, regenerator and selector to be
  revisited.
- **Persistence.** `SymbolTable::imports` and `exports` are persisted, so a change to either
  shape takes a `CACHE_SCHEMA_VERSION` bump.
- **Surfaces.** Types carries the type; the frontend's module extraction is the only
  producer; the binary's import installation, source regeneration, dependency recording,
  cache restore, indexing, lifecycle and test selection are the consumers. Typecheck does not
  read the carrier.

---

## AST

Produced by the frontend, annotated in place by typecheck. The backend does not read it; it
reads the typed view ([Concrete codegen boundary](#concrete-codegen-boundary)).

- **`TopLevel` is the sole top-level input type.** It includes a bare-expression case, so
  there is no separate REPL input type. `Defn` holds one or more `DefnVariant`s; single- and
  multi-signature functions share one shape.
- **`TypeExpr::Bounds`.** A parameter annotation is either a concrete type or a set of trait
  bounds, never both. The binder's single optional `TypeExpr` slot holds one or the other, so
  the exclusion holds by construction; a sidecar carrying both would model a state that
  cannot exist. The `TraitRef`s keep as-written qualification and typecheck accumulates them
  onto the variable's scheme constraints (spec §3.9.2, §3.9.3).
- **Trait-method tails are phase-separated.** The frontend builds `UnresolvedTraitMethodSig`
  and preserves the trailing form verbatim. Typecheck is the only classifier: it completes
  the transactional type-resolution probe before producing `TraitMethodSig`, and an
  unresolved method is never published. `TraitMethodKind` is the one closed sum. For an
  annotated default, the annotation is stored once as the result constraint and is not also
  kept as an outer annotation node.

---

## Type System

- `Type`, `Scheme`, `Subst` and `TypeId` are typecheck's resolved type vocabulary.
- `render_type`, configured by `PrimitiveNaming` and `VarNaming`, is the single `Type`-to-text
  walk. Every renderer in the workspace delegates to it ([Type rendering](#type-rendering)).
- `Type::is_concrete` is the one concreteness verdict
  ([Concrete codegen boundary](#concrete-codegen-boundary)).

### Type rendering

`render_type(ty, PrimitiveNaming, VarNaming)` (`crates/cranelisp-types/src/types.rs`) is the
one structural walk; the two enums are output conventions, not separate renderers. `Display`
for `Type` is `Bare` + `Numbered`; typecheck diagnostics are `Qualified` + `Numbered`; the
binary's REPL and value display is `Qualified` + `Lettered` over a `type_var_names` map, with
the `:Trait var` constraint decoration layered in `src/display.rs` and deliberately outside
this crate. The cells below are the byte-for-byte contract that
`crates/cranelisp-types/src/types/tests.rs` pins; a rendering change edits this table and
those tests together.

| Variant | `PrimitiveNaming::Bare` | `PrimitiveNaming::Qualified` |
|---|---|---|
| `Int`, `Bool`, `String`, `Float` | `Int`, … | `primitives/Int`, … |

| Variant | `VarNaming::Numbered` | `VarNaming::Lettered(m)` |
|---|---|---|
| `Var(id)` | `t{id}` | `m[id]`, or `t{id}` when absent |
| `TyConApp(id, [])` | `(TyCon t{id})` | `{head}` — bare, no parens |
| `TyConApp(id, args)` | `(TyCon t{id} {a…})` | `({head} {a…})` |

| Variant | Both conventions (arguments recurse with the same configuration) |
|---|---|
| `Fn(params, ret)` | `(Fn [{p…}] {ret})`; empty params render `(Fn [] {ret})` |
| `ADT(fqtn, [])` | `{fqtn}` (`module/Name`) |
| `ADT(fqtn, args)` | `({fqtn} {a…})` |

`{head}` is `m[id]` with the same `t{id}` fallback. `TyConApp` is the one variant whose shape
follows `VarNaming` rather than `PrimitiveNaming`: `Numbered` always emits the `TyCon` prefix
and parentheses, `Lettered` never does. A shared arm that only substituted the head name would
regress one path or the other, which is why the walk branches on the discriminant.

**Resolved-stage type identity is module-qualified (Decision 47).**

- Every API past the frontend's resolution stage names a type or trait as `FQTypeName` or
  `FQTraitName` (`crates/cranelisp-types/src/newtype.rs`). Bare `TypeName` and `TraitName`
  are syntactic-stage values.
- The lift happens once, in typecheck's resolver. Unification compares the whole
  `FQTypeName`, so a `Point` defined in two modules yields two distinct types.
- There are exactly two exceptions, neither extendable without `arch` review: recognising or
  emitting the built-in non-ADT primitive types by bare name, which is unique workspace-wide;
  and receiver-pinned lookups, where the table already supplies the module.
- Why: a boundary value carries its full identity, so no consumer needs caller-side module
  context to disambiguate ([Principle 02](principles/02-narrow-interfaces.md)), and a type
  has exactly one qualified name workspace-wide
  ([Principle 07](principles/07-single-source-of-truth.md)). The cross-module guard is
  `tests/spec_fqtypename_boundary.rs`.
- Consequences. The primitive types keep dedicated `Type` variants: they need no tag,
  constructor or heap layout, and `primitives/Int` is a rendering convention, not a
  type-system fact. No derived name-to-module map exists; an ADT type carries its module, so
  display and codegen never reverse-look it up. Constructor names stay `Symbol` because their
  table is already module-pinned.

---

## Pipeline Configuration

- `CodegenBehaviour`, `ModuleStrategy` and `CompileContext`
  (`crates/cranelisp-types/src/pipeline.rs`) parameterise one pipeline. `ModuleStrategy` is a
  call parameter, not a context field, because one context serves both strategies.
- The REPL / `--run` / `--link` session axis is the binary-internal `RunMode`. It gates
  REPL-only introspection and the platform layout-hash policy, and is orthogonal to
  `CodegenBehaviour`. They must not be conflated
  ([introspection ownership](d1-introspection-repl-only.md)).
- `GOT_TABLE_SIZE` is single-sourced here for every crate that needs it.

---

## Typecheck Outputs

Typecheck deposits codegen inputs on symbol-table declarations. Its returned `CheckResult`
is a typecheck-owned transient carrying diagnostics and REPL display (`DisplayInfo`). It is
not a backend input and no function converts it into one. The backend's input is
`SymbolTable::codegen_targets()`.

### Method Resolutions

- `MethodResolutions` holds span-keyed sidecars for one check run. `var_refs` and
  `apply_refs` are total over that run's references: locals record `VarRef::Local` and
  dispatch-less applications record `ApplyRef::ViaCallee`. "No entry means local" is retired.
- `VarRef::Local` carries the binder identity — the bound name plus the span of the binding
  form that introduced it, because the AST has no per-binder span for parameters. It is a
  resolution verdict, not a storage locator: the backend's scope stack owns the slot, and a
  binder absent from it is a producer breach that fails hard naming the binder.
  `ApplyRef::ViaCallee` is a positive verdict that no dispatch was selected at the
  application: the identity rides the callee expression.
- **A view variable has no name** (row MH-1b). `MonoExpr::Var` holds its `VarRef` and no
  spelling, so a reader of a monomorphic body cannot ask whether a spelling is a binder in
  scope.
- `MonoExpr::from_expr` transports them onto the typed view as non-optional fields. A
  real-span reference with no verdict is `ViewBuildError::Unresolved`, read before the node
  type so it cannot degrade into the type error. `VarRef` and `ApplyRef` are closed sums with
  no unresolved case and no `#[non_exhaustive]`: a new variant must break every consumer
  match.
- `Span::SYNTHETIC` is one shared key, so the sidecars cannot address synthetic nodes
  individually. In both builders a synthetic-span node with no entry takes the all-local
  verdict (`VarRef::Local` at the synthetic span, `ApplyRef::ViaCallee`); an entry recorded
  under that key still wins. A compiler-synthesised constructor or accessor body carries
  its declaration's types and is built by `MonoExpr::from_expr` with empty maps (row
  R18-1); `MonoExpr::synthetic_local_from_expr` has left the surface. The standing
  invariant this rests on, and its falsifier, are in
  [backend keyed consumption §4](backend-keyed-consumer.md#4-view-production--typecheck-is-the-sole-producer-w0b).
- The `FQSymbol` inside `Global` and `Dispatch` is the storage identity: the module plus the
  exact table key at which resolution terminated. It is neither the written name nor a
  display name.
- `resolved_calls` (`ResolvedCall`) is supplementary dispatch metadata — built-in intercepts,
  auto-curry counts and trait resolution for the as-value wrapper. It is never the
  keyed-lookup carrier. `ResolvedCall::TraitMethod.impl_module` names the impl writer's
  module, where the selected method body is stored.
- `pattern_ctors` carries each constructor pattern's storage identity to the view's
  `resolved_ctor`.
- Contracts: [backend keyed consumption](backend-keyed-consumer.md),
  [constructor keys](dotted-ctor-canonical-keys.md) and
  [Principle 24](principles/24-resolve-once.md). Exact promises: the rustdoc in
  `crates/cranelisp-types/src/mono_expr.rs` and `crates/cranelisp-types/src/check.rs`.

**`var_refs` stays a public field** (sized 2026-12-19 for `qa`,
[S130 evidence delta §13.203](../../tests/plan/s130-evidence-delta.md); by reading,
nothing run). The claim it bears on is typecheck's: no route records a
`VarRef::Global` without its dependency edge
([typecheck design §12](../typecheck/typecheck.md)).

- *Privacy in `cranelisp-types` does not make that claim structural.* Typecheck is
  another crate, so it would write through a public method, which any caller may use
  as it uses the field now. The edge is recorded in typecheck's own check state, which
  `cranelisp-types` cannot see.
- *What it would cost:* types −1 (the field) and +3 (a reader giving
  `&HashMap<Span, VarRef>`, a writer, a merge). No production code outside typecheck
  touches the field. Tests that build the value do: about 33 lines in the backend,
  28 of them in `test_support.rs`, and one in `src/worker/tests.rs`. A read-only view
  serves every reader, which all hand the map to `MonoExpr::from_expr`.
- *Where the structural form is.* Inside typecheck, with no public line: the check
  state holds its accumulating resolutions behind a private type of its own module,
  whose only way to add a `Global` also records the edge, and which gives up a
  `MethodResolutions` when the check ends. Typecheck has three production writers
  today (`checker.rs`, `infer.rs`, and the merge in `program/register.rs`). It is
  `design`(typecheck)'s to size. Not approved or scheduled here.

### Ownership-inference carriers

- `Mode`, `ModeSummary`, `ResultMode` and `ParamFlow` are the typecheck→backend memory-model
  carrier. A summary rides `Life::Concrete` or `Life::Inline` and is read through
  `Binding::mode_summary`; absence reads as the conservative top.
- A summary on a `Realization::ExternShim` callable is analysis input only: the primary entry
  follows the uniform consuming convention and no call site adapts to the declared facts
  ([safety invariants](safety-invariants.md) row R22).
- No dev-tier emission reads a summary: every call position consumes its arguments whatever
  the callee's summary ([safety invariants](safety-invariants.md) rows R1 and R22). The facts
  stay produced, published and persisted for the release tier
  ([Principle 27](principles/27-dev-tier-optimises-only-against-blow-up.md)).
- `ResultMode` is a closed sum without `#[non_exhaustive]`, so a new variant forces each
  consumer match to be revisited. An equality read against `Fresh` would escape that
  forcing; none exists in production. Re-run the wildcard and equality census when adding a
  variant.
- **The surface offers no ABI comparison of summaries.** A compiled slot's contract does not
  depend on its summary, so a same-type live redefinition publishes whatever its inferred
  modes
  ([ownership inference §5](ownership-inference.md#5-mode-summaries-module-caching-and-the-r3-redefinition-model-part-4)).
- Every variant is serde-visible on persisted summaries, so a change takes a
  `CACHE_SCHEMA_VERSION` bump.
- Ruling and semantics: [ownership inference](ownership-inference.md).

### Written-impl cache carrier

`WrittenTraitImpl`, `enrol_written_trait_impl` and `trait_impl_key` persist the writer-side
record of a trait implementation. A sidecar without the carrier fails to parse and is
rebuilt. Contract: [trait-implementation persistence](trait-impl-cache-carrier.md).

---

## Parse-to-Check Handoff

### `ParsedEntry`

- `ParsedEntry` bridges the frontend's `build_form` to typecheck's `check_forms`. It carries
  only what the parser knows and never lands in a `SymbolTable`, which preserves the table
  invariant "if it is in the table, it is checked". It is not serialised.
- `build_form` returns a vector because one source form can yield several entries, such as a
  macro's clauses or a type plus its constructors. `DefmacroInfo` lives in `cranelisp-types`
  so the binary can name it after `build_form`.

### `check_forms`

- `check_forms` consumes a whole cluster and runs registration then checking internally
  (spec §5.13.1), so forward references and mutual recursion resolve without working state
  crossing the facade. An earlier two-function split exposed that state and was withdrawn
  (Decision 44).
- It is pure with respect to live state. It writes only the orchestrator's staging table,
  through the same accessor used for committed tables, so typecheck cannot tell staging from
  live. The binary commits staging atomically on whole-cluster success; on a gap or type
  error the live table is byte-identical to its prior state.
- Staging is a per-cluster frame, not a second write surface on the canonical store: nothing
  publishes it ([Principle 07](principles/07-single-source-of-truth.md)).
- The caller-supplied `SymbolTableAccess` has two modes, and its two accessors are the only
  place they differ. `Live` reads and writes the committed per-module table. `Cluster` sends
  current-module writes to the binary's staging table and reads through the types-owned
  `View`, which consults staging before live. Staging starts empty, reads union staging over
  live, and publication drains staging into live; no table is cloned per cluster. Two rules
  this pins, each with a regression in `tests/regression.rs`: a cluster-mode read of live
  alone loses an intra-cluster forward reference to a sibling staged in the same cluster
  (FIXME 0179), and cross-form working state lives in the `check_forms` frame and nowhere
  else (FIXME 0177). Cloning live into staging and replacing it on publish was not adopted:
  it costs a clone per cluster for an initial-equal-to-live staging no workload needs, and
  adopting it would be an orchestration change for `arch` and the user, not an accessor
  change.
- Rejected shapes, each returning only with a new ruling: two public pass functions (working
  state could not cross two free-function calls without a public accumulator); one function
  with a pass-discriminator parameter (every consumer would dispatch on the pass —
  [Principle 02](principles/02-narrow-interfaces.md)); staging as a mode of `SymbolTable` (a
  second write surface and a mode-qualified live invariant); a read-view trait implemented
  by `&SymbolTable` (one caller pattern does not earn a trait, so `View` is a concrete
  types-owned value); a cluster-wide macro transaction
  ([macro availability](macro-availability-model.md) §7).
- A cluster is the fully expanded non-macro entry set: one REPL form, the contents of an
  explicit `begin`, or a file's non-structural forms, all on one path
  ([Principle 11](principles/11-single-pipeline-mode-parameters.md)). A source-ordered `defmacro` publishes
  its parent, clauses and generated realizations as a module-local checkpoint once its
  expansion-time closure has typechecked and compiled; a later failure does not roll it
  back. A macro replacement with fewer clauses supplies explicit absent-key ABI-change
  decisions in that publication; omission alone never deletes.
- `instantiate_demands` is the sibling entry point that replays `MonoDemand`s when a REPL
  turn redefines a generic base or overload family. A module reload replays no demands.
- Contracts: [BC 2](bounded-contexts.md#2-typecheck-cratescranelisp-typecheck) (the cluster
  definition and invariants 2, 3a, 7, 10 and 11),
  [BC 6](bounded-contexts.md#6-binary-int-src-cratescranelisp-exe-bundle) and
  [macro availability](macro-availability-model.md). Exact signatures are the rustdoc on
  `check_forms` and `SymbolTableAccess` in `crates/cranelisp-typecheck/src/`.

### Resolution gaps

`ResolutionGap` is the recoverable "this dependency is not ready" value inside
`CheckError::Gap`. It carries no span and is never persisted.

- **Producer.** Typecheck alone: value position's qualified walk
  (`resolve_qualified`, `SymbolTypechecked`), type position (`Type`) and
  `instantiate_demands` (`SymbolTypechecked` on a demand owner's absent home).
- **Meaning, both variants alike** (row RG-1). A gap names a qualified reference into
  another module that is either not loaded or present without the member. Typecheck does
  not tell the two apart; the binary's verdict from live state does (`gap_verdict`): a
  module loaded before the attempt gives spec §8.5.4 edge 4's "module *X* has no member
  *Y*", any other is loaded or parked on and the cluster retried.
- **Consumer.** The binary alone. It reads the gap's module to choose what to load or park
  on, and the module and member to word and place the diagnostic (`gap_target_module`,
  `gap_member`, the gap arm of cluster finalization, the macro checkpoint, and
  `GapReference`). The worker's validation paths print a surviving gap in an error.
- **Macro recognition raises no gap.** Frontend raises none. The binary's macro-head
  recognition substitutes the alias itself and drives the module without a gap value; a head
  whose module is present and lacks the member is not a macro and reaches typecheck as a
  value reference. The sum has no macro variant.
- **The module a gap names** (approved by `arch` 2026-11-19; in source since S127, defect
  1082). Every gap names the
  module resolution probed: the written qualifier after one alias substitution from the
  referring module. A gap's module is then an identity like every other resolved-stage
  `FQSymbol` ([Principle 24](principles/24-resolve-once.md)), and the binary substitutes
  nothing. The specification already requires the behaviour (§8.6.6, §8.5.4 edge 4).
  ACT-1082's four failing cells carry it.
  - Typecheck applies `substitute_module_alias` to the written qualifier in the
    member-absent arm, with the alias table and referring module its scope resolve used.
    Typecheck already calls that function, so no consumer edge is added.
  - Substitution is applied to a written qualifier only, and once. It is not idempotent:
    with aliases `a → b.c` and `b → q`, substituting `a` twice yields `q.c`. This is why the
    consumer cannot repair the gap, which does not say which form it carries.
  - The resolver's `*NotFound` errors are not the source. Their `from_module` has no one
    meaning: typecheck's own projections set it to the current module, the name or the
    empty path.
  - Grade once built: measured, by a typecheck module test at `resolve_qualified` and the
    alias cells of `tests/spec_08_modules.rs`. A written qualifier and a resolved module
    share the type `ModuleFullPath`, so the rule is not structural.

---

## ADT Support Types

`TypeDefInfo`, `TraitDeclInfo` and `FieldInfo` are the persisted type and trait metadata.
Constructor facts live on `CallableOrigin::Ctor`, not in a parallel record.

### ADT recipes — `AdtCtorSpec` + `build_adt_entries`

- `build_adt_entries` (`crates/cranelisp-types/src/adt_build.rs`) is the one pure derivation
  shared by user `deftype` registration and synthetic bootstrap seeds
  ([Principle 24](principles/24-resolve-once.md)).
- It owns the product/sum split, constructor schemes, synthesised bodies, positional tags,
  canonical `member_key` keys, bare-name candidate exposures and the single `TypeDefInfo`
  derivation.
- It returns slot-free recipes. Callers keep only stateful policy: resolve field types,
  submit each recipe to `install_template` or `install_concrete`, and run the bare-alias
  contest policy. No raw slot crosses this boundary and the builder never constructs a
  callable `Binding`.
- The result is generic over the target table's `CodeStore`; consumers must not unwrap and
  rebuild bindings.
- Pin:
  `crates/cranelisp-types/src/adt_build/tests.rs::generic_constructor_recipe_has_no_slot_or_lifecycle_state`.

---

## Module System

[Symbol-table lifecycle](symbol-table-lifecycle.md) is the contract for declaration
ownership, slot conservation and atomic publication. This section maps the facade onto it.

### Symbol table and binding tree

- `SymbolTables` is a concurrent map from module path to `SymbolTable`. Each table owns a
  private ordinary map mutated under its guard. There is no per-symbol concurrent map and no
  shared-pointer wrapper; that distinction is load-bearing.
- The shape is `Binding` → `Decl` → `Callable` → `Life`. Visibility is stored once on
  `Binding`. Metadata lives on the facet that owns it. A product constructor's type facet is
  `CallableOrigin::Ctor { type_def }`, and `Binding::type_def_info` is the single read-through.
- One symbol map holds, per spelling, an optional canonical binding and its visible
  `NameCandidate` references. An accessor and a trait method can share a spelling without
  either gaining a second storage identity.
- Reads go through `get`, `public_symbols`, `all_symbols`, `codegen_targets`, the candidate
  iterators and typed projections. No public iterator has write capability.
- `codegen_targets` is exactly the concrete body realization projection over direct
  callables, overload arms and macro clauses. Templates, inline and host-promised callables,
  extern, platform and facade realizations are excluded by lifecycle shape.
- `CodeStore` and `LinkerStore` are sealed marker traits; only `arch` extends that boundary.

### Lifecycle authoring facade

- Born-settled callables enter through `install_template`, `install_concrete`,
  `install_extern`, `install_inline`, `install_host_promised`, `install_platform`,
  `install_overloaded`, `install_macro` and `install_instance`. `install_binding` accepts
  only aliases, ambiguity sentinels and non-callable declarations.
- Checked source bodies settle through `settle_checked_template` and
  `settle_checked_concrete`, atomically across scheme, source body, view, callees and slot.
  They are the only public settle entries; the unchecked `settle_template` and
  `settle_concrete` compile for the types crate's module tests alone.
- `publish_body_ownership` stamps an annotated view together with its summary; there is no
  one-sided summary setter.
- `remove_non_callable` and `discard_declared` are the only live-table cleanup surfaces.
  `release_callable` is offered only on a decoded `SymbolTable<(), ()>`
  ([symbol-table lifecycle §4.3](symbol-table-lifecycle.md#43-slot-identity)).
- All slot minting, rebinding, displacement and retirement stays inside `SymbolTable`. There
  is no public allocator and no raw callable insertion.
- Live publication is module-atomic. The binary supplies the complete decision set for a
  staging table; the table publishes every binding and slot move or none, records retired
  slots, and returns displaced compiled owners for the binary to retain.
- `install_trait_method` stores a `TraitMethodRecord` at its canonical member key and adds a
  candidate under the bare spelling. The record is a resolution terminal only: it never
  enters `Life`, owns a slot or view, or appears in `codegen_targets`.
- Public declaration records are `#[non_exhaustive]` and are authored across crates only
  through role-specific constructors. The external-consumer test
  `crates/cranelisp-types/tests/lifecycle_facade.rs` exercises them, because an in-crate test
  cannot detect a constructor missing from such a record.

### Checked-registration transaction facade

`RetainedCallables` and `StagedImplShell` are opaque, non-`Clone`, non-serde rollback tokens
for trait-implementation registration.

- Callable rollback restores or removes the named unpublished method entries with their
  prior claims. It refuses to reclaim a fresh non-null GOT row or a code-bearing body.
- Shell rollback verifies the staged occupant before restoring it.
- The writer record is upserted as the final fallible act, so the previous record is
  untouched until success.
- Fresh registration may stage a divergent same-key re-implementation. Cache restore uses
  `enrol_written_trait_impl`, where divergence is a hard error.

### Instance identity funnel

- `InstanceLink` and `MonoDemand` carry the selected template (`CallableTarget`) and one
  `ConcreteType` per generalised variable. The order is first structural occurrence in the
  template scheme: parameters before result, repeated variables once, higher-kinded heads
  before their arguments. It is neither value-parameter order nor numeric variable order.
- `instance_key` applies those substitutions to the template scheme and delegates to
  `concrete_callable_key`, which encodes the authored owner and the complete concrete
  signature including the result, with no arm ordinal. Contract:
  [uniform executable identity](s122-overload-reorder-publication.md).
- `install_instance` derives the storage key from the settled instance scheme and records the
  link. One private validator compares every concrete binding's key with that derivation,
  before install mutation and again in `validate_lifecycle` after restore. A mismatch is
  `LifecycleError::InstanceKeyMismatch`, which cache load treats as stale.
- Macro-clause demands are rejected. There is no ordinal or substitution-key compatibility
  constructor.
- Producer and replay rules:
  [BC 2](bounded-contexts.md#2-typecheck-cratescranelisp-typecheck).

### Slot and cache authority

- Slots occur only in `Life::Concrete`, a declared callable's prior claim and the private
  retired-slot tombstones. Allocation derives its unavailable set from live
  claims plus tombstones; no counter is stored. `CallableSlot` is an opaque newtype, so no
  other crate can mint one.
- The per-module `GotTable` is the runtime pointer source and is rebuilt on restore. A
  whole-file rebuild keeps it under a new table
  ([symbol-table lifecycle §4.3](symbol-table-lifecycle.md#43-slot-identity)).
- `validate_lifecycle` checks slot range and uniqueness, concrete schemes, legal origin, state
  and realization pairings, and instance-key identity.
- A serde-visible change to this tree takes a `CACHE_SCHEMA_VERSION` bump
  (`crates/cranelisp-backend/src/cache/mod.rs`); older sidecars are rejected and rebuilt.

### Qualified lookup dependencies

**Status: implemented at `56e4d2e1` (2026-09-26); QA evidence adequate; phase acceptance pending.**
- The exact three-entry types API and cache schema 30 match the user's approval
  (`sprints/archive/sprint-122.md` §"Lookup dependency implementation approval — 2026-09-26").
  The user confirmed the generated types baseline diff (+3/−0) on 2026-09-26.
- One full suite passed on the delivered source (6,144 of 6,144). Independent types
  and int reviews leave no open blocking or required finding, and QA's evidence
  adequacy is recorded in the [evidence plan](../../tests/plan/s122-evidence-delta.md#adequacy-2026-09-26).
- LD-9, the empty-expansion dependency loss, is corrected and independently
  reviewed in the uncommitted tree ([int §7.6.2.1](../int/int.md#7621-empty-publication-correction));
  its regression and allocated module evidence pass.
- This realizes the user's conservative module-hash direction. Selective reuse and
  optimisation-aware invalidation are [ACT-0992](../../sprints/actions/ACT-0992-optimisation-aware-cache-invalidation.md).

- **Fact.** A module's lookup dependencies are the modules whose tables answered a qualified
  reference while that module compiled, after spec §8.6.6 alias substitution. They cover every
  reference kind, including constructors, patterns, accessors, types, traits and macro heads.
  Terminal `callees` keep their meaning.
- **Carriers.** `Resolved.lookup_module` names the answering module for a qualified spelling
  resolved outside the current module. It is provenance, not an identity. Each `SymbolTable`
  persists its set, read through `lookup_dependencies` and written only through
  `record_lookup_dependency`.
- **Maintenance.** Producers record into the cluster's staging table, and staged publication
  unions the set into the live table. A gap or failure discards staging, and restore
  installs the persisted set. No removal exists: the set is rebuilt only when the module is
  recompiled from source into a new table, as a whole-file rebuild does
  ([symbol-table lifecycle §4.3](symbol-table-lifecycle.md#43-slot-identity)). A stale member
  after a REPL redefinition costs a cache miss or an extra reload recompile, never a stale
  restore.
- **Use.** The dependency record's edges include the set, so it governs cache validity.
  It is not a load edge. Restore does not load these modules; a later compilation that needs
  one loads it on demand (spec §8.5.4). Object loading and `--link` contents still follow
  declared and callee edges ([dependency record](../int/int.md#76-dependency-record-and-validity)).
- **Reload selection and ordering (approved 2026-09-29; implementation in progress).** The
  same recorded edges, callee modules and this set, make a module a reload dependent of each
  module they name, alongside imports, exports and the prelude (REPL spec §14.2 step 4).
  They also order the plan: a whole-file rebuild reuses GOT slot indices, so a dependent must
  rebuild after every module it names that the same plan rebuilds. A failed compile records
  nothing, so Binary/int must keep a failed dependent selectable by the module whose repair
  releases it (§14.6). Mechanism:
  [REPL lifecycle §1.2](../int/repl-lifecycle.md#12-poll-and-reload) and
  [session transaction §7.3](../int/session-transaction.md#73-the-watcher-and-reload-path).
- **Schema.** The field has no `#[serde(default)]`, and its addition bumps
  `CACHE_SCHEMA_VERSION`.

### Module aliases

`ModuleAliases` is a separate session-level namespace keyed only by `module_alias_key`. It
is session-live and not serialised. Lookup rules:
[scoped module aliases](module-alias-scoped-lookup.md).

### Macro Support Types

`MacroDeclaration` and `MacroClause` are the lifecycle-side macro records; `DefmacroInfo` and
`MacroParam` are the parse-side ones. Contracts:
[macro availability](macro-availability-model.md) and
[macro expansion ownership](macro-expansion-ownership.md).

---

## Resolution

`ResolutionScope` is the one public name query. Resolving a name is a keyed query over
symbol-table data; nothing scans.

- **Fallback is intrinsic to the scope.** The prelude is an ordinary import (spec §8.8.1).
  The prelude decision is fixed once at scope construction and no fallback-less resolution
  entry point is public. The earlier per-call opt-in flag was forgotten at several sites,
  each a silent accept or skip.
- **Primitive versus view.** The search primitive is types-owned. The caller supplies the
  first-hop `View`: the binary's macro recognition searches committed tables, and typecheck's
  body resolution searches staging over live. Cross-module hops always land in committed
  modules, because staging only ever holds the current cluster's module.
- **One identity on `Resolved`.** It carries the terminal binding and `canonical`, the one
  terminal storage identity. Codegen carriers, `callees` and diagnostics all derive from it;
  a written spelling is never an identity.
- `resolve_macro_head` is the typed macro projection of the one query. Typecheck's
  kind-specific resolvers are crate-side projections of it.
- The prelude retry requires the prelude's own head binding to be public, not merely the
  chain-followed terminal.
- `member_key` is the one mint point for canonical `Type.member` keys, and `bare_member_name`
  is its inverse projection. No site hand-rolls either half of that grammar.
- A bare `/` operator is not a qualified name
  ([Principle 16](principles/16-punctuation-symbols-are-not-special.md)); the split guards
  live inside the resolver.
- `substitute_module_alias` takes the alias table, the referring module and the path, and
  answers `Option<ModuleFullPath>`. `super` is the referring module's parent with no alias
  applied, and `None` in a top-level module; `ModuleReference::read` is the one reader of
  that spelling. For any other path the leading segment may use the referring module's
  alias at either visibility, and later segments traverse public mounts only. Every step is
  a keyed probe under the shared chain-depth cap. `module_alias_key` is the one alias-key
  mint.
- `resolve` answers `ResolveError::NoParentModule` for a `super` qualifier with no parent.
  It is not `QualifiedModuleUnknown`, which the binary reads as "load and retry".
- Contracts: [prelude and explicit imports](prelude-import-convergence.md),
  [scoped module aliases](module-alias-scoped-lookup.md) and
  [resolve home before enumeration](resolve-home-enumeration.md).

**Evidence gaps recorded for `qa`.**

- `crates/cranelisp-types/src/resolve/tests.rs::prelude_fallback_remains_public_head_only`
  pins the public leg only. No types test preserves the discriminating case of a private
  prelude head chaining to a public terminal.
- `crates/cranelisp-types/src/resolve/tests.rs::alias_walk_refuses_more_than_the_shared_depth_limit`
  pins the alias walker's cap. The same-module chain-follow arm has no dedicated unit pin.

---

## Macro execution

- Recognition is public: the types resolution query, `resolve_macro_head`.
- Execution is not. The binary calls it from its own expand loop, so it has no boundary
  type; typecheck and the frontend run no macro.
- Contract: [macro expansion ownership](macro-expansion-ownership.md).

---

## Concrete codegen boundary

`ConcreteType`, `MonoExpr`, `MonoDefnVariant`, `NotConcrete` and `ViewBuildError` are the
typed-body boundary. A generic is unrepresentable on a view node, the view is non-optional
state of `Realization::Body`, and heap classification takes a `ConcreteType` and has no
variable case.

- Contract: [concrete codegen boundary](concrete-boundary-type.md).
- End-of-typecheck invariant: [total concreteness](total-concreteness.md).

---

## Backend Entry Point

- `compile_to_module` in `cranelisp-backend` is the sole function that compiles a
  callable ([Principle 11](principles/11-single-pipeline-mode-parameters.md);
  [bounded contexts §3](bounded-contexts.md#3-backend-cratescranelisp-backend) invariant 1
  states the one other emission entry, for platform releases). It takes the module, the
  `CodegenTarget`s to compile, the session tables and a Cranelift module, and returns
  `CompilationArtifacts`. A `CodegenTarget` pairs one `CallableTarget` with the modules a
  trace form in its body covers
  ([tracing §5.1.1](tracing.md#511-how-the-set-reaches-the-backend)). It is module-type-agnostic: the caller extracts an entry point for
  the JIT or the full map for object emission.
- Backend-owned runtime carriers such as `Jit` and `Code` stay in the backend because they
  hold runtime state. `Realization::Body.code` is the serde-skipped lifecycle owner of
  compiled code; the GOT remains the runtime address source.
- Interior design: `design/backend/compile-to-module.md` and `design/backend/per-module-got.md`.

---

## Heap Classification

`HeapCategory` is backend-owned (`crates/cranelisp-backend/src/heap.rs`); `classify` is its
single source of truth. It is public because the binary's result exit
(`src/result_owner.rs`) classifies through it.

- `classify` takes `&ConcreteType` and the session tables and returns
  `Option<HeapCategory>`. It has no variable case and no table-less mode.
- A scalar, `String`, a function type, `primitives/Vec` and `primitives/IO` each have a
  category by identity. Any other ADT takes the category of its
  [sum-type representation](#sum-type-representation): `Tags` is `NeverHeap`, `Blocks` is
  `AlwaysHeap`, and `TagOrBlock` is `Mixed`, which no other type is.
- `None` means `sum_repr` refused the type's case. The caller reports that and must not
  choose a category; no site holds a fallback.

## Sum-type representation

`cranelisp-types` derives how the values of each sum type are held
(`crates/cranelisp-types/src/sum_repr.rs`). Producers and readers ask it; none compares a
word with a number of its own.

| Case | Every value of the type is | Given to |
|---|---|---|
| `Tags` | a tag, with no bound | a type with field-less constructors only |
| `Blocks` | a block's base; a field-less constructor is a block with no fields | a type with no field-less constructor, and a type with both kinds whose field-less tags do not all fit the inline range |
| `TagOrBlock` | a tag for a field-less constructor, a block otherwise | a type with both kinds whose field-less tags all fit |

- `sum_repr(table, type)` derives the case on each call from the constructors recorded in
  the table of the type's own module. Nothing stores it
  ([Principle 07](principles/07-single-source-of-truth.md)). `None` is a refusal, never a
  default ([Principle 24](principles/24-resolve-once.md)).
- A consumer asks one of three questions: `fieldless_is_tag()` when it builds a field-less
  constructor, `classify(word)` when Rust code reads a word, and `tag_bound()` when emitted
  code needs the comparison, which only `TagOrBlock` has.
- `code()` and `from_code()` are the case's number where it is written down: a trace's
  display descriptor and a platform schema.
- `SLIST_REPR` and `OPTION_REPR`, with the marshal tags and `TAG_NONE`/`TAG_SOME`, serve Rust
  code that builds `macros/SList` and `primitives/Option` without a table. The binary's
  bootstrap tests compare the registered types with them.
- The inline range and the word below which no block's base lies are private to that
  module. The source rustdoc states what a change to either steps. The requirement is
  [appendix C §C.6.2](../../spec/appendix-c-nfr.md#c62-allocation-pressure); the grades
  are [safety register row R25](safety-invariants.md#4-the-foundational-invariant-register).

It has no flattened-value category: S124 removed `HeapCategory::Value` and the lowering
behind it (packet row D4, `441e31ea`;
[Principle 27](principles/27-dev-tier-optimises-only-against-blow-up.md)), so a one-word
single-constructor value classifies as a heap value. The binary's display walk
(`src/display.rs`) renders by the same layout and follows the backend's classification.

## Heap Object Layouts

- `HeapHeader` lives in `cranelisp-types` and is shared by every heap object. `HeapString`,
  `HeapAdt` and `HeapClosure` live in `cranelisp-intrinsics`; the ADT and closure layouts
  are `cranelisp_intrinsics::alloc` items. The Vec layout's offsets are
  `cranelisp_intrinsics::vec_runtime::{LEN_OFFSET, CAP_OFFSET, DATA_PTR_OFFSET}`. Offsets
  are associated constants beside each `#[repr(C)]` layout
  ([Principle 14](principles/14-ffi-layout-discipline.md)). Every other reader takes them
  from the owner; the rule and its one open exception are
  [BC §4b invariant 2](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics).
- Spec §12.1 describes these layouts as the current reference representation, not as a
  mandate.

### R5 value-representation flattening

- The types-owned layout predicate (`crates/cranelisp-types/src/heap.rs`) is shared by
  typecheck's copy and uniqueness classification and by the backend's value lowering. A
  disagreement could bit-copy a heap pointer without retaining it, so neither consumer
  derives eligibility independently.
- After the approved removal above the backend reads the predicate nowhere. It stays public,
  typecheck keeps classifying through it, and its producer tests stay: it is a retained
  release-tier fact. The coupling hazard returns with any future backend reader, which must
  delegate to it.
- `value_layout` yields a layout for a scalar, or for a single-constructor ADT with exactly
  one transitively value-eligible field, within `VALUE_LAYOUT_MAX_WORDS`. Multiple
  constructors, heap collections, non-concrete stored field types and cycles are ineligible.
- The walk performs no generic substitution; `ctor_field_types_at` is the distinct
  substituting projection. The binary's value display (`src/display.rs`) reads constructor
  field types through it and pairs none itself (row D-1, S125).
- `value_layout_with_lookup` takes the caller's coherent declaration lookup. Typecheck
  supplies a staging-first lookup in which a present staged binding wins even when
  ineligible; the backend uses the same algorithm over its codegen tables.

### Resource scheduling — the `ctx` vtable handle model

- Scheduling state never rides on a value. There is no resource-descriptor header slot and
  no resource-handle layout marking.
- A resource handle is an ordinary ADT carrying the platform's own data in a genuine field.
  It is opaque to the trampoline, not to the user, who may destructure it.
- Runtime scheduling flows through the trampoline-owned `HostCtx` vtable, using
  `ResourceRole` and `Acquire`. `acquire` takes the waker so a parked return can re-poll, and
  is idempotent per in-flight effect. The host releases permits on completion or
  cancellation.
- Contract: [platform interface](platform-interface.md).

### Type-drop glue identity and address boundary

- `drop_glue_symbol_name(module, ConcreteType)` is the one naming authority for a type's drop
  glue. The release symbol for a program result is minted over
  `ConcreteType::result_root`, which strips one `primitives/IO` head.
- The backend result-root enumeration and binary release key both call that rule.
- The binary's result-owner design is `design/int/result-owner.md`.

---

## IO Tag Constants

- `IO_TAG_PURE`, `IO_TAG_EFFECT`, `IO_TAG_BIND` and `IO_TAG_PAR` live in `cranelisp-platform`.
  The IO-node family is a layout contract governed by `cranelisp_platform::ABI_VERSION`
  ([Principle 14](principles/14-ffi-layout-discipline.md)).
- **The `Pure` payload-glue word.** A `Pure` node carries a hidden word after its payload: the
  canonical drop-glue address for the payload's concrete type, or `0` when no discharge is
  owed. The backend stamps it at each construction site, once, before publication. IO values
  are reusable: a force retains the payload and never writes to the node, and teardown alone
  calls through the word.
- **Platform-return stamps are tag-dispatched.** At the backend's one platform-call
  chokepoint the stamp is selected by the returned node's tag, never by the callee's kind.
  An `Effect` node receives the function-name pointer, a `Pure` node receives the
  payload-glue word, and any other tag receives no write. A kind-keyed unconditional store
  would be an out-of-bounds write for a `Pure`-returning platform function. The platform's
  only legal glue-word write is `0`; the backend is the sole stamp authority.
- Contract: [total concreteness](total-concreteness.md) (the payload-glue section) and
  [safety invariants](safety-invariants.md) rows R19 and R20.

### Opaque `IO` (row IO-T)

- **`IO` has no constructor entries, like `Vec`** (spec §10.1). The bootstrap installs
  `IO` as `TypeRecord::Defined` with type parameter `a` and an empty constructor list. No
  table holds an `IO.*` key or a bare `Pure`, `Effect` or `Bind` exposure, so every user
  spelling of a constructor is undefined: bare, qualified, dotted, scrutinee-picked or
  imported.
- **`primitives/pure`** (spec §10.2) is the public lift: a host-promised `RustPrimitive`,
  `∀a. (Fn [a] (IO a))`, installed with `install_host_promised` beside `bind`. Typecheck
  types it from its scheme and resolves a call to `ResolvedCall::BuiltinFn`. It has no body
  and mints no instances.
- **The backend is the only producer of every compiler-built IO node.** `pure` lowers
  inline, as `bind`, `race`, `select` and `sleep` do, through the one host-promised
  lowering that direct application and the first-class wrapper share
  (`crates/cranelisp-backend/src/compiler/apply.rs::lower_host_promised`). A
  platform-built `Pure` node is stamped at the platform-return seam, as above.
- **The platform schema walks `IO` as it walks `Vec`**
  (`crates/cranelisp-backend/src/schema.rs::closure_walk`): no entry of its own, and its
  argument is walked, because `IO`'s layout is ABI.
- **A reader that renders or describes an `IO` value decides from `Type::is_io`** before
  any constructor-table read; the table has nothing to give it.
- **Grade: structural.** No binding exists to resolve, in any module's committed or staged
  view, so no caller can forget a check. The residual is a bootstrap that seeds an `IO`
  constructor again; `src/bootstrap.rs::io_is_seeded_with_no_constructor` measures it.
- **Why not a private constructor.** A module-private `Pure` as `pure`'s typing carrier
  needs a constructor-access mode and a member-resolving scope operation, moves the refusal
  to checks at typecheck's call sites, and still lists `Pure` as a member of `IO` to
  introspection. `pure` typed from a scheme, as `bind` is, needs no constructor.
- **No member-level visibility for user types.** A `deftype`'s constructors carry the
  type's visibility, and both member paths resolve the parent through the scope first,
  which applies spec §8.7.3: the dotted path
  (`crates/cranelisp-typecheck/src/checker.rs::dotted_member_identity`) and the
  scrutinee-picked bare arm
  (`crates/cranelisp-typecheck/src/infer.rs::check_constructor_pattern`). Grade: asserted
  with a named falsifier. *Falsifier:* a form that gives a constructor or trait member
  narrower visibility than its parent, or that makes a private parent resolvable by name
  outside its subtree. Either returns this to `arch`.

---

## Approved changes not yet in source (S124)

The public-API batch record ([discipline](AGENTS.md#public-api-discipline)). A row is a
decided change that no phase checkpoint has reported yet, an escalated one with the
decision it waits on, or a reported row awaiting the user's confirmation of the report.
A reported row's contract is the source rustdoc and its baseline line, and it leaves the
record once the user confirms the report. A design that needs a public change outside
these rows stops and returns to `arch`.

- **Reported and confirmed rows are out of the record.** The
  [S130](#s130-phase-5-checkpoint-2026-12-16),
  [S129](#s129-phase-5-checkpoint-2026-12-12),
  [S128](#s128-phase-5-checkpoint-2026-12-11),
  [S127](#s127-phase-5-checkpoint-2026-12-10) and
  [S126](#s126-phase-5-checkpoint-2026-12-03) checkpoint sections each name their rows,
  the user's confirmation and where each contract now lives.
- **Row CE-1: approved, not built.** By the user's ruling of 2026-12-13 ("Q7 B") it
  stays below for the sprint that builds
  [FIXME 0915](fixmes/0915-codegen-diagnostic-exposes-mangled-doubled-internal-subjects.md)'s
  projection.
- **Built, and in the report of the
  [S130 closing checkpoint](#s130-closing-checkpoint-2026-12-23):** rows EL-2, GS-1,
  UV-1, DS-1, WI-1, IN-1, TK-1, XN-1, RC-1, GM-2 and ME-1, with
  [the compiler's own references](#the-compilers-own-references). They leave
  the record when the user confirms it.
- **Row IB-1: approved for answer A of Q-0093, not built.** It waits for that answer.
- **Two built rows no checkpoint has reported:** the ADT layout edge, built in S126
  Phase 5 Wave 3, and row PF-2, decided and built in S126 Phase 6b. The S126 Phase 5
  report did not name the edge, and row PF-2 was decided after the user approved that
  checkpoint; no later report names either. Both are in source as their rows state
  (read 2026-12-16). They go to the user with the S130 closing checkpoint's report. The backend
  baseline was regenerated for PF-2 on 2026-12-03; the diff is in
  [the row's section](#disassembly-by-artifact-row-pf-2).
- **Retired packets.** The S123 and S124 approval packets and architecture reviews are
  in Git at commit `d4e930a7`, in the `sprints` directory; the S127 architecture review
  is at `7f59af95`, and the S128 architecture review at `43a34ad3`.

| Row | Change | Owning surface | Other surfaces that change | Baseline | Decided | Contract |
|---|---|---|---|---|---|---|
| CE-1 | **The binary reads the typed codegen error** (FIXME 0915). `impl From<CompilationError> for CranelispError`, `impl Display` and `impl Error` for `CompilationError` leave the surface, and the backend keeps no conversion. `CodegenFailed { module, symbol, .. }` becomes `CodegenFailed { target: CallableTarget, .. }` | backend | the binary renders at one function of its own, which takes the error and the tables the failed compile ran against; all six compile call sites use it. A new consumer edge: the binary reads `CallableArm::template_owner()` (row B16) by the error's own target. No schema or ABI change | backend: 5 items removed, 2 fields replaced by 1 (the generated file lists the type under two paths: 14 lines removed, 2 added); types +0 | `arch`, 2026-12-13: approved on three yes answers; a subject field on `CranelispError` is declined. **Amended by `arch`, 2026-12-13, in Phase 3** on `design`(backend)'s return: no backend site used the conversion, three binary sites rendered through `Display`, and a label is not a typed subject. The keyed `template_owner()` read is admissible under int §9.1 statement 1, on the section's four conditions. **Not built in S130** (user ruling, 2026-12-13, verbatim: "Q7 B"): no program produces the fault, and [FIXME 0915](fixmes/0915-codegen-diagnostic-exposes-mangled-doubled-internal-subjects.md) carries it with its trigger. The row stays approved for the sprint that builds the projection; S130's backend baseline shows none of it | [S130 review §3.4](../../sprints/s130-architecture-review.md#34-row-ce-1-the-codegen-subject) |
| EL-2 | **An error's position is fixed in its text** (Q-0062 B). `CranelispError::locate_in(&mut self, file: Option<&Path>, text: &str)` added; `ErrorLocation::set_line_col` removed. Changes of meaning: `CranelispError`'s `Display` prints the span in Unicode scalar values once the position is fixed; `MacroInvokeError`'s `Display` prints no span | types | the binary is the one caller of `locate_in` and drops its one `set_line_col` call (`src/process_form.rs`); `src/main.rs::format_error` reads `line_col()` and no file. No schema, ABI or `CACHE_SCHEMA_VERSION` effect: no persisted type holds an error or a location | types +1, −1; every other baseline +0 | `arch`, 2026-12-16: approved on three yes answers, **amended**: `design`(int) proposed the name `resolve_in`. Not escalated: no bounded-contexts statement changes its meaning. **Built in every crate** (read 2026-12-23), uncommitted. Not confirmed | [an error's position is fixed in its text](#an-errors-position-is-fixed-in-its-text-row-el-2) |
| GS-1 | **A table names its own GOT symbol** (spec §8.9.3, user ruling 2026-11-15). `SymbolTable::got_data_symbol(&self) -> LinkerSymbol` added; the free function `got_data_symbol_name(&ModuleFullPath)` removed; `GotTable::with_static_backing` takes the exported symbol as a second argument. Change of meaning: a table over an exported slab answers that export's symbol, and every other table the escape of its path, which no longer begins `platform_` | types | backend's codegen, JIT and object emission ask the table; primitives passes its export literal; the binary passes the symbol it loaded a platform's table by and asks the table at its two sites. `CACHE_SCHEMA_VERSION` +1. No `ABI_VERSION` step and no platform rebuild | types +1, −1, 1 changed; every other baseline +0 | `arch`, 2026-12-16: approved on three yes answers. Not escalated: no bounded-contexts statement changes its meaning and the platform crate is untouched. **Confirmed unchanged after Q-0065** (user, 2026-12-16). **In source** in types, primitives, backend and the binary (read 2026-12-17), uncommitted; `CACHE_SCHEMA_VERSION` stepped with it. Not reported | [a table names its own GOT symbol](#a-table-names-its-own-got-symbol-row-gs-1) |
| UV-1 | **The value an evaluated turn cannot decide.** `CheckResult::undecided_value: Option<Span>` added. For the REPL's wrapped expression it is the span of a value whose type holds a variable and which typecheck did not refuse, because a query may still show its type. No other item changes | typecheck | the binary's evaluated turn (`src/eval.rs`) refuses it before code generation as the spec §3.11 ambiguous type; `/type` does not read it. No schema, ABI or `CACHE_SCHEMA_VERSION` effect: the wrapper is never stored | typecheck +1; every other baseline +0 | `arch`, 2026-12-17: approved on three yes answers, **amended**: `design`(typecheck) proposed the name `undecided_call`. Not escalated: no bounded-contexts statement changes its meaning. **Built in every crate** (read 2026-12-23), uncommitted. Not confirmed. Returns to `arch` after Q-0072 if the query half needs a second field | [the value an evaluated turn cannot decide](#the-value-an-evaluated-turn-cannot-decide-row-uv-1) |
| DS-1 | **A written function's docstring.** `SymbolTable::set_plain_callable_docstring` is renamed `set_function_docstring`, with the same signature. Change of meaning: it also accepts the canonical local binding of a function written with several signatures, and sets that declaration's docstring | types | the binary's document edit (`src/save/document_edit.rs`) calls the one setter, and `src/save.rs::is_written_function` admits a family. No schema, ABI or `CACHE_SCHEMA_VERSION` effect: `OverloadedCallable::docstring` is already stored | types +1, −1; every other baseline +0 | `arch`, 2026-12-17: approved on three yes answers. Not escalated: no bounded-contexts statement changes its meaning. **Built in every crate** (read 2026-12-23), uncommitted. Not confirmed | [a written function's docstring](#a-written-functions-docstring-row-ds-1) |
| WI-1 | **An implementation's record says which methods it inherits** (REPL §18.6, user ruling Q-0068 A, 2026-12-17). `WrittenTraitImpl::methods` becomes `Vec<ImplMethod>`, and `WrittenTraitImpl::new` takes that list; `ImplMethod { name, source }` and `ImplMethodSource { Written, Inherited }` added | types | typecheck's one producer, `prepare_trait_impl`, states each method's source, and its trait re-entry check reads it; the binary and backend change only where they construct the record, which is tests and fixtures. The stored record changes: covered by `CACHE_SCHEMA_VERSION` 50 while that step is uncommitted, else +1. No `ABI_VERSION` step | types +6, 2 changed; every other baseline +0 | `arch`, 2026-12-17: approved on three yes answers. Not escalated: no bounded-contexts statement changes its meaning. **Built in every crate** (read 2026-12-23), uncommitted. Not confirmed | [an implementation's record says which methods it inherits](#an-implementations-record-says-which-methods-it-inherits-row-wi-1) |
| IN-1 | **An instance is private.** `SymbolTable::install_instance` loses its last argument, `visibility: Visibility`, and installs every instance as `Visibility::Private`. No other item changes | types | typecheck's `register_mono_entry` and the binary's two producers (`src/worker.rs`, `src/process_form/macro_clause.rs`) drop the argument; eleven test fixtures in types, backend and the binary. A stored table holds public instances: covered by `CACHE_SCHEMA_VERSION` 50 while that step is uncommitted, else +1. No `ABI_VERSION` step | types 1 changed; every other baseline +0 | `arch`, 2026-12-17: approved on three yes answers, with two rows required. Not escalated: no bounded-contexts statement changes its meaning. **Built in every crate** (read 2026-12-23), uncommitted. Not confirmed | [an instance is private](#an-instance-is-private-row-in-1) |
| TK-1 | **An implementation method's key names its trait's module** (language §7.3). The stored key and `ResolvedCall::TraitMethod`'s `mangled_name` change from `Trait.method$module/Type` to `Trait.method$module/Type$trait-module`. No item changes: a change of meaning the baseline cannot represent | typecheck, the one mint | backend and binary read the key as given; their readers split at the first `.` or `$` and are unaffected. Every implementation method's linker name changes. A stored table and object hold old keys: covered by `CACHE_SCHEMA_VERSION` 50 while that step is uncommitted, else +1. No `ABI_VERSION` step | every baseline +0 | `arch`, 2026-12-17: approved on three yes answers, with two corrections to the design's census. Not escalated under the gate: no bounded-contexts statement changes its meaning. Language §7.4.2 states the old form and goes to `spec`. **Built in every crate** (read 2026-12-23), uncommitted. Not confirmed | [an implementation method's key names its trait's module](#an-implementation-methods-key-names-its-traits-module-row-tk-1) |
| XN-1 | **The compiler's own names cannot be written in source.** Added: `EXPRESSION_WRAPPER: &str` (`(expression)`), `macro_clause_name(macro, index) -> Symbol` (`(macro m 0)`) and `is_macro_clause_name(name) -> bool`. They replace the literals `__expr` and `__macro_{m}_clause_{i}` in three crates. How a clause gets its name in the frontend is row GM-2 | types | the binary makes a clause's name by the mint and passes it to the frontend; typecheck (six sites) and the binary (about ten) read the constant and the test. Both names are stored: covered by `CACHE_SCHEMA_VERSION` 50 while that step is uncommitted, else +1. No `ABI_VERSION` step | types +3; the frontend's two changed lines are counted in row GM-2; every other baseline +0 | `arch`, 2026-12-17: approved on three yes answers, the third qualified: a name held as text is accepted as the key and not as the marker, which is carried. Not escalated: no bounded-contexts statement changes its meaning, and the residual is already before the user as Q-0084. **In source in every crate** (read 2026-12-22), uncommitted. Not reported | [the compiler's own names and the entry's stored imports](#the-compilers-own-names-and-the-entrys-preload-rows-xn-1-and-rc-1) |
| RC-1 | **The decoded-table release leaves.** Removed: `SymbolTable::<(), ()>::release_callable`, with its tests. Its one consumer is the entry module's slot preload, which the binary deletes | types | the binary deletes `preload_entry_slot_assignments` and its two release functions first; nothing else calls the operation. No schema, ABI or `CACHE_SCHEMA_VERSION` effect | types −1; every other baseline +0 | `arch`, 2026-12-17: approved on three yes answers, built after the binary's deletion was in source. It replaces row CO-1, withdrawn the same day before any build. Not escalated. **Built 2026-12-17**, after the binary's deletion | [the compiler's own names and the entry's preload](#the-compilers-own-names-and-the-entrys-preload-rows-xn-1-and-rc-1) |
| GM-1 | **Superseded by row GM-2**, 2026-12-22, on the user's answer D to Q-0091 and Q-0096. The mark, its reader `gensym_mark_stem` and the binary's renaming step are gone from source (read 2026-12-22); no baseline or commit ever held them | frontend | — | +0 | `arch`, 2026-12-17; withdrawn by `arch`, 2026-12-22 | [row GM-2](#a-generated-name-is-made-in-the-macros-own-clause-row-gm-2) |
| GM-2 | **A generated `x#` name is made in the macro's own clause** (Q-0091 D, Q-0096 D). `synthesize_macro_clause_defn(Symbol, &MacroClause, Span) -> Result<Defn, CranelispError>`: the lowered, built and named clause. `expand_quasiquotes` becomes crate-private; `gensym_mark_stem` is removed. Changes of meaning: `build_form` and `build_forms` refuse an `x#` that is not directly in a macro clause; every clause has the type `(Fn [(SList Sexp) String] Sexp)`, whose `String` is the call's identity | frontend | the binary passes each clause's name, declares the new clause type, supplies the identity at each invocation, and drops its naming step and its renaming step. `CACHE_SCHEMA_VERSION` 50 covers it while that step is uncommitted, else +1. No `ABI_VERSION` step | frontend 2 changed, 2 removed (two functions, each at two paths); every other baseline +0 | `arch`, 2026-12-22: approved on three yes answers, **amended**: `design`(frontend) proposed the lowered clause as a `Result<Sexp, _>`. Not escalated: no bounded-contexts statement changes its meaning. **Built** 2026-12-22 as approved, uncommitted. Not reported | [a generated name is made in the macro's own clause](#a-generated-name-is-made-in-the-macros-own-clause-row-gm-2) |
| ME-1 | **The macro-execution trait leaves.** Removed: `MacroExpander` and `MacroInvokeError`, the whole of `macro_expander.rs`. The error becomes a crate-private type of the binary, which is its one maker and one reader | types | the binary calls its executor directly, as every production path already does. No schema, ABI or `CACHE_SCHEMA_VERSION` effect | types −14; every other baseline +0 | `arch`, 2026-12-22: approved on three yes answers. Not escalated: which context recognises a macro and which executes it does not change. **Built** 2026-12-22 in both crates, uncommitted. Not reported | [the macro-execution trait leaves](#the-macro-execution-trait-leaves-row-me-1) |
| IB-1 | **A check is told its module's import closure** (language §8.6.7; **waits for Q-0093**, answer A). `check_forms` and `instantiate_demands` each take one more required argument, `&ImportClosure`. Added in `cranelisp-typecheck`: `ImportClosure`, with `new` over the closure's modules and `holds(&ModuleFullPath) -> bool` | typecheck | the binary makes the value for the module it checks, at each call site, by a walk over the one edge rule that also gives the module's dependency record. No schema or ABI effect; no `CACHE_SCHEMA_VERSION` step beyond S130's own | typecheck +3, 2 changed; every other baseline +0 | `arch`, 2026-12-17: approved for answer A on three yes answers, **amended**: binary `design` proposed a question answered on demand. Amended again the same day on typecheck `design`'s finding: `instantiate_demands` takes the set too. Not escalated under the gate; the language rule is the user's, in Q-0093. **Not built, and not to be built before that answer** | [a check is told its module's import closure](#a-check-is-told-its-modules-import-closure-row-ib-1) |
| ADT layout edge | Primitives reads the ADT size, tag offset and field offsets from `cranelisp_intrinsics::alloc::HeapAdt` in place of its own constants, in its one ADT node module (`crates/cranelisp-primitives/src/adt.rs`), which marshalling and `int.rs::option_int` use. A new consumer edge; no item changes | intrinsics (producer) | primitives | +0 | the user, 2026-11-17, as part of S124 packet row R10-9; the rest of that row is in source. **Built** in S126 Phase 5 Wave 3: `adt.rs` reads `HeapAdt::payload_size` and `HeapAdt::TAG_OFFSET`. Baseline +0: primitives and intrinsics unchanged at the Phase 5 and Phase 6b regenerations. Waits for the next checkpoint's report | [BC §4b invariant 2](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics) |
| PF-2 | `produce_disasm` disassembles the body its artifact was compiled for. Its `fq` parameter is removed: each `FunctionArtifacts` holds its own `CallableTarget` in a private field, and the slot check reads that target's own GOT slot, so an overload arm is read through the arm's slot. No item is added | backend | the binary's `/disasm` stops refusing an overload arm before the call (`src/repl/commands.rs::handle_disasm`); no schema or ABI change | backend: 1 changed (the `produce_disasm` line); every other baseline +0 | `arch`, 2026-12-03: approved on REPL §3.10 ("Introspection selection", user, 2026-12-03). Not escalated: each answer is yes and no bounded-contexts statement changes. **Built** in S126 Phase 6b. Backend baseline regenerated 2026-12-03 with cargo-public-api 0.52.0: 1 changed, the `produce_disasm` line, as expected; every other baseline +0. Waits for the next checkpoint's report | [disassembly by artifact](#disassembly-by-artifact-row-pf-2) |

### S130 closing checkpoint (2026-12-23)

**Awaits the user's confirmation.** The baselines were regenerated once, with
cargo-public-api 0.52.0 and the
[canonical command](AGENTS.md#baseline-diff-discipline-sprint-67-close), on `cacc2f7a`
plus the working tree, uncommitted. The diff is against the baselines of the
[Phase 5 checkpoint](#s130-phase-5-checkpoint-2026-12-16). Every changed line traces to a
row, and no line is outside one. The guard
`public_api_check_runs_against_every_baselined_crate` passes on the regenerated files.

| Crate | Diff | Rows |
|---|---|---|
| types | +16, −22 | EL-2 (+1, −1); GS-1 (+1, −1, 1 changed); DS-1 (+1, −1); WI-1 (+6, 2 changed); IN-1 (1 changed); XN-1 (+3); RC-1 (−1); ME-1 (−14) |
| frontend | +2, −4 | GM-2 (2 changed, 2 removed: two functions, each at two paths) |
| typecheck | +1 | UV-1 |
| backend, primitives, intrinsics, platform, exe-bundle | +0 | — |

A changed line counts once in each column. Rows with no line: TK-1 and
[the compiler's own references](#the-compilers-own-references), which change
meaning only, and the ADT layout edge and PF-2, whose lines earlier baselines hold. CE-1
and IB-1 are not built, and no baseline shows them.

### S130 Phase 5 checkpoint (2026-12-16)

**Reported to the user, who confirmed it on 2026-12-16; the rows have left the
record, except the unbuilt CE-1.** The baselines were regenerated once, with cargo-public-api 0.52.0 (the version of the previous baselines) and
the [canonical command](AGENTS.md#baseline-diff-discipline-sprint-67-close), on
`cacc2f7a` plus the working tree, uncommitted. Every changed line traces to an
S130 row, and no line is outside one. The guard
`public_api_check_runs_against_every_baselined_crate` passes on the
regenerated files.

| Crate | Diff | Rows |
|---|---|---|
| types | +63, −25 | IV-1 (19 added, 4 removed, 7 changed); MH-1 (7 added, 4 changed); EL-1 (4 fields removed; 4 readers and 4 setters added, each setter with a production writer); MC-1 (+4); MP-1a (−1); MP-1b (+2); MP-1c (3 added, 2 changed); MP-1d (4 added, 1 changed); MH-1b (−1); R18-1 (−1); SH-2 (+2) |
| typecheck | +1 | MC-1 (`CheckError::ModuleCapacity`) |
| frontend, backend, primitives, intrinsics, platform, exe-bundle | +0 | — |

A changed line counts once in each column: 49 added and 11 removed lines, and
14 changed. Rows with no line, as recorded: LH-1, DG-1, TS-1, RT-1 and RG-1,
which change meaning only, and CE-1, not built in S130. `Type`'s derived `Eq`,
recorded with the types step, is an auto-derived impl the canonical command
omits.

Each delta, its consumers and its three answers are in the
[S130 architecture review](../../sprints/s130-architecture-review.md#3-the-rows). Where
each built row's statement is kept, beside its source rustdoc:

- Rows [IV-1](#the-impl-fixed-trait-variable-row-iv-1),
  [TS-1](#a-retired-slot-is-not-persisted-row-ts-1),
  [RT-1](#a-re-established-trait-publishes-row-rt-1),
  [MP-1 and MP-1a](#module-path-ambiguity-row-mp-1),
  [MP-1b](#super-in-a-module-name-command-row-mp-1b),
  [MP-1c](#a-specs-module-is-a-typed-reference-row-mp-1c),
  [MP-1d](#super-in-a-qualified-reference-row-mp-1d),
  [MH-1](#a-macro-templates-references-row-mh-1) and
  [MH-1b](#a-resolved-variable-has-no-second-name-row-mh-1b) have their own sections.
  Row MH-1a is withdrawn.
- Row EL-1, the error location: [bounded contexts §7](bounded-contexts.md#7-cross-crate-types-cratescranelisp-types).
- Row LH-1, the layout-hash header:
  [platform interface §5.5.4](platform-interface.md#554-the-layout-hash--bind-the-artifact-to-the-live-tables).
- Row DG-1, the release drain: the conventions table and invariant 16 of
  [bounded contexts §4b](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics).
- Row R18-1, synthesised bodies carry their types:
  [concrete boundary §3.1.1](concrete-boundary-type.md#311-signature-driven-targets) and
  [register row R18](safety-invariants.md#4-the-foundational-invariant-register).
- Row MC-1, the capacity refusal, and row SH-2, a deferred rollback:
  [symbol-table lifecycle](symbol-table-lifecycle.md), the slot rules and §5.7.
- Row RG-1, the type gap for an absent member: [resolution gaps](#resolution-gaps).
  Reusing `SymbolTypechecked` was declined: it also changes a meaning, and it drops
  the kind.

### S129 Phase 5 checkpoint (2026-12-12)

**Reported to the user, who accepted it at S129 Phase 5 → 6a on 2026-12-12 ("baselines
equal the approved rows"; [sprint record](../../sprints/archive/sprint-129.md#phase-approvals));
the rows have left the record.** Each row's delta, consumers and three answers are in
the [S129 architecture review](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/s129-architecture-review.md#3-the-rows); the
contract is source rustdoc, the [platform interface](platform-interface.md) and
[bounded contexts](bounded-contexts.md). Where each row's statement is kept:

- Rows SR-1, SR-2 and SR-7, the one representation and its `Option` constants:
  [sum-type representation](#sum-type-representation).
- Rows SR-3 and [SR-3a to SR-3c](#the-platform-wrapper-at-abi-14-rows-sr-3a-to-sr-3c),
  the platform wrapper at ABI 14. Row SR-3 was escalated by `arch` and approved by
  the user on 2026-12-12 (the review's decision D3).
- Rows SR-4 and [SR-4a](#the-backends-classifier-row-sr-4a), the backend's writer and
  classifier.
- Rows [SR-5 to SR-7](#the-intrinsics-reader-and-mints-rows-sr-5-to-sr-8), the
  intrinsics reader and mints, with the change to primitives' trusted base.
- Row UI-1, `Type::unwrap_io`:
  [S129 review §7](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/s129-architecture-review.md#7-audit-r4-typeunwrap_io).
- **Row SR-8 is declined**, in
  [its section](#the-intrinsics-reader-and-mints-rows-sr-5-to-sr-8), and carried by
  [ACT-1143](../../sprints/actions/ACT-1143-linked-runtime-archive-not-stamped-against-the-compiler.md).
  It reopens at Phase H release scoping, on a second policy selectable in one build,
  or on a `--link` failure attributed to an archive older than its compiler.

The baselines were regenerated once, with cargo-public-api 0.52.0 and the
[canonical command](AGENTS.md#baseline-diff-discipline-sprint-67-close), on `43a34ad3`
plus the working tree, uncommitted. Every changed line traces to an S129 row, and no
line is outside one:

| Crate | Diff | Rows |
|---|---|---|
| types | +18, −1 | SR-1 (+15: `SumRepr`, its three cases, its impl and five methods; `SumWord` and its two cases; `SLIST_REPR`; `sum_repr`), SR-7 (+3: `OPTION_REPR`, `TAG_NONE`, `TAG_SOME`), SR-2 (−1: `NULLARY_TAG_THRESHOLD`) |
| intrinsics | +2, −2 | SR-5 (+`Borrowed::classify`, −`Owned::is_nullary_tag`), SR-6 (+`Borrowed::to_owned_as`, −`rc::rc_inc`) |
| backend | +1, −1 | SR-4a (the `HeapCategory::classify` line) |
| platform, primitives, frontend, typecheck, exe-bundle | +0 | — |

- **Rows with no line, as recorded:** SR-3, SR-3a, SR-3b, SR-3c, SR-4 and UI-1. Row SR-8
  is declined and changes nothing.
- **What the baseline cannot show.** `ABI_VERSION` reads 14 and `CACHE_SCHEMA_VERSION`
  reads 44; a baseline does not show a constant's value. The methods of `SumRepr` are
  `const fn`, which the generator does show.
- The guard's cells pass on the regenerated files.

### S128 Phase 5 checkpoint (2026-12-11)

**Reported to the user, who approved S128 Phase 5 → 6a on 2026-12-12; the rows have
left the record.** Each row's delta, consumers and three answers are in the
[S128 architecture review](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/s128-architecture-review.md); its contract
is source rustdoc, the [platform interface](platform-interface.md) and
[bounded contexts](bounded-contexts.md).

| Row | Change | Decided |
|---|---|---|
| TB-1, with TB-1a and TB-1b | The ADT wrapper's tag-or-block view. `construct` with no fields refuses a tag at or above the nullary threshold; a field read checks the block's constructor | the user, 2026-12-11, as one ABI change at version 13; the amendments by `arch` the same day ([review §10](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/s128-architecture-review.md#10-phase-3-rulings-the-platform-interior-2026-12-11)) |
| HR-1, with HR-1a to HR-1d | Release of a value by its type. The field witness compares the whole schema key (HR-1a); intrinsics' `platform_host` module with `register_platform_release` and the linked start's `cranelisp_register_platform_release` (HR-1b); the backend's `compile_platform_releases` (HR-1c); the bundle's force-link line (HR-1d) | the user, 2026-12-11, with ABI 13; HR-1c escalated because it rewords [bounded contexts §3](bounded-contexts.md#3-backend-cratescranelisp-backend) invariant 1 to "one emission path for each kind of body", and approved by the user the same day; the others by `arch` ([review §11](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/s128-architecture-review.md#11-phase-3-rulings-the-host-side-of-row-hr-1-2026-12-11)) |
| VA-1 | The platform's version stamp, read before any call | the user, 2026-12-11, with ABI 13 |
| DS-1 | The `drop_state:` key of `declare_platform!` and the `drop_state` field of `PlatformFn` are removed | the user, 2026-12-11 ([sprint notes, Wave 3 rulings](../../sprints/archive/sprint-128.md#notes)) |
| TT-1 | A compile-time assertion in `cranelisp-types` that `GOT_TABLE_SIZE` does not exceed `NULLARY_TAG_THRESHOLD`. It relates the two constants only and does not bound constructor tags; that property is open at [safety register row R25](safety-invariants.md#4-the-foundational-invariant-register) | `arch`, 2026-12-11, scheduled into S128 by the user the same day |
| TP-1 | Intrinsics and the binary decide a tag or a block by one unsigned comparison, so `Owned::is_nullary_tag` and the public consuming entries change meaning on a negative word only, which no program holds. Primitives keeps no such test: its list walk ends at the `SNil` tag | `arch`, 2026-12-11 ([review §12](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/s128-architecture-review.md#12-phase-5-wave-0-rulings-2026-12-11)) |

The baselines were regenerated once, with
cargo-public-api 0.52.0 and the
[canonical command](AGENTS.md#baseline-diff-discipline-sprint-67-close), on `7f59af95`
plus the working tree, uncommitted. Every changed line traces to an S128 row, and no
line is outside one:

| Crate | Diff | Rows |
|---|---|---|
| platform | +17, −7 distinct (−9 raw) | TB-1 (+14, −5), HR-1 (+1), VA-1 (+2, −1), DS-1 (−1) |
| intrinsics | +4, −1 | HR-1b (+3), VA-1 (+1, −1) |
| backend | +1 | HR-1c |
| exe-bundle | +1, 1 changed | HR-1d (+1), VA-1 (the `cranelisp_init_platform` line) |
| types, frontend, typecheck, primitives | +0 | — |

- **Raw count.** The platform file lists a trait method under the trait and under each
  implementation, so row TB-1's removed `raw_ptr` is five raw lines and three distinct
  ones.
- **Rows with no line, as recorded:** HR-1a, TB-1a, TB-1b, TT-1 and TP-1.
- **Renderings the baseline cannot show.** `HostCallbacks::release` and
  `PlatformManifestEntry` are `extern "C"` in source, the second also `unsafe`; the
  generator drops a function-pointer type's ABI and safety. `ABI_VERSION` reads 13; a
  baseline does not show its value.
- The guard's cells and `facade_pif_rows` pass on the regenerated files.

### S127 Phase 5 checkpoint (2026-12-10)

**Reported to the user; the rows left the record at the S128 close, 2026-12-12.** The
baselines were regenerated once, with cargo-public-api 0.52.0, on `66561a42` plus the
working tree, and committed at `dd0f3459`. Every changed line traces to a row, and no
line is outside one:

| Crate | Diff | Rows |
|---|---|---|
| types | +12 | AC-1 (+9), SH-1 (+3) |
| frontend | +1, −2 | NL-1 |
| typecheck | +1, −19 | OV-1 (+1), TE-1 (−19) |
| platform | +1 | HF-1 |
| backend, primitives, intrinsics, exe-bundle | +0 | — |

Rows that change meaning only (the gap module, SM-1, VS-1, IC-1, IS-1) show no
line, as recorded. `CACHE_SCHEMA_VERSION` reads 43; a baseline does not show its
value. The guard's two cells pass on the regenerated files.

Where each row's statement is kept:

- Rows [AC-1](#the-access-rule-row-ac-1), [SM-1](#declarations-before-the-child-row-sm-1),
  [SH-1](#an-impl-shell-is-published-with-its-cluster-row-sh-1),
  [OV-1](#overlap-at-registration-row-ov-1),
  [NL-1](#the-compilation-nesting-limit-row-nl-1),
  [IC-1](#impl-coherence-at-the-shell-key-row-ic-1),
  [IS-1](#impl-shells-are-not-snapshot-content-row-is-1) and
  [HF-1](#the-host-free-callback-row-hf-1) have their own sections.
- The gap module: [resolution gaps](#resolution-gaps).
- Row TE-1, typecheck's table guards made `pub(crate)` (typecheck −19):
  [S127 review §4.3](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/sprints/s127-architecture-review.md#43-row-te-1--typechecks-table-guards-leave-the-public-surface).
- Row VS-1, the built-in `Vec` declares its one type parameter:
  [typecheck traits, step 2](../typecheck/traits.md#registration-pipeline).

### S126 Phase 5 checkpoint (2026-12-03)

**Reported to the user, who approved S126 Phase 5 → 6a on 2026-12-03 ("PF-1 amended
and reported … API guard green"; [sprint record](../../sprints/archive/sprint-126.md#phase-approvals));
the rows have left the record.** The approval covers the rows in the table below and
row PF-1. It does not cover the ADT layout edge or row PF-2, which stay in
[the record](#approved-changes-not-yet-in-source-s124). Each row's statement is kept
in its own section, beside its source rustdoc; rows DQ-1 and DQ-2 share
[one](#the-driver-returns-quiescent-row-dq-1).

Every baseline was regenerated from the working tree with cargo-public-api 0.52.0 and the
[canonical command](AGENTS.md#baseline-diff-discipline-sprint-67-close). Two baselines
moved: intrinsics −42/+54 and types −2/+2. Backend, frontend, typecheck, primitives,
platform and exe-bundle moved +0. Every changed line lies in an approved row, and every
row's expected effect is in the diff.

| Row | Expected | Actual |
|---|---|---|
| B18 | intrinsics: 12 removed, 29 added, 20 changed | as listed in [the row's baseline](#consumers-schema-and-baseline); the four collect entries and the swap line appear in the shapes rows TR-2 and TR-3 gave them |
| TR-1 | intrinsics +2 | `DescriptorKind::Io = 8` at `trace::` and `trace_format::` |
| TR-2 | intrinsics +2, 5 changed | `TraceForm` and `cranelisp_trace_begin() -> TraceForm` added; the swap and the four collect entries take `TraceForm` first |
| TR-3 | +0 beyond TR-2 | the swap line ends `*const *const u8, *mut *const u8) -> SavedGot` |
| SL-1 | intrinsics −7 | `HeapString`, `header`, `len`, its `impl`, `DATA_OFFSET`, `LEN_OFFSET`, `payload_size` removed |
| PN-1 | intrinsics −3 | `runtime_panic`, `PANIC_REPORT_PREFIX`, `PANIC_EXIT_STATUS` removed |
| SD-1 | intrinsics +1 | `pub fn panic::install_trap_handlers()` |
| TM-1 | types −2 | `Expr::Trace::modules` and `MonoExpr::Trace::modules` removed |
| WO-1 | types +2 | `SymbolTable::record_written_origin(&mut self, Symbol, Span)` and `written_origin(&self, &Symbol) -> Option<Span>` |
| String read edge, RP-1, PR-1, DQ-1, SP-1, TG-1 | +0 | +0; the `cranelisp_run_program` and `build_isa` lines are unchanged |
| DQ-2 | no baseline | `src/scheduler.rs`: `wait_execution_ready` replaces `wait_cached_loads_settled`; `ModulePool::is_in_flight` is `pub(crate)` |

- **Row PF-1, reported separately.** It was decided after this regeneration and
  amended at review. Once the amended shape was built, every baseline was regenerated
  again with the same tool and command. Backend moved −2/+6/1 changed, exactly the
  lines the row names: `CompilationArtifacts::clif_ir` and `::code_size` removed;
  `CompilationArtifacts::functions`, `pub struct cranelisp_backend::FunctionArtifacts`
  with no field lines, one `impl cranelisp_backend::FunctionArtifacts` line and the
  `clif_ir`, `code_size` and `jit_address` accessor lines added; the `produce_disasm`
  line's second parameter is `&cranelisp_backend::FunctionArtifacts`. Every other
  baseline was identical to its regeneration above. The amended row had first stated
  +5. It named six lines, and the count was corrected to them.

- **Count.** B18's −32/+49, with TR-1 +2, TR-2 +2, SL-1 −7, PN-1 −3 and SD-1 +1, gives
  −42/+54, the intrinsics diff exactly.
- **A rendering the baseline cannot show.** `vec_runtime::ElemFn` is
  `extern "C" fn(i64) -> i64` in source and appears as `fn(i64) -> i64`: the generator
  drops a function-pointer type's ABI. The source and its rustdoc are the contract.
- **Changes the baselines cannot show.** `CACHE_SCHEMA_VERSION` went from 37 to 42 in
  five steps: SP-1 (38); B18, TR-1, TR-2 and TR-3 (39); RP-1 (40); PN-1 (41); TM-1 and
  WO-1 (42). The changes of meaning of SP-1, PR-1, DQ-1 and RP-1 are carried by rustdoc,
  bounded contexts and the declaration rows.
- **Bounded-contexts change for the user.** BC §4b invariant 13 is restated as "a fault
  ends the process" (row PN-1). Beyond the row it states that a compiler defect detected
  outside intrinsics ends the process without the terminator's report: the emitted match
  fallthrough traps, and primitives' unknown-tag arm aborts.
- **ACT-1111** is delivered by rows B18, TR-2 and TR-3: no intrinsics entry takes a value
  with a run-time description of its own type, and the remainder of its part 4 is
  carried by ACT-0959.

### S124 checkpoints

**Phase 5 checkpoints (2026-11-20).** Each used cargo-public-api 0.52.0 and the
[canonical command](AGENTS.md#baseline-diff-discipline-sprint-67-close) of its format.

- **Functional rows, old format (`ee65d9aa`).** Every line lay in an approved row. The
  user confirmed the diff on 2026-11-20.
- **Row B16 (`c9f573e0`).** The types baseline gained the one approved line, in the old
  format. Every other baseline moved +0.
- **Format contraction, row K11-a.** The seven baselines were regenerated from one tree
  with `--omit auto-trait-impls`. The diff adds and changes no line. Each removed line
  is a generated implementation of `Send`, `Sync`, `Freeze`, `Unpin`, `UnsafeUnpin`,
  `UnwindSafe` or `RefUnwindSafe`, positive or negative.

  | Crate | Lines removed | Distinct lines | Explicit `Send`/`Sync` rows kept |
  |---|---|---|---|
  | types | 971 | 971 | 2 (`GotTable`) |
  | backend | 141 | 122 | 6 (`Code` at two paths, `GotEvent`) |
  | intrinsics | 91 | 70 | 0 |
  | typecheck | 70 | 70 | 0 |
  | frontend | 14 | 7 | 0 |
  | platform | 194 | 194 | 2 (`PlatformFn`) |
  | primitives | 0 | 0 | 0 |

  A baseline lists a re-exported item at each of its paths, so lines exceed distinct
  lines where a crate re-exports a type; the guard's drift summary counts distinct
  lines.

**Phase 6b checkpoint (2026-11-20, read at `23448d9c`).** Read from the committed
baselines and `git diff 3e39a647 HEAD`; no baseline was regenerated for the
checkpoint.

- **Row B17.** `crates/cranelisp-intrinsics/public-api.txt` changed one line at
  `ecae99c9`, the line the row predicted. `dev`(intrinsics) regenerated it in the
  implementing change-set, and that is the phase's one regeneration.

  ```text
  -#[no_mangle] pub c fn cranelisp_intrinsics::trace::cranelisp_collect_trace() -> i64
  +#[no_mangle] pub c fn cranelisp_intrinsics::trace::cranelisp_collect_trace(i64, i64) -> i64
  ```

- **Every other baseline moved +0.** No line lies outside an approved row.
- **A change the baselines cannot show.** `cranelisp_backend::cache::CACHE_SCHEMA_VERSION`
  is a public constant whose baseline line carries its type and not its value. Its
  value went from 35 to 36 at `3c5e41ca`, as row B17 required. No consumer in another
  crate reads the number as a literal; the effect is that every cache written before
  the commit is refused and rebuilt.
- **Surfaces outside the guard at this checkpoint.** No file of the root crate
  or of `cranelisp-exe-bundle` changed in the phase.
- **Left in the record:** the gap-module row, which is not scheduled.
- **Not confirmed by the user (2026-11-22).** The user did not confirm row B17's line
  and directed typed entries; row B18 is the response. The line stands in source and
  in the baseline, unconfirmed, until row B18's work.

**Phase 7 checkpoint (2026-11-22, read at `d4e930a7`).** No baseline line and no file
under `crates/*/src` or `src/` changed after the Phase 6b checkpoint. Two rows stay in
the record: the gap-module row, not scheduled, and row B18, carried.

### An error's position is fixed in its text (row EL-2)

**Approved by `arch`, 2026-12-16, as amended. Built in types and the binary,
uncommitted.** The need is user ruling
Q-0062 B: a presented span counts Unicode scalar values (REPL §5.1). The design, its
source census and the rejected alternatives are
[the S130 binary band §17](../int/s130-src-defects.md#17-a-presented-span-counts-unicode-scalar-values-q-0062-b).
`arch` read `crates/cranelisp-types/src/error.rs`, the source of `MacroInvokeError`, the
types baseline and the callers named below on 2026-12-16.

**The delta, in `cranelisp-types`.**

- **Added:** `CranelispError::locate_in(&mut self, file: Option<&Path>, text: &str)`.
  It fixes the error's position against the text its span counts from.
  - It changes nothing when the span is `Span::SYNTHETIC`, or when the position is
    already fixed: the first text wins.
  - Otherwise it records together the 1-based line and column range and the span in
    scalar values, and sets the location's file to `file`, replacing or clearing the
    one it held. Lines, columns and the scalar span count scalar values; the end is
    exclusive.
  - The conversion is total. An offset inside a character rounds outward, the start
    down and the end up; an offset past the text takes its end.
  - It reaches the location of every variant, `PlatformError`'s included, by a match
    with no wildcard arm.
- **Removed:** `ErrorLocation::set_line_col`. `line_col()` then answers `Some` exactly
  when the position is fixed.
- **Changed meaning:** each arm of `CranelispError`'s `Display` that prints a span
  prints the scalar span of a fixed position, and the byte span otherwise.
  `MacroInvokeError`'s `Display` prints no span; its `span` fields stay.
  ([Row ME-1](#the-macro-execution-trait-leaves-row-me-1) moved that type, with this
  rule, to the binary.)
- **Interior, with no line.** The location's private detail holds the line and column
  range and the scalar span as one optional value, so neither exists without the
  other. The scalar span is a private type of its own, not a `Span`: `Span` stays a
  byte range in every public position
  ([Principle 20](principles/20-model-invariants-by-representation.md)).

**The amendment.** `design`(int) proposed `resolve_in`. In this crate and its consumers
"resolve" means name resolution: `ResolutionGap` is in the same file, and typecheck has
`scope_resolve_in`. The operation locates an error in a text, so it is `locate_in`.
Nothing else in §17.6 changes.

**Producers and consumers.**

- The binary is the one caller of `locate_in`, through the private text value of band
  §17.3. Frontend, typecheck, backend and platform construct errors and do not call it.
- `set_line_col` has one production caller, `src/process_form.rs` in
  `reanchor_expansion_diagnostic`, which clears a value no production code sets. Its
  other callers are the types crate's own tests.
- `MacroInvokeError`'s text is embedded by the binary's expander in a `MacroError`
  located at the same span. No test outside the types crate matches the removed words.

**The three questions, for `cranelisp-types`.**

- *Bounded context: yes.* The crate owns the error, its location, its `Display` and
  `Span`. The operation sits beside the enum it matches over, and both parameters are
  data the error cannot reach. No dependency is added
  ([Principle 15](principles/15-facade-types-live-with-behavior.md)).
- *Simple API: yes.* One operation fixes a position, and it replaces the binary's
  `derive_line_col` and its file read at presentation. No second path remains:
  `set_line_col` goes in the same row.
- *Strongly typed: yes, with one residual.* Line, column and scalar span are set
  together or not at all, by representation.
  - *Residual: `ErrorLocation::span` is a public field*, so code can write the byte
    span of a fixed location and leave its scalar span stale. Three sites write it
    (`src/process_form.rs`, and two in typecheck's `traits/default_copy.rs`), each
    before any text is applied. Grade: asserted. Falsifier: a presented span that
    disagrees with its line and column. Closing it by making the field private touches
    about a hundred readers and is not in this row.
  - *Residual: an error presented before its position is fixed prints bytes.* The band
    grades it asserted and names its falsifier (§17.5).

**No schema, ABI or cache step.** No persisted type holds a `CranelispError` or an
`ErrorLocation` (searched 2026-12-16), and no cached artifact holds an error's text.

**Baseline and report.** Expected: types +1 (the `locate_in` line), −1 (the
`set_line_col` line); every other baseline +0.

- The S130 Phase 5 baselines were regenerated and confirmed on 2026-12-16, before this
  row. They are not regenerated in the implementing change-set.
- From the types step landing, [the guard](AGENTS.md#baseline-diff-discipline-sprint-67-close)
  reports the types baseline's drift: exactly those two lines. It is an expected
  maintenance red until the regeneration, and `qa` lists it as one.
- The types baseline is regenerated once, at the checkpoint where the user accepts the
  late wave that builds this row. `arch` compares the diff with this row and reports it
  to the user there, with the ADT layout edge and row PF-2. The row leaves the record
  when the user confirms that report.

**Build order.**

1. The types step, with band §17.7 rows 1 to 3, read with this section: the name is
   `locate_in`; row 2 also holds that `line_col()` is `None` before and `Some` after,
   that a `None` file clears a held one, and that a synthetic span leaves the file
   alone. The crate's two tests of `set_line_col` are rewritten over `locate_in`.
2. The binary step, as one change-set (rows 4 to 10).

- The binary's one `set_line_col` call stops compiling at the types step. Deleting it
  changes no behaviour, so it lands first or with the types step, as `sprint`
  sequences; the workspace then builds between the two steps, and `Display` prints
  bytes as today until the binary step.
- With the types step, `ErrorLocation`'s rustdoc and
  [bounded contexts §7](bounded-contexts.md#7-cross-crate-types-cratescranelisp-types)
  state the fixed position.
- **Module evidence, types step.** Twelve rows in
  `crates/cranelisp-types/src/error/tests.rs` and one for `MacroInvokeError`, now in
  `src/expander.rs`. Ten of
  the thirteen were red against a no-op `locate_in` and the old macro text. Five planted faults were
  each caught and reverted: `Display` printing bytes, a later text moving a fixed
  position, a synthetic span located, the start rounding up, and the file not taken
  from the text. The ASCII twin stays green under each.

### A table names its own GOT symbol (row GS-1)

**Approved by `arch`, 2026-12-16. In source in types, primitives, backend and the
binary, uncommitted; not reported.** `arch` read the backend and binary steps in
source on 2026-12-17 and ran no build: every site asks the table, the backend's
forward is gone, and no caller names the removed function.

**After Q-0065 (user, 2026-12-16, verbatim: "platform is an illegal name for a
module").** No source module lies under `platform.`, so the measured collision below
is now a refused program, and the row is finished as approved.

- **What the row still closes.** A root module may be named `platform-x` or
  `platform_x`. Under the old mint `platform-x` took `__cranelisp_got_platform_hx`,
  the export of a platform named `hx`, and `platform_x` took the export of one named
  `_x`. Language §8.9.3's ruling of 2026-11-15 requires these kept apart with no name
  restriction. The escape's `platform` rule does that for every platform name.
- **Nothing becomes simpler.** A path test would again tell a platform from a source
  module, but only while the refusal holds on every route by which a module gets its
  name. The table's answer does not depend on it: an exported slab's symbol comes
  from its export, at the one place the slab is wrapped. Returning to a function over
  the path would also undo two built steps for no surface saved. The battery keeps
  its rows over paths under `platform`: the mint is total, and they hold whether or
  not a program can spell such a module.
- **The cache step stands.** A root module named `platform-x` or `platform_x`, and
  its importers, change symbol.

**The fault.** `got_data_symbol_name` decided from the path's `platform.` prefix that a
module is a loaded platform, and joined such a path with `_`. A source file under a
`platform` directory is an ordinary module (language §8.1.2), so `platform/a_b.cl` and
`platform/a/b.cl` take one symbol, `__cranelisp_got_platform_a_b`. Binary `design`
measured it on 2026-12-16
([binary band §7.4](../int/s130-src-defects.md#74-follow-up-a-platform-is-recognised-by-the-session-px1)):
their results sum to 6 for 43 under `--run`, and `--link` stops on a duplicate symbol.
Language §8.9.3 carries the user's ruling of 2026-11-15: colliding encodings are kept
apart, with no new restriction on a source name. A path cannot say which kind of
module it names; the table can.

**The mechanism.** A module's GOT symbol is a fact of its table.

- **A table built over an exported slab answers that export's symbol.** These are the
  `primitives` table and each loaded platform's table. `GotTable::with_static_backing`
  takes the symbol with the slab, so a static backing cannot exist without one. The
  caller passes the name it exported or loaded the slab by: primitives the literal
  beside its `export_name`, the binary the name it looked up in the library.
- **Every other table answers the escape of its path.** The escape is the present one,
  with no carve-out, and one more rule: a path that begins `platform` followed by a
  character that is not ASCII alphanumeric writes its first character as `_u000070`.
  - No escaped path then begins `platform_`, and every platform export does. The two
    sets are disjoint for every platform name.
  - The escape stays decodable, so it stays injective. A purely alphanumeric path is
    still a fixed point.
  - `platform/a_b.cl` and `platform/a/b.cl` take `_u000070latform_da__b` and
    `_u000070latform_da_db`.

**The delta, in `cranelisp-types`.**

- **Added:** `SymbolTable<C, L>::got_data_symbol(&self) -> LinkerSymbol`.
- **Removed:** `got_data_symbol_name(&ModuleFullPath) -> String`.
- **Changed:** `GotTable::with_static_backing(&'static [AtomicPtr<u8>; GOT_TABLE_SIZE],
  LinkerSymbol) -> Self`.
- **Interior, with no line.** The static case of the table's backing holds the slab
  and the symbol together.

**Producers and consumers.**

- **Backend:** seven production sites name a GOT symbol, and each holds the table or
  the map it is in ([per-module GOT §5.1](../backend/per-module-got.md#51-the-sites),
  read in source by `design`(backend) on 2026-12-16). Five are in codegen: the
  selected overload arm's call, the direct call, the poll effect's load, the function
  value and the trace swap. The other two are the JIT's registration and the
  definition of a module's own symbol in its object. An extern primitive has no site
  of its own. A missing table is a codegen error. The crate's private forwarding
  function goes.
- **The cache linker reads the prefix.** `crates/cranelisp-backend/src/cache/linker.rs`
  recognises a GOT atom by `__cranelisp_got_`, so an object's own slab never shadows
  the live one. Every symbol this row mints keeps the prefix, and a static backing's
  symbol must carry it: `with_static_backing`'s rustdoc states that as a caller
  obligation, and both callers pass a name that has it.
- **Primitives:** passes `__cranelisp_got_primitives` to `with_static_backing`.
- **The binary:** passes the looked-up name at `src/platform.rs`, and asks the table in
  `src/worker.rs::session_linker` and `src/exe.rs`.
- **Platform crate and platform authors:** nothing changes. The exported name,
  `ABI_VERSION` and every built platform library stand.

**The three questions, for `cranelisp-types`.**

- *Bounded context: yes.* The table owns its path and its backing, and the method
  takes no parameter. The naming scheme stays in the one crate its two consumers
  share. No dependency is added.
- *Simple API: yes.* One path to a table's symbol replaces a function a caller could
  give any path. No caller decides whether a module is a platform
  ([Principle 24](principles/24-resolve-once.md),
  [Principle 19](principles/19-no-module-privileged-by-name.md)).
- *Strongly typed: yes.* A source module cannot take a platform's symbol, because the
  symbol comes from the backing. The result is a `LinkerSymbol`, as
  [the identifier vocabulary](#string-newtypes) requires.

**Effects.**

- **Cache: `CACHE_SCHEMA_VERSION` +1**, in backend's step. The symbol changes for every module whose
  path begins `platform` followed by a character that is not ASCII alphanumeric: a
  module under `platform`, and a root module such as `platform_x` or `platform-x`.
  A cached object of one, or of its importer, holds the old symbol. No other module's
  symbol changes. Binary band §7.4 shares this step if it is built in this row's binary step:
  the workspace does not build between the types step and the binary step, so no
  compiler exists that writes a cache at the new version without both changes. Built
  as a separate change-set, §7.4 takes its own step.
- **Platform ABI: none.**
- **Linked executables:** a platform's symbol is unchanged and still resolves against
  the platform library. A module whose symbol changes defines and imports its new
  symbol in the same link. An executable is relinked from source, so none is stale.

**Register row R4.** The recorded residual closes with the build: a platform name that
begins `d`, `h`, `u` or `_` can no longer meet a source module's image. Its recorded
close, loader-side validation of platform names, is withdrawn: the ruling of 2026-11-15
forbids a new name restriction.

**A platform beside a source file of its path.** A loaded platform `x` and a source
file `platform/x.cl` would name one module path. Q-0065 decides it: the source file is
refused, so one path has one table.

**Baseline and report.** Expected: types +1, −1 and 1 changed; every other baseline +0.
It is regenerated and reported with [row EL-2](#an-errors-position-is-fixed-in-its-text-row-el-2),
at the checkpoint where the user accepts the late wave, or at the Phase 5 checkpoint of
the sprint that builds it.

**Build order.** Types, then primitives, backend with the cache step, and the binary.
The workspace does not build until the binary step.

- **The battery comes back first.** The types crate has no test of the mint: its
  round-trip battery left `crates/cranelisp-types/src/module/tests.rs` at `992cb595`
  (S121 close), and four backend cells that reach the mint through the forward are
  its only direct tests. This row deletes those four. So the types step first
  restores the battery against the present function, in the types crate, and runs it
  green: a decoder that inverts the escape, the round trip over a path corpus, the
  `a.b` against `a_b` pair, the alphanumeric fixed points with the `primitives`
  literal, the `_entry` sentinel, and the `__cranelisp_got_` prefix on every answer.
  Two rows over paths under `platform` are red there, and they are the row's
  red-first evidence. The mint changes only after that.
- **Types rows, with the change:** two paths under `platform` that differ only in `_`
  against `.` take different symbols; no escaped path begins `platform_`, over the
  battery's corpus with `platform`, `platform.x`, `platform_x`, `platform-x` and
  `platformx`; a static-backed table answers the symbol it was given whatever its
  path; the `primitives` table answers its export literal.
- **Detection proofs:** restoring the carve-out fails the first row; dropping the new
  escape rule fails the second; a planted non-injective escape fails the round trip.
- **Module evidence, types step.** Eleven rows in
  `crates/cranelisp-types/src/module/got_symbol_tests.rs`. The battery of seven ran
  against the old function first: five green, and the two `platform` rows red. Four
  planted faults were each caught and reverted: the carve-out restored, the new
  escape rule dropped, a non-injective escape, and a table that ignores its export.
- **Primitives step built** (2026-12-16): it passes its export literal to
  `with_static_backing`.
- **What stopped compiling at the types step, as predicted.** Primitives: its
  `with_static_backing` call.
  Backend: the forward in `compiler/resolution.rs`, through which its five codegen
  sites and its object definition reach the mint, the JIT's import, and the four
  cells that test the mint. The binary: `src/platform.rs`, `src/worker.rs` and
  `src/exe.rs`. Frontend, typecheck, intrinsics and platform build.

### The value an evaluated turn cannot decide (row UV-1)

**Approved by `arch`, 2026-12-17, as amended. Built, uncommitted.** The need and the design are
[typecheck traits §7.0.9, "A call entered at the prompt"](../typecheck/traits.md#a-call-entered-at-the-prompt),
with row EX1: `(e 3)` at the prompt, for `(defn e [x] [])`, gives an internal compiler
error and must be the spec §3.11 ambiguous type. `arch` read
`crates/cranelisp-typecheck/src/result.rs`, the typecheck baseline and the binary's
readers of `unresolved_dispatch` on 2026-12-17. No build was run.

**The delta, in `cranelisp-typecheck`.**

- **Added:** the field `CheckResult::undecided_value: Option<Span>`.
  - *Meaning.* `Some(span)`: the wrapped expression holds, at `span`, a value whose
    type holds a variable, and typecheck did not refuse it, because a query may still
    show its type. An evaluated turn must refuse it as the §3.11 ambiguous type.
    `None` for every other check, a module's and a definition's included.
  - *Producer today.* The application at the wrapper's root whose recorded type is not
    concrete, with the two exceptions the design names: a constructor callee, and an
    unresolved return dispatch, which has its own record.
- No other item changes.

**The amendment.** `design`(typecheck) proposed `undecided_call`. The design already
says the field's meaning would widen to "the undecided value" under Q-0072 A, where
the scan records its verdict in it. A field named for its first producer would then be
renamed, which is a removed and an added line. Under the meaning above, either ruling
changes which values the producer records and not what the field says. Nothing else in
the design changes.

**Whether the existing carrier should hold it: no.**
`CheckResult::unresolved_dispatch` is a list of `UnresolvedDispatchSite`, and each
site requires the trait method's name and the reason its dispatch is unresolved. The
call `(e 3)` is no dispatch, and a call whose head is an expression has no name. It
would enter that record only through a placeholder.

- *The better shape is larger and is not in this row:* one list of undecided sites as
  a sum over both facts. It renames a field the binary threads through about forty
  sites. It reopens if a third such fact appears, or if Q-0072's ruling needs the
  type to travel in the result.

**Producers and consumers.**

- **Typecheck** is the one producer, in the check of the REPL's wrapper.
- **The binary** is the one consumer. It constructs `CheckResult` by name in
  `src/eval.rs`, so the new field stops that site compiling until it is carried. The
  evaluated turn refuses a recorded value before code generation, beside its read of
  `unresolved_dispatch`. `/type` does not read the field. The batch `main` gate does
  not either: a definition's body is scanned and refused in typecheck.

**The three questions, for `cranelisp-typecheck`.**

- *Bounded context: yes.* Typecheck cannot know whether an expression is evaluated or
  queried, so it records the fact and the binary applies it, as for an unresolved
  dispatch ([Principle 19](principles/19-no-module-privileged-by-name.md);
  [bounded contexts §2](bounded-contexts.md#2-typecheck--cratescranelisp-typecheck)).
- *Simple API: yes.* The field replaces no path and duplicates none: the dispatch
  record cannot state this fact. The binary uses the span as given.
- *Strongly typed: yes.* At most one value is recorded for one wrapper, and the type
  says so. The field has one meaning from its one producer.

**No schema, ABI or cache step.** `CheckResult` is not persisted and the wrapper is
never stored.

**Baseline and report.** Expected: typecheck +1,
`pub cranelisp_typecheck::CheckResult::undecided_value: core::option::Option<cranelisp_types::span::Span>`;
every other baseline +0. It is regenerated once and reported with rows
[EL-2](#an-errors-position-is-fixed-in-its-text-row-el-2) and
[GS-1](#a-table-names-its-own-got-symbol-row-gs-1), at the checkpoint where the user
accepts the late wave.

**After Q-0072.** Under B nothing here changes: the query refuses a recorded value.
Under A the producer also records the scan's verdict, within the meaning above. A
second field, for a type that the table cannot hold, returns to `arch`.

### A written function's docstring (row DS-1)

**Approved by `arch`, 2026-12-17. Built in types and the binary, uncommitted.** The need is cell AG4's several-signature
leg, red, in `tests/agent.rs`
([S130 evidence delta §13.45](../../tests/plan/s130-evidence-delta.md)): `set-doc` on
`(defn idf "Old." ([:primitives/Int x] x) ([:primitives/Bool x] x))` is refused.
Grade C, older than S130. `arch` read the setter, `OverloadedCallable`, the binary's
`docstring_target` and `src/save/document_edit.rs` on 2026-12-17. No build was run.

**Why types must change.** A function written with several signatures is one
`Decl::Overloaded` binding under its base name, and its record already holds the
declaration's docstring. The table gives no mutable access to a binding, by design,
and its one docstring operation refuses every binding that is not a plain callable.
The binary cannot set the field by any other path.

**The delta, in `cranelisp-types`.**

- **Renamed:** `SymbolTable::set_plain_callable_docstring` to
  `SymbolTable::set_function_docstring`, signature unchanged:
  `(&mut self, &Symbol, String) -> Result<(), LifecycleError>`.
- **Change of meaning:** `name` must be the canonical local binding of a written
  function, which is a plain callable or an overloaded declaration.
  - For an overloaded declaration it replaces `OverloadedCallable::docstring` and
    records one symbol mutation. No arm, slot, candidate or lifecycle state changes.
  - Every present refusal stands: a missing binding, a candidate-only spelling, a
    binding that is not a function, and a callable of any other origin.
  - As built, the refusal of a callable of another origin names what was expected as
    "written function", where it said "plain callable".
- No other item changes.

**One operation, not a second setter.** The caller holds a name and a text. Which
record shape lies under the name is the table's knowledge. A second setter would
make the binary choose between two by reading the declaration, which is the decision
the table already makes.

**Producers and consumers.** The binary is the one consumer.

- `DocumentEdit::apply` in `src/save/document_edit.rs` calls the setter. Three unit
  tests in `src/save.rs` name it.
- `src/save.rs::is_written_function` admits `PersistedKind::Family`, so
  `docstring_target` in `src/agent/pull.rs` stops refusing.
- The file edit finds the docstring by the form's shape, the string after the name.
  A several-signature form has that shape. This is read from source and not run;
  AG4's leg decides it.

**The three questions, for `cranelisp-types`.**

- *Bounded context: yes.* The table owns each binding and admits each mutation by a
  named operation
  ([symbol-table lifecycle](symbol-table-lifecycle.md)). Documentation of a
  declaration it holds is within that.
- *Simple API: yes.* One operation states "the docstring of this written function".
  The count of public operations does not change.
- *Strongly typed: yes.* The docstring is the declaration's own field in both
  shapes. No access to a binding is opened, and a name that is no written function
  is refused with the existing error.

**No schema, ABI or cache step.** The field is already in the stored record. Changing
a docstring already changes no cached artifact for a plain function, and the same
holds here.

**Evidence for the types step,** in `crates/cranelisp-types/src/module/tests.rs`,
2026-12-17:

- `function_docstring_replaces_an_overloaded_declarations`, with and without a prior
  docstring: red against the old setter (`NotCallable`), then green. The binding, its
  candidates and the table's retired slots are otherwise unchanged, and one revision
  is recorded.
- `function_docstring_refuses_a_trait_method`: green before and after, as a refusal
  that stands. The four present rows for a plain callable pass under the new name.
- Three planted faults were each caught and reverted: no revision recorded, any
  callable accepted, an overloaded declaration refused.
- A constructor's refusal has no row of its own: the present row refuses a primitive,
  which takes the same arm.

**Baseline and report.** Expected: types +1, −1, the setter's line under each name;
every other baseline +0. It belongs in the one regeneration, reported with rows
[EL-2](#an-errors-position-is-fixed-in-its-text-row-el-2),
[GS-1](#a-table-names-its-own-got-symbol-row-gs-1) and
[UV-1](#the-value-an-evaluated-turn-cannot-decide-row-uv-1).

**When built,** [symbol-table lifecycle](symbol-table-lifecycle.md) names the setter
and its two accepted shapes; `arch` updates it with the types step.

### An implementation's record says which methods it inherits (row WI-1)

**Approved by `arch`, 2026-12-17. Built in types and typecheck, uncommitted.** The need and the design are
[typecheck traits §3.10](../typecheck/traits.md#310-a-new-default-is-refused-when-a-live-implementation-could-not-inherit-it),
with cell RT2: a re-entered trait must be refused when a loaded implementation that
inherits a changed default could not inherit the new one. `arch` read
`WrittenTraitImpl`, its constructor, its readers and the types baseline on
2026-12-17. No build was run.

**Why a stored fact.** `WrittenTraitImpl::methods` and the shell's list name written
and inherited methods alike. The record is what a restart restores, so a fact held
only in a session would be absent for the implementations the ruling names. Typecheck
decides the fact once, in `prepare_trait_impl`, and it travels with the record.

**The delta, in `cranelisp-types`.**

- **Added:**
  - `pub struct ImplMethod { pub name: Symbol, pub source: ImplMethodSource }`
  - `pub enum ImplMethodSource { Written, Inherited }`
  - Both derive `Debug`, `Clone`, `PartialEq`, `Eq`, `Serialize` and `Deserialize`;
    the enum is also `Copy`. Neither is `#[non_exhaustive]`: a third source must stop
    its readers compiling.
- **Changed:** the field `WrittenTraitImpl::methods`, from `Vec<Symbol>` to
  `Vec<ImplMethod>`, in the same order.
- **Changed:** the fourth argument of `WrittenTraitImpl::new`, likewise.
- *Meaning.* `Inherited`: the method's body is a copy of the trait's default, made
  because the `impl` form did not write the method. `Written`: the form wrote it, a
  macro-written method included.
- No other item changes. `ImplShell::methods` stays a list of names; the crate compares
  and copies names through a private reading of the record.

**One list, not a second.** A second list `inherited: Vec<Symbol>` can name a method
the record does not have, and a record decoded without it would read as "none
inherited". With one list neither state can be written, and a record of the old shape
does not decode.

**Producers and consumers.**

- **Typecheck** is the one producer, in `prepare_trait_impl`, and the one reader of
  `source`, in §3.10's check.
- **Types** reads names only: record validation, shell staging and enrolment.
- **The binary** reads only whether the list is empty
  (`src/process_form/cache_restore.rs`). It, the backend and typecheck construct the
  record in tests and fixtures, which change with the constructor: about twenty sites.

**The three questions, for `cranelisp-types`.**

- *Bounded context: yes.* The record is already the one published and persisted
  carrier of what an `impl` settled, its binding included
  ([trait-impl cache carrier](trait-impl-cache-carrier.md)). This is one more such
  fact, from the same producer.
- *Simple API: yes.* No item is added to the record and none to the table. The
  alternative asked the binary for the authored form, which makes typecheck depend on
  text for a fact it decided.
- *Strongly typed: yes.* Each method has exactly one source, a source cannot name a
  method outside the list, and the source is a two-case type and not a flag.

**Schema.** The stored record's shape changes. `CACHE_SCHEMA_VERSION` 50 covers it
only while that step is uncommitted and the types step lands in the same commit;
otherwise it steps again. A cache written earlier in this build at 50 holds the old
shape, which fails to decode and is not misread. In-repo schema fixtures that hold a
written implementation are regenerated by `test`. No `ABI_VERSION` step.

**Evidence for the types step,** in `crates/cranelisp-types/src/module/tests.rs`,
2026-12-17:

- `written_impl_record_of_the_old_method_shape_does_not_decode`: red against the old
  record, then green.
- `written_impl_record_keeps_each_methods_source_through_serialisation` and
  `a_methods_source_distinguishes_records_and_not_their_shells`: new with the types,
  so they had no red run. The second enrols a written and an inherited record and
  finds one shell.
- A planted fault, a shell's method names never compared, is caught by the present
  row `restore_refuses_another_module_and_keeps_the_stale_error_for_its_own`.
- *Sites left,* by a workspace check: the producer at
  `crates/cranelisp-typecheck/src/traits/impl_check.rs:511`; typecheck's tests at
  `checker/tests.rs:1109`, `infer/tests.rs:296` and `traits/dispatch/tests.rs:118`
  and `:693`; the backend's at `cache/serialize/tests.rs:671`. The binary was not
  reached by the check; by search its four are `src/session_v4/types.rs:822`,
  `src/repl/mod.rs:1373` and `src/save.rs:2361` and `:2546`.

**Whether a restored fact is ever read** (asked by `qa`,
[S130 evidence delta §13.198](../../tests/plan/s130-evidence-delta.md); answered by
`arch` on 2026-12-19, by reading, nothing run).

- *The reader.* The trial reads the writer's live table
  (`crates/cranelisp-typecheck/src/traits/inheritance.rs::live_inheritors`). A cache
  hit installs that table as stored. So the question is whether a writer can be
  restored and stay unrebuilt until a cluster of the trait's home is checked.
- *Why the two tried routes rebuild.* `/mod` rebuilds a cache-installed target with
  its dependents (`src/repl/commands.rs::recompile_cache_installed_module`), and a
  writer always depends on the home. A reference to the writer from the home is a
  cycle.
- *A route that does not, by reading.* `/exports <module>` and `/doc <module>` load a
  module named as an argument through `module_argument`, and do not rebuild it or
  change the current module. So: the home `t.cl` is the entry and holds the trait with
  a default; `w.cl` imports `t` and its `impl` inherits. Session 1: `/exports w`,
  quit. Session 2: `/exports w`, which restores `w`; then the forbidden edit of the
  trait. The trial then reads `w`'s restored record. The same holds for a home that
  is not the entry: `/mod t`, then `/exports w` for a `w` not loaded before.
  **Asserted until `test` runs it:** the leg must show the cache hit for `w` and no
  compile of `w` before the edit, and the plant "the fact not restored" must turn it
  red. The index worker checks against a private copy and writes no live record, by
  its own test (`src/session_v4/index_worker.rs`).
- *The field stays in the stored form whatever that leg shows.* A restored table is
  installed as the live table, and the record's type gives every method a source. A
  form that did not store the fact would have to invent one at restore, and `Written`
  is the answer that wrongly accepts an edit. If the leg shows that no restored
  record can reach the trial, the claim stays asserted with that leg as its
  falsifier, and nothing is struck: striking is a change of the stored shape and one
  more step of `CACHE_SCHEMA_VERSION`, for no gain.

**Baseline and report.** Expected: types +6 (the struct, its two fields, the enum,
its two variants) and 2 changed (the field and the constructor); every other baseline
+0. It belongs in the one regeneration, reported with rows
[EL-2](#an-errors-position-is-fixed-in-its-text-row-el-2),
[GS-1](#a-table-names-its-own-got-symbol-row-gs-1),
[UV-1](#the-value-an-evaluated-turn-cannot-decide-row-uv-1) and
[DS-1](#a-written-functions-docstring-row-ds-1).

### An instance is private (row IN-1)

**Approved by `arch`, 2026-12-17. Built in every crate, uncommitted.** The need and the design are
[typecheck monomorphisation §3.6.1](../typecheck/monomorphisation.md#361-an-instance-is-not-a-name),
with cell IM1, grade B: two modules that use one generic at one type cannot both be
imported by wildcard. `arch` read `install_instance`, its ten call sites and the types
baseline on 2026-12-17. No build was run.

**The delta, in `cranelisp-types`.**

- **Changed:** `SymbolTable::install_instance` loses its tenth argument,
  `visibility: Visibility`. Every instance is installed `Visibility::Private`.
- No other item changes, and nothing is added.

**Producers and consumers.**

- **Typecheck:** `register_mono_entry` in `traits/monomorphise.rs`.
- **The binary:** the settled family in `src/worker.rs:946`, and a macro clause's
  instance in `src/process_form/macro_clause.rs:350`.
- **Test fixtures:** four in the types crate and one in its facade test, changed with
  the types step. Left: two in the backend (`cache/serialize/tests.rs:63`,
  `compiler/trace_codegen/tests.rs:364`) and four in the binary
  (`src/redefine.rs:982`, `src/process_form/macro_clause.rs:645`,
  `src/worker/tests.rs:753`, `src/cache/dependency_record/tests.rs:1139`).
- **The family producer is to be removed, 2026-12-17.** By typecheck `design`'s
  reading
  ([monomorphisation §3.6.1](../typecheck/monomorphisation.md#361-an-instance-is-not-a-name)),
  no program reaches the install that `materialize_settled_overload_demands` made in `src/worker.rs`;
  one hand-built module test does. `arch` ruled that binary `dev` delete the install
  and that test in S130, in place of editing them for this row, and that a demand which
  would have reached it be refused as an internal state. Grade: asserted, with that
  refusal and the full run as the falsifier. The binary then has one producer, the
  macro clause's.
- **Readers of an instance's visibility** are listed in the design. `arch` did not
  check them and relies on the two rows below.

**The three questions, for `cranelisp-types`.**

- *Bounded context: yes.* The table owns each binding's visibility. An instance is no
  module's name
  ([symbol-table lifecycle §5.2](symbol-table-lifecycle.md#52-templates-and-instances)),
  and the funnel that already fixes its key now fixes this too.
- *Simple API: yes.* One argument fewer, and three producers stop restating a fact
  that has one value.
- *Strongly typed: yes.* A public instance cannot be constructed. The alternative,
  each producer passing `Private`, leaves it constructable.

**Evidence for the types step,** 2026-12-17:
`crates/cranelisp-types/src/module/tests.rs::an_instance_of_a_public_template_is_private`
was red while the
funnel took `Public` from its caller, and is green. A planted `Public` in the funnel
is caught. The public names of a table that holds a public template and its instance
are the template alone.

**Two rows the approval requires,** beyond the design's, each in three modes where
the mode applies:

- a public macro with a generic clause, used from a second module, fresh and from the
  cache: the one instance that another module's turn reaches in its home table;
- cell IM1's program and one of the design's other four under `--link`, which `qa`
  did not probe.

**Schema.** A stored table holds instances as public, and the redefinition guard
refuses a changed visibility. `CACHE_SCHEMA_VERSION` 50 covers it only while that
step is uncommitted; otherwise it steps again. No `ABI_VERSION` step.

**It does not stand against one instance held by no module.** The row removes an
argument and records no holder. Under that direction the funnel moves to another
owner, where visibility has no meaning at all.

**Baseline and report.** Expected: types 1 changed, the method's line without its
last argument; every other baseline +0. It belongs in the one regeneration, with rows
[DS-1](#a-written-functions-docstring-row-ds-1) and
[WI-1](#an-implementations-record-says-which-methods-it-inherits-row-wi-1).

### An implementation method's key names its trait's module (row TK-1)

**Approved by `arch`, 2026-12-17. Built, uncommitted.** The need and the design are
[typecheck traits §3.1, "The key names the trait's module"](../typecheck/traits.md#the-key-names-the-traits-module),
with cell TK1, grade B: `a/Z` and `b/Z` cannot both be implemented for `Int` in one
module, because both methods take the key `Z.zz$primitives/Int`. `arch` read the mint,
its callers and every reader of `$` outside typecheck on 2026-12-17. No build was run.

**The change of meaning.** The key becomes
`{Trait}.{method}${module/Type}${trait's module}`, for example
`Z.zz$primitives/Int$a`. `mangle_trait_method`, private to typecheck, takes the
`FQTraitName` in place of the trait's short name. No public item changes.

**The design's census, checked.**

- *Callers:* eight outside tests, not seven: `impl_check.rs` has five. One more is in
  `program/dispatch_test_support.rs`. The changed parameter type finds each.
- *Readers outside typecheck,* each unaffected:
  - `src/redefine.rs:800` and `src/worker.rs:3014` split at, or look for, the first `$`;
  - `src/repl/commands.rs:2582` looks for any `$`;
  - the backend's `bare_name` (`compiler/control_flow/utilization.rs`), which the
    design lists by name only, takes what follows the last `/` and then what precedes
    the first `$`. For such a key that is the type's short name, before and after. A
    module path holds no `/`.
- *No new character follows the first `$`.* The type's qualified name already brings
  `/` and `.` there, so a reader that copes today copes with a module path.
- *Displays.* `/clif`, the code generation dump and any message that prints a key show
  the longer text.

**The three questions.**

- *Bounded context: yes.* Typecheck owns the one mint, and other crates take the key as
  an identity ([backend keyed consumer](backend-keyed-consumer.md)).
- *Simple API: yes.* One key now belongs to one trait, type and method, so the
  narrower repair of §3.5 is not needed.
- *Strongly typed: yes.* The mint takes the trait's identity, so a caller cannot give a
  short name. The key divides in one way
  ([register row R4](safety-invariants.md)):
  - a written trait, method or type name holds no `$`, and a trait name no `.`
    (`crates/cranelisp-frontend/src/reader.rs`, the symbol and operator characters), so
    the first `.` and the first `$` end the trait and the method;
  - a module path holds no `/`, and the type's name neither `/` nor `$`, so what
    remains has one `/`, which ends the type's module, and the next `$` ends the type.
  - A module path may hold `$`: an entry file `a$b.cl` runs as module `a$b`. The
    division does not need otherwise. `arch` first recorded that it did, which was
    wrong.
  - *A name that holds `$`.* A macro can give a definition one today. Typecheck
    `design` observed the result on `cranelisp-c36`, 2026-12-17: two keys can then
    meet, before this change and after it, and the second definition is refused; no
    wrong method is called, because the lifecycle compares trait and type in full.
    Language §1.4.9 (Q-0084 A) refuses such a name at every definition head
    ([frontend binder-head reject §7](../frontend/binder-head-reject.md#7-a-definitions-name-is-one-that-source-can-spell)),
    which makes the division structural once it is built.
  - *Reviewed again 2026-12-17,* against
    [traits §3.1](../typecheck/traits.md#the-key-names-the-traits-module) as it now
    stands and [the higher-kinded design](../typecheck/hkt.md), before typecheck's
    step 3: the row stands unchanged. The design now counts eight callers and gives
    this division. A higher-kinded method's key takes the same mint, so it gains the
    trait's module with no case of its own.

**Schema.** A stored table holds old keys and its object old names.
`CACHE_SCHEMA_VERSION` 50 covers it only while that step is uncommitted; otherwise it
steps again. No `ABI_VERSION` step.

**With one instance held by no module
([symbol-table lifecycle §5.2](symbol-table-lifecycle.md#52-templates-and-instances)).**
It helps and does not obstruct. An instance's identity is its template and types, and a
method template's identity must tell `a/Z` from `b/Z` before instances of both can
share one table. The added module is the trait's home and records no holder.

**For `spec`.** Language §7.4.2 states the form `Trait.method$Type`, which source
already departs from by qualifying the type. Whether the specification states an
internal key at all is the user's question, through `spec`.

### The compiler's own names and the entry's preload (rows XN-1 and RC-1)

**Approved by `arch`, 2026-12-17. Both rows are in source, uncommitted; outside tests no
reader of the old literals is left (read 2026-12-22).** The needs and designs are
[binary design §31](../int/s130-src-defects.md#31-the-compilers-own-names-can-be-typed-xn1)
(cell XN1, grade A) and
[§29, "The preload goes"](../int/s130-src-defects.md#the-preload-goes), which cures
cell CO1 of §30. `arch` searched the three crates for both literals and read the
preload and `release_callable` on 2026-12-17. No build was run.

**Row XN-1, the delta in `cranelisp-types`,** beside the other key mints in
`resolve.rs`:

- `pub const EXPRESSION_WRAPPER: &str`, the text `(expression)`;
- `pub fn macro_clause_name(macro_name: &str, index: usize) -> Symbol`, giving
  `(macro m 0)`;
- `pub fn is_macro_clause_name(name: &str) -> bool`, true exactly for what the mint
  gives.

**How a clause gets its name.** Language §1.4.9 (Q-0084 A) refuses, at every definition
head, a name source cannot spell, so `(macro m 0)` cannot stand in a form. The binary
passes the name and the frontend sets it on the built `Defn`
([row GM-2](#a-generated-name-is-made-in-the-macros-own-clause-row-gm-2)). A clause that
keeps a name source can write cannot be made.

**The census, checked.** The design's sites are right. Outside tests the literals are
in `crates/cranelisp-frontend/src/defmacro.rs` (one writer), typecheck's
`program/finalize.rs` (two), `finalize/ambiguity.rs` (two), `mono_collect.rs` (one) and
`support.rs` (one test of the clause shape), and in the binary at the places the design
lists. Typecheck's `program/test_driver.rs` holds two more, in test code. Unit tests in
`src/redefine.rs`, `src/save.rs` and `src/process_form/macro_clause.rs` hold the rest.

**Is text the right carrier.** *As the key, yes; as the marker, no.*

- A table is keyed by `Symbol`, so each of these functions needs a key, and the key
  must be one no source name can equal. The row gives that. It is needed whatever
  marks the function.
- What marks a function as the compiler's is still its spelling:
  `is_internal_listing_name` and the redefinition guard ask the name. The typed form
  is a fact on the definition and on its binding, as `minted_from` is for an
  instance: a role on `Defn`, which typecheck reads before any binding exists, and a
  `CallableOrigin` for each. Every reader then asks the binding.
- *Its cost:* two origin variants and one `Defn` field, each a stored shape; every
  exhaustive match of `CallableOrigin` in four crates; about the same sites again.
  It is not a repair of XN1, which the key alone cures.
- *Carried to S131,* beside
  [one instance held by no module](symbol-table-lifecycle.md#52-templates-and-instances),
  which reworks the same listing test and the same keys.

**The three questions, for `cranelisp-types`, row XN-1.**

- *Bounded context: yes.* Types already owns each key's mint
  ([Principle 07](principles/07-single-source-of-truth.md)), and three crates hold
  these two by literal today.
- *Simple API: yes.* One constant, one mint and its one test, in place of about
  twenty literals.
- *Strongly typed: yes, qualified.* No source text reads as either name, so the
  collision cannot be written. A macro can still build any symbol; that residual is
  the subject of Q-0084 and is before the user there. The marker stays a spelling,
  as above.

**Row RC-1, the delta:** `SymbolTable::<(), ()>::release_callable` is removed.

- *Why the preload can go,* checked in `src/session_v4/lifecycle.rs`. It kept the
  entry's slot numbers so that an importer's stored object stayed good. It now runs
  only when the cache was made from the text being read, and compiling that text
  again numbers the slots alike. If it ever did not, an importer's record holds the
  entry's slot layout (`src/cache/dependency_record.rs::AuthoredSlotLayout`), so the
  importer is compiled again: time, and no wrong answer. That the numbering repeats is
  read and not run; the binary design's row 3 measures it.
- *Row CO-1 is withdrawn.* `release_foreign_exposures` repaired what the preload
  carried. With no preload there is nothing to repair, and it was never built.
- *The three questions.* Bounded context: yes, an operation with no caller is no part
  of the table's intent. Simple API: yes, one line fewer. Strongly typed: yes, nothing
  is weakened.
- *Order.* The binary deletes its caller first, or `src/` does not compile.
  [Symbol-table lifecycle](symbol-table-lifecycle.md) and the crate's `AGENTS.md`
  name the operation; `arch` corrects both with the build.

**Evidence for the types steps,** 2026-12-17. In
`crates/cranelisp-types/src/resolve/tests.rs`:
`macro_clause_name_is_recognised_exactly`,
`macro_clause_names_are_distinct_by_macro_and_index` and
`the_compilers_names_hold_what_no_source_symbol_holds`. Two planted faults were each
caught: the test not asking the mint, and the mint leaving out the index. That the
reader refuses each name as one symbol is the frontend's row. `release_callable` and
its three tests are removed; the binary's preload was already gone, and nothing else
called it.

**Schema.** XN-1 changes stored names: `CACHE_SCHEMA_VERSION` 50 covers it only while
that step is uncommitted, else it steps again. RC-1 changes no stored shape.

**Baseline and report.** Expected: types +3 and −1; every other baseline +0. Both
belong in the one regeneration.

### A generated name is made in the macro's own clause (row GM-2)

**Approved by `arch`, 2026-12-22, as amended. Built the same day, uncommitted; not
reported.** The need is the user's answer D to
[Q-0091](../../sprints/questions/ruled/Q-0091-one-generated-name-per-macro-call.md) and
[Q-0096](../../sprints/questions/ruled/Q-0096-a-symbol-shaped-like-a-generated-name.md).
The design is
[frontend quasiquote fold §9](../frontend/quasiquote-fold.md#9-auto-gensym-names).

**What was built is this delta,** read by `arch` on 2026-12-22 in `defmacro.rs`,
`quasiquote.rs`, `ast_builder.rs`, the frontend's exports, `macro_clause.rs`,
`src/expander.rs` and `src/expander/template_scope.rs`. The signature, the narrowed and
the removed function, the two changes of meaning and the three conditions are as stated
below, and the frontend exports nothing else new. The binary's identity is 12 hex digits,
`_` and a count, which meets condition 2. One change came with it that this row did not
state: [the compiler's own references](#the-compilers-own-references) are now scoped.

**The delta, in `cranelisp-frontend`.**

- **Changed:** `synthesize_macro_clause_defn`, at its two public paths, becomes

  ```text
  pub fn synthesize_macro_clause_defn(
      name: Symbol, clause: &MacroClause, span: Span,
  ) -> Result<Defn, CranelispError>
  ```

  It lowers the clause's templates, builds the function and gives it `name`.
- **Narrowed:** `expand_quasiquotes` becomes `pub(crate)`. The change above took its one
  caller outside the crate.
- **Removed:** `gensym_mark_stem`.
- **Change of meaning, `build_form` and `build_forms`:** each refuses, at the symbol,
  an `x#` at the outer level of a template that is not directly in a macro clause.
  Signatures are unchanged.
- **Change of meaning, the clause:** its type goes from `(Fn [(SList Sexp)] Sexp)` to
  `(Fn [(SList Sexp) String] Sexp)`. Every clause has both parameters, whether or not
  it holds an `x#`, and takes both as owned values.

**The amendment: a built `Defn`, not a lowered `Sexp`.** The design answered
`Result<Sexp, _>`, which left the caller to build the form, set each name by position,
and check that every form is a function and has its name. With a `Defn` that carries
its name:

- the binary needs no naming step and no check of one: a clause without its key cannot
  be made;
- the placeholder `macro-clause` stays inside the frontend. The name is set after the
  build, so no definition head holds a text source cannot spell;
- a lowered clause no longer passes through `build_forms`, the entry that refuses `x#`.

The form-level synthesis stays as a private function, which the module's tests read.

**Conditions.**

1. *`build_form` answers a `defmacro` with its clause bodies as written.* It folds them
   to refuse what a clause would refuse, and does not hand on the lowered body. A
   lowered body names the clause's hidden parameter, and `synthesize_macro_clause_defn`
   would then choose another prefix for it and leave that name unbound. No caller
   does this today; the condition keeps one meaning for `DefmacroInfo`, whichever
   function made it.
2. *The identity's contract is in the function's rustdoc:* the binary passes, at each
   invocation, a string of symbol characters that starts with a letter or digit and
   never holds `__auto_`. It differs between two invocations made for one written form
   and between different written calls, and is the same when one written call is
   expanded again. The last `__auto_` in a name is then always the one the fold wrote,
   so a name reads back to one stem, one template and one call. The first character
   matters because a `_` stands before the string: with `_auto_5_c`, `x#` in template 0
   would give the text of `x__auto_0#` in template 5 of a call `c`.
3. *The executor's typed entry changes with the type.* `MacroClauseAbi` in the binary
   names the exact machine signature, so its one variant is replaced and not reused.

**Producers and consumers.**

- The binary's checkpoint is the one consumer of `synthesize_macro_clause_defn`; its
  executor is the one supplier of the identity. `macro_clause_scheme` is the one
  statement of the clause type there, and the check of a built clause and of a cached
  one both read it.
- Typecheck and the backend see an ordinary function of two parameters: no change.
- `build_forms` has callers that pass a form before its macros are expanded, against
  its documented contract: `src/save.rs::entry_keys`, the index worker, and the
  binder-rich pre-check in `form_walk.rs`. A form there with `x#` in a macro call's
  argument would be refused, though its expansion builds. The binary's
  [§6.6](../int/expansion-qualification-scope.md#66-a-form-read-before-its-macros-are-expanded)
  disposes of it: the first and the third read a declaration without its bodies, and
  the index worker needs no change.

**The three questions, for `cranelisp-frontend`.**

- *Bounded context: yes.* The frontend owns the template's lowering and the clause's
  synthesis. It now makes the whole name, and learns nothing of a call: the identity
  is a value its emitted code receives.
- *Simple API: yes.* One call gives a finished clause, where there were a synthesis, a
  lowering, a build, a naming and a check. Two functions leave the surface.
- *Strongly typed: yes.* A clause that is not lowered, not a function or not named
  cannot be handed on, and no text has to be recognised as a mark. *Qualified for the
  clause's type:* it is stated twice, by the frontend's annotations and by the
  binary's scheme. The binary compares the two at every `defmacro`
  (`same_macro_abi`), so it is measured.

**Cache: the step to 50 covers this change while it is uncommitted.** `HEAD` holds 44
and the working tree 50 (read 2026-12-22).

- *A step is needed.* No stored shape changes, but a stored function that holds `x#`
  gives an old shared name, or a mark that nothing renames, and a stored module may hold
  an `x#` that is now refused. A stored clause is also refused by its old type
  (`cached_clauses_keep_the_abi`), which does not cover either case.
- *Falsifier of the coverage:* any commit that holds 50 without this change. The
  change then steps to 51.
- *The build id does not separate two uncommitted builds.* A cache written by an
  earlier S130 build at 50 is accepted, so each is deleted once before the new binary
  is measured. No fixture under `tests/fixtures/` is at 50; `s130-bn1-cache` is at 48.

**Baseline.** Expected against the committed file: frontend 2 changed, the
`synthesize_macro_clause_defn` lines; and 2
removed, the `expand_quasiquotes` lines. `gensym_mark_stem` shows no line, because no
baseline held it. Each stands at the root and under its module. The changed line reads,
at the root:

```text
pub fn cranelisp_frontend::synthesize_macro_clause_defn(cranelisp_types::newtype::Symbol, &cranelisp_types::parsed::MacroClause, cranelisp_types::span::Span) -> core::result::Result<cranelisp_types::ast::Defn, cranelisp_types::error::CranelispError>
```

**At the checkpoint.** The baselines are regenerated and the row is reported to the user.
The language text is `spec`'s, for the user's approval.

### The macro-execution trait leaves (row ME-1)

**Approved by `arch`, 2026-12-22. Built the same day in both crates, uncommitted; not
reported.** Row GM-2 gives each invocation an identity, and `MacroExpander::invoke` had
no place for one. `arch` searched every crate and the root tests before the change: no
`dyn MacroExpander` existed, the binary was the one implementor, and the one call
through the trait was a binary unit test
(`jit_macro_expander_absent_clause_code_is_clear_abort`). Production called the
binary's own `invoke_expansion`, which also answers more than the trait could.

**The delta, in `cranelisp-types`:** `MacroExpander` and `MacroInvokeError` are removed
with their file. In the binary, `invoke_expansion` is the one entry, the test calls it,
and the error becomes a crate-private type with its three `Display` tests. Row EL-2's
rule, that its text holds no span, goes with it.

**Rejected.**

- *Extended:* a fourth parameter on an interface nobody calls through.
- *Left:* its implementation would have to invent an identity, so two calls through it
  could share a name, against its own documentation.
- *The trait removed and the error left:* a shared type that one crate makes and reads.

**The three questions, for `cranelisp-types`.** *Bounded context: yes.* The crate holds
what crosses a boundary, and this crosses none. *Simple API: yes.* One path to
execution, not two. *Strongly typed: yes.* Nothing is weakened; the error keeps its
variants.

**Not escalated, and shown to the user at the checkpoint.** The model the user approved
on 2026-06-03 named this callback as its mechanism. What that ruling decides stands:
the loop and the execution are the binary's, typecheck never sees a macro invocation,
and there is no bridge crate.

**Where the contract now lives:**
[macro expansion ownership §2](macro-expansion-ownership.md#2-execution-is-private-to-the-binary).
Outside the binary only a test's defect record names either item (read 2026-12-22).

**Evidence,** 2026-12-22, after the types step: `cargo check --workspace --all-targets`
is clean and the types lib tests pass.

**Baseline.** Expected: types −14, the trait's 2 lines and the error's 12; every other
baseline +0. No schema, ABI or cache step.

### A check is told its module's import closure (row IB-1)

**Approved by `arch`, 2026-12-17, for answer A of Q-0093, as amended; not built. It
waits for that answer.** The need and the design are
[binary design §37](../int/s130-src-defects.md#37-a-call-sees-every-implementation-that-is-loaded-ib1),
with cell IB1, grade B: a trait call finds whatever implementation is loaded, so the
order of imports decides a program's verdict. `arch` read the design, `check_forms`'
signature and its callers on 2026-12-17. No build was run.

**The delta, in `cranelisp-typecheck`.**

- **Added:** `pub struct ImportClosure`, its field private;
  `ImportClosure::new(modules: impl IntoIterator<Item = ModuleFullPath>) -> Self`;
  `ImportClosure::holds(&self, module: &ModuleFullPath) -> bool`.
- **Changed:** `check_forms` and `instantiate_demands` each take `&ImportClosure` as
  a last, required argument: the set of the module whose check or whose instances
  they serve.
- *Meaning.* The modules in the transitive import closure of the module being
  checked, by the rule of §37: each `import` and `export` that names something, and
  the implicit prelude. Typecheck itself admits the asking module, the trait's home
  and the type's home, which need no walk.
- *An instance's body is not judged, with one exception*
  ([typecheck traits §3.12](../typecheck/traits.md#312-an-implementation-counts-only-where-its-writer-is-imported)):
  a bound on a value that only an instance decides, as in
  `(defn f [z] (let [a :T z] 5))` at `(f 3)`. No use judges it, so it is judged by the
  set of the module that demands the instance. `arch` first left
  `instantiate_demands` without the argument; a redefined generic that gains such a
  bound would then be accepted for a saved use and refused at the next start. With the
  argument on both, typecheck needs no case that admits every writer.

**The amendment: a value, not a question.** The design hands `check_forms` a question
that the binary answers on demand. `arch` approves a set made before the check:

- *One rule serves the verdict and the cache.* A cached and a fresh start agree only
  if the module's dependency record covers every module whose implementations the
  verdict could rest on. The set is not stored a second time in the record
  ([Principle 07](principles/07-single-source-of-truth.md)). The set's walk and the
  record's walk both take their edges from the binary's one function,
  `import_edges`, and a test holds that the record covers the set, proven against
  an edge kind planted in one walk and not the other.
- *The answer cannot change during a check,* and a test states it as data.
- *Its cost* is one walk of the import graph for each check. A lazy walk saves it
  where no implementation stands apart from its trait and type; the binary may keep
  that inside the value's construction if a measurement asks for it.

**Whose the closure is: the binary's, today.** A table stores each import as written.
Which module a written import means is the binary's `SpecResolver`, so typecheck
cannot walk the tables it holds. The other form is a stored fact: each table records
the modules its imports resolved to, and typecheck walks them. It is a field in
`cranelisp-types` and a cache step, and it would give the rule of which imports load a
single stored source. It is not needed for this repair, and is not approved here.

**The three questions, for `cranelisp-typecheck`.**

- *Bounded context: yes.* Typecheck judges which implementation a use may see; the
  binary knows what a module imports
  ([bounded contexts §2](bounded-contexts.md#2-typecheck--cratescranelisp-typecheck)).
- *Simple API: yes.* One required argument, so no caller can leave the judgement out.
  No permissive constructor is public: a test builds the set it means.
- *Strongly typed: yes.* A named set of module paths, where the present neighbour
  `PreludeFallback` is a bare map.

**What the cache must record,** for the binary's design:

- the source key of every module of the passed set, so an import removed in the
  middle compiles the module again (probed by `design`);
- every module reached by a written path and by no import, such as a type's home,
  whose implementation the verdict may rest on. A row: the writer is the type's home,
  reached by a path; its implementation is removed; the cached start refuses as the
  fresh one does.
- A module accepted under the old fault is covered by S130's step of
  `CACHE_SCHEMA_VERSION`.

**With one instance held by no module**
([symbol-table lifecycle §5.2](symbol-table-lifecycle.md#52-templates-and-instances)).
Coherence allows one implementation for a trait and type, so every module that may
demand an instance gets the same body. The exception above is a verdict on the
demanding module and not on the body. A second module that reuses the instance must
still be judged, so that design keeps each such bound as a fact of the template, read
at every use.

**Baseline and report.** Expected: typecheck +3 and 2 changed; every other baseline
+0. It belongs in the one regeneration if Q-0093 is answered A in S130.

### The platform wrapper at ABI 14 (rows SR-3a to SR-3c)

`arch`, 2026-12-12, S129 Phase 3: three answers to `design`(platform), each inside
row SR-3 as the user approved it (decision D3). None changes a public line, a
signature or the platform's [bounded-context statement](bounded-contexts.md#5-platform-cratescranelisp-platform),
so none is escalated. They are reported with row SR-3 at the Phase 5 checkpoint.
`arch` opened `crates/cranelisp-platform/src/adt.rs`, `declare.rs` and `lib.rs`,
`crates/cranelisp-types/src/sum_repr.rs`,
`crates/cranelisp-intrinsics/src/alloc.rs` and `platform_host.rs`, and
`src/process_form/platform.rs`; it ran nothing.

**SR-3a: `construct` builds only a value of its type.**

- *Delta.* `CLAdt::<T>::construct(tag, fields)` finds `tag` among `T`'s constructors
  in the embedded schema and refuses unless that constructor's field count equals
  `fields.len()`. The refusal is a panic naming the tag, the count given and the
  type, like the field-read refusals. The case's `fieldless_is_tag` then decides, for
  a count of zero, between the tag and a block with no fields.
- *Why.* `cranelisp_alloc_with_tag` builds a block of exactly the count it is given,
  and the host's release for `T` reads the block's tag and releases that constructor's
  fields. A block with fewer fields than its constructor is therefore read past its
  end at release, and one with more leaks the extra references. That follows from the
  two functions as read; it has not been run. The check also covers a tag that names
  no constructor, on either path.
- *One rule, not two.* `design`'s refusal on the path with no fields is this check at
  a count of zero. The path with fields already needs the schema for every later
  operation on the value, so the lookup adds no requirement, and it sits beside a
  host allocation.
- *What it does not check.* The fields are untyped words. A word of the wrong type in
  the right position still compiles and still builds; the marker extension in the
  platform design is where that would be answered.
- *Three questions.* Bounded context: yes, the wrapper already owns reading its schema.
  Simple API: yes, one precondition replaces a size proxy and no path is added.
  Strongly typed: yes within the signature, with the residual above stated.
- *Evidence, for `qa` to allocate.* A module cell for each refusal (a count too few,
  a count too many, an unknown tag) with the matching count as its control.

**SR-3b: the block floor and the case's numbering are ABI-governed.**

- *The rule is the existing one.* A constant a platform compiles in that fixes a
  crossing word's meaning steps `ABI_VERSION`
  ([bounded contexts §5](bounded-contexts.md#5-platform-cratescranelisp-platform)).
  Row SR-2 removes the name the rule cites, not the fact: a platform still compiles
  in the floor, through `SumRepr::classify`, and the numbering, through
  `SumRepr::from_code`.
- *What steps what.*

  | Value in `cranelisp-types` | `ABI_VERSION` | `CACHE_SCHEMA_VERSION` | Why |
  |---|---|---|---|
  | The block floor | step | step | A platform and emitted code both compare with it. The schema text does not contain it, so the layout hash does not see a change |
  | The numbers `code` writes | step | step | A platform and a host built either side of a renumbering read one schema text, with one hash, two ways; a descriptor carries the same number |
  | The inline limit | no | step | A platform compiles in no policy: a type whose case changes has another schema text and another hash |

- *Where the rule is stated.* Each carrier changes with its source change-set, not
  before:
  - `dev`(platform), with row SR-3: bump rule (ii) of the `ABI_VERSION` rustdoc names
    the floor and the numbering in place of `NULLARY_TAG_THRESHOLD`, and the version
    14 entry records it.
  - `arch`, with row SR-2: the rustdoc of the floor and of `SumRepr::code` in
    `crates/cranelisp-types/src/sum_repr.rs` states the two steps, where the edit
    would be made; the bounded-contexts bullet and
    [platform interface §5.6](platform-interface.md#56-the-calling-convention-and-the-value-encodings)
    replace the threshold's name.
- *The detector.* The platform crate's tests pin
  `SumRepr::TagOrBlock.tag_bound()` to its literal value beside the `ABI_VERSION`
  pin, with a message that names the step. The types tests compare the bound with
  the floor by name and already pin the three codes by number, so only the floor
  lacks a literal pin. Grade sought: measured. `qa` classes it as a maintenance
  check.
- *Not done: exporting the floor.* A public constant would return what row SR-2
  removes.

**SR-3c: an embedded schema that does not parse is not installed.**

- *The defect.* The entry parses the embedded text and ends the process on a failure
  (`declare.rs`, the `schema:` arm). The loader calls the entry before it reads the
  layout hash. A platform whose artifact predates a grammar change therefore cannot
  load in any mode, the REPL included, and `/platform-schema` needs a loaded platform.
  The architecture already says the REPL warns and loads on a stale schema "because
  it is where the artefact is regenerated"; the parse was a second, earlier judge of
  staleness that pre-empted it.
- *Delta.* On a parse failure the entry installs no schema and continues. Nothing
  else in the expansion changes: the hash export is computed from the bytes at build
  time and does not depend on the parse.
- *What each mode then does.* The stale text has a stale hash, so `--run`, `--link`
  and a linked start refuse it by the existing gate, and the REPL warns with the
  regeneration command and loads. A `CLAdt` operation on a platform with no installed
  schema ends the process with the remedy, as the platform design already states for
  a platform that embeds none. The report's remedy must hold for both causes:
  regenerate with `/platform-schema` and rebuild.
- *Why the hash is a sufficient judge.* A text whose hash matches is the host
  generator's own output, and
  `tests/platform_schema_roundtrip.rs` pins that the parser reads it. A text that
  fails to parse with a matching hash is that test failing.
- *Declined: hand-written codes in the three in-repo artifacts.* It makes the
  migration a hand edit of a machine-written artifact, and leaves every platform
  author, and every later grammar change, at the same dead end.
- *Declined: keeping the parse error for the report.* It needs a second slot or a
  changed `set_global_schema`, a public line, for a message whose remedy is the same.
  It reopens if an author cannot tell the two causes apart in practice.
- *Three questions.* Bounded context: yes; currency of the artifact is the host's
  judgment, at the hash. Simple API: yes; one judge of staleness, not two
  ([Principle 07](principles/07-single-source-of-truth.md)). Strongly typed: yes; no
  type changes and the absent schema is the existing empty slot.
- *Evidence, for `qa` to allocate.* A platform embedding a text that does not parse
  loads at the REPL with the warning and is refused under `--run`; a `CLAdt`
  operation on it ends the process with the remedy.
- *Sequencing.* In Phase 5 the three in-repo schemas are regenerated after the
  backend's generator writes the case and the binary builds, by loading each
  platform at the REPL. No hand edit.

### The backend's classifier (row SR-4a)

`arch`, 2026-12-12, S129 Phase 3: the gate on the one line `design`(backend) returned
beyond row SR-4
([sum representation §11](../backend/sum-representation.md#11-public-lines)), and its
reading of `IO` and `Vec`. Each answer is yes and the
[backend's statement](bounded-contexts.md#3-backend-cratescranelisp-backend) keeps
`classify` public for the binary's result exit, so the row is not escalated. It is
reported at the Phase 5 checkpoint. `arch` opened
`crates/cranelisp-backend/src/heap.rs`, the backend baseline, `src/result_owner.rs`,
`crates/cranelisp-types/src/concrete.rs`, `heap.rs` and `types.rs`, and
`crates/cranelisp-backend/src/compiler/control_flow/par_bind.rs`, and searched the
workspace for callers; it ran nothing.

| Baseline line | Effect |
|---|---|
| `pub fn cranelisp_backend::heap::HeapCategory::classify<C, L>(&cranelisp_types::concrete::ConcreteType, core::option::Option<&dashmap::DashMap<cranelisp_types::newtype::ModuleFullPath, cranelisp_types::module::SymbolTable<C, L>>>) -> cranelisp_backend::heap::HeapCategory where C: cranelisp_types::module::CodeStore, L: cranelisp_types::module::LinkerStore` | removed |
| `pub fn cranelisp_backend::heap::HeapCategory::classify<C, L>(&cranelisp_types::concrete::ConcreteType, &dashmap::DashMap<cranelisp_types::newtype::ModuleFullPath, cranelisp_types::module::SymbolTable<C, L>>) -> core::option::Option<cranelisp_backend::heap::HeapCategory> where C: cranelisp_types::module::CodeStore, L: cranelisp_types::module::LinkerStore` | added |

- *Verified at source.* Outside the backend, `classify` has three callers, all in
  `src/result_owner.rs`: two in production and one unit test. Each passes
  `Some(tables)`. Both production callers already return
  `Result<_, CranelispError>` and hold the type they classify.
- *Outcome.* `Some(category)` for every scalar, `String` and function type, for
  `primitives/Vec` and `primitives/IO`, and for an ADT whose case `sum_repr` answers.
  `None` only for an ADT whose case `sum_repr` refuses. The function's rustdoc states
  this, and that `Mixed` is exactly a `TagOrBlock` type.
- *Bounded context: yes.* The category stays the backend's fact, derived from
  types' case. The tables are data the function cannot reach. No dependency and no
  consumer edge is added.
- *Simple API: yes.* One entry serves the backend's sites and the binary. A mode no
  caller uses leaves the signature, and the answer has the shape of `sum_repr`'s,
  which it forwards
  ([Principle 24](principles/24-resolve-once.md)).
- *Strongly typed: yes.* Today the signature can express two states the
  [representation contract](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/s129-architecture-review.md#21-one-value-for-each-sum-type)
  forbids: a classification without tables, and a category for a type whose case is
  unknown. Neither can be written afterwards. This is
  [rule R-1](safety-invariants.md#4-the-foundational-invariant-register) at the
  classifier: a miss is the absence of a category, not `Mixed` (register rows R17
  and R18).
- *What no type carries.* A caller can still turn `None` into a category. The
  backend's sites and the binary's two are the whole population, so `review` reads
  them, and no census is added for it.
- *Declined: the same line with a panic on a miss, and a crate-private fallible
  form.* It keeps two entries to one derivation, and it ends the process without a
  location for a fact both of the binary's callers can report as an error.
- *`Vec` and `IO` by identity: approved, with no public line.* One crate-private
  predicate in the backend names `primitives/Vec` and `primitives/IO`. It agrees
  with types' spellings of the same identity, `Type::is_io` and
  `ConcreteType::result_root`, and with
  [total concreteness §3.1](total-concreteness.md#31-constructors): `IO` has no
  constructor entry, so its category is not a fact `sum_repr` owns. No other crate
  asks the question, so types publishes no predicate
  ([Principle 02](principles/02-narrow-interfaces.md)).
- *The binary is unaffected by the move of `IO`.* Its callers treat `AlwaysHeap` and
  `Mixed` alike, and `result_root` removes one `IO` before they classify.
- *"No `IO` word is a tag" is asserted, with a named falsifier,* as
  [sum representation §12](../backend/sum-representation.md#12-evidence-grades-and-golden-acceptance)
  grades it: a fault below address 1,040 in an emitted retain or release of an `IO`
  value. It rests on the assumption the review's §5 already carries, that no
  supported target maps that page. The category stays named from the word's static
  type, so rule R-1 holds with the guards removed. `arch` records the claim with its
  falsifier when it regrades register row R25 after the build.
- *Carriers that change when the row is built.* [Heap Classification](#heap-classification)
  and [concrete boundary type §3.1](concrete-boundary-type.md#31-backend-consumption)
  say `classify` is total; it becomes total over the type's variants and refusing
  over the tables.

### The intrinsics reader and mints (rows SR-5 to SR-8)

`arch`, 2026-12-12, S129 Phase 3: the gate on the lines `design`(intrinsics) returned
([ownership and disposal §2.1.3](../intrinsics/ownership-and-disposal.md#213-public-api-lines-for-arch)),
its question on the `Pure` witness, and two leads. None changes a
[bounded-context statement](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)
and each answer is yes, so none is escalated. They are reported at the Phase 5
checkpoint. `arch` opened `crates/cranelisp-intrinsics/src/handle.rs` and `rc.rs`, the
intrinsics baseline, `crates/cranelisp-types/src/sum_repr.rs`,
`crates/cranelisp-primitives/src/int.rs` and `marshal.rs`, `src/bootstrap.rs`,
`src/marshal.rs`, `src/exe.rs`, `src/session_v4/test_runner/run.rs`,
`crates/cranelisp-platform/src/lib.rs` and the exe-bundle memory, and searched the
workspace for callers; it ran nothing.

**Rows SR-5 and SR-6: the four lines.**

| Baseline line | Row | Effect |
|---|---|---|
| `pub fn cranelisp_intrinsics::handle::Owned::is_nullary_tag(&self) -> bool` | SR-5 | removed |
| `pub fn cranelisp_intrinsics::handle::Borrowed<'a>::classify(self, cranelisp_types::sum_repr::SumRepr) -> cranelisp_types::sum_repr::SumWord` | SR-5 | added |
| `pub fn cranelisp_intrinsics::rc::rc_inc(i64)` | SR-6 | removed |
| `pub fn cranelisp_intrinsics::handle::Borrowed<'a>::to_owned_as(self, cranelisp_types::sum_repr::SumRepr) -> cranelisp_intrinsics::handle::Owned` | SR-6 | added |

- *Verified at source.* Outside intrinsics, `is_nullary_tag` has one caller
  (`src/marshal.rs::take_clause_result`) and `rc_inc` has six, all in two backend test
  files. Every `consume_shallow` call outside intrinsics releases a `String`.
- *Consumers now.* `classify`: primitives' list walk and the binary's display and
  marshaller. `to_owned_as`: primitives' `shallow_rc_inc`, where the design measured
  `SNil` traffic.
- *Bounded context: yes.* The handle vocabulary already owns reading and minting a
  runtime word. The `SumRepr` parameter is data a `Borrowed` cannot reach. No
  dependency is added: intrinsics' signatures newly name two types of a crate it
  already depends on.
- *Simple API: yes.* `Borrowed::classify` is the one way to ask of a handle; it
  delegates to `SumRepr::classify`, which stays the one comparison, and it holds the
  unsigned read that each consumer would otherwise write as a cast. One reader on
  `Borrowed`, reached from an `Owned` through `as_borrowed`. Two mints, because a
  `String` has no case to name. No sum-typed shallow release is published, because no
  other crate needs one
  ([Principle 02](principles/02-narrow-interfaces.md)).
- *Strongly typed: yes.* A public retain over any `i64` leaves the surface, and the
  mint that may meet a tag takes the case. The skip that `to_owned` loses was never
  total: it decided without the type, and is wrong today for a `Tags` type's tag at or
  above 1,024 (R25).
- *What no type carries.* That a `Borrowed` given to `to_owned` is a block, and that
  the case given to `to_owned_as` is the value's type's. Both have the standing a
  handle's layout already has: asserted where the handle is adopted and enumerated by
  the trusted-base lists. A block-typed borrow would carry the first. It is a larger
  change that belongs with the allocation vocabulary of
  [ACT-0959](../../sprints/actions/ACT-0959-public-allocation-api-redesign.md); the
  row is not widened.
- *Declined: marking the two mints `unsafe`.* The consuming entries are safe functions
  with the same kind of layout obligation. A marker on two of them changes a line,
  detects nothing, and leaves the surface inconsistent.
- *Declined: renaming `to_owned` so the build finds every site.* Nine sites outside
  tests call it (three in primitives' `marshal.rs`, three in `src/marshal.rs`, two in
  intrinsics' `io.rs`, one in `trace.rs`). A permanent second name costs more than
  listing nine sites once.

**Conditions on row SR-6.**

1. *The build does not find a `to_owned` site that holds a sum-type word.* The line
   does not change, so a site left on `to_owned` compiles and faults only when a tag
   arrives. `design`(primitives) and `design`(binary) each list their `to_owned`
   sites with the type each holds, and `review` compares the lists with source.
2. *Rustdoc states the obligations.* `to_owned`: the value is a block, and a sum-type
   word goes through `to_owned_as`. `to_owned_as`: the case is the one derived for
   the value's type. Each block-only consumer stops saying "or a bare nullary tag".
3. *The trusted-base list gains `to_owned_as` in the same change-set*, as the design
   states.
4. *The per-value stamp is the backend's change* and lands in the change-set that
   steps `CACHE_SCHEMA_VERSION`. Its discriminating evidence is a `TagOrBlock` payload
   stamped once as a tag and once as a block; `qa` allocates it.
5. *Build order.* The force loses its skip in the intrinsics step and the backend
   stamps per value in a later step of the approved cascade. No emitted code runs
   between them, because the workspace does not build until the binary's step. A
   split that builds and runs between the two is refused: a tag payload stamped
   `Owned(glue)` would be retained at address 8.

**The `Pure` witness needs no `ABI_VERSION` step of its own.**

- `ABI_VERSION` is the stamp between a platform and the host. A platform writes the
  `0` sentinel at the witness offset and the host replaces it; that is unchanged, and
  so are the node's words and size (`crates/cranelisp-platform/src/lib.rs`, the
  witness offset's rustdoc).
- What changes is between emitted code and the runtime: the stamp writes `Scalar`
  over a tag, and the force retains without a test. A cached object stamped the old
  way would be wrong to serve to the new runtime, so the obligation is the
  `CACHE_SCHEMA_VERSION` step, which row SR-4 already makes; one step serves both
  when they share a change-set.
- The stamp agrees with what
  [total concreteness §3.4](total-concreteness.md) already says the word means: what
  the payload owes. Its sentence that the stamp site's type closes the wild write "by
  construction" is true only once the stamp is per value; `arch` rewords it with the
  backend change-set.
- *Three questions, for the changed meaning.* Bounded context: yes; stamp authority
  stays the backend's and the force stays intrinsics'. Simple API: yes; the type is
  applied once, where it is held, and the node gains no word. Strongly typed: yes;
  `Owned(glue)` has one meaning, a block that `glue` releases.

**Row SR-7: `primitives/Option`.**

- *The finding.* `option_int` builds `None` as the word 0 and `Some` with a private
  `SOME_TAG` of 1. The binary registers the type by position in
  `src/bootstrap.rs::register_option_type`. Two crates each hold the numbering, and
  the producer asks no representation. `div-i64` and `parse-int` reach it.
- *It corrects the review.* §2.4 named `SList` as the one runtime-known type with
  both kinds of constructor. `Option` is a second.
- *Delta.* The three constants of the row, in types, beside `SLIST_REPR`.
  `OPTION_REPR` is derived from the two tags and the field counts 0 and 1 by the
  private derivation.
- *Three questions.* Bounded context: yes; types already holds the tags of the types
  Rust code mirrors, primitives needs these now, and no dependency is added. Simple
  API: yes; the constants replace a private copy and a literal
  ([Principle 07](principles/07-single-source-of-truth.md)). Strongly typed: yes; the
  producer asks a `SumRepr` and cannot build a word its type does not hold.
- *Declined: a public derivation from constructor shapes.* One line instead of
  three, but each caller would supply the determinants, which is the copy the row
  removes.
- *Declined: building the `Option` in emitted code.* It changes two primitives' ABI
  for a constant's worth of benefit.
- *Assurance.* That the binary's registration agrees with the constants is not
  structural: registration numbers by position. Grade sought: measured, by a
  bootstrap test comparing `sum_repr` of the registered type with `OPTION_REPR` and
  each constructor's tag with its constant. The same test is owed for `SLIST_REPR`
  (the `qa` lead in the sprint plan). `qa` allocates both.
- *Build.* Built by `arch` in types with unit tests. `design`(primitives) designs
  against it.

**Row SR-8, declined: no stamp between the compiler and the runtime archive.**

- *Measured.* `src/exe.rs::find_bundle_lib` returns the first archive that exists
  among an environment path, the compiler's directory and its sibling profile
  directories. Nothing compares it with the compiler. The linked start compares a
  platform's stamp with the archive's `ABI_VERSION`; that is platform against
  runtime, not compiler against runtime. So a linked executable can meet an archive
  from another revision, as the exe-bundle memory already warns.
- *Why S129 adds nothing.* The review's §5 proposed a refusal for an archive built
  under another policy. Decision D2 leaves one policy for each revision, so two
  policies meet only through a stale archive. That exposure is the existing one for
  every change to the contract between emitted code and the runtime, and S129 does
  not change its kind.
- *Cost against the residual.* `ABI_VERSION` cannot be the stamp: by row SR-3b a
  revised inline limit does not step it, yet the archive compiles the limit in. The
  build identity cannot either: two builds of one commit share it, which is the
  development case. A sufficient stamp is a new maintained value, a symbol in the
  archive and a comparison in the stub, for a failure that the documented rebuild
  already prevents and that release packaging can remove by shipping the two
  together.
- *What S129 does carry.*
  - `arch`, with row SR-2: the inline limit's rustdoc says the runtime archive
    compiles it in and is rebuilt with the compiler.
  - `sprint`, Phase 5: the archive is rebuilt after the intrinsics and primitives
    steps and before any link-mode evidence, by the existing build hook.
- *Residual, for `sprint` to file as an action:* release packaging decides how a
  compiler and its archive are kept together. Owner `ops`, at Phase H release
  scoping.

**Primitives' trusted base under rows SR-5 to SR-7.** `arch`, 2026-12-12, S129
Phase 3, on two questions `design`(primitives) returned
([primitives §2.7](../primitives/primitives.md#27-sum-type-words)). No public line
changes. `arch` opened `crates/cranelisp-primitives/src/abi_facts.rs`,
`crates/cranelisp-primitives/src/adt.rs`, `crates/cranelisp-primitives/src/int.rs`,
`crates/cranelisp-primitives/src/marshal.rs`, both files' `tests.rs` under
`abi_facts/` and `int/`, and `crates/cranelisp-intrinsics/src/drop.rs`; it ran
nothing.

- *Approved: one producer of a field-less constructor's value.* `crates/cranelisp-primitives/src/adt.rs` gains it;
  `crates/cranelisp-primitives/src/int.rs::option_int` and
  `crates/cranelisp-primitives/src/marshal.rs::build_runtime_list` stop calling the
  produced-value adapter. The adapter's calling functions go from 16 to 15, counted
  in the primitives guard. Its precondition becomes: a fresh RC=1 value, or the tag
  of a field-less constructor of a type whose case holds it as a tag.
  - *Why.* Today two sites each adopt a literal word and ask nothing, so a policy
    revision would leave both wrong. One site that asks `fieldless_is_tag()` is the
    one decision point ([Principle 07](principles/07-single-source-of-truth.md)). The
    precondition's wording names a class where it named `None` and `SNil`; the sites
    that may rely on it fall from two to one.
  - *The user sees it before Phase 5.* Primitives' design routes an added site to
    `arch` and the user. No operation is added and the site count falls, so `arch`
    does not escalate it as a decision; `sprint` reports it at the Phase 3 to 4
    checkpoint.
- *Conditions.*
  1. The producer holds one adapter call, for the tag. Its block arm adopts at the
     node constructor's existing site.
  2. The producer adopts a word its callers supply, so the guard also pins the
     producer's calling functions: `option_int` and `build_runtime_list`. A third
     caller is a trusted-base change.
  3. Both in-repo cases are `TagOrBlock`, so no program reaches the block arm. A
     unit test calls the producer with `SumRepr::Blocks` and reads the stored tag,
     in the change-set that adds it.
- *Declined: a paired case-and-tag value published by types.* It would make
  condition 2 structural, at the cost of a public row for two crate-private callers.
- *Declined: the fallback.* Keeping both sites, each asking the case, with a
  field-less block builder open to both, keeps two tag adoptions and two copies of
  the decision.
- *Confirmed: a test may end an `Owned` that holds a tag with `into_raw()`, as the
  tag arm of a release that asked the case.* It is not a fourth use of `into_raw`
  and adds no operation: `consume_slist` does the same on `SNil`, destructuring and
  decrementing nothing.
  - An `Option Int` has no Rust release, because emitted glue releases it. Its units
    share one test helper that asks `classify(OPTION_REPR)`: a tag is discarded, a
    block goes to `consume_shallow`.
  - An SList is released through `consume_slist`, never discarded.
  - A bare `into_raw()` on a result the test expects to be a tag is refused: it
    disarms the leak report for a block returned in error.
- *Declined: a sum-typed release published by intrinsics.* No production code needs
  one (row SR-6; [Principle 02](principles/02-narrow-interfaces.md)).

### An impl shell is published with its cluster (row SH-1)

**Approved by `arch`, 2026-12-05. Built across types, typecheck and the binary in
S127 wave 4 (2026-12-09); reported at the
[S127 Phase 5 checkpoint](#s127-phase-5-checkpoint-2026-12-10).** Returned by `design`(typecheck) with
defect 1073. The binary's commit and discard points are
[`design`(int)'s reading](../int/s117-conformance-recovery.md#24-where-int-commits-and-discards-a-staging-table-for-row-sh-1).

- **What was opened before the build (2026-12-05).**
  - `crates/cranelisp-typecheck/src/form.rs::check_forms`: on `Ok` the binary drains
    staging into the live table. Its rustdoc promises an unchanged live table across
    any `Err`.
  - `crates/cranelisp-typecheck/src/traits/impl_check.rs`: the shell is staged in the
    trait home's live table and committed when its own implementation's bodies
    settle. It is the one write outside staging.
  - `crates/cranelisp-types/src/module.rs`: `StagedImplShell::commit` is empty and its
    `Drop` releases the reservation only. A shell is undone by
    `SymbolTable::rollback_trait_impl_shell` on the trait home's table. The table's
    private `transactions` field already clones to an empty value and is not
    serialised.
  - `crates/cranelisp-typecheck/src/result.rs`: `CheckResult` is cloneable and not
    generic over the code store, so it cannot hold the token.
- **The gap it closed.** A cluster could succeed in typecheck and fail in the
  binary, at codegen. The binary discarded staging, and the shell stayed live with
  no methods. The next call was refused with an internal symbol.
- **The decision.** A shell is part of its cluster's publication
  ([symbol-table lifecycle](symbol-table-lifecycle.md) §5.7,
  [Principle 26](principles/26-record-from-settled-state.md)). The side that
  publishes commits it, and the side that discards rolls it back. Typecheck stops
  committing live state on success.
- **Delta, in `crates/cranelisp-types/src/module.rs`.**
  - `pub fn hold_staged_impl_shell(&mut self, shell: StagedImplShell<C>)` on
    `SymbolTable<C, L>`. The table keeps the token, in the order given, until it is
    taken. The holder is a private field that is not serialised and clones to
    empty, as `transactions` does: a token cannot be copied, so a cloned table
    holds none and the original keeps them all. As built, the holder asserts
    in debug builds when a table is dropped still holding a token, except
    while unwinding.
  - `pub fn take_staged_impl_shells(&mut self) -> Vec<StagedImplShell<C>>` on
    `SymbolTable<C, L>`. It returns every held token in staging order and leaves the
    table holding none.
  - `pub fn trait_home(&self) -> &ModuleFullPath` on `StagedImplShell<C>`: the module
    whose table the token rolls back in.
  - `commit`, `rollback_trait_impl_shell` and the token's `Drop` do not change.
- **Typecheck's contract.** No item changes.
  - On `Ok`, every shell the cluster staged is live and uncommitted, and its token
    is held by the staging table of the module checked. Typecheck commits none.
  - On `Err`, a gap return included, typecheck has rolled back every shell itself,
    latest first, and the staging table holds no token. The promise of an unchanged
    live table stands. When a rollback is itself refused, the first refusal is
    the one reported.
  - The crate-private `ImplShellFrame` is the owner inside the call. It deposits
    on the `Ok` exit in place of committing.
- **The binary's contract.**
  - Whoever consumes or drops a staging table that `check_forms` returned `Ok` into
    takes its tokens first. Publication commits each. A discard rolls each back,
    latest first, in the live table of its `trait_home`, with no other module's
    write guard held.
  - A caller that never publishes, such as `/type` and the agent's dry run, always
    rolls back.
  - A rollback refused because the key changed meanwhile is reported; it is not
    dropped.
  - The owner that pairs a staging table with the session, and rolls back when
    dropped, is the binary's interior
    ([the staging owner](../int/s117-conformance-recovery.md#241-the-staging-owner-row-sh-1s-binary-interior-designed-2026-12-05-built-s127-as-srcworkerimpl_shellsrs)).
  - **A rollback whose home table is held is deferred, not waited for**
    (accepted by `arch`, 2026-12-09, as the built answer to the guard-order
    return below). Until the session's next drain site the refused cluster's
    shell stays live. Its rollback is parked with its home, and the next writer
    of its key applies it first, so a second staging is not refused (row SH-2,
    [symbol-table lifecycle §5.7](symbol-table-lifecycle.md#57-trait-declarations-and-implementations)).
    The drain sites and their order are the staging owner's.
- **Producers and consumers.** Producer: types. Consumers: typecheck's cluster frame
  and the binary's six callers. The index worker commits into its private tables.
- **Schema, ABI and baseline.** None for schema and ABI: the holder is not
  serialised. Types +3. Every other baseline +0.
- **The three questions.**
  - *Bounded context:* yes. Types owns the token and the table's transactions; the
    binary owns publication policy
    ([BC §6](bounded-contexts.md#6-binary--int--src--cratescranelisp-exe-bundle));
    typecheck owns neither and stops acting for one of them.
  - *Simple API:* yes. A shell has one commit point, the cluster's publication. The
    staging table is the one value every caller holds on every exit, so no result
    type grows and no second hand-over exists.
  - *Strongly typed:* yes at the level the token holds today, and no grade drops.
    A token dropped without commit or rollback still leaves its shell live, as it
    does now. A token whose drop is a detected fault would close that; it changes
    every current holder and is not this row.
- **What it costs.** A shell stays staged through codegen, not only through
  typecheck. A second staging of the same key in that time is refused, as it is
  during typecheck today. Two clusters staging one key are a duplicate
  implementation or a serial redefinition, so no conforming program meets it.
- **Grade.** Measured, at module level, on `qa`'s adequacy statement
  ([S127 evidence delta §19.21](../../tests/plan/s127-evidence-delta.md#1921-row-sh-1-the-restore-row-and-adequacy-across-three-surfaces)),
  which rests on `dev`'s reported runs. Types: the staging and rollback rows and
  the drop check on both legs. Typecheck: the deposit, shown red against a
  planted fault. The binary: one row per drain site, each red only under its own
  plant, and the rows that go red when the rollback is skipped. No end-to-end
  cell holds the deferred-rollback window. *Falsifier:* a cluster that typechecks
  and then fails in codegen, after which the trait home's live table still
  holds the shell past the next drain site.
- **Texts that follow the row.** The `check_forms` rustdoc and
  [typecheck traits, step 8](../typecheck/traits.md#registration-pipeline), which
  says a token rolls back when dropped: it does not, and the frame rolls back
  through the table call. [Symbol-table lifecycle](symbol-table-lifecycle.md) §5.7
  and [the trait-impl carrier](trait-impl-cache-carrier.md), revised by `arch` on
  2026-12-09.
- **Returns to `arch` if** a caller must publish from a clone of the staging table
  it checked into, a rollback needs a guard order the binary cannot give, or the
  macro checkpoint's scratch table cannot hand its tokens to the table that
  publishes.
- **Build order.** `dev`(types) for the three additions, by `arch`'s approval of the
  change-set; then `dev`(typecheck), with defect 1073's cluster-frame element; then
  `dev`(int). The first two may be one change-set.

### Declarations before the child (row SM-1)

**Approved by `arch`, 2026-12-05. Its two open points were ruled by the user on
2026-12-05 (rulings 2c and Q-B) and are spec §8.1.1, §8.5.4 and REPL §14.5. In
source; reported at the [S127 Phase 5 checkpoint](#s127-phase-5-checkpoint-2026-12-10).** It is the readiness condition [row AC-1](#the-access-rule-row-ac-1)'s rule 1
needs, stated before the access function so that the load-drive convergence can be
built first. `design`(int)'s interior is
[the module load drive](../int/s127-module-load-drive.md).

- **What was opened (2026-12-05, working tree).**
  - `crates/cranelisp-types/src/module.rs`: `SymbolTable::submodules` is a public
    field, documented as the declarations in source order, read by the binary for
    submodule loading.
  - `src/process_form/form_dispatch.rs::record_submodule_on_symbol_table` appends one
    declaration when its form is dispatched. A table whose module is blocked on an
    earlier import therefore holds only the declarations above that import.
  - `src/process_form/dependency.rs::mod_declarations` already derives a module's
    whole declaration list from its parsed forms, for the cycle walk. Spec §8.2.6
    makes that sound: `mod` forms are top-level and extracted before macro expansion.
  - `check_private_submodule_import` in the same file returns `Ok` when the parent
    has no table, and a child can load in that state.
- **The contract.**
  1. **Complete on sight.** From the moment a module's table is visible to another
     module, `submodules` holds every `mod` and `mod-` declaration of the source read
     for that module so far. For a file that is the whole file, recorded before any of
     its forms can block. For the REPL it is every declaration entered.
  2. **Ancestors first.** No table exists for a source child before the complete
     table of each of its ancestors. The single load drive establishes this for every
     route to a module: `import`, `export`, a qualified reference, `(mod name)`,
     `/mod`, a platform declaration, cache restore, and the two routes the wave 3
     review found outside it (2026-12-08, by reading; `dev`(int) closes both
     through the drive's ancestor step, and `design`(int) adds them to
     [the route census](../int/s127-module-load-drive.md#22-every-route-to-a-table)):
     - **A save that rebuilds a module from its own file**
       (`rebuild_from_file` in `src/session_v4/lifecycle.rs`). It installs a
       fresh table for a dotted module and queues its compile with no ancestor
       step, so a child whose parent is absent or does not declare it compiles
       and clears its failure. The save of a refused child is refused again
       while its parent still refuses it.
     - **A cache restore's load of a foreign trait home**
       (`src/process_form/cache_restore.rs`, the direct `try_cache_hit_load`
       for a writer's unloaded home). It can publish a dotted home's table
       before its parent's; the later dependency walk skips a table that
       exists.
     - **A source child needs its parent** (spec §8.1.1). The drive refuses to load
       a dotted source module when a prefix of its path has no source, or when its
       parent's complete list does not name it. A child file alone is not a module.
     - **The condition holds at every answer, not only at load.** REPL §14.2 step 3
       makes a rebuilt module's submodule declarations exactly those its saved
       source establishes. A loaded child whose declaration a save removes is
       therefore no longer a module: the drive does not answer it ready, and a
       module that reached it fails as a restart from the saved files would fail
       it. How the child's table is retired is `design`(int)'s.
     - **An ancestor whose source cannot be read or parsed** refuses the child's
       load. Its declarations are unknown, so the child's privacy is.
  3. **The ancestor is compiled** (spec §8.1.1). A reference to `p.c` from a program
     that never loaded `p` compiles `p` and `p`'s other declared children. A failure
     in `p` is the program's failure in every mode: it fails a `--run` or `--link`
     compile, and in the REPL it locks the session as the requested module's own
     failure does (REPL §14.5). The drive still records no wait and no dependency
     edge on the ancestor.
  4. **Loading is not access, and access is not existence.** The drive decides
     whether a module exists, and loads it whoever asks. Rule 1 decides who may reach
     it, once, when the reference is resolved
     ([Principle 24](principles/24-resolve-once.md)). The drive carries no privacy
     check and rule 1 carries no existence check.
  5. **A path level with no table, or with no declaration of the next segment,**
     reaches rule 1 only for a module that has no source: the synthetic
     `platform.<name>` of spec §8.9, whose prefix `platform` is no module. Such a
     level declares nothing private and constrains nothing.
- **What it declines.** The resolver reporting the ancestor as the module to load.
  The ancestor's declarations need its source read, and the asker does not wait on
  its typecheck. A module the parent imports can therefore refer to the parent's
  child while the parent is blocked on it, and no wait on the parent arises that
  could be read as a cycle. No `ResolutionGap` variant is added.
- **Producers and consumers.** Producer: the binary, the field's one writer.
  Consumers: the binary's submodule drive and save path, as today; row AC-1's access
  function, inside types, when it is built.
- **Schema, ABI and baseline.** The field, its order and its serialised form do not
  change; a restored table already holds the whole list. `CACHE_SCHEMA_VERSION` +1
  with the drive, by
  [the acceptance obligation](AGENTS.md#public-api-discipline): a child
  cached before the drive may have no declaring parent. No ABI effect; every
  baseline +0.
- **The three questions.**
  - *Bounded context:* yes. The table owns a module's structural declarations and the
    binary stays their one writer
    ([symbol-table lifecycle](symbol-table-lifecycle.md)). Types gains a reader of its
    own datum.
  - *Simple API:* yes. One carrier answers "what did this module declare"; no pending
    list, second lookup or gap variant is added
    ([Principle 07](principles/07-single-source-of-truth.md)).
  - *Strongly typed:* yes for items 1 to 4. **For item 5 it is no, and the row goes
    to the user with that answer.** "This prefix is no module" and "this module is
    not loaded" are both a missing table. They are told apart by the drive's order
    (item 2), which has one establishing site, and not by a representation. A marker
    in types for a prefix that is no module would represent it. That is a public
    addition serving one synthetic namespace, and an empty table cannot serve,
    because spec §8.5.4 requires "not found" where an empty table answers "no
    member". `arch` recommends accepting the row without the marker.
- **Grade.** Measured: the condition 49 cells for a private submodule reached by
  import and by qualified reference, with the parent loaded and not loaded. Item 2
  has one establishing site once the four drive copies converge; `review` greps for
  a table created for a dotted module outside it
  ([load drive §2.2](../int/s127-module-load-drive.md#22-every-route-to-a-table)).
  Item 5 is asserted. Its falsifier is a table for a source module one of whose
  ancestors has a source and no table; the same grep finds it.
- **Returns to `arch` if** a route creates a child's table outside the single drive,
  a mode runs a program whose ancestor failed to compile, a module the REPL creates
  with no file cannot meet item 2, a session can still evaluate through a child
  whose declaration a save removed, or item 4 changes which diagnostic a user sees
  first in a way `qa`'s cells refuse.
- **Texts that follow the row.** The `submodules` rustdoc, which `arch` revises in the
  change-set that builds the row; [symbol-table lifecycle](symbol-table-lifecycle.md),
  folded by `arch` when the row is reported. The load-drive design is `design`(int)'s;
  its first open question is answered by item 2.
- **Build order.** With the load-drive convergence, `dev`(int), ahead of row AC-1.
  Until AC-1 is built, `check_private_submodule_import` is the field's privacy reader
  and its skip becomes unreachable.

### The access rule (row AC-1)

**Approved by `arch`, 2026-12-07, on the user's rulings of 2026-12-05 (2a, 2b, 2c and
2d; spec §8.1.1, §8.2.3, §8.7.3). In source (`1b272fdd`); reported at the
[S127 Phase 5 checkpoint](#s127-phase-5-checkpoint-2026-12-10).** One decision point answers what a
module exposes to another, for a qualified reference, an `import` and an `export`
([Principle 24](principles/24-resolve-once.md),
[Principle 07](principles/07-single-source-of-truth.md)). The two rules it replaces
and their four divergences are read in
[S127 review §1](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/sprints/s127-architecture-review.md#1-where-names-are-resolved-through-a-module).

- **The rule.** For a module `m` after alias substitution, a spelling `n` and an
  accessing module `x`:
  1. **Reach** (spec §8.2.3). For each proper ancestor `A` of `m` whose subtree does
     not hold `x`: if `A`'s table declares the next segment of `m`'s path with
     `mod-`, the access is refused. An ancestor whose subtree holds `x` is not read.
     A level with no table or no declaration constrains nothing
     ([row SM-1](#declarations-before-the-child-row-sm-1), item 5).
  2. **A public exposure** of `n` in `m`, a public definition or an export, is
     exposed to every `x`. The terminal's own visibility and home are not consulted
     again, so a re-exported private name is reached through its exporter by import
     and by qualified reference alike (spec §8.7.3, re-export rule).
  3. **A private definition of `m`**, a bare member spelling of one included, is
     exposed to `x` in `m`'s subtree.
  4. **An import held by `m`** is exposed to no accessor (spec §8.7.3, "An import is
     local"; §8.6.5 rule 1). It is a private exposure whose terminal's home is
     another module.
  5. **A dotted member with no exposure of its own.** When rules 2 to 4 give `x`
     nothing under `P.member`, whatever candidates `m` holds there, the answer
     comes through the parent: for each terminal `h/Q` that
     rules 2 to 4 give for `P`, the terminal `h/Q.member` where `h` holds it (spec
     §8.5.2, §8.5.3). The key is minted by `member_key`. The own-module arm applies
     the same rule over the staged view (below).
     The member key's own visibility is not read. Across modules that is the
     specified outcome: a re-exported parent reaches its members by qualified
     reference as by import (spec §8.7.3). Within one home table it is sound only
     while no registration gives a member key a visibility other than its
     type's. That is asserted, with that registration as its falsifier, and
     graded by `qa`'s probe
     ([S127 evidence delta §17.1](../../tests/plan/s127-evidence-delta.md#171-the-parent-split-fallback-in-cranelisp-types)).
     One declaration form does not guarantee it: `deftype-` registers the
     canonical accessor public today, a typecheck defect that §17.1 records.
- **The answer** is every terminal rules 2 to 5 expose, deduplicated. Several
  terminals may be answered; spec §8.6.4 registration and §8.6.5 selection are not
  this rule's. With none, the refusal is typed:
  - `m` has no table: `QualifiedModuleUnknown`, the load gap, as today;
  - rule 1: `PrivateSubmodule`;
  - `m` defines `n` privately, `x` is outside its subtree and rule 5 gives nothing:
    `PrivateInaccessible`, with `m` as the defining module;
  - otherwise not found. An import alone does not define `m/n`.
- **Globs.** `[*]` and `Parent.*` take rule 1, then the public exposures only, which
  `public_name_candidates` already gives (spec §8.7.3).
- **Delta, in `crates/cranelisp-types`, re-exported at the crate root.**

  ```rust
  pub fn exposed_terminals<C: CodeStore, L: LinkerStore>(
      symbol_tables: &SymbolTables<C, L>,
      module: &ModuleFullPath,
      name: &Symbol,
      accessor: &ModuleFullPath,
      span: Span,
  ) -> Result<Vec<FQSymbol>, ResolveError>;

  pub fn check_module_reachable<C: CodeStore, L: LinkerStore>(
      symbol_tables: &SymbolTables<C, L>,
      module: &ModuleFullPath,
      accessor: &ModuleFullPath,
      span: Span,
  ) -> Result<(), ResolveError>;

  impl ModuleFullPath {
      pub fn is_in_subtree_of(&self, ancestor: &ModuleFullPath) -> bool;
  }

  // in `ResolveError`, which is `#[non_exhaustive]`
  PrivateSubmodule {
      module: ModuleFullPath,      // the submodule declared `mod-`
      declared_in: ModuleFullPath, // the ancestor that declares it
      from_module: ModuleFullPath,
      span: Span,
  }
  ```

  - `exposed_terminals` is the whole rule for a named entry. `Ok` is never empty.
  - `check_module_reachable` is rule 1 alone, for a glob. `exposed_terminals` applies
    it itself.
  - `is_in_subtree_of` holds for the path itself and for a dotted descendant. An
    empty ancestor holds every path, as the installer's copy has it today.
  - `span` only attributes the refusal, as elsewhere in `resolve`.
  - Nothing public is removed.
- **Changes of meaning. No item changes.** `SymbolTable::record_lookup_dependency`
  is not among them: it records the module asked about and nothing else, as today.
  - `ResolutionScope`'s qualified arm for another module answers by this rule. It
    stops testing the terminal's visibility against the terminal's home, and it stops
    reading the binding stored under the spelling as a second source.
  - **Its own-module arm gains rule 5** (`design`(typecheck)'s return, approved
    2026-12-07). The arm still reads the caller's staged view and keeps its order:
    the candidates whose home is the current module, else its exports, never an
    import. When that order gives nothing under a dotted `P.member`, an import
    under that spelling included, it resolves
    `P` in that order and answers `h/Q.member` where `h` holds it. One rule then
    answers a dotted spelling behind any qualifier, in value and pattern position,
    and typecheck deletes `OwnDotted`, `DottedMember`'s parent scope and
    `ParentScope` ([typecheck §3.7](../typecheck/typecheck.md#37-own-module-qualified-names)).
    A dotted member through a re-exporting module therefore resolves inside that
    module. A local `T` still wins over an
    imported one.
- **Ancestors are inputs to an acceptance, and the binary derives them.** An
  ancestor outside the accessor's line decides reach (rule 1), and every ancestor
  decides whether `m` is a module at all (row SM-1, item 2).
  - The binary derives the proper ancestors of each recorded module, other than
    the table's own module, in one crate-private function. Reload selection and
    the cache closure read it, so a save that changes `mod` to `mod-` or drops a
    declaration selects the accessor and misses its cache
    ([load drive §5](../int/s127-module-load-drive.md#5-lookup-dependencies-and-failure-records-row-ac-1)).
  - Reload order, the publication cycle check and the completion graph do not read
    it. An ancestor is no dependency (spec §8.10.1; row SM-1, item 3).
  - Types stores no ancestor. They are a function of the path
    ([Principle 07](principles/07-single-source-of-truth.md)), and the binary's one
    edge function cannot tell a stored ancestor from a module asked about.
    **Declined, 2026-12-07, on `design`(int)'s return:** `arch`'s first delta stored
    them in the lookup set. That refuses an acyclic program as circular: `p`
    declares `c` and `d` and imports `p.c`, and `p.c` calls `p.d/g`. A second set
    in types would avoid it at the cost of a public addition and a persisted
    shape.
- **Caller obligations, for the rustdoc.**
  - `module` is the path after alias substitution.
  - The caller holds no guard on any table across the call. The rule reads `m`'s
    table and the tables of ancestors outside `x`'s line, never `x`'s own or an
    ancestor of `x`.
- **Removed, none of it public.**
  - `resolve.rs`: `visibility_check`, `in_subtree`, the stored-binding fallback of
    the foreign arm, and the walk compiled out under `#[cfg(any())]`.
  - `src/imports.rs`: `is_in_subtree` and the filter in `collect_name`.
  - `src/process_form/dependency.rs`: `check_private_submodule_import` and
    `path_in_subtree`.
  - `src/session_v4/index_worker.rs`: `path_in_subtree`.
- **Producers and consumers.** Producer: types.
  - The binary's installer, `src/imports.rs`, a new consumer edge on an existing
    dependency. `collect_name` binds what `exposed_terminals` returns under the local
    name with the import's or export's visibility. The glob arms call
    `check_module_reachable` first. It records each module it installs from as a
    lookup dependency.
  - The binary records `PrivateSubmodule::declared_in` as a module the refused
    accessor failed against, so that a save of the declaring module recompiles it
    (REPL §14.2 step 4). Where it records is `design`(int)'s.
  - `src/process_form/dependency.rs` and `src/session_v4/index_worker.rs` read the
    predicate. The index keeps its own scan of `mod-` declarations, because it holds
    modules the session has not loaded
    ([Principle 24](principles/24-resolve-once.md), the `/search` carve-out).
  - Typecheck and macro-head recognition reach the rule through `ResolutionScope`
    with no item change. Typecheck's projection of `ResolveError` carries the new
    variant.
- **Schema, ABI and baseline.**
  - `CACHE_SCHEMA_VERSION` +1 in the change-set that switches the resolver, by
    [the acceptance obligation](AGENTS.md#public-api-discipline): a module
    cached under the old rules may hold an acceptance the rule refuses. The
    persisted shape does not change.
  - No ABI effect.
  - **Types +9:** the variant line and its four field lines; the
    `impl cranelisp_types::ModuleFullPath` line and the `is_in_subtree_of` line; the
    two function lines. Every other baseline +0.
- **The three questions.**
  - *Bounded context:* yes. The rule is a query over the symbol tables, which types
    owns ([Principle 15](principles/15-facade-types-live-with-behavior.md)). The
    binary keeps installation and gives up a decision it copied in S76. No
    dependency is added.
  - *Simple API:* yes. One path answers "what does `m` expose to `x`". The additions
    replace a consumer-side rule and four predicate copies. The installer binds the
    returned terminals as given. The second function exists because a glob has no
    spelling to ask about.
  - *Strongly typed:* yes. Each refusal is a variant a consumer acts on:
    `PrivateSubmodule` names the declaring module with a module path, where reusing
    `PrivateInaccessible` would have put a module name in a `Symbol`.
    `NameCandidate.visibility` still means "exported from this table" for an
    exposure and "declared private" for a definition, told apart by the candidate's
    home; that reading stays inside the function. The non-empty `Ok` is a
    convention, as it is for `resolve_candidates`. Row SM-1's item 5 is the one
    reading this rule takes from an order and not from a representation.
- **Grade.** Structural for "import, export and qualified reference agree": there is
  one decision point. Measured for the rule's content: condition 49's cells, and
  module tests in the types change-set for each rule and each refusal. Asserted for
  the derived ancestors, with named falsifiers: a cached accessor that keeps its
  acceptance after an ancestor changes `mod` to `mod-`, and the acyclic program
  above refused as circular; `qa` decides whether cells are owed.
- **What changes for a user.** Leads for `qa`'s cells.
  - Accepted where refused today: a private type's bare member written qualified
    from the subtree (D1); a re-exported private name written qualified through its
    exporter; a dotted member written through a re-exporting module from outside
    it (`spec_08_modules::s127_dotted_reexport_*`).
  - Refused where accepted today: a qualified reference, an `export` or a glob
    through a private submodule from outside its declaring subtree (D3); a child's
    import of a name its parent only imported.
  - An import and a qualified reference refused for one cause carry one typed
    refusal. The wording an existing cell pins is `qa`'s to reconcile.
- **Returns to `arch` if** a consumer must hold a table guard across the call, a
  derived ancestor reaches an order or cycle check, a qualified
  dotted spelling still needs a parent split in typecheck after rule 5, or the
  index's scan and rule 1 are found to disagree on a `/search` row.
- **Texts that follow the row.** The rustdoc of the additions;
  [resolution](#resolution) in this document
  and [bounded contexts §7](bounded-contexts.md#7-cross-crate-types--cratescranelisp-types),
  revised by `arch` in the change-set that builds the row.
  The binary's side is
  [the load drive, section 5](../int/s127-module-load-drive.md#5-lookup-dependencies-and-failure-records-row-ac-1),
  `design`(int)'s; its private-submodule-import design retired with
  `check_private_submodule_import`.
- **Build order.** After row SM-1 and the load drive. `dev`(types) for the delta, the
  resolver's foreign arm, the removal of the compiled-out walk and the module tests,
  by `arch`'s approval of the change-set; then `dev`(int) for the installer, the
  predicate's three readers and the schema step, taken in the binary's change-set
  as rows TM-1 and WO-1 took theirs; then `dev`(typecheck) to delete the own-module
  dotted split
  ([typecheck §3.7](../typecheck/typecheck.md#37-own-module-qualified-names)).

### Overlap at registration (row OV-1)

**Approved by `arch`, 2026-12-07, on the user's rulings of 2026-12-05 and
2026-12-06 (spec §8.6.4, §8.6.5, §8.8.3), with the exact signature
`design`(typecheck) returned the same day. In source (`ab1c8e41`); reported at the
[S127 Phase 5 checkpoint](#s127-phase-5-checkpoint-2026-12-10).** The comparison, its
cluster-end asker and its diagnostics are
[typecheck §5.3](../typecheck/typecheck.md#53-overlap-at-registration-row-ov-1).

- **The requirement.** A module is refused when two distinct value declarations
  under one of its spellings have inferred, generalised schemes that unify on type
  structure, bounds disregarded, any one pair of constituent signatures sufficing.
  The refusal does not wait for a use.
- **Where a complete scheme is.** The comparison reads published schemes only
  ([Principle 26](principles/26-record-from-settled-state.md)).
  - **A declaration in another module** — an import, an export, a glob member, a
    prelude name: on its terminal's `Decl` in the home module's published table.
    The installer already installs only from a module whose generation has
    published ([int §6.11](../int/int.md#611-module-cycles-at-publication),
    *Declaration readiness*), so the scheme is complete when the exposure is
    written.
  - **A derived member** — a constructor, an accessor, a trait method: complete when
    its type or trait declaration registers.
  - **A definition of the module being compiled:** complete when its cluster's
    inference has generalised it, inside `check_forms`, before the cluster is
    published. It does not exist earlier, whatever signature was written.
- **The decision: one predicate, owned by typecheck, asked at the two points where
  a candidate set can gain a member.**
  - *At the end of a cluster's inference,* inside `check_forms` and before it
    returns `Ok`: each definition of the cluster against every other candidate under
    its spelling, staged, live and public prelude. Every caller of `check_forms` is
    covered by the one site, and a refusal is an `Err`, which leaves the live table
    unchanged.
  - *Before the binary writes a batch of import or export exposures:* each exposure
    against the candidates its spelling already has and against the rest of the
    batch, and against the prelude's public candidates when the module has the
    fallback. This is the point where the binary already validates a whole batch
    before any write
    ([int §6.7](../int/int.md#67-public-candidate-exposure--the-export-closure-gate)).
  - The predicate is typecheck's because unification is. Types holds the schemes
    and no unifier, and a second unifier there would be a second answer to "do
    these types unify". So the refusal is not made inside
    `SymbolTable::expose_candidate`, and the table can still hold an overlapping
    pair.
- **Delta, in `cranelisp-typecheck`, at the crate root.**

  ```rust
  pub fn check_exposure_overlap<C: CodeStore, L: LinkerStore>(
      symbol_tables: &SymbolTables<C, L>,
      module: &ModuleFullPath,
      prelude_fallback: &PreludeFallback,
      exposures: &[(Symbol, FQSymbol)],
      span: Span,
  ) -> Result<(), CranelispError>;
  ```

  - Each exposure is a local spelling and the terminal it binds. It is compared
    with the module's live candidates of that spelling, with the prelude's public
    candidates when the module has the fallback, and with the rest of the batch.
  - The refusal is the located error the installer already returns. Which pair it
    names is decided by display order, never by batch order.
  - Caller obligations, for the rustdoc: call it before any exposure of the batch
    is written, and hold no table guard across the call.
  - Typecheck's own call at the cluster end is not public. No type is added:
    `PreludeFallback`, `Symbol`, `FQSymbol` and `CranelispError` are public today.
- **Producers and consumers.** Producer: typecheck. Consumer: the binary's
  installer, `src/imports.rs`, on an existing dependency.
- **Schema, ABI and baseline.** `CACHE_SCHEMA_VERSION` +1 with the installer's
  call, by [the acceptance obligation](AGENTS.md#public-api-discipline): a
  module cached before the check may hold a pair it refuses. No ABI effect.
  Typecheck +1; every other baseline +0.
- **The three questions.**
  - *Bounded context:* yes. The comparison lives with the unifier, and the binary
    keeps installation.
  - *Simple API:* yes. One predicate with two askers; neither compares schemes
    itself, and the installer forwards the error it is given. Every parameter is
    data the function cannot reach: the tables, the module, its fallback bit and
    the batch not yet written.
  - *Strongly typed:* yes for what the row adds. The exposure pair uses the
    published identifier types. That no registered module holds an overlapping
    pair is not carried by the table; it is measured.
- **Timing a user can observe. None is a choice that needs a ruling.**
  - Two foreign declarations that overlap are refused when the second is installed,
    before any form of the module is typechecked.
  - A definition that overlaps a foreign declaration is refused when its cluster
    has been inferred. A cluster that fails inference for another reason reports
    that error and no overlap, because no scheme exists to compare. The module is
    refused either way.
  - A use that is ambiguous between two candidates which also overlap can be met
    during the same inference. The module is refused either way. Which of the two
    diagnostics is reported is typecheck's interior and no part of this row: the
    specification orders registration before selection and states no diagnostic
    precedence. `design`(typecheck) reports the overlap by parking the ambiguous
    use until the cluster end, and weighs that mechanism's cost against the
    diagnostic it buys.
  - Across REPL turns the later turn is refused, whichever of the two declarations
    it enters. A redefinition whose new scheme overlaps is refused as a new
    definition is.
  - A dependency edited so that its scheme now overlaps in a dependent refuses the
    dependent when it is recompiled, in a cascade or at a restart.
- **The definition/export restriction** (condition 48) stays a separate rule, since
  it refuses a pair whatever the types. Its gate stays where
  [the load-drive design §3.1](../int/s127-module-load-drive.md#31-placement) puts
  it, in the binary.
- **Grade.** Measured, by the cells `qa` allocates for spec §8.6.4, with the
  predicate's module tests in typecheck's change-set. Not structural.
- **Not measured.** `qa`'s census
  ([evidence delta §7](../../tests/plan/s127-evidence-delta.md#7-the-act-1125-census))
  counted the study's three options. The rule as ruled compares inferred schemes
  with bounds disregarded, which no option was. Its refusals in `stdlib/`,
  `examples/` and `exemplar/` are not known, and a trait method whose type is a
  variable applied to an argument can unify with every concrete function of that
  shape under its spelling. `arch` asks `qa` for that count before the waves are
  fixed.
- **Returns to `arch` if** the installer needs a result other than the error it
  forwards, or the batch must carry more than a spelling and a terminal.
  `design`(typecheck) has shown that neither asker covers the other: the installer
  runs before any definition has a scheme, and a module that only imports runs no
  cluster.
- **Build order.** `dev`(typecheck), then `dev`(int) for the installer's call.
  Independent of rows AC-1 and SM-1.

### The compilation nesting limit (row NL-1)

**Approved by `arch`, 2026-12-07, on the user's ruling of 2026-12-05 ("use
reasonable limits"; spec appendix C §C.7). In source, with the binary's two walks
(`src/expander.rs`, `src/marshal.rs`); reported at the
[S127 Phase 5 checkpoint](#s127-phase-5-checkpoint-2026-12-10).**

- **The value: 512.** It is set from the headroom measured for defect 1067
  ([binary concurrency §2.11](../int/concurrency-architecture.md#211-the-stack-a-compile-walk-runs-on-s127-defect-1067-not-in-source)):
  on the debug build a compile walk costs about 36 KiB of stack for each level of
  the tree it walks, and the 64 MiB a compile thread is given
  ([bounded contexts §6](bounded-contexts.md#6-binary--int--src--cratescranelisp-exe-bundle))
  carries about 1,800 levels.
  - 512 levels of nested application need 18.2 MiB, measured: 3.5 times the
    headroom on the shapes measured, kept for the shapes that are not.
  - The deepest bracket nesting in `stdlib/`, `examples/` and `exemplar/` is 49.
  - The release build is not measured; its frames are smaller.
- **What is counted.** Two depths, each held to the one constant. A list, a vector
  and an annotated form each take one level below the form that holds them, and an
  atom takes none ([frontend §4](../frontend/frontend.md#4-the-compilation-nesting-limit)).
  - *Bracket nesting:* the depth of a form's lists, vectors and annotated forms, as
    read and as expanded.
  - *Built nesting:* the depth of the tree the AST build produces from the form,
    over expressions, patterns and type expressions, with quoted data counted as
    lowered.
  - Built nesting is the one that bounds the compile walks, because they recurse
    on the built tree. It exceeds bracket nesting for quoted data: the frontend
    lowers a quoted list to a chain of constructor applications, one level for
    each **element**. **Measured 2026-12-07** on the debug binary of 2026-12-05,
    `--run --no-cache`: a flat quoted list of 60 elements exhausts today's
    default worker stack, and one of 3,000 elements exhausts 64 MiB. A limit on
    bracket nesting alone therefore bounds nothing.
- **Where it is enforced.**
  - **The AST build is the gate.** `build_form`, `build_forms` and `build_expr`
    count built nesting as they descend and refuse past the constant. Every form
    reaches typecheck and the backend through them, after expansion, so code a
    macro wrote and the reader never saw is bounded with the rest
    ([macro expansion ownership](macro-expansion-ownership.md) §1). The gate keeps
    the one count: bracket nesting is already held by the walks before it
    ([AST builder §9.1](../frontend/ast-builder.md#91-what-the-gate-counts)).
  - **Each walk that runs before the gate bounds its own recursion** with the same
    constant, on bracket nesting: the reader; the frontend's quote lowering; and,
    in the binary, the conversion of a macro's result and the expand loop's
    descent, which meets a result spliced below its call.
  - **The quote lowering also bounds the tree it emits,** in the levels the gate
    will count, and refuses at the written list
    ([quasiquote fold §8.1](../frontend/quasiquote-fold.md#81-two-bounds-what-the-walk-descends-and-what-it-emits)).
    It checks a container's depth before it builds the chain, because a long
    list built first would exhaust the stack when the chain is dropped.
    - The emitted bound counts only what the lowering itself emits:
      constructors, cons cells and lowered atoms. **An unquoted or spliced
      expression adds no emitted depth** (`arch`, 2026-12-08, on
      `design`(frontend)'s return). The lowering cannot count it as the gate
      will, since the gate does not count fixed-shape brackets such as a
      binding, parameter or arm vector, and a bracket count there refused
      forms the gate builds. The expression's own nesting is held by the
      descent bound before the gate and by the gate after it.
  - No walk before the gate refuses a form the gate would build.
  - No walk after the gate counts. Typecheck and the backend add no limit of their
    own.
- **The refusal** is a compile error located at the form where the count passes
  the constant. A node the quote lowering or a macro produced carries the written
  form it came from. It is distinct from the macro expansion iteration limit (spec
  §9.3.3) and the trait instantiation depth limit (spec §3.10).
- **Delta.** `pub const COMPILATION_NESTING_LIMIT: usize = 512;` at the root of
  `cranelisp-frontend`, read by the binary's two walks. The three build entries
  and `parse` keep their signatures and return the error they already return.
- **Removed: `expand_quote_template`** (`arch`, 2026-12-08, on `dev`(frontend)'s
  return). It returns a bare `Sexp`, so it cannot refuse a deep quote, and no
  other crate calls it. A public lowering outside the limit is a second path
  past the gate ([Principle 02](principles/02-narrow-interfaces.md)). It leaves
  the crate root and the `quasiquote` module's surface: frontend −2. Each of
  the three answers is yes. Every quote is lowered through
  `expand_quasiquotes`.
- **Producers and consumers.** Producer: frontend. Consumer: the binary's expand
  loop and macro-result conversion. Frontend +1 and −2; every other baseline +0.
  `CACHE_SCHEMA_VERSION` +1 with the gate, by
  [the acceptance obligation](AGENTS.md#public-api-discipline). No ABI effect.
- **The three questions.** Bounded context: yes, the frontend owns the tree the
  limit measures, and the binary owns no second number. Simple API: yes, one
  constant and one quote lowering. Strongly typed: yes for what the row adds; that a built tree is within
  the limit is held by the gate and not by the tree's type.
- **The exact boundary** (`arch`, 2026-12-08, on `qa`'s finding). The count is
  over the whole top-level form, and the form itself is level 1 when it is a
  list, vector or annotated form. A form whose deepest compound is at level 512
  compiles, and one at level 513 is refused.
  - A top-level expression of 512 nested applications compiles; 513 is refused.
  - Inside `(defn f [] …)` the `defn` takes level 1, so a body of 511 nested
    applications compiles and 512 is refused. That is the rule, not a defect.
  - A level the user did not write and no macro wrote, such as a wrapper a mode
    puts around an expression, is not counted. A mode that refuses a top-level
    expression of 512 nested applications counts such a level and is a defect.
- **What a user meets.** A top-level call nested 512 deep is the deepest that
  compiles.
  Quoted data nests three built levels to a written level, so `'(a (a …))` is
  refused past about 170 levels, with the nesting diagnostic located in the
  quote. A flat quoted list depends on a choice the user has not made:
  - **If the chunked lowering is adopted**
    ([quasiquote fold §8.3](../frontend/quasiquote-fold.md#83-a-flatter-lowering-for-long-lists),
    `design`(frontend)'s recommendation and `arch`'s): a flat quoted list costs
    about twice the square root of its length and is refused past about 65,000
    elements. A list of 16 elements or fewer lowers as today, and the longest in
    the corpus has 7. The change is interior to the frontend: no public item,
    schema, ABI or specification moves.
  - **If it is carried:** a flat quoted list is refused past about 510 elements
    with the nesting diagnostic, though it has no nesting. The proposal is then
    triggered by a user or corpus program meeting that.
  - Either way, lowering quoted data to a constant would remove the cost of
    quoted nesting. It needs a new expression form across types, typecheck and
    the backend, and is not proposed.
- **Grade.** Measured: a form at the limit compiles and one past it is refused with
  its location, in each mode, for each shape `qa` allocates, a macro-written form
  among them, on a thread of the stated stack. Asserted, with a named falsifier,
  for a walk whose recursion grows with something other than the built tree's
  nesting: a program within the limit that exhausts a compile thread's stack. Each
  such finding is a defect of that walk.
- **It rests on the stack contract.** The headroom holds on a thread spawned with
  the binary's compile-stack constant. `design`(int) lists every thread that runs
  the reader, the expand loop or the AST build, the background index's among them,
  and a thread outside the list returns to `arch`.
- **Returns to `arch` if** a form at the limit exhausts a compile thread's stack in
  either build profile, a walk before the gate cannot count without a signature
  change, or the location of a macro-written form cannot name a written form.
- **Texts that follow the row.**
  [Bounded contexts §1](bounded-contexts.md#1-frontend--cratescranelisp-frontend)
  and its §6, revised by `arch` in the change-set that builds the row; the
  frontend and binary designs.
- **Build order.** `dev`(frontend) for the constant, the gate, the reader and the
  quote lowering, with module tests at and past the limit; then `dev`(int).
  Defect 1067's stack constant is built first or with it.

### Impl coherence at the shell key (row IC-1)

**Approved by `arch`, 2026-12-09, on the user's ruling 3 (b) of that day (spec
§7.3, "Impl coherence and declaring module"). In source: the crate-private
`check_impl_coherence`. Reported at the
[S127 Phase 5 checkpoint](#s127-phase-5-checkpoint-2026-12-10).**

- **What was opened before the build (2026-12-09).**
  - `crates/cranelisp-types/src/module.rs`: a pair has one discovery shell, at
    `trait_impl_key` in the trait home's table, and the shell carries
    `impl_module`. `stage_trait_impl_shell` retains whatever shell is there and
    replaces it, whoever wrote it. `enrol_written_trait_impl` refuses a
    divergent shell with a message about stale cache metadata.
  - Fresh registration in every mode reaches the first through typecheck; a
    cache restore reaches the second. No other code writes a shell.
- **The decision.** One crate-private predicate in `cranelisp-types`, called by
  both functions before they write: a prior shell at the key whose
  `impl_module` differs from the candidate's refuses the candidate. A REPL
  turn, a file load, `--run`, `--link` and a restore therefore take one
  decision ([Principle 24](principles/24-resolve-once.md),
  [Principle 11](principles/11-single-pipeline-mode-parameters.md)).
  - The same module re-entering its own pair replaces it, as today (spec
    §5.4.5).
  - **The refusal names both modules, in path order,** with no holder and
    proposer roles (amended 2026-12-09 on `design`(int)'s return). When two
    files meet, which one enrolled first depends on load order, so a text
    naming only the holder would differ between runs and between a source run
    and a restored one. Naming both always names the declaring module, which
    spec §7.3 requires. *Falsifier:* a restored run whose refusal names a
    different pair of modules, or a different order, from the source run's.
  - **The predicate refuses before anything is written or reserved**
    (confirmed on `design`(typecheck)'s record). In `stage_trait_impl_shell`
    it runs before the staging reservation and before the binding is replaced;
    in `enrol_written_trait_impl`, before the insert. A refused candidate
    leaves the prior shell, its revision and the key's reservation as they
    were. *Falsifier:* a prior shell or a reservation changed after a refused
    stage.
  - A restored refusal is located at the writer module only, because the
    written record carries no span. Spec §7.3 requires no location.
- **No other path writes a shell** (amended 2026-12-09 on `review`'s finding). The first build left two generic writers that could replace
  a shell with another module's: `SymbolTable::install_binding`, and the
  collision rule of `publish_staged`. No production caller was found using
  either, and both predate the row.
  - `install_binding` refuses a `Decl::ImplShell`, as it already refuses a
    callable, an overload, a macro and a trait method: a shell is created only
    through its two funnels. `enrol_written_trait_impl` writes through the
    table's private path instead.
  - Publication applies the same predicate where a staged shell meets a live
    one, and refuses a different module's with the `WrongState` it already
    returns for a displacement it does not allow. It is a predicate and not an
    outright refusal of staged shells because `arch` has not established by
    reading that no staging table ever carries one.
  - No item changes; every baseline +0. Both are changes of meaning.
  - *Falsifier:* a `Decl::ImplShell` reaching a table by any call but the two
    funnels and publication; `review` greps for the construction and for a
    shell passed to `install_binding`.
  - **On restore,** a divergent shell from the same module stays the
    cache-staleness error. Only a different module is the coherence refusal,
    and it is a program error, not a miss to rebuild from source.
- **Delta.** No item changes; every baseline +0. The meaning of both functions
  changes: each now refuses a candidate it accepted or misreported. The reason
  travels as text in the `ModuleError` each already returns. Typecheck adds the
  impl form's location and decides nothing.
- **Schema.** The compiler refuses programs it accepted, so
  [the acceptance obligation](AGENTS.md#public-api-discipline) applies. It
  rides S127's one step, 42 to 43, which is in the working tree. No persisted
  shape and no ABI changes.
- **The three questions.**
  - *Bounded context:* yes. Types owns the shell, its key and both writers.
  - *Simple API:* yes. Both writers already read the prior occupant; no
    function, parameter or second path is added.
  - *Strongly typed:* partly. The refusal is told from the neighbouring ones
    by its text, as the divergent-shell refusal is today, so no grade drops. A
    consumer that must tell it apart by type needs a new error variant, which
    is a public addition and returns to `arch`.
- **Open, with the user (asked 2026-12-09).** Do two writers of one pair,
  loaded in one session with no module that imports both, meet?
  - The key holds one shell for a session, so this decision reads "both
    published in one session" as "meet". That equals spec §8.6.7 when every
    loaded module is in the entry's import closure.
  - It refuses more than §8.6.7 where two writers are loaded with no common
    importer: a REPL session that loads each on its own, or a sibling compiled
    only because its parent was
    ([row SM-1](#declarations-before-the-child-row-sm-1), item 3).
  - **The build refuses in the meantime.** Today the second writer silently
    replaces the first's shell, which is wrong under either answer.
  - If the answer is that they do not meet, one key cannot hold both and
    discovery must be answered for each importer. That is a larger change, not
    drafted here.
- **Grade.** Structural for the two funnels: both call the one predicate, read
  in source 2026-12-09. Not yet for the table as a whole, until the generic
  writers above are closed. `dev` reports seven planted
  faults caught by its module tests; `arch` has not seen the runs. The outcome
  in each mode is `qa`'s cells (evidence delta §19.39).
- **Returns to `arch` if** a route writes a shell through neither function, a
  cell needs the refusal as a typed error, or the user's answer is that
  unimported writers do not meet.
- **Texts that follow the row.** The rustdoc of both functions;
  [the trait-impl carrier](trait-impl-cache-carrier.md) §4 and
  [symbol-table lifecycle](symbol-table-lifecycle.md) §5.7, revised by `arch`
  on 2026-12-09. `design`(typecheck) records that
  typecheck only locates the refusal; `design`(int) records the restore's
  program error.
- **Build order.** `dev`(types) for the predicate with module tests on both
  writers, each with its same-module control, the same text from either
  enrolment order, and an unchanged prior shell and reservation after a
  refusal; then `dev`(typecheck) and
  `dev`(int) for the location and the restore's report.

### Impl shells are not snapshot content (row IS-1)

**Approved by `arch`, 2026-12-10, conditional on measurement (below). Built by
`dev`(types) the same day; the condition held. Reported at the
[S127 Phase 5 checkpoint](#s127-phase-5-checkpoint-2026-12-10).**
Returned by `design`(int) and `dev`(`src/`) with the opener token of
[int §7.7](../int/int.md#77-one-generation-beside-an-entry-act-1083).

- **The gap.** A trait home's `.meta.json` persists its whole `symbols` map,
  other modules' impl shells included (`dev`'s reading; `arch` found no filter
  in source). `stage_trait_impl_shell` writes an uncommitted shell into the
  home's live table during another module's `check_forms`, and nothing opens
  the home's generation there. A home's object pass can therefore snapshot and
  persist an uncommitted shell, and a later session restore it. Derived from
  source, not reproduced.
- **The decision.** No shell is persisted, so a staged one cannot be.
  [The trait-impl carrier](trait-impl-cache-carrier.md) §7 already makes the
  writer's `WrittenTraitImpl` record the sole persistence authority and the
  home's shell a live-session discovery fact; its §5 has restore re-enrol
  every shell from the writer's records. A persisted shell is a second
  persistence authority
  ([Principle 07](principles/07-single-source-of-truth.md)), and it also
  outlives a writer that changed or was removed.
- **Delta, in `cranelisp-types`.** The persisted form of a `SymbolTable`
  omits every binding whose declaration is `Decl::ImplShell`, a module's own
  included. No item changes; every baseline +0. The live table is unchanged.
- **Schema.** The meaning of a persisted table changes, so the change-set
  rides the S127 step, 42 to 43, when it lands with it, and steps
  `CACHE_SCHEMA_VERSION` again otherwise. No ABI effect.
- **Declined.**
  - *The binary opens the home around `check_forms`.* It cannot name the home
    before typecheck resolves the trait, and opening it re-runs the home's
    object pass for each foreign impl, which is the cross-module cache timing
    the carrier's §7 rejects.
  - *A capability the types writer requires.* A public change through three
    crates to protect a datum that should not be persisted.
- **The three questions.** Bounded context: yes, types owns the serde shape
  and the shell. Simple API: yes, one persistence authority and nothing added.
  Strongly typed: yes for what it adds; that a restored table holds no shell
  before enrolment follows from the persisted form.
- **Condition, measured inside the build.** Every warm-restore cell stays
  green with the omission. The case to look for is a trait home restored with
  no writer record to re-enrol from, so that dispatch after a restore lacks a
  shell a fresh run has.
  - **It held** (2026-12-10, `dev`'s reported run, relayed by `sprint`; `arch`
    saw no log): all 477 warm, restore and cache cells green, the restart cell
    for a pair held by another module among them.
  - Had it failed, the row would have returned to `arch`, with the gap carried
    as an accepted residual and not closed by the opener.
- **Grade: structural.** `symbols` serialises through a view that omits every
  impl shell, read in source 2026-12-10, so an omitted declaration cannot be
  restored. `dev` reports a red-first round-trip module test and two planted
  faults caught.
- **Texts that follow the row.** The trait-impl carrier §5 and §7, revised by
  `arch` on 2026-12-10; `design`(int) records in int
  §7.7 that shell staging needs no home token.
- **Build order.** `dev`(types), then the warm-restore run.

### The impl-fixed trait variable (row IV-1)

`arch`, 2026-12-13, S130 Phase 3: the exact lines, fixed from `design`(typecheck)'s
design ([traits §3.3](../typecheck/traits.md#33-the-impl-fixed-binding-and-bounds-with-an-argument-row-iv-1))
under the user's decision to build (2026-12-13) and the ruling that a trait method
may bound a caller-chosen variable (language §3.9.2). In source; reported at the
[S130 checkpoint](#s130-phase-5-checkpoint-2026-12-16). The
[S130 review §3.1](../../sprints/s130-architecture-review.md#31-row-iv-1-the-impl-fixed-trait-variable)
holds the answers to typecheck's questions, the three answers for each module and
what differs from the shape the user saw.

- **The feature.** `(deftrait (Lookup [a]) …)` declares a conventional trait with
  one impl-fixed variable beside the constructor binder of `(Functor f)`. Each
  implementing type fixes one binding, inferred from its impl. A bound is written
  applied, `(Lookup Int)`, or bare and inferred (spec §7.1, §7.3.6, §3.3.2; REPL
  §1.4, §18.6, §18.7).
- **Read for the lines.** `crates/cranelisp-types/src/ast.rs`, `check.rs`, `types.rs`,
  `lifecycle.rs`, `module.rs` and the types baseline; the frontend's
  `ast_builder.rs`; typecheck's `traits/dispatch.rs`, `traits/impl_check.rs` and
  `program/finalize.rs`; `src/process_form.rs` and `src/repl/mod.rs`; a search
  of every crate for each changed name. Three REPL probes ran against the built
  compiler; the review states them.

**The types lines.** Every path is under `cranelisp_types`.

| Baseline line | Effect |
|---|---|
| `pub enum TraitHead` with `Plain`, `Constructor(Symbol)`, `ImplFixed(Symbol)` | added, 4 lines |
| `pub TraitDecl::type_params: Vec<Symbol>` | becomes `pub TraitDecl::head: TraitHead` |
| `pub TraitDeclInfo::type_params: Vec<Symbol>` | becomes `pub TraitDeclInfo::head: TraitHead` |
| `pub struct BoundRef` with `pub trait_ref: TraitRef` and `pub args: Vec<TypeExpr>` | added, 3 lines |
| `pub TypeExpr::Bounds(Vec<TraitRef>)` | becomes `Bounds(Vec<BoundRef>)` |
| `pub TypeExpr::BoundedVar(Vec<BoundRef>, Symbol)` | added |
| `pub TraitImpl::type_constraints: Vec<(Symbol, TraitRef)>` | becomes `Vec<(Symbol, BoundRef)>` |
| `pub struct TraitBound` with `pub trait_name: FQTraitName` and `pub binding: Option<Type>` | added, 3 lines |
| `pub Scheme::constraints: HashMap<TypeId, Vec<FQTraitName>>` | becomes `HashMap<TypeId, Vec<TraitBound>>` |
| `pub struct ImplBinding`, its `impl` line, `pub fn new(Vec<Type>, Type) -> Option<Self>`, `pub fn target_args(&self) -> &[Type]`, `pub fn binding(&self) -> &Type` | added, 5 lines |
| `pub WrittenTraitImpl::binding: Option<ImplBinding>` | added |
| `pub fn SymbolTable<C, L>::written_trait_impl(&self, &FQTypeName, &FQTraitName) -> Option<&WrittenTraitImpl>` | added |
| `pub fn TraitMethodRecord::receiver(&self) -> TypeId` | added; the field is private |
| `pub fn TraitMethodRecord::new(Scheme, Vec<Symbol>, Option<String>, FQTraitName) -> Self` | takes `TypeId` as its second parameter and returns `Option<Self>` |
| `pub struct ConstrainedMeta`, its `constraints` field, its `impl` line and `new` | removed, 4 lines |
| `pub TemplateKind::Constrained(Box<ConstrainedMeta>)` | becomes `Constrained` |

- **Expected baseline.** Types: 19 lines added, 4 removed, 7 changed; the
  generated diff reads 26 added and 11 removed. Every other baseline +0.
- **Unchanged on purpose.** `ImplShell`, `WrittenTraitImpl::new`,
  `stage_trait_impl_shell`, `upsert_written_trait_impl`, `enrol_written_trait_impl`,
  `TraitRef`, `TraitImpl::head_con_var`, `TraitMethodSig`.

**What each carrier means.** Rustdoc states each rule on its item.

- *`TraitHead`* is closed and not `#[non_exhaustive]`: a new head breaks every
  match. It derives no `PartialEq`. A binder's spelling is what was written and
  is not part of a trait's interface (language §7.1.6, REPL §18.6), so `==` on
  two heads would answer a question the language does not ask, and it does not
  compile. A reader matches the variant for the head's role. Derived impls are
  outside the baseline, so no line changes.
- *`BoundRef`* is a bound as written: the trait reference and its arguments, none
  for `:Display`, one for `:(Lookup Int)`. The frontend keeps what was written.
  Typecheck alone judges the count and whether the trait's head takes an argument,
  as it does for the single annotation that arrives as `TypeExpr::Applied`.
- *`TypeExpr::Bounds`* is a parameter's stacked run, whose subject is the parameter
  and has no written type. *`TypeExpr::BoundedVar`* is a bound type variable in a
  type position, `:(user/Lookup a) b` inside `(Fn […] …)` or an applied type's
  arguments. Its subject is a bare type variable by construction, so a bound on a
  named or applied type cannot be carried.
- *`TraitImpl::type_constraints`* holds the same `BoundRef`, so the frontend has one
  conversion from an annotation to a bound and no site drops a written argument.
- *`TraitBound::binding`* is present exactly when the trait's head is `ImplFixed`.
  The rule spans the bound and the trait's record; it is stated, not represented.
  A binding shares type variables with the scheme's type.
- *`ImplBinding`* is an impl's binding over its target's type arguments. `new`
  returns `None` when the binding holds a variable no target argument holds, and
  numbers the variables in order of first occurrence in the target arguments.
  Deserialisation goes through `new`. The numbering is the record's own: a reader
  renames the variables before either type meets a substitution.
- *`WrittenTraitImpl::binding`* is the one published carrier of an impl's binding;
  `ImplShell` holds none. `new` leaves it `None`. Typecheck sets it on its own
  record at the settlement point, before the one upsert, so a published record is
  built from settled state
  ([Principle 26](principles/26-record-from-settled-state.md)). The shell is staged
  earlier from the same record, and staging reads only the shell's four fields.
  Presence follows the rule stated for `TraitBound`.
- *`SymbolTable::written_trait_impl`* is the keyed read of a writer's record, by the
  key `trait_impl_key` mints. `written_trait_impls` stays the list for a consumer
  that enumerates.
- *`TraitMethodRecord::receiver()`* is the variable of the method's scheme that
  stands for the implementing type, or for the constructor under a `Constructor`
  head. Registration sets it once; dispatch reads it and derives nothing from the
  bounds. `new` returns `None` unless the scheme quantifies the receiver and
  bounds it by the record's own trait, and deserialisation goes through `new`.
  The other three fields stay public
  ([the receiver is recorded](#the-receiver-is-recorded-not-derived-at-each-call)).
- *`TemplateKind::Constrained`* carries no copy of the scheme's bounds. A reader
  reads the scheme.

**Changes of meaning with no line.**

- `cranelisp_frontend::parse_type_expr` accepts a bound type variable.
- `cranelisp_typecheck::check_type_expr` refuses one, by name: it returns a `Type`,
  which holds no bound. A platform signature therefore still carries none.
- `TypeExpr::head_ref` returns `None` for `BoundedVar`.

**The frontend's part.** `design`(frontend) designs it; frontend baseline +0.

1. *The `deftrait` head* is built as a `TraitHead`: a bare name is `Plain`,
   `(X f)` is `Constructor`, `(X [a])` is `ImplFixed`. The bracket holds exactly
   one bare lowercase symbol under the binder rules the constructor variable takes.
   An empty bracket, a second symbol and a head with both a constructor variable
   and a bracket are located parse errors.
2. *An `impl`'s slot 1* refuses the bracketed shape with a located parse error: the
   impl grammar has no such head, and `head_con_var` cannot hold one.
3. *`hkt_param_index`* is computed for a `Constructor` head only.
4. *One conversion* from an annotation's type expression to a `BoundRef` replaces
   `type_expr_to_trait_ref`: a name gives no arguments, an application keeps its
   arguments as written. `design`(frontend) decides whether any other annotation
   in a bound's place is refused at the parser; `arch` recommends that it is.
5. *A parameter's run* of two or more annotations is `Bounds` of `BoundRef`s. A run
   of one stays the type expression it is today.
6. *A type position* accepts an annotated form whose innermost subject is a bare
   lowercase symbol, and builds `BoundedVar` from the whole run, a run of one
   included. Any other subject is a located parse error. `build_type_expr` is the
   one place, so the rule holds in an `Fn` parameter list and result, in an applied
   type's arguments and through `parse_type_expr`.
7. *An impl target's bound variable* keeps its shape: the target holds the
   variable and `type_constraints` holds its `BoundRef`.

**The other consumers.**

| Surface | Change |
|---|---|
| typecheck | Registration reads the head's variant and sets each method's receiver through `new`, whose `None` no declaration reaches and `design`(typecheck) reports as an internal error; bound resolution takes a `BoundRef`, for a parameter, a bound type variable and an impl target's variable alike; inference, generalisation and settlement carry `TraitBound`; the binding reader uses `written_trait_impl`; the three `ConstrainedMeta` writes go. The same-name `deftrait` comparison is typecheck's interior, stated below. Baseline +0 for this row |
| backend | Its one production site builds an empty map and compiles unchanged. Two test files stop building `ConstrainedMeta`. It steps `CACHE_SCHEMA_VERSION` |
| the binary | Display and `.cl` regeneration of the three heads, an applied bound and a bound type variable; the redefinition comparison includes a bound's binding; the written-reference walk visits a bound's arguments |
| primitives, intrinsics, platform, exe-bundle | None |

**A same-name `deftrait` is compared by typecheck** (`arch`, 2026-12-13, on
`design`(int)'s return). No types line carries the comparison.

- *What is compared* is the interface of REPL §18.6: the head's role, which is
  the `TraitHead` variant with its payload ignored, and each method's scheme up
  to one renaming of variables, bindings included.
- *The binder's relationships need no name.* Under an `ImplFixed` head every
  method's scheme gives the receiver the bound `TraitBound { binding: Some(α) }`,
  so where the binder stands in each method type is in the scheme. Renaming
  `[a]` to `[b]` changes no scheme; moving the binder to another parameter
  changes one.
- *The same holds for a `Constructor` head's variable and for method-level
  variables.* `(deftrait (Functor g) …)` after `(deftrait (Functor f) …)` is the
  same interface.
- *The binary has no comparison site.* Its guard reads a trait's declaration
  class and visibility; a head reaches no `redefine` comparand
  ([binary band §9.4](../int/s130-src-defects.md#94-the-redefinition-comparand)).
- *No types item is added for it.* The types crate's scheme comparison up to
  renaming is private and pairs overload arms. `install_trait_method` accepts a
  second record only when it is identical, variable numbers, parameter names
  and docstring included, so it is not this comparison.
- *An accepted redeclaration is written by publication*, not by a second
  install into the table that holds the trait
  ([row RT-1](#a-re-established-trait-publishes-row-rt-1)).

**Persistence and ABI.** `CACHE_SCHEMA_VERSION` +1, once, in the backend's step of
the migration: `TraitDecl`, `TraitDeclInfo`, `TypeExpr`, `TraitImpl`, `Scheme`,
`TemplateKind`, `TraitMethodRecord` and `WrittenTraitImpl` change shape. No
`ABI_VERSION` step. No platform schema is regenerated.

**The types step.** `arch` builds it, with rows EL-1, MC-1, TS-1 and R18-1.

- Scheme equivalence in `module.rs` compares bindings under the renaming it builds
  for the type, and trait-method record equality includes the receiver.
- `TraitMethodRecord::new` lands with module tests in the same change-set. It
  refuses a receiver the scheme does not quantify, and one the scheme does not
  bound by the record's trait. It accepts a scheme with two variables bounded
  by that trait and keeps the one it was given. A serialised record with a
  foreign receiver fails to decode.
- `ImplBinding::new` lands with module tests in the same change-set: a free
  variable is refused, and two bindings equal up to renaming compare equal.
  `written_trait_impl` lands with a test of a hit and a miss.
- `WrittenTraitImpl` keeps `PartialEq`. It keeps `Eq` only if `Type` can derive it;
  derived impls are outside the baseline.
- `TraitHead` derives `Debug`, `Clone`, `Serialize` and `Deserialize` only. No
  type that holds one derives `PartialEq` today (`TraitDecl`, `TraitDeclInfo`).
  A test reads a head with `matches!`.
- Row TS-1's attribute and tests land here
  ([a retired slot is not persisted](#a-retired-slot-is-not-persisted-row-ts-1)).

#### The receiver is recorded, not derived at each call

`arch`, 2026-12-13, under the [public-API gate](AGENTS.md#public-api-discipline).

- **The language fact.** A trait method's type says which position is the
  implementing type: a bare parameter or `self` (language §7.1.1). Every other
  variable is the caller's and is instantiated at each call (language §3.9.2).
  For `(holds? [s :Shape other] primitives/Bool)` the type is
  `(Fn [self :Shape other] primitives/Bool)`: the call selects the
  implementation by `s`, and one instance of that implementation is made for
  each type of `other`
  ([recursion through dispatch](../typecheck/monomorphisation.md#3103-recursion-through-dispatch):
  such a member is minted once per instantiation).
- **Why a carrier is needed.** A `Scheme` holds quantified variables and
  bounds. `s` and `other` are both variables bounded by `Shape`, so the scheme
  alone no longer says which is `self`. The record holds the scheme and the
  receiver, and together they are the method's type.
- **Declined: derive it at each call** from the declaration's written
  signature, walked in step with the scheme. It adds no types line. It is a
  second derivation of a fact registration resolved, by a second stage
  ([Principle 24](principles/24-resolve-once.md)), and it rests on the written
  signature and the resolved type keeping the same shape.
- **The three answers, for the lifecycle records.**
  - *Bounded context:* yes. The receiver is declaration metadata on the
    declaration's own record. Typecheck produces it and is its one reader; the
    record is the persisted carrier, and typecheck keeps none across sessions.
  - *Simple API:* yes. One accessor replaces the search of the bounds in
    `self_binding`, and no second path reaches the fact.
  - *Strongly typed:* yes. A record whose receiver its scheme does not
    quantify and bound by the record's trait is not built or restored
    ([Principle 20](principles/20-model-invariants-by-representation.md),
    accessor enforcement). Which bounded variable is `self` is the
    declaration's datum, as a parameter's type is;
    [evidence cell A3](../../tests/plan/s130-evidence-delta.md#67-condition-79-c-method-variable-bound-ruling-1-act-0985)
    measures the producer.
- **Grade.** *A record's receiver is a variable its scheme bounds by its own
  trait:* **structural** at construction and restoration. The residual is a
  holder of an owned record assigning its public `scheme` or `trait_name`
  afterwards. No production site assigns either (searched at `cacc2f7a`), and
  the table hands out shared references only.
- **Not widened.** Private `scheme`, `param_names`, `docstring` and
  `trait_name` with accessors would close the residual. It changes four lines
  and every reader of a method's scheme in typecheck and the binary.

**Noted, not adopted.**

- An impl target could carry its bound variables as `BoundedVar` and lose
  `type_constraints`. It adds an arm to every typecheck reader of a target's
  arguments; the row is not widened.
- `TemplateKind` restates whether the scheme has a bound. Its two production
  readers match the variant, so only the copy leaves.
- `TraitMethodSig::hkt_param_index` locates a higher-kinded receiver by position.
  It stays; the receiver field does not replace it in this row.

### A retired slot is not persisted (row TS-1)

`arch`, 2026-12-13, S130 Phase 3, on the user's decision to build. In source; reported at the
[S130 checkpoint](#s130-phase-5-checkpoint-2026-12-16).
The measurement, the three answers and the grade are in the
[S130 review §2.2](../../sprints/s130-architecture-review.md#22-act-1128-the-module-definition-cap);
the binary's consequences are in the
[binary band §10](../int/s130-src-defects.md#10-a-retired-slot-lasts-for-its-table-row-ts-1).

- **The change.** `#[serde(skip)]` on `SymbolTable`'s private `retired_slots`
  field (`crates/cranelisp-types/src/module.rs`). A decoded table holds an empty
  list.
- **Public API: +0, confirmed.** The field is private. `retired_slots()`,
  `RetiredSlot` and `RetireReason` keep their lines. The two types keep their
  serde derives, which the baseline does not hold and nothing else reads.
- **Persistence.** A persisted shape changes, so `CACHE_SCHEMA_VERSION` steps, in
  the backend step that rows IV-1 and R18-1 already take. No ABI step.

**The types step's tests** (`crates/cranelisp-types/src/module/tests.rs`).

- *A refusal's atomicity is observed on the retirements directly.* Nine tests
  compare a table's serialised form before and after a refused operation. That
  form stops holding the retirements, so a refusal that wrongly retired or
  dropped a slot would pass. Each of the thirteen comparisons goes through one test-local
  snapshot that pairs the serialised form with `retired_slots().to_vec()`. One
  helper applies to every site, so no site is judged alone. Tests that already
  compare the list stay as they are.
- *The module row `qa` allocated* (S130 evidence delta, types, TS-1): a table
  holding a live claim and a retirement, serialised and decoded, holds no
  retirement, keeps the claim at its slot and passes `validate_lifecycle`; the
  next mint takes the formerly retired index. The negative leg is the live
  table, which does not reissue it; `concrete_to_template_conserves_and_never_reissues_prior_slot`
  already observes that.
- *One committed test asserted a retirement restored by decoding*
  (corrected 2026-12-15; the Phase 3 search at `cacc2f7a` missed it).
  `released_callable_slot_is_reissued_and_tombstones_are_kept` retired a
  slot, decoded the table and expected the retirement to survive. The types
  step moved its retirement after the decode, so it still shows that a
  release keeps a tombstone the table holds. The load-validation tests push
  a retirement onto an in-memory table and are unchanged.

**Documents that change with the source.**

- The [types memory](../../crates/cranelisp-types/AGENTS.md) lists
  `retired_slots` among the `#[serde(skip)]` fields.
- [Symbol-table lifecycle](symbol-table-lifecycle.md) loses the statement that an
  entry module restores its retirements at startup. Its decoded-table release
  says that a decoded table starts with no tombstone and keeps one made on it
  afterwards. Both applied 2026-12-15.

### A re-established trait publishes (row RT-1)

`arch`, 2026-12-13, S130 Phase 3, on `design`(typecheck)'s return
([traits §2](../typecheck/traits.md#interface-identity), *Not designed*) and
`qa`'s cells W4 and W5
([S130 evidence delta §3.17](../../tests/plan/s130-evidence-delta.md#317-a-same-name-deftrait-is-compared-by-method-names-and-arities-only)).
In source; reported at the
[S130 checkpoint](#s130-phase-5-checkpoint-2026-12-16). The three answers and the declined alternatives are in the
[S130 review §3.9](../../sprints/s130-architecture-review.md#39-row-rt-1-a-re-established-trait-publishes).

- **Need.** An equivalent same-name `deftrait` updates the trait's and its
  methods' documentation and the template of each default method, for impls
  made afterwards (REPL §18.6; language §7.1.6).
- **Read in source at `cacc2f7a`** (`crates/cranelisp-types/src/module.rs`,
  `crates/cranelisp-typecheck/src/checker.rs` and `traits/registry.rs`,
  `traits/impl_check.rs`, `src/worker.rs`).
  - A turn's cluster is checked into a staging table that holds only what the
    cluster authors; the committed trait is in the live table. Typecheck's
    identity probe reads staging first, then live.
  - The default template is `TraitDeclInfo::methods[..].kind`, on the trait's
    record. An impl clones it when the impl registers, so replacing the record
    reaches later impls only.
  - `publish_staged` is the one write from staging to live. Its collision rule
    admits a staged trait-method record over a live one only when
    `trait_method_records_equal`, and refuses a staged trait record over a live
    one whose methods are projected.
- **The change**, private to `validate_publication_collision`:
  - *A trait-method record over a live one* is admitted when the visibility
    and `trait_name` are equal and the two schemes are equal up to one
    renaming of variables that takes receiver to receiver, bindings included.
    The comparison does not depend on the order of `type_vars`. Docstring,
    parameter names and variable numbers may differ. The staged record
    replaces the live one whole.
  - *A trait record over a live one that owns method projections* is admitted
    when the visibility is equal and the two records name the same methods.
    The staged record replaces the live one whole: head as written, written
    signatures, docstrings and default bodies.
  - Every other pairing is refused as today, and a refusal leaves the live
    table unchanged.
- **What the table judges, and what it does not.** The table refuses a change
  of a published method's language type in place, as it does for a
  synthesised constructor or accessor. Whether two declarations are one
  interface is typecheck's judgement over the whole trait (row IV-1, *a
  same-name `deftrait` is compared by typecheck*). The table's rule is implied
  by that judgement, so a declaration typecheck accepts is never refused
  here. Agreement between a trait record's written signatures and its method
  records' schemes is the producer's, as at a first declaration.
- **Unchanged on purpose.** `install_trait_method`'s retry rule and
  `install_binding`'s refusal to displace a trait with projected methods. A
  second declaration inside one unpublished table still writes nothing.
- **Public API: +0, every baseline.** No item, signature or error variant
  changes; the refusals use `LifecycleError::WrongState`.
- **Persistence and ABI.** No shape changes and no cached artifact becomes
  wrong to serve by this row. The accepted-program change is typecheck's
  comparison, which rides row IV-1's `CACHE_SCHEMA_VERSION` step. No
  `ABI_VERSION` step.

**Consumers.**

| Surface | Change |
|---|---|
| typecheck | On a probe hit in the live table, an equivalent declaration is authored into staging by steps 2 to 5 of registration: `install_trait_method` for each method, then `install_binding`. On a hit in staging it writes nothing. A different declaration is refused before either. Baseline +0 |
| the binary | `commit_staging_to_live` publishes the staged trait and method keys. `design`(int) confirms the guard admits them, the backing form is the new declaration and the confirmation line is unchanged |
| frontend, backend, primitives, intrinsics, platform, exe-bundle | None |

**The types step's tests** (`crates/cranelisp-types/src/module/tests.rs`),
in the change-set that changes the rule.

- *Admitted:* a staged trait and its method records over a live trait with
  projected methods, differing in docstrings, parameter names, variable
  numbers, quantifier order and a default body. After publication the live
  records are the staged ones, each bare method spelling has one projection,
  and `validate_lifecycle` passes.
- *Refused, each with the live table's serialised form unchanged:* a changed
  parameter type; a changed result type; a receiver moved to another
  variable; a changed bound or binding; a changed visibility on the trait and
  on a method; a method added, removed or renamed; a trait record over a
  callable.
- *Control:* an identical staged record publishes as it does today.

**Grade.** *A published trait method's language type does not change in
place:* **measured** by the refused legs above. *An equivalent
re-declaration's documentation and templates reach the live table:*
**measured** by cells W4 and W5, which also execute the types rule through
its consumer.

**Documents that change with the source.** The rustdoc of `publish_staged`
states the two admissions.

**Returns to `arch` if** typecheck needs the write inside one unpublished
table, or the binary needs a table operation other than `publish_staged` to
commit the staged trait.

### Module-path ambiguity (row MP-1)

`arch`, 2026-12-14, S130 Phase 3, on the user's ruling "D", which replaces
"Q51 C": a child declaration installs no short name, and every written
module path starts at the top level. In source, and reported at the
[S130 checkpoint](#s130-phase-5-checkpoint-2026-12-16): the binary writes no
child entry, and its spec resolver reads a written path from the top level. The source reading, the
probes and the fit are in the
[S130 review §3.10](../../sprints/s130-architecture-review.md#310-row-mp-1-module-path-ambiguity).

- **Row MP-1: no public line.** The binary stops writing a declared child's
  entry into the alias map, and its spec resolver returns the spelling.
  - `substitute_module_alias` is unchanged by this row; a full path
    resolves without the child's entry.
    [Row MP-1d](#super-in-a-qualified-reference-row-mp-1d) changes its
    result.
  - `ModuleAliasEntry` and `ResolveError` keep their shapes.
  - Typecheck changes only by
    [row MP-1d](#super-in-a-qualified-reference-row-mp-1d), at its two
    calls of the walk. The frontend changes only by
    [row MP-1c](#a-specs-module-is-a-typed-reference-row-mp-1c), where its
    parser builds the typed reference.
- **Expected baseline.** Every crate +0 for row MP-1.
- **Persistence and ABI.** `CACHE_SCHEMA_VERSION` +1, because accepted
  programs change meaning and a cached module holds its imports' bindings.
  No record fact is added. No ABI step.
- **Row MP-1a: `cranelisp_types::resolve_module_by_name_chain` is removed.**
  - It read a bare module name as the current module's child first, which
    the rule forbids.
  - The function and its facade re-export are out of source: types −1, no
    schema or ABI effect. No consumer remains: `/exports`, like `/mod` and
    `/doc`, reads its module argument through
    `src/repl/commands.rs::module_argument`, which reads the written path
    from the top level through the current module's aliases and `super` by
    the one walk, `substitute_module_alias`.
- **Rustdoc, no line.** `module_alias_key` and `ModuleAliases` stop
  describing a `(mod util)` short name.

**Documents that change with the source.**

- [Scoped module aliases](module-alias-scoped-lookup.md): §2.1 and §2.2
  lose the submodule short name; §3 loses its two writers; "an alias
  declared by the referring module shadows a same-named real module" then
  speaks of import aliases only.
- [Resolution](#resolution) and
  [BC 7](bounded-contexts.md#7-cross-crate-types-cratescranelisp-types), where
  either names the short name.

#### `super` in a module-name command (row MP-1b)

`arch`, 2026-12-14, S130 Phase 3, on the return in
[int §6.9.2](../int/int.md#692-module-names-at-the-prompt). Approved on three
yes answers. **Amended twice the same day:**
[row MP-1c](#a-specs-module-is-a-typed-reference-row-mp-1c) made the result
type types-owned, and
[row MP-1d](#super-in-a-qualified-reference-row-mp-1d) moved the reading to
types, because the alias walk needs it and types does not depend on the
frontend. **The frontend publishes nothing for this row.** In source; reported at the
[S130 checkpoint](#s130-phase-5-checkpoint-2026-12-16).
The source reading and the probes are in the
[S130 review §3.10](../../sprints/s130-architecture-review.md#310-row-mp-1-module-path-ambiguity).

- **Need.** REPL §3.9 admits `super` as the name in `/mod`, `/exports` and
  `/doc <module>`. Today the one reading of `super` is private to the
  frontend's import and export specifier parser, and `/mod super` reports
  `Module 'super' not found`.
- **Decision.** The spelling `super` and the parent rule have one reader,
  in types, beside the type it answers
  ([Principle 07](principles/07-single-source-of-truth.md),
  [Principle 15](principles/15-facade-types-live-with-behavior.md),
  [Principle 24](principles/24-resolve-once.md)).
- **Contract, types (`module`).**

  ```rust
  impl ModuleReference {
      /// How one written module path reads, before any alias (spec §8.3.8,
      /// §8.11.2.1). `None` when `written` is `super` and
      /// `containing_module` is a top-level module: the spelling then
      /// names no module.
      pub fn read(
          containing_module: &ModuleFullPath,
          written: &str,
      ) -> Option<ModuleReference>
  }
  ```

  - `super` is recognised as the whole spelling only, as the grammar's
    `module_spec` gives it. `super.x` is `Path`.
  - The function is total and reports nothing. The frontend's specifier
    parser words its own refusal of `None`, the located
    `'super' <noun> used in top-level module` error.
- **Consumers.**
  - The frontend's `parse_module_spec`, which builds each spec's
    `ModuleReference` with it. This is the consumer in another crate.
  - `substitute_module_alias`, inside types (row MP-1d).
  - **The commands call neither.** `/mod`, `/exports` and `/doc <module>`
    read the typed name through the alias walk, as
    [int §6.9.2](../int/int.md#692-module-names-at-the-prompt) already
    designs, and the walk answers the parent. In a top-level module the
    walk answers no module, and the command reports REPL §3.9's
    unknown-module error naming `super`.
- **The three questions, for types `module`.**
  - *Bounded context: yes.* Types already owns the reading of a module
    path: the alias walk, the alias key and the subtree test. The
    frontend's private copy of the parent rule was the one reading outside
    it. No dependency is added.
  - *Simple API: yes.* One constructor for the type, used by every site
    that reads a spelling.
  - *Strongly typed: yes.* The result's arm says whether a path is subject
    to aliases, and the top-level case has no path to misuse.
- **Persistence and ABI.** None of its own.
- **Expected baseline.** Types +2: the inherent `impl` and the function.
  Frontend +0.
- **Build order.** In the migration's types step, with rows MP-1c and
  MP-1d, and unit rows for both arms, `None` and `super.x`. The frontend's
  parser moves onto it in the frontend step and keeps its two `super` rows.
- **Assurance.**
  - *Measured:* the types unit rows; the frontend's parser rows; `qa`'s
    cells for `super` in each command.
  - *Asserted, with a named falsifier:* `ModuleReference::read` is the only
    reader of the spelling. *Falsifier:* a search of `src/` and of every
    crate's non-test source for the literal `"super"` used as a module path
    outside that function.

#### A spec's module is a typed reference (row MP-1c)

`arch`, 2026-12-14, S130 Phase 3. Approved on three yes answers. In source; reported at the
[S130 checkpoint](#s130-phase-5-checkpoint-2026-12-16). The source reading and the probes are in the
[S130 review §3.10](../../sprints/s130-architecture-review.md#310-row-mp-1-module-path-ambiguity).

- **Need.** A parsed `ImportSpec` or `ExportSpec` holds the expanded path
  only, so `(import [super [f]])` inside `a.b` and `(import [a [f]])` are
  one value. Two readers need them apart.
  - *The alias row* of
    [int §6.9.7](../int/int.md#697-the-c6-hang-two-keys-for-one-import)
    substitutes a path's leading segment through the module's own
    aliases. With `(import [(x a) []])` and no typed reference it would read
    the `super` import as `x`. Language §8.3.8 makes `super` the parent.
  - *Regeneration* writes the spec's path. Probed at the checkpoint build:
    a save of `a.b` rewrites `(import [super [f]])` as `(import [a [f]])`,
    which under the same alias names `x` when the file is next read.
- **Decision.** A spec carries the reference as written and read, not a
  bare path. One field of each spec changes type.
- **Contract, types (`module`, at the crate root).**

  ```rust
  /// The module a written module path names, before any alias
  /// (spec §8.3.8, §8.11.2.1).
  #[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
  pub enum ModuleReference {
      /// Written `super`: the containing module's parent, by full path.
      /// It names that module itself and is never read through an alias.
      Parent(ModuleFullPath),
      /// Any other spelling: a path from the top level, subject to the
      /// aliases the containing module declares.
      Path(ModuleFullPath),
  }
  ```

  - `ImportSpec::module_path: ModuleFullPath` becomes
    `ImportSpec::module: ModuleReference`. `ExportSpec` changes the same
    way. The old field is removed, not kept beside the new one, so every
    reader stops compiling until it decides both arms.
  - The enum is closed and not `#[non_exhaustive]`, as `ImportNames` is:
    its arms are the grammar's alternatives.
  - It has no accessor that answers a path for either arm. Such a reader
    would be the erasure this row removes.
- **Producers.** The frontend's specifier parser, through
  `ModuleReference::read` (row MP-1b). The binary builds `Path` where it builds a spec itself: the
  implicit prelude import on restore (`src/process_form/cache_restore.rs`)
  and the index worker's specs.
- **Consumers, all in the binary.** Typecheck and the backend read no
  spec's module.
  - The spec resolver (`src/imports.rs`) is the one reader that names a
    module from a spec: `Parent(p)` is `p`, and the alias row applies to
    `Path` only. The cluster's dependencies, the record's edges, the reload
    edges and test selection already ask the resolver.
  - Regeneration (`src/save.rs`) writes `super` for `Parent`.
  - The prelude test by spelling (`gets_prelude_fallback`, and the save
    filter) reads `Path` only.
- **The three questions.**
  - *Bounded context, types `module`: yes.* A spec is the record of what
    the user wrote; which of the grammar's two specifier forms was written
    is part of it. No datum changes owner and no dependency is added.
  - *Simple API: yes.* One field replaces one, and the sum is the one row
    MP-1b's reading answers.
  - *Strongly typed: yes.* Whether a spec's module is subject to aliases is
    carried by the arm. `super` with no parent is not a value a spec can
    hold.
- **Declined.**
  - *A flag beside the path.* Every existing reader would keep compiling
    and keep reading the path.
  - *The alias row told to skip the parent's path.* `(import [a [f]])`
    written in `a.b` is that same path and must read through the alias.
  - *Refusing an alias named like an ancestor.* It is behaviour the
    specification does not require, and regeneration would still not write
    `super`.
- **Persistence and ABI.** Both specs are persisted in a module's table, so
  the cached shape changes: `CACHE_SCHEMA_VERSION` steps in the same
  migration, on the step row IV-1 takes. Older caches are discarded; no
  restore code reads the old shape. No `ABI_VERSION` step and no platform
  schema.
- **Expected baseline.** Types +3 (the enum and its two variants) and 2
  changed (each spec's field). Every other crate +0.
- **Build order.** Types, by `arch`, in the migration's types step with a
  round-trip row for each arm. Frontend next. The binary last: its readers
  are the consumers that make the lines land.
- **Assurance.**
  - *Structural:* a reader of a spec's module does not compile until it
    handles `Parent`; a spec cannot hold an unexpanded or parentless
    `super`.
  - *Measured:* the frontend row that `(import [a [f]])` in `a.b` is `Path`
    and `(import [super [f]])` is `Parent` of the same path; the binary's
    resolver and regeneration rows; `qa`'s cells.
- **Documents that change with the source.**
  [BC 1](bounded-contexts.md#1-frontend--cratescranelisp-frontend) invariant 3
  names the new field: a spec's `Parent` holds the resolved parent path, and
  no spec holds the spelling `super`.

#### `super` in a qualified reference (row MP-1d)

`arch`, 2026-12-14, S130 Phase 3. Approved on three yes answers, and
**revised the same day: the walk is fallible.** In source; reported at the
[S130 checkpoint](#s130-phase-5-checkpoint-2026-12-16).

- **Authority.** Language §8.6.6 step 3, §8.3.8 and §8.11.2.1 admit `super`
  as a qualified reference's module: inside `a.b`, `(super/f)` addresses
  `a/f`. In a top-level module `super/f` and `/mod super` MUST be an error,
  and a top-level `super.cl` does not supply the missing parent
  ([Appendix D, parent-reference readings](../../spec/appendix-d-open-questions.md#s130-q11-dotted-import-under-a-declared-child)).
  Today the first is refused as an unknown module `super`, and the second
  reaches the file; `qa` grades both.
- **Decision.** The alias walk reads `super`, and answers no module where
  there is no parent. `substitute_module_alias` is already the one reading
  of a written qualifier, for typecheck, for the qualified resolver in
  types and for the binary's nine callers, and each passes the referring
  module.
- **Contract, types (`resolve`).**

  ```rust
  /// `None` when `module_path` is `super` and `referring_module` is a
  /// top-level module: the path names no module (spec §8.3.8).
  pub fn substitute_module_alias(
      module_aliases: &ModuleAliases,
      referring_module: &ModuleFullPath,
      module_path: &ModuleFullPath,
  ) -> Option<ModuleFullPath>
  ```

  It first reads `module_path` through `ModuleReference::read`.
  - `Parent(p)`: `Some(p)`, with no alias applied.
  - `Path`: `Some` of the walk as it is, the unchanged path at the chain
    limit included.
  - no reference: `None`.

  ```rust
  // ResolveError, a new variant
  /// `super` written as a qualifier in a top-level module (spec §8.3.8).
  NoParentModule {
      from_module: ModuleFullPath,
      name: Symbol,
      span: Span,
  },
  ```

  - `resolve_qualified` answers it when the walk answers `None`. It is
    apart from `QualifiedModuleUnknown` because that variant is the signal
    to load the named module, and nothing is to be loaded here.
  - Its message names `super`, the top-level module and the missing
    parent, as the frontend's import refusal does.
  - **A macro head is refused at expansion.**
    `ResolutionScope::resolve_macro_head` answers `Err(NoParentModule)`
    for a head `(super/m …)` in a top-level module, with its hard
    failures. `Ok(None)` there means a head that may yet prove to be a
    macro, and this one cannot. Answered as not-a-macro, the form's
    arguments would be read as expressions first, and their errors would
    precede the real one. Typecheck raises the same variant for every
    other position, so the message is one wherever it is caught. No line
    changes: the function's signature stands and its hard class gains the
    variant.
- **Consumers. Each handles `None` with no path in hand, so none can ask
  for a module named `super`.**
  - *Types:* `resolve_qualified`, as above.
  - *Typecheck* (`crates/cranelisp-typecheck/src/checker.rs`):
    `normalize_self_qualified` keeps the written spelling, so resolution
    reports it; the resolution-gap arm raises no gap; `NoParentModule` is
    carried as a located compile-time error with the hard errors.
  - *The binary, a reference in source:* the load-on-reference boundary,
    the qualifier scans of the static closure and the drive's mount route
    name no module, load nothing and add no edge. The binary adds no
    refusal: a macro head is refused by `resolve_macro_head` during
    expansion, and every other position by typecheck.
  - *The binary, at the prompt:* `resolve_symbol_arg` and the module-name
    commands of row MP-1b report REPL §3.9's unknown-module error naming
    `super`, and load nothing.
  - The frontend reads no qualifier and does not change for this row.
- **The three questions, for types `resolve`.**
  - *Bounded context: yes.* The walk is the reading of a written module
    path from a referring module, and `super` is such a path.
  - *Simple API: yes.* One function still answers every qualifier. The new
    variant is not a second path to an existing outcome: the existing one
    means "load and retry".
  - *Strongly typed: yes.* "Names no module" is a value with no path in
    it, in place of a spelling that a later lookup could match to a file.
- **Persistence and ABI.** `CACHE_SCHEMA_VERSION` steps, because the
  accepted programs change both ways: `super/f` in a child is accepted, and
  `super/f` in a top-level module beside a `super.cl` is refused. It is the
  step row MP-1 takes. No persisted shape, no `ABI_VERSION` step.
- **Expected baseline.** Types +4 (the variant and its three fields) and 1
  changed (the walk's result). Every other crate +0.
- **Build order.** In the migration's types step, by `arch`, with rows
  MP-1b and MP-1c, a walk row for each of the three readings (the `Parent`
  one under an alias named as the parent's leading segment), a
  `resolve_qualified` row for the new variant and a `resolve_macro_head`
  row that answers it as an error. Typecheck and the binary
  stop compiling at each call until their steps.
- **Assurance.**
  - *Structural:* every reader of a qualifier calls the walk, and `None`
    carries no path, so no reader can look up or load `super`.
  - *Measured:* the unit rows above and `qa`'s cells.
- **A template's `super`** is read with the macro's defining module as
  referring: each caller passes the module of the symbol's scope
  ([row MH-1](#a-macro-templates-references-row-mh-1)).
- **Leads, unclassified.**
  - *For `spec`, not blocking:* whether a top-level module may be named
    `super` at all. This row needs no answer: such a module is not
    reachable through the spelling `super` from anywhere.

### A macro template's references (row MH-1)

`arch`, 2026-12-14, S130 Phase 3. The user ruled "Q57. B": names a macro's
author writes in a template bind where the macro is defined
([language §9.8](../../spec/09-macros.md#98-hygiene)). The user then ruled
"B" on the carrier: a template symbol carries its referring module through
`Sexp`, the syntax tree, typecheck's name reads, marshalling and the cached
forms. This row is that carrier. Approved on three yes answers for each
module. Every step is in source, with the gate on the binary's step met;
reported at the [S130 checkpoint](#s130-phase-5-checkpoint-2026-12-16). The source reading, the probes and the
sizes are in
the
[S130 review §3.11](../../sprints/s130-architecture-review.md#311-row-mh-1-a-macro-templates-references).

#### The carrier

```rust
// cranelisp-types
/// Where a symbol's reference is read.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub enum ReferenceScope {
    /// The enclosing form's lexical scope, then the module the form is
    /// compiled in. Every symbol the reader produces.
    #[default]
    Enclosing,
    /// That module's top-level scope: its definitions, imports, aliases,
    /// parent and prelude fallback. No local binding binds the reference.
    Module(ModuleFullPath),
}
```

| Item | Change |
|---|---|
| `Sexp::Symbol(String, Span)` | becomes `Sexp::Symbol(String, Span, ReferenceScope)` |
| `Expr::Var` | gains `scope: ReferenceScope` |
| `SymbolRef`, `TypeRef`, `TraitRef` | each gains `pub scope: ReferenceScope`; each `new(module, name)` becomes `new(module, name, scope)` |
| `Expr::var(name, span)` | unchanged, and documented as `Enclosing`: it is the compiler's own synthesis. A reference built from a source symbol names the symbol's scope |
| `MacroExpander::invoke` | signature unchanged; its result's meaning changes, below. The trait has since left ([row ME-1](#the-macro-execution-trait-leaves-row-me-1)) |

- **One meaning.** `Module(m)` on a reference says: resolve this name as
  written at `m`'s top level. A bare name, an alias-led path and `super` are
  read by the one resolver with `m` as the referring module. Access is still
  judged from the module being compiled (language §9.3.4).
- **A scope is read only where a symbol is a reference.** A binder, a
  declaration name, a syntax head, a type variable and quoted data ignore
  it. `Sexp` cannot say which positions those are, since a macro handles a
  form as data; the syntax tree can, and only its reference nodes have the
  field.
- **A type variable is always `Enclosing`,** an applied lowercase head such
  as the `f` of `(f a)` included. Read at a module's top level it would
  miss its own signature's binding
  ([frontend §3.1](../frontend/reference-scope.md#31-a-type-variable-is-decided-by-spelling-once)).
- **The removed field forces each site.** A tuple field on the one variant,
  and a required argument on each `new`, stop every construction compiling
  until it names a scope. A second symbol variant was declined: every site
  that recognises a head by matching `Sexp::Symbol` would silently miss it.
- **The heap form is unchanged.** A macro's clause sees and builds symbols
  as strings, as now. Scopes are written when a result is read back.

#### Which context does what

- **The binary, as an expansion returns.** Every symbol of the result that is not an argument's own
  symbol carries `Module(defining module)`. An argument's symbol comes back
  with the scope it went in with, so a caller's argument stays the
  caller's and a template symbol passed through an inner macro stays its
  template's.
- **The binary, when a form is fully expanded.** It sets `Enclosing` on
  each template symbol that a binder of the same expansion binds, and on
  each reference to a name the same expansion declares: those take ordinary
  lexical scope and the caller's module (language §9.8, §4.3). It holds the
  binder model and the expansion's identity for this, privately. It
  resolves nothing but a macro head, which it must recognise before
  calling: a scoped head is asked of the resolver with its module as
  referring. It writes no path: the read-back stamps
  (`src/marshal.rs::take_clause_result`, from
  `src/expander.rs::invoke_recognized`), and the pass is
  `src/expander/template_scope.rs`.
- **The binary, for a module-phase declaration in a macro's output.** It
  refuses it. Language §2.1 and §8.12.1 forbid a `mod`, `import`, `export`
  or `platform` form after the module phase (`spec`, 2026-12-14), so no
  template specifier is ever read. Probed at the checkpoint build, a macro
  that emits `(import [h [seven]])` is refused only by accident: at the
  prompt as `undefined variable: import`, and in a file as a top-level
  expression. The dedicated refusal exists for a written `begin` alone
  (`src/process_form.rs::begin_members`).
- **The frontend.** It copies a symbol's scope onto the reference node it
  builds from it and reads it nowhere else. It writes `Module(m)` on the
  references that are its own ([below](#the-compilers-own-references)). Its
  signatures do not change.
- **Typecheck.** At every name read from a reference node: `Enclosing` as
  today; `Module(m)` skips the local environment and asks the resolver
  with `m` as referring, through the seam it already has for a named
  module (`with_scope`). It then judges access to the answer from the
  current module, by `exposed_terminals` at the answer's home. A miss is
  the resolver's error, located at the call; the current module is not
  tried. A module to load is the one the walk answers from `m`. Several
  candidates are filtered by types as for any name.
- **Typecheck and the backend, after resolution.** A variable is local or
  global by its recorded `VarRef`, never by its spelling against the
  binders in scope. [Row MH-1b](#a-resolved-variable-has-no-second-name-row-mh-1b)
  makes that the only reading available. The backend reads no scope.

#### The compiler's own references

**Added 2026-12-22 with the `x#` change; reviewed by `arch` after it was built, and
approved.** The quote lowering and the clause synthesis refer to definitions of
`macros` and `primitives`. Each such reference keeps its qualified spelling and now
carries `Module(macros)` or `Module(primitives)`
([frontend reference scope §3.2](../frontend/reference-scope.md#32-quoted-data-and-macro-synthesis)).
As `Enclosing`, it was redirected by a program's own import alias of that name.

- *The three questions: yes to each.* The frontend knows which module its own
  reference means, so it states the fact it owns. No item is added, and `Module(m)`
  keeps its one meaning: typecheck reads these as it reads a template's. One private
  function makes the spelling and the scope from one module name, so they agree.
- *Effect.* Every baseline +0. No schema or ABI step: the stored shape is unchanged, and
  a stored function resolved its names when it was compiled.
- *Rustdoc.* `ReferenceScope` in `crates/cranelisp-types/src/newtype.rs` names the
  frontend as a writer of `Module`, beside the reader and an expansion.

#### What this closes, and what it does not

- *Closed:* the caller's alias redirecting a template path; a template name
  with several candidates; a type or trait name in a template's type
  position. No path is written, so none is read back, and the read-back
  refusal is not built.
- *Withdrawn:* the refusal of a caller binder between a template's binder
  and its reference. `spec` reads language §9.8 and §4.3 as ordinary
  lexical scope.
- *Not closed by the carrier:* a template that refers to a name another
  macro in the same output declares, where the declaring form is kept
  after the referring one. The reference still carries its module when it
  is built, and typecheck refuses it as absent there. It is a limit of the
  order in which the binary keeps forms. `design`(int) may close it by
  holding a spliced group's forms until the group is fully expanded; no
  public line depends on the choice.

#### Gate

- **Types `sexp`, `ast`, `newtype` (the scope and its four carriers).**
  - *Bounded context: yes.* `Sexp` is already what crosses from expansion
    to the builders, and the three reference types and `Expr::Var` are the
    as-written references typecheck resolves. No datum changes owner and
    no dependency is added.
  - *Simple API: yes.* One type with one meaning, in place of the binary's
    rewriting of names and its own lookup.
  - *Strongly typed: yes.* The scope is an enum, not a flag or an optional
    path, and in the tree it exists only on references. On a `Sexp` symbol
    in a position that is not a reference it is carried and unread; `Sexp`
    has no narrower place for it.
- **Types `MacroExpander`.** *Yes* to all three: the result already is the
  expansion's output; the contract adds what each symbol's scope is.
- **Frontend, typecheck, backend:** no public item changes.
- **Not escalated.** The user ruled this carrier by name on 2026-12-14.

#### Effects

- **Expected baseline.** Types +7 and 4 changed: the enum and its two
  variants, `Expr::Var::scope` and the three `scope` fields; changed,
  `Sexp::Symbol` and the three `new`. Row MH-1b is types −1. Every other
  crate +0.
- **Persistence.** `Sexp` and the tree are cached, so
  `CACHE_SCHEMA_VERSION` steps for the shape, on the step row IV-1 takes.
  The change of accepted programs is in the same step.
- **ABI.** None. The runtime form of a symbol and the platform surface do
  not change.
- **Build order.** One migration, the one rows IV-1 and MP-1a to MP-1d
  ride.
  1. *Types*, by `arch`: every line above with the other rows' lines.
  2. *Frontend:* each symbol site names its scope, and reference nodes
     carry it.
  3. *Typecheck:* the scoped read; its readers after resolution moved to
     the verdict, the ownership walkers by row MH-1b's removal; module rows
     that build scoped nodes by hand.
  4. *Backend:* its readers moved to the verdict by row MH-1b's removal,
     with its rows; the cache step.
  5. *The binary*, last: the census, then stamping, the fixed-point pass
     and the removal of the rewrite in one change-set.

  Steps 1 to 4 change no current program: no producer writes `Module`, and
  a verdict agrees with the spelling wherever the rewrite has run. The
  carrier's behaviour changes at step 5 and nowhere earlier.
- **The refusal of an emitted module-phase declaration is outside this
  order and outside the gate.** It tests a head's spelling and reads no
  scope, so it does not depend on the carrier
  ([expansion qualification §5.5](../int/expansion-qualification-scope.md#55-a-module-phase-declaration-in-a-macros-output-is-refused)).
  It lands in the binary before stamping, as its own change-set with its
  cells, and it stays if the gate leaves the carrier unwritten. It is
  private to the binary: every baseline +0. It changes which programs are
  accepted only in the message of a refusal, so it takes no cache step.
- **The gate on step 5, met (2026-12-16).** Stamping was to land only when
  typecheck's and the backend's rows were green with their detection
  proofs, and `qa`'s cells for a template name under a same-spelled caller
  local balanced the heap on a build that stamps
  ([evidence delta §7.6](../../tests/plan/s130-evidence-delta.md#76-a-templates-scope-module-rows-and-the-gate-on-stamping)).
  Step 5 landed in Wave 3e.
- **Measured before it binds.** A template name absent from its defining
  module becomes an error. The binary counts those first, over the suite,
  `stdlib/`, `examples/` and `exemplar/`; stamping lands with the count at
  zero or with the counted macros respelled in the same change-set.
- **Assurance.**
  - *Structural:* no site builds a symbol or a reference node without
    naming its scope; a scoped reference cannot be bound by a local or
    read through the caller's aliases, because typecheck is not given the
    caller's scope for it.
  - *Measured:* the census; typecheck's module rows; `qa`'s cells in every
    mode and from a cache.
  - *Structural, from row MH-1b:* nothing that reads a monomorphic body
    can ask whether a variable's spelling is a binder in scope.
  - *Asserted, with a named falsifier:* before monomorphisation, typecheck
    reads a resolved `Expr::Var` by its verdict. Its name stays public, as
    the written input. *Falsifier:* a scoped reference under a caller local
    of its spelling whose dispatch, dependency order or self-call test
    takes the local
    ([typecheck §3.10](../typecheck/typecheck.md#310-a-reference-read-at-a-named-module-row-mh-1),
    rows S3, S9 and S10).
- **Found in the types step (2026-12-15), and part of this row.**
  - `free_vars_expr` never counts a `Module`-scoped variable as free: it is
    read at a module's top level, so no enclosing binder supplies it.
  - A scope is part of `Sexp`'s and each reference type's equality, and no
    part of `format_flat` or `Display`. Two forms that print alike may
    differ. A comparison that must ignore scope compares the spelling.
    What `/expand` prints for a scoped symbol is REPL §11.1's (user ruling
    "Q58 C").
- **Documents that change with the source.**
  [Macro expansion ownership](macro-expansion-ownership.md) §1 and §2: the
  binary's obligation and the callback's result (applied 2026-12-15).
  [BC 7](bounded-contexts.md#7-cross-crate-types-cratescranelisp-types),
  where it describes `Sexp` and the reference types.
- **For the close.**
  [Principle 17](principles/17-module-locality-in-typecheck.md) names a
  short name's lookup as the current module's. A scoped read is the same
  lookup at a named module; whether the principle's text should say so is
  a Phase 7 question.

#### A resolved variable has no second name (row MH-1b)

`arch`, 2026-12-14, S130 Phase 3, on the returns of `design`(typecheck) and
`design`(backend) against row MH-1's fit condition. Approved on three yes
answers. The field is out of source, and its readers in typecheck and the
backend read the verdict; reported at the
[S130 checkpoint](#s130-phase-5-checkpoint-2026-12-16).

- **Need.** After typecheck, twelve or more readers decide what a variable
  is from its spelling: typecheck's ownership walkers, and the backend's
  ownership plan, free-variable analysis, variable and call compilation and
  utilisation. They agree with typecheck today because typecheck reads the
  same spelling the same way. The rewrite leaves a template's name bare
  under a caller binder of its spelling, and typecheck then binds it to the
  local: probed by `qa` and reproduced, a template's `(word)` under the
  caller's `(let [word (fn [] 2)] …)` answers 2 and not 8, with the heap
  balanced. That is the capture ruling "Q57. B" ends. Under row MH-1
  typecheck binds the template's `word` to the definition, and a reader by
  spelling still takes the local: for the first time the verdict and the
  spelling disagree, with reference counts and ownership facts of the
  wrong value.
- **Weight.** The failure is silent and bears on memory safety, and the
  trigger is ordinary: a caller local named as a function a library macro
  calls. The two designs found the readers by reading. A search for the
  pattern finds two more that neither names
  (`crates/cranelisp-typecheck/src/ownership/classify.rs` and
  `crates/cranelisp-backend/src/compiler/control_flow/sparkability.rs`), so
  a census by reading is not the control.
- **Contract, types (`mono_expr`).** `MonoExpr::Var::name` is removed. The
  node's `resolution: VarRef` already holds what a reader needs:
  `Local { binder, .. }` for a local and `Global(FQSymbol)` for a
  definition. A reader matches it, so the local-or-global question has one
  answer, typecheck's
  ([Principle 24](principles/24-resolve-once.md), the corollary;
  [Principle 20](principles/20-model-invariants-by-representation.md)).
- **Producers and consumers.** Producer: `MonoExpr::from_expr` in types.
  Consumers: 13 patterns that bind the name outside tests, 7 in typecheck's
  `ownership/` and 6 in the backend, and the constructions in both crates'
  tests. Each stops compiling until it reads the verdict.
- **The three questions, for types `mono_expr`.**
  - *Bounded context: yes.* The name is a second copy of what the verdict
    says.
  - *Simple API: yes.* One way to know what a variable refers to.
  - *Strongly typed: yes.* A global has no bare spelling to look up among
    binders.
- **Persistence and ABI.** The monomorphic view is cached, so the shape
  change is in the step row IV-1 takes. No ABI step.
- **Expected baseline.** Types −1.
- **Build order.** In the migration's types step. It is what moves the
  readers in steps 3 and 4 of row MH-1.
- **Returns to `arch` if** a reader needs a global's written spelling, for
  a diagnostic or a trace name.
- **Grade.** [Safety register row R26](safety-invariants.md#4-the-foundational-invariant-register).

#### The syntax-head predicate (row MH-1a): withdrawn

Withdrawn 2026-12-14, the day it was approved, with no line in source. The
binary no longer decides which symbols are syntax: it scopes every template
symbol, and the frontend ignores a scope on a head it reads as syntax.

### The host free callback (row HF-1)

**Drafted by `arch` and approved by the user, 2026-12-05. Built 2026-12-09 and
checked against source by `design`(platform); reported at the
[S127 Phase 5 checkpoint](#s127-phase-5-checkpoint-2026-12-10).** It fixes
defect 1018: a free made inside the platform crate bypasses the host allocator's ledger
([S126 evidence plan §2](../../tests/plan/s126-evidence-delta.md#2-attribution-of-1018-cranelisp-platform)).
The standing contract, with each side's obligations, is
[platform interface §6.6](platform-interface.md#66-host-callbacks-and-retired-surface);
this section is the change.

- **What was opened (2026-12-05, working tree).**
  - `crates/cranelisp-platform/src/lib.rs`: `CLHeap::dec_rc` calls
    `std::alloc::dealloc` when its decrement finds a count of 1. It is the one direct
    deallocation in the crate's production source. `HostCallbacks` holds `alloc` and
    `alloc_with_tag`.
  - `crates/cranelisp-intrinsics/src/alloc.rs`: `dealloc` is the allocator's one free.
    It counts, removes the block from the debug live set and applies quarantine and
    scrub. `heap_dealloc` is its emitted-code entry and returns a zero word.
  - `crates/cranelisp-intrinsics/src/lib.rs::host_callbacks` is the one production <!-- doc-check: literal reason="Dated reading of 2026-12-05; the builder moved to platform_host at ABI 13" -->
    construction of the struct. Every other literal is a test's, in the platform crate.
- **Delta.**
  - `HostCallbacks` gains a third and last field:
    `pub free: extern "C" fn(base: i64)`. It returns nothing: `heap_dealloc`'s zero
    word serves emitted code's calling convention, and a platform could only discard
    it.
  - `host_callbacks` wires `free` to a crate-private `extern "C"` function over
    `alloc::dealloc`. Intrinsics gains no public item.
  - `CLHeap::dec_rc` keeps its decrement and calls `free` with the base in place of
    reading the size and deallocating. The trait method's signature does not change.
  - The slot's fallback before a host is installed is `pub(crate)`. No other crate
    names it, unlike `null_alloc_with_tag`, which the baseline already holds.
  - `ABI_VERSION` 11 → 12 in the same change-set, with its rustdoc history entry
    ([Principle 14](principles/14-ffi-layout-discipline.md)).
    `platforms/shapes-badabi` is re-pointed to 11. <!-- doc-check: literal reason="Row HF-1 as built in S127; the fixture was retired in S128" -->
  - The step has this one cause. Removing `PlatformFn.ptr`, which
    [platform design](../platform/platform.md) §8 defers to a later step, is not part
    of the row. It is a layout change with its own row and its own step when a
    consumer needs it.
- **Producers and consumers.** Producer: intrinsics. Consumer: the platform crate's
  `dec_rc`, reached by every wrapper's drop. Every platform rebuilds; a version 11
  platform is refused at load. A platform author's source does not change unless it
  builds a `HostCallbacks` literal by hand, which only a test of the boundary does.
- **Schema and ABI.** `ABI_VERSION` as above. No cache schema effect: the struct is
  not persisted.
- **Baseline.** Platform +1, the field line. Every other baseline +0.
- **The three questions.**
  - *Bounded context:* yes. The free returns to the allocator's owner
    ([BC §4b](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)), and the
    platform stops assuming it shares the host's allocator. The count stays with the
    side that decrements it.
  - *Simple API:* yes. A block has one way out of the heap
    ([Principle 07](principles/07-single-source-of-truth.md)), and the consumer passes
    the pointer it already holds.
  - *Strongly typed:* yes at the level the struct holds today. The base is an `i64`
    as in every `CL*` wrapper, and `alloc` still returns a payload pointer. A typed
    base pointer across the struct would be a larger change and is not this row.
- **Bounded-contexts text that changes.** [BC §5](bounded-contexts.md#5-platform-cratescranelisp-platform):
  the struct is the allocator's surface, and the host frees every block. It is
  written.
- **Evidence that follows the row, each its owner's.**
  - Defect 1018's five cells flip green with the change-set. They are the measured
    grade of "no platform free bypasses the ledger".
  - `tests/facade_pif_rows.rs` holds the struct's frozen field list, and the platform
    crate's tests build the struct by hand: `test` and `dev`(platform) add the field.
  - The unit test at the seam is the platform crate's: a last-reference drop reaches
    the installed `free` once with the base, and a drop above a count of 1 does not.
- **Texts that follow the row, each its owner's.**
  - `design`(platform): [platform DLLs §2](../platform/platform-dlls.md), which
    grounds the pair on "platform code never explicitly frees", and the invariant and
    falsifier in [platform design](../platform/platform.md) that name exactly two
    fields.
  - `dev`(platform): the `HostCallbacks`, `ABI_VERSION` and crate-root rustdoc, and
    `crates/cranelisp-platform/AGENTS.md`.
  - `dev`(intrinsics): the `host_callbacks` rustdoc.
- **Returns to `arch` if** the fallback must be public, the free must take anything
  but the base, a second field is needed, or a platform free remains that cannot
  reach the callback.
- **Build order.** One change-set across platform and intrinsics, since the struct
  literal and the field land together: `design`(platform) for the interior, then
  `dev`. It depends on nothing else in S127.

### Per-function compile artifacts (row PF-1)

**Approved by `arch`, 2026-12-03, and built in S126 Phase 5. Amended by `arch` the same
day on `review`'s blocking finding, and built as amended. Reported at the
[S126 Phase 5 checkpoint](#s126-phase-5-checkpoint-2026-12-03).**

- **The amendment.** In the first-approved shape, `FunctionArtifacts`' fields were
  public. `#[non_exhaustive]` stops a crate outside the backend from constructing one.
  It does not stop that crate from mutating one that compilation returned. Safe code
  could set a short function's `code_size` to a longer function's size and keep the
  short function's address. The slot check would pass, and `produce_disasm` would read
  past the function's end. The first shape's *strongly typed* answer was therefore
  wrong: the address and size arrived as one value, but nothing held them together.
  The amended shape makes the fields private and gives read accessors. Only the backend
  constructs or changes an artifact, so every artifact a caller holds keeps the
  address and size of the one compile that produced it. The change is confined to the
  backend's surface. No consumer writes a field: `src/code_facts.rs` reads and clones
  artifacts, and `src/repl/commands.rs` reads `code_size`.

- **Need.** REPL §3.1 and §3.6 require `/clif`, `/info` and `/disasm` of a name to
  describe the code that name runs. `compile_to_module` joins every compiled function's
  CLIF and sums their sizes, so the binary records the whole compile against each member
  (condition 45). `produce_disasm` then reads the summed size from one member's address,
  past that function's end.
- **The delta, in `crates/cranelisp-backend/src/lib.rs`.**

  ```rust
  #[non_exhaustive]
  pub struct CompilationArtifacts {
      pub functions: HashMap<CallableTarget, FunctionArtifacts>, // replaces clif_ir, code_size
      pub compile_duration: Duration,                            // unchanged
      pub drop_glues: HashMap<ConcreteType, DropGlueArtifact>,  // unchanged
  }

  #[derive(Debug, Clone)]
  pub struct FunctionArtifacts {       // was pub(crate), code_size: u32
      clif_ir: Option<String>,         // private: only the backend writes an artifact
      code_size: usize,
      jit_address: Option<usize>,
  }

  impl FunctionArtifacts {
      pub fn clif_ir(&self) -> Option<&str>;      // Some exactly when the call captured CLIF
      pub fn code_size(&self) -> usize;           // this function's native code alone
      pub fn jit_address(&self) -> Option<usize>; // its finalized entry; Some exactly in JIT mode
  }

  pub fn produce_disasm<C, L>(
      fq: &FQSymbol,
      code: &FunctionArtifacts,        // was code_size: usize
      symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
  ) -> Result<String, CompilationError>
  ```

- **Rustdoc promises.**
  - On `Ok`, `functions` holds exactly one entry for each target passed, keyed by that
    target. Drop glue is not a target and stays in `drop_glues`.
  - `produce_disasm` reads `code_size` bytes from `jit_address` only when `fq`'s live
    GOT slot holds `jit_address`. It refuses with `SymbolNotCompilable` when
    `jit_address` is `None` or the slot holds other code. Its `# Safety` note rests on
    that check. The variant's rustdoc is widened to "no installed code matches the
    request". No new variant: the binary's one reader treats every refusal alike
    ([Principle 02](principles/02-narrow-interfaces.md)).
- **Producer and consumers.**
  - Producer: `compile_to_module`, in both modes. The size and address are what
    `compile_defn_in_module` and `write_finalized_got_slots` already read per function.
  - The binary: `src/worker.rs` (`PreparedCompilation`, `record_compiled_artifacts`,
    and step 7 of `inline_jit_codegen_for_names` while it exists) records each target's
    own entry; `src/repl/commands.rs::handle_disasm` passes the record's artifacts.
    The record's shape is `design`(int)'s. It is keyed by the owner, while a key here
    may be an overload arm or a macro clause. As built, `produce_disasm` refuses those,
    because it resolves only the slot under the owner's name; row PF-2 reads the
    artifact's own target's slot instead.
  - The backend's own tests that read the joined text move to per-target lookups. A
    crate-private helper may join them; nothing joined goes on the public surface
    ([Principle 05](principles/05-testability-is-structural.md)).
- **Schema and ABI.** Neither artifact type is persisted and emitted code does not
  change, so `CACHE_SCHEMA_VERSION` does not step.
- **Expected baseline, backend.**
  - Removed (2): `CompilationArtifacts::clif_ir` and `CompilationArtifacts::code_size`.
  - Added (6), as amended: `CompilationArtifacts::functions`; the line
    `pub struct cranelisp_backend::FunctionArtifacts` with no field lines; one
    `impl cranelisp_backend::FunctionArtifacts` line; and the three accessor lines
    `FunctionArtifacts::clif_ir(&self) -> core::option::Option<&str>`,
    `::code_size(&self) -> usize` and
    `::jit_address(&self) -> core::option::Option<usize>`. The first-approved shape
    added five: `functions`, a `#[non_exhaustive]` struct line and three field lines.
  - Changed (1): the `produce_disasm` line, whose second parameter becomes
    `&cranelisp_backend::FunctionArtifacts`.
  - Every other baseline +0. A field line, or an `impl` line other than the accessors'
    one, is outside the row.
  - `Clone` and `Debug` stay derived, and are omitted from the baseline. A clone copies
    the pair together, so it cannot split it.
- **The three questions.**
  - *Bounded context:* yes. Per-function code facts are the backend's, already computed
    and discarded. Introspection stays the binary's: the backend keys its byproducts by
    its own input, as `cache::load_cached_object` already keys addresses by
    `CallableTarget`, and never names the record
    ([introspection ownership §5](d1-introspection-repl-only.md#5-public-boundary)). No
    dependency is added. `produce_disasm`'s new parameter is data its tables do not hold:
    no table persists a size.
  - *Simple API:* yes. The joined forms are removed, not kept beside the per-function
    forms ([Principle 07](principles/07-single-source-of-truth.md)). The binary records
    what it is given, and does not split joined text or divide a sum.
  - *Strongly typed:* yes. Each entry is keyed by its typed identity, not by position or
    a generated label. Uncaptured CLIF is `None`, not an empty string. As amended,
    address and size reach `produce_disasm` as one value that only the backend can
    write ([Principle 20](principles/20-model-invariants-by-representation.md)). Safe
    code outside the backend therefore cannot pair one compile's address with another's
    size. Grade: structural, since an assignment to a field does not compile outside the
    backend. Measured: a field made public again adds a field line to the backend
    baseline, which the public-API guard (`tests/public_api_relocations.rs`, armed by
    its detection-proof test) reports as drift. The first-approved answer claimed this
    with public fields and was wrong: one value is not a held pair while its parts can
    be assigned.
- **The `/disasm` hazard: carry the address rather than derive the size.**
  - *Derive the size from the installed code: not chosen.* The backend would keep a
    size table in the JIT and in the cache `Linker`, and reach it from an entry through
    the sealed `CodeStore` contract in types. That is a larger change for the same
    guarantee.
  - *Chosen:* the record holds the address with the size, and the read happens only
    while the slot holds that address. A stale record, from a path that installs code
    without recording, is refused rather than read. That is the class conditions 43 and
    45 both showed. Since condition 44's skip-data decoding, an over-long range is
    printed to its end, which raises the cost of a wrong size.
  - *Residual, asserted with a falsifier.* A slot stored after the check and before the
    read leaves the read on displaced code. That code is still mapped only while its
    owner is retained ([Principle 22](principles/22-published-pointers-have-retention-owners.md)).
    Every reader and every drain runs on the evaluation thread
    ([binary design §6.2](../int/s125-binary-clean.md#62-1087-the-owed-trace-recompile)).
    Falsifier: a GOT store into a module, from another thread, while `/disasm` runs.
  - *Residual: address reuse, asserted with a falsifier.* The slot check identifies
    code by its address, so a stale artifact would pass it if new code were installed
    at the address the artifact recorded. The binary's session retention pool keeps
    every displaced owner's code mapped for the session
    ([session transaction §6.1](../int/session-transaction.md#61-the-pool)), so no new
    body can take a displaced body's address, and on every pooling path a stale
    artifact cannot meet a reused address. Two displacement paths do not pool:
    cache-hit owner publication (`worker::load_cached_module_via_linker`) drops the
    owners it displaces, and a commit with no session `SharedState` keeps the plain
    drop. Only the first runs in a session that serves `/disasm`. The residual is
    therefore §6.1's own retention claim, and closes with it. Falsifier: `/disasm`
    disassembling a body whose slot word equals a recorded `jit_address` after a
    cache-hit publication displaced the recorded owner. Measuring reachability is
    `qa`'s, as §6.1 assigns.
- **Evidence owed with the change-set.**
  - `dev`(backend) adds module tests in `jit/disasm_tests.rs` and the assembly tests:
    - a two-target compile gives two entries, each with one `function` header and the
      size of that body compiled alone;
    - `capture_clif = false` gives `None`;
    - object mode gives `jit_address: None`.
  - The refusal needs a detection proof. After a recompile of the target, an artifact
    whose address the slot no longer holds is refused. The negative leg: the current
    artifact disassembles to exactly one return.
  - Condition 45 is the acceptance cell.
  - For the amendment, the backend's existing tests read through the accessors. No new
    test is owed for privacy itself: it is a compile-time fact, and the baseline guard
    measures its regression.
- **The amended build (handoff).** It is small and touches two surfaces, in this order.
  The workspace does not build between the passes, so the suite runs after the second.
  - `dev`(backend): make the three fields of `FunctionArtifacts` private and drop its
    `#[non_exhaustive]`, which private fields make redundant. Add the three accessors
    with rustdoc that carries the field promises. Add to the type's rustdoc that only
    the backend constructs or changes an artifact, and that `produce_disasm`'s
    `# Safety` note relies on that. Move the crate's own reads to the accessors or keep
    them on the fields, whichever is clearer. Change no other item.
  - `dev`(`src/`): `src/code_facts.rs` reads `piece.jit_address()` and
    `piece.clif_ir()`, and `src/repl/commands.rs` reads `piece.code_size()`. The
    module tests in `src/code_facts/tests.rs` and `src/worker/tests.rs` that read the
    fields move to the accessors. Every one of these sites reads and none writes, so no
    other change is needed. The e2e suite names no field.
  - Then `arch` regenerates the backend baseline, compares it with the amended
    expectation above and reports the row.
- **Noted, not in the row.** `CompilationArtifacts::compile_duration` has no reader in
  any crate. Its removal is a separate +0/−1 change and waits for its own row.
- **Build order.** `design`(backend), then `dev`(backend). Then `dev`(`src/`), after
  condition 46's change to `src/repl/commands.rs`, with the one writer of binary
  design §6.2. The workspace does not build between the two `dev` passes, so the suite
  runs after the second.
- **Returns to `arch` if** a consumer needs a joined form or a target-free entry, or
  if the slot check cannot be made at `produce_disasm`'s one read.

### Disassembly by artifact (row PF-2)

**Approved by `arch`, 2026-12-03, in S126 Phase 6b. Built in S126 Phase 6b; waits for
the next checkpoint's report.**

- **Baseline, regenerated 2026-12-03.** cargo-public-api 0.52.0 and the
  [canonical command](AGENTS.md#baseline-diff-discipline-sprint-67-close). Backend: one
  changed line, `produce_disasm`, which loses `&cranelisp_types::newtype::FQSymbol` and
  keeps `&cranelisp_backend::FunctionArtifacts` and the table map. No line for the private
  `target` field. Types, frontend, typecheck, primitives, intrinsics, platform and
  exe-bundle regenerated identical to their baselines. The diff matches
  the expected baseline below.

- **Need.** REPL §3.10 ("Introspection selection", user, 2026-12-03) requires
  `/disasm :(Fn [Int] Int) f` to show the one body the qualifier selects, including one
  arm of an overloaded name. `produce_disasm(fq, code, tables)` resolves the slot through
  `fq`'s binding (`Binding::callable_got_slot`), which an overloaded declaration does not
  have, so the binary refuses an arm before calling it.
- **Every body has its own slot.** Each overload arm and macro clause is a `Life::Concrete`
  arm with its own GOT slot in its owner's module, and a call to an arm loads that slot
  (`crates/cranelisp-backend/src/compiler/apply.rs::compile_moded_family_target_call`,
  through `callable_arm_slot`). The binary's currency read already checks each arm
  against that slot (`src/code_facts.rs::live_bodies`). The arm's code is therefore
  current exactly when its own slot holds the artifact's address, and PF-1's check
  applies unchanged once the read resolves the target instead of the name.
- **The delta, in `crates/cranelisp-backend/src/lib.rs`.**

  ```rust
  pub struct FunctionArtifacts {
      target: CallableTarget,  // added, private: the target this artifact was compiled for
      clif_ir: Option<String>,
      code_size: usize,
      jit_address: Option<usize>,
  }

  pub fn produce_disasm<C, L>(
      code: &FunctionArtifacts,  // `fq: &FQSymbol` removed
      symbol_tables: &DashMap<ModuleFullPath, SymbolTable<C, L>>,
  ) -> Result<String, CompilationError>
  ```

  - `compile_to_module` writes the target as it keys the artifact in `functions`. It
    already refuses a target with no owner before compiling, so no artifact holds one;
    how the read reaches the owner is `design`(backend)'s.
  - The read resolves the owner's module table, then `SymbolTable::callable_target` on
    the artifact's target, then that arm's `Life::Concrete` slot. A missing table or arm,
    a non-concrete arm, no address or a slot holding other code refuses with
    `SymbolNotCompilable`, naming the owner. The table's read guard is held through the
    read, as before. No accessor for the target is added: the binary keys its pieces by
    target already.
- **Rejected: the binary passes the live address it validated.** The address would be
  the caller's claim, so `produce_disasm`'s `# Safety` note would rest on its caller
  and the function would be unsound as a safe `fn`. It would also repeat, at the
  caller, a check the backend can make from its own tables
  ([Principle 07](principles/07-single-source-of-truth.md)). The premise, that an arm
  has no slot to check, is false.
- **Soundness.** Unchanged from [compile-to-module §11.2](../backend/compile-to-module.md#112-why-the-read-is-sound):
  the address and size are one compile's facts about one body, and the slot that
  holds the address is that body's own. Both residuals keep their grade, asserted with
  a falsifier. The store-between-check-and-read falsifier is a GOT store into the
  target's owner's module from another thread while `produce_disasm` runs; address
  reuse is unchanged.
- **Producer and consumers.**
  - Producer: `compile_to_module` (`publish_finalized_functions`) writes the target;
    `produce_disasm` reads it.
  - The binary: `src/repl/commands.rs::handle_disasm` passes the selected piece and
    deletes its `CallableTarget::Binding` match and the arm refusal. A macro clause is
    refused before selection, as REPL §3.10 requires, so the widened entry does not
    change what `/disasm` shows for a macro.
  - Backend tests in `jit/disasm_tests.rs` drop the `fq` argument.
- **Schema and ABI.** `FunctionArtifacts` is not persisted and emitted code does not
  change, so `CACHE_SCHEMA_VERSION` does not step.
- **Expected baseline.** Backend: 1 changed, the `produce_disasm` line, which loses its
  `&cranelisp_types::newtype::FQSymbol` parameter. A private field adds no line. Every
  other baseline +0.
- **The three questions.**
  - *Bounded context:* yes. Disassembly of installed code stays with the backend, which
    owns the artifact and reads the table's slot. No datum changes owner and no
    dependency is added. The removed parameter is data the artifact can carry itself.
  - *Simple API:* yes. One path: disassemble this artifact. The binary's pre-call
    target match and its refusal are deleted, not moved.
  - *Strongly typed:* yes. A caller can no longer pair one name with another body's
    artifact; today the slot check turns that mismatch into a refusal, and after the row
    it cannot be expressed. The R11 and PF-1 grades do not drop: the slot check stays in
    the backend.
- **Noted, not in the row.** `CallableTarget` has no public owner accessor, so the
  backend (`crates/cranelisp-backend/src/lib.rs::callable_target_owner`) and the binary
  (`src/worker.rs::callable_target_owner`) each derive an `Option` owner, although every
  variant names one. A total `CallableTarget::owner()` in types would retire both. It is
  a types change with its own consumers and waits for its own row.
- **Evidence owed with the change-set.** `dev`(backend), in `jit/disasm_tests.rs`: a
  compile of an overloaded declaration with two arms gives two artifacts, each of which
  disassembles. Detection proof: after one arm is recompiled, that arm's old artifact is
  refused; the negative leg is that its sibling arm's current artifact still
  disassembles. `dev`(`src/`): no test pins today's arm refusal; a module test that a
  qualified `/disasm` of one arm shows that arm's code is red first. The e2e cell for `/disasm :(Fn …) f` on an overloaded name is `qa`'s to
  allocate.
- **Build order.** `design`(backend) states §11.1 for a target, then `dev`(backend), then
  `dev`(`src/`). The workspace does not build between the two `dev` passes.
- **Returns to `arch` if** a body that runs has no `Life::Concrete` slot of its own, or a
  consumer needs to disassemble code that no artifact names.

### Robust primitive schemes (row RP-1)

**In source, S126 Phase 5 Wave 3. Reported at the S126 Phase 5 checkpoint (2026-12-03).**

- **Need.** Spec S125-Q12 (user, 2026-11-28): every primitive reports failure through its
  type, and `div-i64` with a zero divisor and `vec-get` and `vec-set` out of bounds become
  robust forms. S126-Q1 and Q2 (user, 2026-11-29) chose the signatures: the names stay,
  `div-i64` returns `(Option Int)` and is `None` for a zero divisor and for
  `Int.MIN / -1`, `vec-get` returns `(Option a)`, `vec-set` returns `(Option (Vec a))`,
  and `checked-quot` is retired.
- **Three rows and no more.** `add-i64`, `sub-i64` and `mul-i64` wrap as defined behaviour
  and keep their types (user, 2026-11-29). Wrapping addition and multiplication leave a
  library free to build an arbitrary-precision integer over `(Vec Int)`; no primitive is
  added for it.
- **Contract, primitives.** The three rows of
  `crates/cranelisp-primitives/src/declarations.rs` state the new schemes and their
  ownership facts. `PRIMITIVES_TABLE` is unchanged as an item.
- **One realisation each.** Division has one: the extern body
  `crates/cranelisp-primitives/src/int.rs::div_i64`, which the backend calls through its
  slot; the backend's inline division is deleted
  ([Principle 07](principles/07-single-source-of-truth.md);
  [BC §4a invariant 5](bounded-contexts.md#4a-primitives-cratescranelisp-primitives)).
  The Vec forms stay inline: a polymorphic operation has no slot.
- **The backend reads the result type's constructors by key.** An inline form takes the
  constructor tags of the sum its declaration returns from its codegen tables,
  never from a constant (`crates/cranelisp-backend/src/compiler/context.rs::robust_sum_at`;
  [Principle 24](principles/24-resolve-once.md)).
- **No second spelling of one operation.** `checked-quot` is not declared; `div-i64` is
  the one integer division.
- **Schema and ABI.** No serialised shape changes. Emitted code changes, so
  `CACHE_SCHEMA_VERSION` steps in the backend change-set; it reads 40.
- **The three questions.** *Bounded context:* yes; a primitive changes when the
  specification does (BC §4a invariant 7), and no dependency is added. *Simple API:* yes,
  on the two conditions above. *Strongly typed:* yes; a failure is a value of the result
  type and no caller can read a result that was never produced.
- **Returns to `arch` if** the lowering needs a backend or types public item, or if
  `Vec` update through the new `vec-set` result stops being linear for a uniquely held
  vector ([Principle 27](principles/27-dev-tier-optimises-only-against-blow-up.md)).

### The panic entry removed (row PN-1)

**In source, S126 Phase 5 Wave 4, in intrinsics, backend, the binary's test runner and
`platforms/poll-pool`. Reported at the S126 Phase 5 checkpoint (2026-12-03).**

- **Need.** The same ruling removes runtime panics as a category. With RP-1 built, the
  emitted division and index raises and the primitive body's raise are gone.
- **Delta, intrinsics.** Removed: `panic::runtime_panic`, its catalog row,
  `panic::PANIC_REPORT_PREFIX` and `panic::PANIC_EXIT_STATUS`. The `panic` module stays for
  `cranelisp_run_program`. The terminator stays crate-private and keeps its other kinds:
  the platform dispatch fault, the runtime defect, the expired backstop and the
  configuration fault.
- **Consumers.**
  - Backend: the raise module and the handle it threaded through compilation are
    deleted, and the match fallthrough ends in a trap
    ([backend §7.4](../backend/backend.md#74-the-match-fallthrough-is-a-trap)); no public
    item.
  - Primitives: `crates/cranelisp-primitives/src/marshal.rs`'s unknown-tag arm is a
    defect and ends as one, with no intrinsics item.
  - Binary: `src/session_v4/test_runner/child.rs` classifies an ended child by its exit
    and last stderr line only.
  - `platforms/poll-pool` dropped its link-name import of `runtime/panic`, and its
    `poll-fault` leaf is retired
    ([poll-leaf authoring §2.1](../platform/poll-leaf-authoring.md#21-failure-is-a-value-the-poll-path-has-no-fault-channel)).
- **Schema and ABI.** A cached object that imports the removed symbol must be refused:
  `CACHE_SCHEMA_VERSION` +1; it reads 41. The platform ABI does not change; no platform contract names
  the entry.
- **The three questions.** *Bounded context:* yes; a removed item has no consumer once
  its raisers are gone ([Principle 02](principles/02-narrow-interfaces.md)). *Simple API:*
  yes; one way for a process to end on a fault, the terminator, with no entry a caller can
  reach. *Strongly typed:* yes; "a language panic" stops being a constructible fault kind.
- **Reported to the user as a bounded-contexts change.** BC §4b invariant 13 is restated
  as "a fault ends the process" and loses its panic sources. The change carries out ruling
  item 3 and adds nothing to it.
- **Safety register.** [Register row R13](safety-invariants.md#4-the-foundational-invariant-register)
  is restated, not retired, as **no continuation past a fault**: a thread that continued
  past a fault would still run on broken state. Its emitted half had no subject left and
  was removed with the module, with its census, detection proof, blind-spot note and
  falsifier; a new process-ending export is a public addition the
  [gate](AGENTS.md#public-api-discipline) and the intrinsics baseline report. No grade
  dropped.
- **Built last.** It landed after the remaining raisers were replaced: the empty
  `select`, the nested-trace guard (row TR-2) and the emitted match safety net.

### The exhaustion diagnostic (row SD-1)

**In source, S126 Phase 5 Wave 2, in intrinsics and in the binary's `main`. Reported at
the S126 Phase 5 checkpoint (2026-12-03).**

- **Need.** Ruling item 4: on stack exhaustion or failed allocation the implementation
  should write one line naming the cause, at no cost to execution that does not fail.
- **Owner.** Intrinsics, in the trap handler it already owns
  ([BC §4b invariant 14](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)).
  No second writer of the trap dispositions is added, in the binary or the linked startup.
- **Constraints.**
  - No emitted check: no stack-limit test in a function prologue.
  - The handler tells exhaustion from a defect from the trap alone. An unarmed `SIGSEGV`
    or `SIGBUS` is exhaustion when its fault address lies within a fixed window of the
    interrupted stack pointer, read from the signal context. Every other unarmed trap goes
    to the recorded action.
    - *Why not the thread's recorded bounds.* The system query for a thread's stack is not
      async-signal-safe, and bounds recorded in advance need a hook on every thread that
      runs language code, which the binary's own threads start without. Stack around the
      stack pointer is mapped, so a fault next to it is a fault on the region that ends the
      stack.
    - *The window is a constant of intrinsics.* The backend owes it no frame-size bound
      and no probe; no cross-crate fact is added
      ([Principle 02](principles/02-narrow-interfaces.md)). The probes of
      [row SP-1](#stack-probes-in-emitted-code-row-sp-1) are a separate control, and
      recognition is correct with or without them.
    - *A miss is the safe direction.* An exhaustion the window does not recognise is
      forwarded like any other unarmed trap: the process still ends on its signal, without
      the line. User ruling S126-Q6 bounds the diagnostic to what a zero-cost mechanism
      reaches.
    - *Grade: asserted, with named falsifiers.* A frame larger than the window, whose
      first touch lands outside it; and a defect that faults beside the stack pointer,
      such as a corrupted stack pointer, reported as exhaustion.
      - *Row SP-1, in source, narrows the first falsifier.* A probed emitted frame
        faults in its probe, not at its first use. Every x86-64 probe and every unrolled
        aarch64 probe stores at the lowered stack pointer, so the fault is at the
        interrupted stack pointer and inside any window. The aarch64 probe loop stores
        below a stack pointer it has not moved, so only an aarch64 emitted frame larger
        than the window can still miss
        ([backend §7.9](../backend/backend.md#79-stack-probes) holds the probe shapes,
        read from Cranelift by `design`(backend)). A Rust frame larger than the window
        is unchanged by row SP-1. The narrowing is a consequence, not a dependency: the
        handler reads no probe fact.
      [Process lifecycle §1.9](../intrinsics/process-lifecycle.md#19-stack-exhaustion-row-sd-1)
      holds the window and its unit rows.
  - The handler is installed before the first language frame in every process, and every
    thread that runs language code has an alternate signal stack. A linked executable has
    no Rust runtime start, so intrinsics provides both there.
  - One text in every mode. The report allocates nothing.
- **Delta.** One function, in `crates/cranelisp-intrinsics/src/panic.rs`:

  ```rust
  /// Install the runtime's trap handler for this process. Idempotent.
  pub fn install_trap_handlers()
  ```

  - *Compiler process.* The binary calls it first in `src/main.rs::main`, before the
    environment supply and before any thread exists. Every later thread is one Rust's
    runtime spawns, so each already has an alternate signal stack (asserted; T-STACK's
    `--run`, REPL and macro-clause cells are the falsifier).
  - *Linked executable.* +0. `cranelisp_install_runtime_switches`, which the startup stub
    already calls first, performs the same install and gives the main thread and each
    worker it creates an alternate stack.
  - It is the install the platform guard already performs on first use, moved earlier;
    the guard's `Once` makes the two the same act. It reads no switch, so it does not
    disturb the rule that switches install before their first read.
  - *Bounded context:* yes; the binary is the named consumer
    ([BC §4b invariant 1](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)),
    and intrinsics stays the one writer of the dispositions. *Simple API:* yes; one call
    with no argument, and no handler installed as a side effect of an unrelated call.
    *Strongly typed:* not applicable to a function with no parameter; the "installed
    before the first frame" rule is measured by T-STACK's macro-clause and linked cells.
  - **The compiler's own recursion is reported by the same handler.** A compile worker
    that overflows its stack (defect 1067) takes the same signal. The line names stack
    exhaustion and does not say whose. The worker's stack size does not enter the design:
    the handler reads the interrupted stack pointer, whichever thread trapped.
- **Allocation failure: no item and, by reading, no mechanism.** A runtime allocation
  that fails ends in Rust's allocation-error path, which writes one line and aborts. The
  counted-heap funnel (`alloc::alloc_with_rc`) and the Vec data buffer check for null and
  call it.
  - *The trace swap takes the same path.* Its saved table and its substituted copy
    (`crates/cranelisp-intrinsics/src/trace.rs::install_wrappers`) are a `Box` and a `Vec`,
    as rewritten under [row TR-2](#the-forms-start-row-tr-2).
  - *Grade: asserted.* *Falsifier:* a mode in which a failed allocation ends the process
    with no line; `qa` measures it.
- **Bounded contexts: applied with source (2026-12-01).**
  [BC §4b invariant 14](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)
  gains two statements and loses none, in the wording the user confirmed on 2026-12-01
  ("confirmed"): the handler is installed before the first language frame in every
  process; and an unarmed trap recognised as stack exhaustion is reported in one line and
  ends the process on its signal, before any other unarmed trap is forwarded. The owner of
  the dispositions does not change.
  - The invariant also states what the two statements rest on: recognition from the trap
    alone, and the alternate signal stack. Invariant 19 states that only the handler runs
    on that stack.
  - *As built.* The line is `error: stack exhausted`. It shares the terminator's
    termination claim, so one report is written under concurrency, and it flushes no
    buffered output: it is written in signal context. The window is 64 KiB either side of
    the interrupted stack pointer. On a target whose signal-context layout intrinsics does
    not know, no stack pointer is read and every unarmed trap is forwarded.

### Stack probes in emitted code (row SP-1)

**In source, S126 Phase 5 Wave 1. Reported at the S126 Phase 5 checkpoint (2026-12-03).**

- **Need.** Memory safety, not the diagnostic. An emitted frame is spill area and has no
  bound ([backend §7](../backend/backend.md#7-runtime-failure)). Without a probe, a frame
  larger than the guard region below a stack moves the stack pointer past the guard, and
  its first write lands in whatever is mapped beyond: a silent wild write where the
  language promises a process ending.
- **Decision (user, 2026-12-01, "yes").** Emitted code carries Cranelift's inline stack
  probes: a frame of a page or more touches each page of its extent in descending order
  before using it, so growth past the stack faults on the guard.
  - *Every mode.* One ISA is built for `--run`, `--link` and the REPL, and the setting
    lives there ([Principle 11](principles/11-single-pipeline-mode-parameters.md)).
  - *Not an optimisation question.* The probe is the simplest correct lowering of a
    large frame, so [Principle 27](principles/27-dev-tier-optimises-only-against-blow-up.md)
    does not weigh it.
  - *Separate from row SD-1.* The probe decides whether exhaustion faults; row SD-1
    decides what the handler prints when it does. Neither depends on the other, and user
    ruling S126-Q6's zero-cost bound applies to the diagnostic, not to this control.
- **Frames under a page carry no probe.** *Grade: asserted, with a named falsifier.* The
  reasoning is that consecutive frames each smaller than a page cannot pass a guard
  region without one of them writing into it. *Falsifier:* a target or a thread whose
  guard is smaller than the span consecutive unprobed frames can leave unwritten, for
  example a callee that writes only at the far end of its frame below a caller that wrote
  only at the near end of its own. The probe interval is 4 KiB on every target, and the
  per-target guard it assumes is in [backend §7.9](../backend/backend.md#79-stack-probes).
- **Every stack that runs language code has a guard of at least 4 KiB.** Both the probed
  and the unprobed case rest on it.
  - *Owner.* The context that creates the thread: intrinsics for the worker pool
    (`crates/cranelisp-intrinsics/src/runtime_switches.rs`), the binary for its workers
    and the REPL evaluator. The backend states the interval and owns no thread.
  - *Rule.* Neither creator sets a guard size or runs language code on a stack it
    allocated itself. A change that does either returns to `arch` first, because the
    probe interval is a backend constant the creator cannot see.
  - *Grade: asserted, with a named falsifier.* Read 2026-12-01: every such thread is
    the main thread, a `std::thread` or a worker of the default `rayon` pool, and no
    source in `crates/` or `src/` sets a guard size or creates a thread or a stack
    another way. `std::thread` offers no guard-size setting, so the guard is the host
    default, which is at least a page. *Falsifier:* a guard-size call, a direct
    `pthread_create`, a `rayon` spawn handler or a runtime-allocated stack, such as a
    stackful strand, in a context that runs language code; or a host whose default
    thread guard is under 4 KiB. Row SD-1's worker start handler and the alternate
    signal stack it maps are neither: the handler creates no thread, and only the
    trap handler runs on that stack.
  - *Why no check.* A start-of-thread measurement needs a hook on every thread, which
    the binary's threads start without (the same limit as
    [row SD-1](#the-exhaustion-diagnostic-row-sd-1)), and reading a guard size is
    host-specific. A source census would repeat what the absence of a `std` setting
    already gives and would not see a dependency's threads. The falsifier's likeliest
    form is a deliberate design change, which the rule routes to `arch`.
- **Rust frames are outside this row.** Intrinsics, primitives and platform code are
  compiled by `rustc`, which probes its own frames on the supported targets.
- **Owner and delta.** Backend, in the ISA it builds
  (`crates/cranelisp-backend/src/cache/object.rs::build_isa`). No intrinsics entry and
  no new item: the probe is inline code, not a call. `design`(backend) owns the
  mechanism.
  - *A change of meaning the baseline cannot show.* `build_isa` is public and the
    binary calls it for the startup object, the main alias and each module's object.
    Every ISA it returns probes, so those objects are probed with no change in the
    binary. Its rustdoc states the promise.
  - *Bounded context:* yes; the shape of an emitted frame is backend's fact, and the
    binary receives it without stating it. *Simple API:* yes; the signature is
    unchanged and one construction point serves every mode
    ([Principle 11](principles/11-single-pipeline-mode-parameters.md)). *Strongly
    typed:* yes; no probe parameter is added, so a consumer cannot ask for an unprobed
    ISA, and row R23's grade rises
    ([Principle 18](principles/18-enforce-invariants-structurally.md)).
  - A second ISA construction point, in any crate, returns to `arch`: it would be an
    unprobed path the one-builder argument does not cover.
    - *What the rule counts.* A path by which emitted code can come from an ISA that
      `build_isa` did not return. `build_isa`'s private helpers `isa_flags` and
      `finish_isa` are one construction: production composes them only in `build_isa`.
    - *The test-only `unprobed_isa` is not a second point* (`arch`, 2026-12-01). It
      composes the same two helpers with the probe turned off, inside the `cfg(test)`
      child module of `cache::object`, as the planted fault of row R23's detection
      proof. No production build contains it and no other module or crate can call
      it. Widening either helper's visibility, or exposing an unprobed ISA through
      `test_support`, returns to `arch`.
- **Schema.** `CACHE_SCHEMA_VERSION` 37 to 38 with the setting. A cached object holds
  unprobed frames and the serde shape does not change, so a warm hit on unchanged source
  would load them; `BUILD_ID` does not cover an uncommitted build. One bump serves this
  row and any other backend row landing in the same change-set.
- **Register.** [Safety invariants](safety-invariants.md) row R23 holds the invariant, its
  grades and its detection proof.
- **Bounded contexts.** [BC §3](bounded-contexts.md#3-backend-cratescranelisp-backend)
  invariant 11 states the frame invariant: every emitted frame of 4 KiB or more probes
  its extent before use, in every mode.
  [BC §4b](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics) invariant 19 and
  [BC §6](bounded-contexts.md#6-binary--int--src--cratescranelisp-exe-bundle), under its
  known constraints, state the thread-guard rule above for the threads each creates.

### Per-force poll-leaf state (row PR-1)

**In source, S126 Phase 5 Wave 2. Reported at the S126 Phase 5 checkpoint (2026-12-03).**

- **Need.** Spec §10.8.1: each force of an `IO` value is interpreted as the first. A
  poll-shape leaf's state closure is built once with the node, and a leaf that keeps its
  phase in the result slot leaves it set for the next force
  ([safety invariants](safety-invariants.md) R20).
- **Contract.** A force starts from the constructed state: the result slot zero and the
  baked arguments as built. What a force writes is that force's alone. The state closure
  reachable from a published node is not written after construction, as R20 already
  requires of the node. Every force borrows the baked arguments; the node's closure owns
  them.
- **Realisation, in source.** `crates/cranelisp-intrinsics/src/io.rs::await_poll_node`
  takes one reference on the closure for the life of the force, and
  `crates/cranelisp-intrinsics/src/reactor.rs::ForceState` copies the closure's
  environment into a state block of the same layout that the poll function runs on. Both
  are released once, on completion or on cancellation. No return condition below was met.
- **Bounded contexts: applied with source (2026-12-01).**
  [BC §4b invariant 15](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)
  states the per-force reference and copy; [safety invariants](safety-invariants.md) R20
  holds the grade and the cells.
- **Schema and ABI.** None. `PollFn`, the `PollEnv` layout and `ABI_VERSION` are
  unchanged, and no leaf's source changes.
- **The three questions.** *Bounded context:* yes; the host owns when a leaf runs and what
  state it runs on. *Simple API:* yes; a leaf author keeps one rule, "the slot is zero on
  the first poll". *Strongly typed:* yes for the node, which gains no mutable field; the
  per-force rule itself is measured by the two T-POLL-REUSE subjects.
- **Returns to `arch` if** the repair needs a change to `PollFn`, the state layout, the
  `drop_state` hook's meaning or `ABI_VERSION`.

### The driver returns quiescent (row DQ-1)

**Approved by `arch`, 2026-12-02. In source, S126 Phase 5 Wave 3** (the two rustdoc
clauses in `panic.rs`, the wait `ivar.rs::await_no_live_spark_tasks` at the driver's
single exit). The amendment below and row DQ-2 are in source in the same wave (the
driver's second caller obligation in `panic.rs`; the readiness wait, the execution point
and the test runner in `src/`). **Reported at the S126 Phase 5 checkpoint (2026-12-03).**
At approval `arch` read the driver
(`crates/cranelisp-intrinsics/src/panic.rs`), the spark spawn
(`crates/cranelisp-intrinsics/src/ivar.rs::ivar_spark`) and the binary's three call
sites in the working tree, and ran nothing.

- **Need.** The driver returns while a spark task's tail can still run: the claimant's
  release of the thunk, which runs JIT drop glue, and the task's release of the cell.
  Int's exit-time counters, its `/mem` window and the retention of a turn's code
  ([Principle 22](principles/22-published-pointers-have-retention-owners.md)) need
  the tails ended at the return
  ([io integration §1](../int/io-integration.md#1-running-a-program); intake
  [evidence delta §19.6](../../tests/plan/s126-evidence-delta.md)).
- **Delta.** Two clauses join the driver's rustdoc; no item, signature, symbol or
  layout changes.
  - *Postcondition:* on return, no spark task is live anywhere in the process.
  - *Precondition:* the caller is a host thread, never a spark task or a `rayon`
    worker.
- **Realisation, `design`(intrinsics)'s.**
  [Process lifecycle §3](../intrinsics/process-lifecycle.md#3-the-driver-returns-quiescent):
  a crate-private live-task count held by one guard per spark task, constructed
  before the spawn and dropped last; one wait at the driver's single exit. The live
  count, its guard and the wait stay `pub(crate)`.
- **Producers and consumers.** Intrinsics produces. The binary's callers are
  `src/pipeline.rs` (the REPL), `src/session_v4/lifecycle.rs` (`--run`) and the
  startup stub `src/exe.rs` emits (`--link`). All three call from a host thread and
  need no source change. The driver is not in the catalog, so compiled code cannot
  reach it.
- **Schema, ABI and baseline.** None; `CACHE_SCHEMA_VERSION` and `ABI_VERSION` do not
  change. Every baseline +0. The intrinsics line for the driver is unchanged.
- **The three questions.**
  - *Bounded context:* yes. A spark task's life is runtime cadence, which intrinsics
    owns; no datum changes owner and no crate edge is added. Int needs the promise now
    and no longer needs a wait of its own, so the one driver keeps serving every mode
    ([Principle 11](principles/11-single-pipeline-mode-parameters.md)).
  - *Simple API:* yes. One entry, one exit, and the consumer uses the returned word as
    before. No second entry and no liveness query is published.
  - *Strongly typed:* yes for what representation can carry. A spark task cannot exist
    uncounted, because the guard's construction is the spawn path
    ([Principle 18](principles/18-enforce-invariants-structurally.md)). The settle is
    measured by the red leg of process lifecycle §3.6. The precondition cannot be
    carried by a C-ABI signature: it is structural for compiled code, which cannot
    reach the driver, and asserted for Rust callers with a named falsifier, a driver
    call reached from a `rayon` worker or spark task, observed as a hang at the
    driver's exit. No safety-register grade drops.
- **Not chosen.**
  - A runtime check of the precondition, such as refusing entry on a `rayon` worker.
    No Rust caller runs on a worker, the binary uses no `rayon`, and the check would
    need its own detection proof for a misuse that a new call site makes visible at
    once as a hang.
  - Waiting on `IN_FLIGHT_SPARKS`, for the reasons process lifecycle §3.2 gives.
  - A wait in the binary, which would cover one mode.
- **Bounded contexts on landing.** `arch` adds the postcondition to the "One program
  driver" bullet of
  [BC §6](bounded-contexts.md#6-binary--int--src--cratescranelisp-exe-bundle) and to
  the driver's line in BC §4b's scope; the driver's rustdoc states both clauses.
- **Amended by `arch`, 2026-12-02: a second caller obligation.** At approval, process
  lifecycle §3.4 asserted that the host runs no compiled code on another thread while
  the driver runs. `design`(int) refuted that for the REPL by reading source; nothing
  was run ([io integration §3](../int/io-integration.md#3-open-gaps)). A turn that
  names an unloaded module waits only for its declarations, so it can execute while a
  priority worker expands the module's declared children and runs their macro
  clauses, which may spark. `arch` read the path the same day (`src/eval.rs`
  `register_dep_for_eval`, `src/process_form.rs` publishing the generation before
  `drive_submodules`, `src/expander.rs::invoke_clause`) and ran nothing.
  - *Effect.* The wait still ends, because a compile is finite, but it can last until
    the concurrent compile stops sparking. A task such code sparks after the driver's
    zero reading can be live at the return, so the postcondition as written is false
    for that turn. Every task the call itself created has ended: each was created
    before `main` returned, and so before the zero reading. The turn's own code
    retention ([Principle 22](principles/22-published-pointers-have-retention-owners.md))
    therefore still holds. What is lost is the settled reading int's `/mem` window
    needs ([Principle 26](principles/26-record-from-settled-state.md)), and that
    window is already disturbed by the concurrent clauses' own allocations.
  - *Delta.* A third rustdoc clause: while the call runs, no other host thread runs
    compiled code. The postcondition holds when both obligations hold. The driver can
    neither see nor prevent another thread's compiled code, so the obligation is the
    caller's. Signature, symbol, ABI and every baseline are unchanged.
  - *Who keeps it.* Int. `--run`, REPL startup and the linked stub meet it by
    ordering. A REPL turn and the test child meet it through row DQ-2.
  - *The three questions*, unchanged. Bounded context: yes; when compiled code runs
    on which host thread is int's scheduling, and intrinsics states only what its
    wait needs. Simple API: yes; one sentence and no item. Strongly typed: the C-ABI
    signature cannot carry the obligation; on int's side row DQ-2 carries it as the
    readiness value the execution point already requires.
- **Row DQ-2: the REPL waits for in-flight loads before executing** (`arch`,
  2026-12-02, approved in shape). The execution point already required
  `scheduler::ExecutionReadiness`, then built only by a wait for cached-object loads
  (`wait_cached_loads_settled`). Its meaning widens to "no load is in
  flight that can still run compiled code", which covers a named module's declared
  children and any load an earlier turn left compiling. Its one constructor waits
  for both. A turn then runs compiled code only after the loads it started have
  settled, as `--run` and REPL startup already do
  ([Principle 11](principles/11-single-pipeline-mode-parameters.md)), and it cannot
  reach the driver without the wait
  ([Principle 18](principles/18-enforce-invariants-structurally.md)).
  - *Not chosen.* Narrowing the postcondition to "every task this call created has
    ended". It is true without int's ordering, but it moves the settle onto every
    process-wide reader, and the concurrent clauses still disturb `/mem`.
  - *Constraints on int's design.* The set of turns the REPL refuses does not
    change: a load that fails during the wait reports as it does today, and a change
    to which turns are refused goes to `spec`. The wait cannot deadlock on a load
    blocked on the REPL module itself. Every host thread that can run compiled code
    is named, including the embedded agent's.
  - *Exact delta, approved by `arch` 2026-12-02.* As
    [int §7.1](../int/int.md#71-cache-hit-flow-inside-register_module), *No load in
    flight*, states it. The root crate has no baseline, so the source diff is the
    evidence. `arch` read `src/scheduler.rs` (`ModulePool`, the wait, every pool
    transition and its wakeup), `src/eval.rs`, `src/process_form/dependency.rs::block_dep`,
    the test runner's `run_tests` and the wait's test callers, and ran nothing.
    - *Bounded context:* yes. When compiled code runs is int's scheduling; no datum
      changes owner and no crate edge is added. The pool stays the one
      classification of a module's progress
      ([Principle 07](principles/07-single-source-of-truth.md)).
    - *Simple API:* yes. One wait, one value, one execution point; the rename stops
      the name claiming the narrower meaning.
    - *Strongly typed:* yes. The readiness value keeps its private field and one
      constructor, and `is_in_flight` is an exhaustive match, so a new pool cannot
      compile unclassified ([Principle 18](principles/18-enforce-invariants-structurally.md)).
    - *Refused turns: int's judgment that no `spec` ruling is needed holds.* The
      wait's only refusal input stays a failed cached load. A load that fails
      during the longer wait is one that, in another interleaving today, has
      already failed when the turn reaches the wait, so the set of refused turns
      is unchanged and only the race goes. No `repl/spec` text fixes when a turn
      executes relative to a background compile. Two observable shifts are not
      refusals and need no ruling: a compile that never ends, such as a macro
      clause that never returns, now holds every code turn, as it already holds
      REPL startup and `--run`; and `/time` and `/mem` include the wait.
    - *Deadlock: int's argument holds on source.* The eval thread never moves its
      entry out of its terminal pool (`block_dep`'s eval branch records only a
      cycle-check edge). Every module in a typecheck pool is in a priority queue,
      because `register_module` and `requeue_for_typecheck` always enqueue, and a
      session has at least one priority worker. Every transition out of an
      in-flight pool wakes `completion`: `notify_settled`, `notify_module_failed`,
      `fail_generation` and `hold_waiting_generation`. The cycle and
      failed-dependency refusals inside `block_for_typecheck` mark `Failed` without
      a wakeup of their own; the worker's error path then calls
      `notify_module_failed`, which wakes.
    - *Host threads:* every thread is named in
      [io integration §1.3](../int/io-integration.md#13-no-other-host-thread-runs-compiled-code-during-a-call),
      including the embedded agent, which runs on the eval thread.
    - *Conditions on the build.* (1) The wait checks the whole table for a failed
      cached load before it parks on anything in flight, as today. (2) The rustdoc
      of the wait and of `ExecutionReadiness` state the widened proof and drop the
      cached-only wording. (3) The wait's test callers are not pure renames: a
      fixture with a fresh module queued and no priority worker now parks. Each
      caller is checked against its intent, and a hang there is a fixture defect.
    - *Grade.* Landed with E1 to E3, E6 and S1 green and each red before the
      change: safety register R24 property 4 is structural at the execution point
      for the REPL and the test child. No REPL step and no test reaches the driver
      without the widened wait. That the wait suffices is asserted, with
      io integration §1.3's two named falsifiers: a load registered by anything
      but the eval thread, and a thread that runs compiled code missing from the
      table.
- **The test runner calls through the driver** (`arch`, 2026-12-02; in source with
  row DQ-2). `run_one` (`src/session_v4/test_runner/run.rs`) calls each compiled
  test, on the test child's main thread, through `cranelisp_run_program(code, false)`:
  a test has the driver's non-IO entry shape, `extern "C" fn() -> i64`. Macro
  clauses are left as the one host site that runs compiled code outside the driver,
  and each test's spark tails end before the next test and before `code_owner` drops; runner row 9
  gates the order (R24 property 5).
  No public item changes: the binary already consumes the driver. Process
  lifecycle §3.5's trigger therefore stays scoped to macro clauses.
- **Returns to `arch` if** the realisation needs a public item, including process
  lifecycle §3.5's settle entry for macro clauses; or if a host path is found that
  runs compiled code on another thread during a driver call and row DQ-2's wait does
  not cover it.

### Display markers in a trace (row TR-1)

- **Need.** Spec §12.9.1 is one format for the REPL and for `trace`. A
  trace renders a function value as `<closure>`, and bakes a nested `IO`
  value as an ADT, and [`IO` has no constructor table](#opaque-io-row-io-t).
- **Contract, intrinsics.** `DescriptorKind::Io = 8`: renders `#io`, no
  children, no payload. `DescriptorKind::Fn` renders `#closure`. The
  descriptor layout is unchanged.
- **Backend.** A `Type::ADT` for which `Type::is_io` holds bakes `Io`, before
  the `Vec` and ADT arms. `CACHE_SCHEMA_VERSION` +1, because cached objects
  hold baked descriptors.
- **Baseline.** The enum is listed at `trace::` and `trace_format::`: +2.
- **The three questions.** *Bounded context:* yes; rendering stays in
  intrinsics and baking in the backend. *Simple API:* yes; one kind per
  marker, as `Fn` is. *Strongly typed:* yes; the runtime renders no node it
  cannot describe.
- **Beside row B18.** Row B18 keeps the descriptor layout, so the new kind stands in either order.
- **In source, S126 Phase 5 Wave 1:** the kind, both markers and the backend's `Io`
  arm. One `CACHE_SCHEMA_VERSION` step, 38 to 39, serves this row and rows B18, TR-2 and
  TR-3, which landed in one change-set. **Reported at the S126 Phase 5 checkpoint
  (2026-12-03).**

### The form's start (row TR-2)

**Approved by the user, 2026-12-01 ("approve TR-2 handle version, keep S124-Q18"). In
source, S126 Phase 5 Wave 1. Reported at the S126 Phase 5 checkpoint (2026-12-03).**
[Tracing §6](tracing.md#6-nested-trace) states the behaviour and the emitted
sequence.

- **Need.** User ruling S126-Q4: the first form to activate is the active
  trace, and any form entered while it is active returns an unrecorded
  `::untraced::` root carrying its value. The runtime cannot do this from the
  calls it receives today.
  - It infers a form from its swap calls. On the recording thread an inner
    form's first swap and the outer form's next swap are the same call.
  - A form that swaps no slot makes no call before its collect.
  - The collect entry reads the thread's role before it knows which form it
    closes, so an inner form's collect would close the outer form.
- **Delta, intrinsics.** Stated against row B18's signatures.

  ```rust
  // crates/cranelisp-intrinsics/src/trace.rs
  #[repr(transparent)] #[derive(Clone, Copy)]
  pub struct TraceForm(i64);   // opaque: made by begin, read by swap and collect

  pub extern "C" fn cranelisp_trace_begin() -> TraceForm               // added
  pub extern "C" fn cranelisp_trace_swap_got(
      form: TraceForm, got_base: *mut *const u8, n_slots: usize,
      slots: *const u32, wrappers: *const *const u8) -> SavedGot       // + form
  pub extern "C" fn cranelisp_collect_trace_int(form: TraceForm, value: i64) -> Owned
  pub extern "C" fn cranelisp_collect_trace_float(form: TraceForm, value: f64) -> Owned
  pub extern "C" fn cranelisp_collect_trace_bool(form: TraceForm, value: bool) -> Owned
  pub extern "C" fn cranelisp_collect_trace_described(
      form: TraceForm, value: Borrowed<'_>, descriptor: NonNull<DisplayDescriptor>) -> Owned
  ```

  `cranelisp_trace_restore_got`, the wrapper entries and the field readers are
  as row B18 has them. The catalog gains one row.
- **Meaning.**
  - `cranelisp_trace_begin` is emitted once per form, before any swap. If no
    trace is active and the calling thread has no unrecorded form open, it
    takes the role, pushes the `::trace::` root and returns a recording form.
    Otherwise it returns an unrecorded form. Either form holds its start time.
  - **S124-Q18 stands** (user, 2026-12-01). A form entered inside an
    unrecorded form on the same thread is unrecorded, even after the active
    trace has completed. A thread therefore remembers that it has an
    unrecorded form open, from that form's begin to its collect.
  - A swap installs wrappers for a recording form and nothing for an
    unrecorded one, for which it returns the `SavedGot` that restore ignores.
  - A collect closes the form it is given. For a recording form it pops the
    root and releases the role. For an unrecorded form it builds `::untraced::`
    with no children and touches neither the role nor the stack. Both roots
    carry the value's display and the elapsed time since begin.
  - What `TraceForm` holds, and how a thread remembers its open unrecorded
    forms, are interior to intrinsics.
- **Backend.** `compile_trace` emits begin first and passes its result to each
  swap and to the collect. Every form emits the same sequence.
  `CACHE_SCHEMA_VERSION` +1, because a cached object holds the sequence; one
  bump serves this row and row B18 when one backend change-set carries both.
- **What it removes.** The nested-trace panic, which was one of the three
  raisers [row PN-1](#the-panic-entry-removed-row-pn-1) waited on; the
  per-thread boundary flag, swapped-base set and skip mark; and the collect
  entry's unswapped state, with its elapsed time of 0.
- **Baseline.** Intrinsics, counted after row B18: 2 lines added (`TraceForm`,
  `cranelisp_trace_begin`) and 5 changed (the swap entry and the four collect
  entries). Every other baseline +0.
- **The three questions.**
  - *Bounded context:* yes. Which form is active is the runtime's fact, and
    where a form starts is the emitter's. No dependency is added and no datum
    changes owner.
  - *Simple API:* yes. A form is one bracket, begin to collect, and the
    backend never asks whether it records.
  - *Strongly typed:* yes, within the emitted ABI. A swap or a collect cannot
    be emitted without the form's value, and the runtime reads a form's state
    from that value, not from thread state read in an order. That a form is
    collected once stays the emitter's obligation, as it is today.
- **What the user approved beyond the lines.** The row amends five entries
  approved "as drafted" in row B18, and it restates
  [BC §4b](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics): the
  swap and collect convention rows, and the nested-trace guard among invariant
  13's sources. Those statements change with source.
- **Not chosen.**
  - *`cranelisp_trace_begin()` with no result, the form's state kept per
    thread.* One line added and none changed. The runtime would still work
    out which form a swap or a collect belongs to from thread state, which is
    the fault this row repairs, and a collect with no begin would stay
    expressible. The user chose the handle.
  - *One call that swaps every table of a form.* The call would be the form's
    start, but it needs a relocated table of GOT symbols in data: a larger
    emitted change for the same result.
  - *A compile-time nesting check.* It sees lexical nesting only.
- **Build order.** With row B18's trace family, in the same cascade: both
  rewrite the swap and collect entries and the emitted sequence, so building
  them apart writes each twice.
- **Returns to `arch` if** `spec`'s §4.12 revision gives an unrecorded root a
  field this row does not carry.

### The swap owns the site's buffers (row TR-3)

**Approved by the user, 2026-12-01 ("approve tr3"). In source, S126 Phase 5 Wave 1.
Reported at the S126 Phase 5 checkpoint (2026-12-03).** It amends the swap
entry the user approved in rows B18 and TR-2.

- **Need.** A trace site's `originals` and `wrappers` buffers are static, one pair per
  site and group, and a wrapper reaches its original only through them
  ([tracing §3.3](tracing.md#33-backend-codegen)). Under row TR-2 every form fills
  them in emitted code before its swap, whether or not it records. The runtime decides
  whether a form records, so the party that writes the buffers does not know whether the
  write is wanted.
  - *The defect `review` found.* A site entered again while it records stores its own
    wrapper as the original, and the wrapper calls itself without end. Spec §4.12.5
    requires the inner form to evaluate its body normally.
  - *The repair inside row TR-2, which is not built.* A guard on each emitted store
    would leave alone a slot that holds this site's wrapper. It repairs the defect and
    leaves a residual: across threads, an unrecorded form's late store can land in a
    buffer that a later recording at that site is using, so a call is recorded twice or
    two wrappers call each other without end.
- **Delta, intrinsics.** Stated against row TR-2's signature, as in the working tree.

  ```rust
  // crates/cranelisp-intrinsics/src/trace.rs
  pub extern "C" fn cranelisp_trace_swap_got(
      form: TraceForm, got_base: *mut *const u8, n_slots: usize,
      slots: *const u32, wrappers: *const *const u8,
      originals: *mut *const u8) -> SavedGot                           // + originals
  ```

  The catalog row gains one word parameter. No item is added or removed.
- **Meaning.**
  - For a recording form the swap saves the table, writes `originals[i]` from the
    saved entry of `slots[i]` for every `i`, and then installs `wrappers[i]` at each
    slot whose saved entry is not empty, in one copy. The originals are written before
    the table is installed, so no wrapper is reachable before its original is in place.
  - For an unrecorded form the swap reads and writes nothing, as row TR-2 states.
  - `wrappers` holds the site's wrapper addresses for the life of the program and is
    never written. `originals` has one writer, a recording form's swap, and one kind
    of reader, the site's wrappers.
  - The empty-slot rule moves from emitted code into the swap: an empty slot stays
    empty and gets no wrapper
    ([tracing §5](tracing.md#5-discovery--swap-every-symbol-table)).
- **Why the failure cannot be built.** The role is taken at begin and released at
  collect, and every restore precedes the collect. A recording form's swap therefore
  saves a table that holds no wrapper, and what it writes to `originals` is the slot's
  body. An unrecorded form has no code that writes a buffer. Re-entry of a recording
  site, and a form at a second site on any thread, write nothing.
  - *Grade.* Single writer: structural, since no emitted store exists. A wrapper-free
    saved table: rests on the emitted order of restore before collect, which the
    backend's module rows read from one emission site.
  - A same-type REPL redefinition is still picked up: every recording swap refills
    `originals` from the live table.
- **Backend.** `compile_trace` stops loading the slots and stops storing to either
  buffer. It emits `wrappers` as read-only data whose entries are function-address
  relocations, the relocation the GOT's own data symbol already carries, and passes the
  `originals` buffer's address to the swap. The emitted sequence needs no guard on a
  store and carries no cross-thread residual. The interior and its evidence are
  `design`(backend)'s
  ([trace codegen §5.1](../backend/trace-codegen.md#51-the-forms-sequence)); its
  re-entry row still discriminates the defect. No extra `CACHE_SCHEMA_VERSION` bump when it lands in the change-set
  that carries rows B18 and TR-2.
- **Baseline.** Intrinsics +0 beyond row TR-2's count: the swap line is one of its five
  changed lines. Every other baseline +0.
- **The three questions.**
  - *Bounded context:* yes. The swap decides whether a form installs wrappers, and
    with this row it also writes the data the wrappers read. The backend keeps what it
    owns: where the buffers are and what the wrappers are. No dependency is added
    ([Principle 15](principles/15-facade-types-live-with-behavior.md)).
  - *Simple API:* yes. The emitted fill is a consumer-side derivation of a fact the
    callee already holds in the table it saves, and it goes
    ([Principle 07](principles/07-single-source-of-truth.md)). The backend still
    never asks whether a form records. The entry has six parameters, three of them
    parallel arrays; that is its cost.
  - *Strongly typed:* yes, within the emitted ABI. `wrappers` is a `*const` to
    read-only data and `originals` the one `*mut` buffer. A write by a form that does
    not record is not expressible, because no emitted code writes
    ([Principle 18](principles/18-enforce-invariants-structurally.md)).
- **Not chosen.**
  - *The guard alone, with its residual.* The residual needs a thread held between two
    adjacent instructions across two whole forms, with forms at two sites over one
    function on several threads, and it ends in a doubled frame or the stack-exhaustion
    line. The guard costs a branch per slot in every form and a rule that takes four
    sub-rules to justify, and its claim stays asserted.
  - *Per-invocation originals.* A wrapper is entered through the GOT with the traced
    function's arguments only and reaches no frame of the form.
  - *Emitted code that asks whether the form records.* A query entry and a second
    reading of a fact intrinsics owns, which row TR-2 excluded.
  - *A lock around the buffer writes.* A mechanism that keeps the second writer.
- **Build order.** In the open B18 and TR-2 cascade, before the Phase 5 checkpoint:
  `design`(intrinsics) and `design`(backend) restate their sections, then
  `dev`(intrinsics), then `dev`(backend). The guard is not built.
- **The three load paths (`arch`, 2026-12-01).** `design`(backend) returned the row:
  relocated read-only `wrappers` data holds in the JIT and under `--link` and does not
  hold on a cache hit
  ([trace codegen §5.1.1](../backend/trace-codegen.md#511-the-cache-hit-loader-relocates-data)).
  - *Verified in source.* `crates/cranelisp-backend/src/cache/linker.rs::Linker::load_object`
    copies each data section and applies relocations from the text section only. A
    restored `wrappers` buffer would read zero.
  - *Disposition: the loader applies data relocations.* On a cache hit the loader
    applies the absolute relocations of the data sections it loads, after the object's
    text symbols are registered, and refuses a data relocation of a kind it does not
    implement. The `.o`'s own GOT atom stays unused and zeroed, as
    `Linker::load_data_sections` leaves it today. The row stands as
    approved: its delta, its meaning and its baseline do not change.
  - *Gate.* No public item, signature or consumer edge changes, and no persisted shape
    changes, so no row and no further `CACHE_SCHEMA_VERSION` bump. The loader now does
    for data what `cache::load_cached_object`'s rustdoc already promises. The interior
    is `design`(backend)'s.
  - *Why not a writable `wrappers` filled by every form.* It leaves the loader silently
    dropping data relocations, so the next relocated datum fails the same way on a
    cache hit only. It also puts an emitted store per slot back in every form and
    makes the cache-hit path differ from the other two in which code initialises the
    buffer ([Principle 11](principles/11-single-pipeline-mode-parameters.md),
    [Principle 18](principles/18-enforce-invariants-structurally.md)). The loader
    change reuses the two absolute-relocation arms the text loop already has.
  - *What "read-only" means per path.* Nothing writes `wrappers` after load in any
    path. The JIT and the system linker also page-protect it. The cache-hit loader
    maps every data section writable, string constants included, and this row does
    not change that.
  - *Evidence.* The loader change lands with a cache-hit cell that runs a traced call
    from a restored form; without one the change has no executing consumer. Allocation
    is `qa`'s.
  - The intrinsics side is the same under either option: the swap reads `wrappers[i]`
    and never writes it.

### One trap guard (row TG-1)

**Withdrawn 2026-11-28. Reported at the S126 Phase 5 checkpoint (2026-12-03), +0.**

- **The rule the row served stands without it.** The dispositions of `SIGFPE`,
  `SIGILL`, `SIGBUS` and `SIGSEGV` are process state with one owner,
  intrinsics ([BC §4b invariant 14](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)).
  The binary installs no trap handler and calls a macro clause directly
  ([binary design §8](../int/s125-binary-clean.md#8-the-macro-clause-runs-under-no-binary-trap-guard-f2)),
  so it needs no intrinsics item.
- **Why a second writer is excluded, even a careful one.** A guard that saves
  and restores with `signal` around its own call re-installs intrinsics'
  handler without `SA_SIGINFO` and `SA_ONSTACK`, and while its call is in
  flight a platform trap on another thread reaches its handler and jumps
  through a buffer that thread never armed.
- **Withdrawn, not built.** The published guard has no consumer, and an item
  with no consumer fails the
  bounded-context question
  ([Principle 02](principles/02-narrow-interfaces.md)).
- **Nothing reopens it.** Spec S125-Q12 (user, 2026-11-28) rules that a trap in a
  macro clause may end the process on its signal, with no report. Stack exhaustion is
  reported by intrinsics' own handler ([row SD-1](#the-exhaustion-diagnostic-row-sd-1)),
  which needs no guard around the clause call.
- **Declined in any case.** A second handler in the binary, including one
  that follows the install-once rule; and recovery from a clause trap as an
  expansion error at the call site, which abandons frames without their
  destructors and contradicts spec §9.12.

### The typed intrinsics batch (row B18)

**Approved by the user, 2026-11-29 ("approve b18 as drafted"). In source, S126 Phase 5
Wave 1, with rows TR-2 and TR-3 applied to its trace family. Reported at the S126 Phase 5
checkpoint (2026-12-03).** On
2026-11-22 the user directed that the trace value entries be typed, "an enum or
multiple functions; compiler would emit the right call". On 2026-11-29 the user
widened the decision to ACT-1111 parts 1 to 3 and to the Vec entries whose
element meaning a nullable function-pointer word decides at run time, and asked
for the repair of the `'static` borrows minted from raw words. This entry is the
exact delta. Every signature below was drafted against the function's source.

- **The rule the batch applies.** A fact the backend knows when it emits a call
  is carried by the entry it chooses or by the parameter's type, never by a
  second word the runtime inspects. After the batch no public entry takes a
  value together with a run-time description of its own representation.

#### 1. The catalog states register classes (ACT-1111 part 3)

```rust
// crates/cranelisp-intrinsics/src/catalog.rs
pub enum AbiClass { Word, Float, Bool }

pub struct IntrinsicEntry {
    pub name: &'static str,
    pub ptr: *const u8,
    pub params: &'static [AbiClass],     // replaces param_count
    pub result: Option<AbiClass>,        // replaces has_return
}
```

- `Word` is a 64-bit integer register, `Float` a 64-bit float register and
  `Bool` a truth value in an integer register. A row still derives its pair
  from its function's pointer type, so a row cannot disagree with its function.
- The count and the return flag are not kept beside the classes: the slice's
  length and the option answer them
  ([Principle 07](principles/07-single-source-of-truth.md)).
- `AbiClass` is a closed sum. The backend's exhaustive match on it is the
  safety contract, so it is not `#[non_exhaustive]`.
- **Backend.** `crates/cranelisp-backend/src/jit.rs::declare_intrinsics_generic`
  builds each signature from the classes. The trace lowering stops declaring
  the trace entries a second time from literal arities
  (`crates/cranelisp-backend/src/compiler/trace_codegen.rs`) and takes each
  from the one declaration. Emitted values stay 64-bit words: a `Float`
  argument is a bit-cast at the call, and a `Bool` argument is a comparison
  against zero, never a truncation, so an entry cannot receive a truth value
  that is neither 0 nor 1.

#### 2. The trace family (parts 1 and 2)

```rust
// crates/cranelisp-intrinsics/src/trace.rs

// the form's bracket
#[repr(transparent)] pub struct SavedGot(i64);   // opaque: made by swap, taken by restore
pub extern "C" fn cranelisp_trace_swap_got(
    got_base: *mut *const u8, n_slots: usize,
    slots: *const u32, wrappers: *const *const u8) -> SavedGot
pub extern "C" fn cranelisp_trace_restore_got(got_base: *mut *const u8, saved: SavedGot)

// a wrapper: enter, one call per parameter, the original, one exit call
pub extern "C" fn cranelisp_trace_enter(name: *const u8, name_len: usize)
pub extern "C" fn cranelisp_trace_param_int(value: i64)
pub extern "C" fn cranelisp_trace_param_float(value: f64)
pub extern "C" fn cranelisp_trace_param_bool(value: bool)
pub extern "C" fn cranelisp_trace_param_described(
    value: Borrowed<'_>, descriptor: NonNull<DisplayDescriptor>)
pub extern "C" fn cranelisp_trace_exit_int(value: i64)
pub extern "C" fn cranelisp_trace_exit_float(value: f64)
pub extern "C" fn cranelisp_trace_exit_bool(value: bool)
pub extern "C" fn cranelisp_trace_exit_described(
    value: Borrowed<'_>, descriptor: NonNull<DisplayDescriptor>)

// the form's closing call: returns the form's Trace node
pub extern "C" fn cranelisp_collect_trace_int(value: i64) -> Owned
pub extern "C" fn cranelisp_collect_trace_float(value: f64) -> Owned
pub extern "C" fn cranelisp_collect_trace_bool(value: bool) -> Owned
pub extern "C" fn cranelisp_collect_trace_described(
    value: Borrowed<'_>, descriptor: NonNull<DisplayDescriptor>) -> Owned

// the Trace field readers: each takes the Trace
pub extern "C" fn cranelisp_trace_name(trace: Owned) -> Owned
pub extern "C" fn cranelisp_trace_params(trace: Owned) -> Owned
pub extern "C" fn cranelisp_trace_result(trace: Owned) -> Owned
pub extern "C" fn cranelisp_trace_children(trace: Owned) -> Owned
pub extern "C" fn cranelisp_trace_nanos(trace: Owned) -> i64
```

Removed: `cranelisp_trace_format` (listed at `trace::` and `trace_format::`),
`cranelisp_collect_trace` and `cranelisp_trace_exit(i64, i64) -> i64`.

- **This differs from the row as first drafted, and is better typed at the
  same cost.** The first draft kept a formatting entry that returned "a String
  or 0", which the wrapper stored in a stack array and handed to enter and
  exit. That word could not be typed, and its ownership crossed emitted code
  three times. Here the wrapper hands each value to the runtime once, and the
  runtime formats it only when the thread records. No formatted String exists
  in emitted code, the parameter array and its stack slot go, and exit no
  longer passes the result through as a word of unknown type.
- **Tracing §7 rule 2 holds by construction.** A wrapper that does not record
  allocates nothing, because it never holds a string.
- `_described` serves every value whose display reads the heap or a
  constructor table: `String`, `Vec`, every ADT including one whose value may
  be a bare nullary tag, and a function value. The descriptor is a blob root
  with data after the struct, so it is a non-null raw pointer and not a
  reference.
- **Every static type selects an entry** (confirmed from `design`(backend)'s return,
  2026-12-01). A type that is not concrete selects `_described` with a `TypeVar`
  descriptor, whose walk formats the word and reads nothing through it
  (`crates/cranelisp-intrinsics/src/trace_format.rs`). No wrapper root is expected to
  meet that arm: discovery selects only entries holding a callable slot, and only a
  concrete signature holds one
  ([register row R11](safety-invariants.md#4-the-foundational-invariant-register),
  I-CONC). The arm keeps the selection total; it carries no claim of its own.
- The collect entries behave as tracing §3.6 states in every state of the
  form. The descriptor layout does not change.
- The field readers are also bodies of host-promised entries
  ([BC §4b](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics));
  their emitted calls do not change.

#### 3. The Vec entries

```rust
// crates/cranelisp-intrinsics/src/vec_runtime.rs
pub type ElemFn = extern "C" fn(i64) -> i64;    // backend-generated element glue

pub extern "C" fn vec_new(cap: usize) -> Owned                                // runtime/vec_new
pub extern "C" fn vec_set_copy_scalar(vec: Borrowed<'_>, idx: usize, elem: i64) -> Owned
pub extern "C" fn vec_set_copy_counted(
    vec: Borrowed<'_>, idx: usize, elem: Owned, retain: ElemFn) -> Owned
pub extern "C" fn vec_push_copy_scalar(vec: Borrowed<'_>, elem: i64) -> Owned
pub extern "C" fn vec_push_copy_counted(vec: Borrowed<'_>, elem: Owned, retain: ElemFn) -> Owned
pub extern "C" fn vec_push_grow(vec: Owned, elem: i64) -> Owned               // vec-push-grow
pub extern "C" fn vec_drop_scalar(vec: i64)                                   // runtime/vec_drop_scalar
pub extern "C" fn vec_drop_counted(vec: i64, release: ElemFn)                 // runtime/vec_drop_counted
```

Removed: `vec_set_copy(i64, i64, i64, i64)`, `vec_push_copy(i64, i64, i64)` and
`vec_drop(i64, i64)`. The four new copy entries take the export names
`vec-set-copy-scalar`, `vec-set-copy-counted`, `vec-push-copy-scalar` and
`vec-push-copy-counted`.

- **Two entries, not `Option<ElemFn>`.** A nullable function pointer is one
  word and would change no emitted code, but the runtime would still decide
  per call what the backend knew at emission. The backend already chooses
  whether to pass 0 from the element's category; it now chooses the entry.
- A scalar element is a word the Vec stores and never reads, so it stays
  `i64`. A counted element is the reference the emitting site supplies.
- `vec_drop_*` keep the allocation as a word. It is a teardown tail: the count
  has reached zero, so the word is neither an owned nor a borrowed reference
  (item 6).
- These are the entries robust `vec-set` and `vec-get` lower to
  ([row RP-1](#robust-primitive-schemes-row-rp-1)); the split lands before or
  with that lowering.

#### 4. Entries the same vocabulary types (most of part 4)

```rust
pub extern "C" fn heap_alloc_string(bytes: *const u8, len: usize) -> Owned   // runtime/alloc_string
pub extern "C" fn cranelisp_run_io(tree: Owned) -> i64                       // runtime/run_io
pub extern "C" fn ivar_create(thunk: Owned) -> Owned
pub extern "C" fn ivar_spark(cell: Borrowed<'_>) -> i64
pub extern "C" fn ivar_force(cell: Borrowed<'_>) -> i64
pub extern "C" fn spark_budget_try_reserve(n: usize) -> bool
```

- **`arch` decides these join.** With parts 1 to 3 built they cost signature
  lines and no new vocabulary, and leaving them would keep two conventions in
  one catalog. Only `spark_budget_try_reserve` changes emitted code: its
  result is a truth value and is stated as one.
- The results of `cranelisp_run_io` and `ivar_force` stay words: each is a
  value whose type the runtime never learns.

#### 5. No `'static` borrow of a runtime value

```rust
// crates/cranelisp-intrinsics/src/handle.rs
impl<'a> Borrowed<'a> {
    pub unsafe fn from_abi(raw: &'a i64) -> Borrowed<'a>      // was (i64) -> Borrowed<'static>
    pub unsafe fn field(self, offset: usize) -> Borrowed<'a>  // new
}
// crates/cranelisp-intrinsics/src/heap_string.rs
pub unsafe fn read_string_as_str<'a>(s: Borrowed<'a>) -> &'a str   // was (i64) -> &'static str
// crates/cranelisp-intrinsics/src/vec_runtime.rs
pub unsafe fn vec_strings_from_owned(elements: Vec<Owned>) -> Owned      // was (Vec<i64>) -> i64
pub unsafe fn with_vec_strings<R>(
    vec: Borrowed<'_>, read: impl for<'e> FnOnce(&'e [Borrowed<'e>]) -> R) -> R
```

Removed: `heap_string::string_read`.

- **What was wrong.** `read_string_as_str` returned a `&'static str` into an
  allocation that a later release frees, and `Borrowed::from_abi` returned a
  `Borrowed<'static>`. Every production caller then narrowed the result by
  hand. `with_vec_strings` minted no `'static` borrow itself; it took a raw
  word and yielded raw words, which its one consumer turned into strings
  through `read_string_as_str`.
- **`from_abi` takes its lifetime from the word's holder.** The borrow cannot
  outlive the variable the raw word sits in.
- **`field` replaces three copies of one helper**: a `borrowed_field` in each
  of the primitives and binary marshal modules and a `borrowed_io_field` in
  the intrinsics IO module. Each read a child word and narrowed a `'static`
  borrow to its parent. None is in the working tree (2026-12-01);
  `crates/cranelisp-intrinsics/src/handle.rs::field` is the one reader.
- **A string's bytes live as long as the borrow that reached them.**
  `string_read` wrote the same bytes through two out-pointers with no
  lifetime at all; its one caller, `src/marshal.rs`, takes
  `read_string_as_str`.
- **Primitives deletes its wrapper** over `vec_strings_from_owned`
  (`crates/cranelisp-primitives/src/string.rs`), which existed to convert
  handles to words and back.
- All five stay `unsafe`: a `Borrowed` does not say which layout it points to.

#### 6. Left out, with ACT-0959

- **The allocation and teardown entries:** `runtime/alloc`,
  `heap_alloc_payload`, `cranelisp_alloc_with_tag`, `runtime/dealloc`,
  `cranelisp_ivar_dealloc`, the allocation word of `vec_drop_*`, and the
  Rust-path `alloc_with_rc`, `alloc_string`, `dealloc` and `rc_inc`.
- **Why they stay carried.** An allocation that is not yet initialised and one
  whose count has reached zero are neither `Owned` nor `Borrowed`. Typing them
  needs new vocabulary, which is ACT-0959's question, and typing them as bare
  pointers now would restate them twice. The platform's host callbacks and
  defect 1018's free path are in the same set, and platform is not in focus.
- ACT-0959 loses two of its items to this batch: borrowed child projection
  (`field`) and the Vec-of-String constructor.
- `io::run_io_trampoline` and the `drop` funnels are Rust-path functions, not
  entries, and are unchanged.

#### Consumers, schema and baseline

- **Producer:** intrinsics. **Consumers:** backend (the declaration loop,
  trace lowering, Vec lowering and drop glue, the spark site); primitives
  (`string.rs`, `marshal.rs`, `int.rs`, `bool.rs`); the binary
  (`src/marshal.rs`, `src/display.rs`, `src/session_v4/test_runner.rs`,
  `src/session_v4/test_runner/run.rs`); the unit tiers of all four. The
  binary's linker registration reads names and pointers only.
  `cranelisp-exe-bundle` re-exports modules and does not change.
- **Schema, ABI and cache.** Every parameter and result still crosses in one
  register. Emitted symbols and three register classes change, so
  `CACHE_SCHEMA_VERSION` +1. No serialised shape, descriptor layout or
  platform ABI changes.
- **Expected baseline.** Intrinsics: 12 lines removed, 29 added, 20 changed in
  place. Every other baseline +0.
  - *Removed (12):* `param_count` and `has_return` at two paths (4);
    `string_read`; `cranelisp_collect_trace`; `cranelisp_trace_format` at two
    paths (2); `cranelisp_trace_exit`; `vec_drop`, `vec_push_copy`,
    `vec_set_copy`.
  - *Added (29):* `params` and `result` at two paths (4); `AbiClass` and its
    three variants (4); `Borrowed::field`; `SavedGot`; twelve trace entries;
    six Vec entries; `ElemFn`.
  - *Changed (20):* `Borrowed::from_abi`; `heap_alloc_string`;
    `read_string_as_str`; `cranelisp_run_io`; four fork-join entries; five
    field readers; `cranelisp_trace_enter`; the two GOT entries; `vec_new`;
    `vec_push_grow`; `vec_strings_from_owned`; `with_vec_strings`.

#### The three questions

- *Bounded context:* yes for each crate. The runtime keeps rendering, the
  trace frame and the Vec layout; choosing an entry from a static type is code
  generation. No dependency is added and no datum changes owner. Two
  consumer-side helpers and one wrapper are deleted.
- *Simple API:* yes, with the cost stated. Each static type has one entry and
  each fact one carrier. The catalog grows by twelve rows: nine in the trace
  family and three in Vec.
- *Strongly typed:* yes. A scalar entry cannot be handed a reference to read;
  a described entry cannot be handed a missing descriptor; a counted Vec entry
  cannot be handed a missing glue function; a borrow of a runtime value cannot
  outlive what anchors it.

#### What the user approved beyond the lines

- **Separate entries, not one entry with an enum parameter.** The user asked
  and kept separate entries: an enum with a payload does not cross the
  emitted C ABI as a word, and its tag would be read at run time.
- **Three bounded-contexts statements change, approved with the row.** They
  are applied to bounded contexts in the change-set that changes source,
  because that document states current state. In
  [BC §4b](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics):
  - "Emitted-call and platform entry signatures remain raw ABI words" becomes:
    an emitted-call entry states each parameter's meaning in its Rust
    signature, each still crosses in one register, and platform entry
    signatures are unchanged.
  - Invariant 11's record becomes name, register classes and pointer.
  - The conventions table loses its `cranelisp_trace_format` row and restates
    the enter, exit and collect rows; the Vec rows are stated per entry.

#### Returns to `arch` if

- `Owned`, which has a destructor in debug builds only, cannot be a parameter
  or result of an `extern "C"` entry without a lint or an ABI difference
  between profiles;
- the poll-leaf row needs a class this sum lacks. It keeps its three-word
  declaration, which describes no call; an address-only row kind is a larger
  change.

#### Build order

One cascade, closing on the full run: `design`(intrinsics) and
`design`(backend); then `dev`(intrinsics); `dev`(backend) with the bump;
`dev`(primitives); `dev`(`src/`). After the intrinsics step no consumer
builds until its own step, and none of the intermediate steps is a handoff.

### The String read edge

**Approved by `arch`, 2026-12-01. In source, S126 Phase 5 Wave 1. Reported at the S126
Phase 5 checkpoint (2026-12-03).** Returned by `design`(primitives).
Row B18 does not cover it: the user approved that row's listed deletions, and a removed
consumer edge is its own change under the gate.

- **Delta.** In `crates/cranelisp-primitives/src/string.rs`, the local readers
  `read_string_parts`, `read_str` and `read_scoped_vec_string` and the raw length load in
  `str_len` go. Each read takes
  `heap_string::read_string_as_str<'a>(Borrowed<'a>) -> &'a str` as
  [row B18 item 5](#the-typed-intrinsics-batch-row-b18) states it; bytes and length come
  from the `&str`. Primitives' production source no longer names `HeapString`.
- **No item changes in this row.** Every baseline +0. No schema or ABI effect. The edge
  leaves `HeapString` and its offsets with no reader outside intrinsics;
  [row SL-1](#the-string-layout-made-private-row-sl-1) narrows them.
- **The three questions.**
  - *Bounded context:* yes. The String layout is intrinsics' datum, and primitives stops
    holding a second reader of it. Primitives still takes layout constants for the
    [ADT layout edge](#approved-changes-not-yet-in-source-s124), so its
    [BC §4a](bounded-contexts.md#4a-primitives-cratescranelisp-primitives) statement does not change.
  - *Simple API:* yes. A Rust-path reader has one way to a String's text
    ([Principle 07](principles/07-single-source-of-truth.md)); three consumer-side copies
    go.
  - *Strongly typed:* yes. `read_scoped_vec_string` took a raw word and returned a borrow
    of a lifetime its caller chose; the element borrows `with_vec_strings` yields now
    bound it.
- **Build order.** `dev`(primitives)'s step of row B18's cascade, after the intrinsics
  step anchors the reader. Not separable before it: today's `read_string_as_str` returns
  a `'static` borrow.

### The String layout made private (row SL-1)

**Approved by `arch`, 2026-12-01. In source, S126 Phase 5 Wave 1. Reported at the S126
Phase 5 checkpoint (2026-12-03).** Returned by `dev`(intrinsics).
The String read edge first recorded that the offsets stay public because the backend
emits loads at them. Source does not support that.

- **What was opened (2026-12-01, working tree).**
  - No backend source names `HeapString`, `LEN_OFFSET` or `DATA_OFFSET` of
    `heap_string`, and none loads a String field at a literal offset. The backend
    builds a String through `runtime/alloc_string` and reads one through
    `read_string_as_str`; the struct's own rustdoc says the layout is opaque to the
    backend.
  - `crates/cranelisp-primitives/src/string.rs` is the one source outside intrinsics
    that names `HeapString`, and the String read edge removes that use.
  - The binary, the platform crate, `platforms/`, `stdlib/`, `exemplar/` and `tests/`
    name none of the items. The exe-bundle re-exports the `heap_string` module to keep
    its symbols linked and reads no item of it.
- **Delta.** In `crates/cranelisp-intrinsics/src/heap_string.rs`, `HeapString`, its
  fields `header` and `len`, and its associated items `LEN_OFFSET`, `DATA_OFFSET` and
  `payload_size` become `pub(crate)`. Values, types and the layout do not change. The
  module and its functions stay public as row B18 states them.
- **Baseline.** Intrinsics −7, counted after row B18: the struct line, two field lines,
  the `impl` line, two constant lines and the `payload_size` line. Every other baseline
  +0; the exe-bundle's one `intrinsics_string` line is the module re-export and stays.
- **Schema and ABI.** None. No emitted code and no cached artifact depends on the
  items' visibility.
- **The three questions.**
  - *Bounded context:* yes. [BC §4b invariant 2](bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)
    already says a layout with no outside reader stays private to its module; the row
    makes source agree, and no bounded-contexts text changes. A removed item has no
    consumer ([Principle 02](principles/02-narrow-interfaces.md)).
  - *Simple API:* yes. `read_string_as_str` is the one way to a String's text from
    another crate ([Principle 07](principles/07-single-source-of-truth.md)); a second,
    offset-based way can no longer be written.
  - *Strongly typed:* yes. A reader outside intrinsics cannot form a String field
    address, so the borrow `read_string_as_str` bounds is the only access
    ([Principle 18](principles/18-enforce-invariants-structurally.md)). No register
    grade drops.
- **Texts that follow the row, each its owner's.** The rustdoc of the two constants,
  which names primitives as their reader, and the consumer list in
  `crates/cranelisp-intrinsics/src/lib.rs`; the layout line in
  `crates/cranelisp-intrinsics/AGENTS.md`; the module rustdoc of
  `crates/cranelisp-primitives/src/string.rs`; the String row's readers in
  [heap layout owners](../intrinsics/heap-layout.md).
- **Returns to `arch` if** a source outside intrinsics still names one of the items
  when the row is built. The build then fails at that site.
- **Build order.** `dev`(intrinsics), after `dev`(primitives)'s step of row B18's
  cascade removes the last outside reader. Before that step the narrowing does not
  build.

### The trace node's module list (row TM-1)

**Approved by `arch`, 2026-12-02. In source, S126 Phase 5 Wave 5. Reported at the S126
Phase 5 checkpoint (2026-12-03).** Proposed 2026-12-01 on
`design`(backend)'s and `dev`(backend)'s returns, which both found the field unread.

- **What was opened (2026-12-02, working tree).**
  - `crates/cranelisp-frontend/src/ast_builder.rs::build_trace` is the one production
    writer of `Expr::Trace` and writes `modules: vec![]`.
  - `crates/cranelisp-types/src/mono_expr.rs` copies the field into `MonoExpr::Trace` at
    two sites, and `src/bind_chain_analysis.rs` copies it when it rebuilds the node.
  - No production code reads it. Every other match in the crates and the binary skips it
    with `..`. The one read is `crates/cranelisp-frontend/src/ast_builder/tests.rs`,
    asserting that it is empty. No source under `tests/` names the node.
  - The modules a form covers reach the backend as `trace_modules` on the compile
    target ([tracing §5.1](tracing.md#51-which-modules-a-form-covers)), not on the
    node. The form `(trace expr)` has no module operand (`spec/04-expressions.md`
    §4.12.1).
- **Delta.** `modules: Vec<Symbol>` leaves `Expr::Trace` and `MonoExpr::Trace` in
  `crates/cranelisp-types/src/ast.rs` and `crates/cranelisp-types/src/mono_expr.rs`. No
  other item changes.
- **Consumers.** Frontend's builder and its unit test; the two conversion sites in types;
  the binary's rebuild; seven node constructions in
  `crates/cranelisp-backend/src/compiler/trace_codegen/tests.rs`.
- **Schema.** `MonoExpr` is persisted in the cache sidecar through its serde derive, so
  `CACHE_SCHEMA_VERSION` (`crates/cranelisp-backend/src/cache/mod.rs`) steps by one in
  the same change-set ([Principle 14](principles/14-ffi-layout-discipline.md)): 41 to
  42 if no other step lands first. No ABI effect.
- **Baseline.** Types −2: the two `Trace::modules` field lines. Every other baseline +0.
- **The three questions.**
  - *Bounded context:* yes. A removed item has no consumer
    ([Principle 02](principles/02-narrow-interfaces.md)), and the covered set keeps its
    one owner, the binary's supply.
  - *Simple API:* yes. The field reads as a second carrier of the covered set, beside
    `trace_modules`, and holds nothing
    ([Principle 07](principles/07-single-source-of-truth.md)).
  - *Strongly typed:* yes. A node can no longer state a module list that disagrees with
    the set the form covers.
- **Build order.** One change-set, built serially after any other source work in the
  tree has stopped; the removal breaks every constructor until the later steps land, so
  nothing is built between steps.
  1. `arch`(types): remove both fields and the two conversion copies.
  2. `dev`(frontend): the builder's write and the unit test's read.
  3. `dev`(backend): the seven fixture constructions and the schema step.
  4. `dev`(`src/`): the rebuild in `src/bind_chain_analysis.rs`.
  5. The last `dev` builds the workspace with all targets and runs the suite. No new
     test is owed: the removal is structural, and the builder test keeps its body
     assertion.
- **Returns to `arch` if** `spec` gives the trace form a module operand.

### Each definition's written origin (row WO-1)

**Approved by `arch`, 2026-12-02. In source, S126 Phase 5 Wave 5. Reported at the S126
Phase 5 checkpoint (2026-12-03).** Not escalated: each of the three answers is yes, and
no bounded-contexts statement changes.

- **Need.** REPL spec §5.5 locates a compiler-stage refusal at its subject's written form,
  and spec §9.3.5 places an expansion at its macro call. The guard
  `tests/spec_09_macros.rs::s125_1036_cached_written_location` restores a macro-produced
  function from the cache into a `--run` and finds the `discover-tests` refusal at the
  expansion's synthetic offset. Its cold twin, `s125_1036_cold_written_location`, passes.
  This is the residual [test runner §7.3](../int/test-runner.md) named, with its remedy:
  the stored module carries each definition's origin.
- **What was opened (2026-12-02, working tree).**
  - `src/exe.rs::refuse_dev_session_externs` reads the session's
    `definition_origins: DashMap<FQSymbol, Span>`, and falls back to the declaration's own
    span. For a macro-produced function that span is the expansion's.
  - The map's writers are in `src/process_form.rs`: `BuiltProgram::extend` stages the
    authored form's span for each built definition, and `record_macro_origin` writes a
    published macro's. `ProcessedCluster::install_published_records` (`src/cluster.rs`)
    installs the staged spans after the generation publishes. Its other reader is the
    `main` gate, `validate_entry_main` in `src/session_v4/lifecycle.rs`.
  - A cache restore installs the decoded table (`install_cached_table`,
    `src/process_form/cache_restore.rs`) and writes no origin. `write_meta` and `load_meta`
    (`crates/cranelisp-backend/src/cache/serialize.rs`) persist the table and nothing
    else.
  - Every origin key is in its writer's module: a declaration's name, or a written
    implementation's `trait_impl_key` (`src/session_v4/types.rs::impl_identity`).
- **Delta, types** (`crates/cranelisp-types/src/module.rs`).
  - A private field on `SymbolTable`, a map from `Symbol` to `Span`, serialised with no
    `#[serde(default)]`. A pre-change sidecar fails to decode, as one without
    `lookup_dependencies` does.
  - Two methods:

    ```rust
    pub fn written_origin(&self, name: &Symbol) -> Option<Span>
    pub fn record_written_origin(&mut self, name: Symbol, origin: Span)
    ```

  - Rustdoc promise: the origin is the byte range, in this module's file, of the written
    top-level form that defined `name`; for a definition a macro produced it is the macro
    call. `name` is a declaration's name or a written implementation's `trait_impl_key`.
    `None` means no form read from the file defined it, such as a minted instance or a
    definition entered at the REPL. A later record for `name` replaces the earlier one.
    No removal exists; a reader keys from a live definition, so a retired name's origin
    is never read, and a whole-file rebuild starts a new table.
  - Maintenance follows [qualified lookup dependencies](#qualified-lookup-dependencies):
    producers record into the cluster's staging table, staged publication carries the
    records into the live table with the declarations, a gap or failure discards them,
    and `into_concrete` carries the field.
- **Delta, backend.** `CACHE_SCHEMA_VERSION` steps by one in the types change-set
  ([Principle 14](principles/14-ffi-layout-discipline.md)). If row TM-1 lands in the same
  change-set, one step serves both. `write_meta`, `load_meta` and `CachedModule` do not
  change.
- **Delta, binary** (no baseline; `design`(int) designs the interior).
  - Producers record into the table: the cluster's origins into its staging table before
    publication, or into the live table where the check committed directly, and a
    published macro's origin under its table's guard.
  - Only a form read from the module's file records an origin. An entered form's span is
    not a position in the file, and no gate runs in the REPL.
  - `refuse_dev_session_externs` and `validate_entry_main` read
    `table.written_origin(..)`. `SharedState.definition_origins` and the post-publication
    install are deleted in the same change-set.
  - **Restore step: none.** The restored table carries its origins, and its spans stay
    valid because the restore matched the file's hash.
- **Baseline.** Types +2: the two methods; the field is private. Every other baseline +0.
- **The three questions.**
  - *Bounded context:* yes, for types, backend and the binary. The table already holds
    the module's written-form records: the import, export, platform and `mod` forms with
    their spans, the preamble and the written implementations. A definition's written
    origin is the same kind of fact. The writer stays the binary, which owns the table
    ([bounded contexts §7](bounded-contexts.md#7-cross-crate-types--cratescranelisp-types)).
    No dependency is added, and the binary reads the methods now.
  - *Simple API:* yes. One writer and one reader replace the session's parallel map, so
    the record has one carrier, which the cache persists with the declarations it locates
    ([Principle 07](principles/07-single-source-of-truth.md)). The gates use the span as
    given.
  - *Strongly typed:* yes. The value has one meaning from every producer: a byte range in
    the module's file. Entered forms, the one producer that would have given it a second
    meaning, record nothing. A `Span` can still hold a synthetic value. A written-span
    type that excludes one would need a types-owned predicate and a frontend constructor,
    because the frontend's synthetic-span convention is private to it. That is a larger
    change, and this row does not widen to it.
- **Not chosen.**
  - *`write_meta` and `load_meta` carry the origins beside the table.* This would bring
    back the envelope removed at S111 and keep two carriers in memory, the session map
    and the decoded sidecar, with a copy step at each end.
  - *A field on `Binding`.* A written implementation's key has no binding. Typecheck
    builds bindings and does not know the authored form behind an expansion, so a second
    writer would have to patch each binding afterwards.
  - *Stamping the expansion's declaration with the call's span.* Declaration spans key
    bodies and lambdas, and several definitions from one call would share one span.
- **Build order.** Serial, after TM-1 or in its change-set.
  1. `arch`(types) and `dev`(backend): the field, the methods, both publication funnels,
     `into_concrete`, the constructors and the schema step, with a types unit test that
     staged publication carries an origin, and a backend round-trip unit test.
  2. `design`(int): §7.3's *A cache-restored definition* and *Residual* in
     [test runner](../int/test-runner.md), and the origin's carrier in
     [io-integration §1](../int/io-integration.md#1-running-a-program).
  3. `dev`(`src/`): the producers, the two readers and the map's retirement. The guard
     turns green; the cold twin and the `main` location cells stay green.
- **Returns to `arch` if** an origin's key lies outside its writer's module, or a gate in
  the REPL needs an entered form's origin.

### The root's result (row B17)

In source at `ecae99c9` (intrinsics) and `3c5e41ca` (backend); reported at the Phase 6b
checkpoint. [Tracing §3.6](tracing.md#36-the-roots-result) holds the contract, the
entry's signature, the persistence and ABI effect, the three questions and the
alternatives. `qa` accepted ACT-1094 at `9316028b`.

### An instance's template owner (row B16)

- **Need.** Spec §4.12.4 names an instance's trace frame by its template's qualified name
  alone. The backend spells frame names
  ([trace codegen §1.4](../backend/trace-codegen.md#14-a-frames-name)), and no published
  projection returns the template's name: `template_module()` returns its module only.
- **Contract, types (in source, `c9f573e0`).** One method on `CallableArm<C>`, beside
  `template_module()`:

  ```rust
  pub fn template_owner(&self) -> Option<&FQSymbol>
  ```

  - `Some` exactly for a minted instance (`Life::Concrete` with a recorded
    `InstanceLink`), and `None` for every other arm.
  - The value is the declaration that owns the link's template: the template's own
    qualified name for a directly named template, and the overloaded or macro declaration
    for an arm or clause of one. It reads the recorded link and derives nothing.
  - `template_module()` is `template_owner().map(|owner| &owner.module)`.
  - Inside types the method reads the private `callable_target_owner`, so the crate
    keeps one destructure of a target's owner.
- **Consumer (in source, `2ffc84d3`).** Backend trace discovery names an instance's
  frame by the returned `FQSymbol`'s `Display`, and an authored entry by its covered
  module and table key. It parses no instance key
  ([Principle 24](principles/24-resolve-once.md)).
- **Schema and ABI.** None. No serialised shape or meaning changes, so no
  `CACHE_SCHEMA_VERSION` bump applies.
- **The three questions.**
  - *Bounded context:* yes. Types owns the instance link and its projections
    ([Principle 15](principles/15-facade-types-live-with-behavior.md)); no dependency is
    added; the backend needs the fact now
    ([Principle 02](principles/02-narrow-interfaces.md)).
  - *Simple API:* yes. The link has one projection, from which the module reading
    derives ([Principle 07](principles/07-single-source-of-truth.md)). The backend uses
    the value as given.
  - *Strongly typed:* yes. The value is an `FQSymbol`, and absence means exactly "not an
    instance", as it does for `template_module()`.
- **Approved under a different name from the request.** `design`(backend) asked for
  `template()`. `InstanceLink::template` is a `CallableTarget`, which for an overload arm
  identifies the arm; the method returns the owning declaration. One public name would
  carry two meanings, so the method is named for what it returns. The cost is the same.
- **Not chosen.** The backend destructuring `minted_from` and `CallableTarget` itself. No
  item changes, but backend production gains a consumer edge to `InstanceLink` and a
  second copy of the projection types already owns.

### The unattributed codegen failure (row B15)

- **The state it removed.** A failure outside any one target, such as a missing module
  table, a missing intrinsic, the glue fence or GOT emission, has a module and no symbol.
  `CodegenFailed::symbol` is a `Symbol`, so the generic conversion filled it, and `module`,
  with an empty string, and the failure rendered `codegen failed for /`
  ([release contract](../backend/non-concrete-release-contract.md) §7.2.1,
  *Unattributed*).
- **Contract.** `CodegenFailed` is a failing target: `module` and `symbol` name it and
  neither is empty. `ModuleFailed` is a failure of the module's compilation with no failing
  target, and renders the module as its only subject. The backend has no conversion that
  produces either without a module, so a site that forgets the module does not compile.
- **The three questions.**
  - *Bounded context:* yes. The error type stays with the crate that raises it
    ([Principle 15](principles/15-facade-types-live-with-behavior.md)); both removed items
    have no consumer in another crate
    ([Principle 02](principles/02-narrow-interfaces.md)).
  - *Simple API:* yes. One variant per subject; the binary still renders through the one
    outward conversion and tests no field for emptiness.
  - *Strongly typed:* yes. The absent subject is a variant, not an empty string
    ([Principle 20](principles/20-model-invariants-by-representation.md)).
- **Not chosen.** `symbol: Option<Symbol>` on `CodegenFailed` leaves every reader of a
  failing target handling an absence that target never has.
- **Rendering.** The message text of both variants is `design`(backend)'s, under Rule 3
  of the same section. No specification text names it.

Declined, `arch`, 2026-11-19:

- **`CallableOrigin::TraitMethod` carrying its member** (`member: Symbol`; types +1,
  schema bump). Typecheck writes the origin and is the only reader that wants the member,
  so the field would grow a shared persisted type for one crate's interior (bounded
  context). The field would not remove an invalid state: a member the trait lacks is as
  expressible as an entry no member names (strongly typed). Typecheck recovers the member by matching each of the trait's members' mangled entry
  name, and refuses an entry no member names. Grade: asserted. Reopened by a second reader
  in another crate, or by two members of one trait mangling to one entry.

- **A public `jit::FarJitModule`** with public `Module` and `CodeFinalizer` implementations,
  as [JIT/object convergence §3](../backend/jit-object-convergence.md#3-call-reach-in-the-jit-act-1070)
  proposed for row B13. No crate outside the backend names the JIT's module type, so the
  name has no consumer (bounded context), and the binary's one path is to pass the value
  to `compile_to_module`, which an opaque return expresses and a nameable `Module` does
  not (simple API). The opaque wrapper carries the same type guarantee: with the
  `JITModule` implementation removed, a module that compiles near calls cannot be passed
  to `compile_to_module` (strongly typed). The wrapper itself is approved as row
  B13's crate-private mechanism. Reopened by a consumer in another crate that must name
  the type, for example to store the module or to pass it as an explicit type argument.
- **A Cranelift upgrade for a contiguous JIT code arena**, as the remedy for ACT-1070. Row
  B13 makes call reach independent of placement on the selected version, and its cost is a
  constant per local call in the dev tier
  ([Principle 27](principles/27-dev-tier-optimises-only-against-blow-up.md)). No later
  version was assessed. Reopened by a second fault that follows from allocator-placed JIT
  code, or by an upgrade selected for another reason.

- **A constructor pattern that carries its resolved constructor** (2026-11-20; from
  `design`(backend), ACT-0968 item 1). `MonoMatchArm` holds `pattern: Pattern` beside
  `resolved_ctor: Option<FQSymbol>`, so a constructor pattern with no carrier is
  expressible and consumers treat it as invalid. The answer to *strongly typed* is no for
  the type as it stands. Two repairs were weighed and neither is taken now.
  - *The structural form* is a mono-view pattern type whose constructor variant holds the
    key. It changes a persisted type and the schema version, the two view builders in
    types, the backend's reader and typecheck's ownership readers.
  - *A gate at the view builder*, refusing a constructor pattern with no `pattern_ctors`
    entry as `ViewBuildError::Unresolved`, changes no item. It repeats a control that
    exists: typecheck is the sole producer, and the backend's one reader refuses a
    carrier-less arm with a located error
    (`match_codegen::a_constructor_pattern_with_no_carrier_is_a_codegen_error`, `9bb1f0aa`).
  - Residual: the refusal is raised by the reader, not at the producer's seam. Grade:
    measured at the one reader. Reopened by a second reader of an arm's constructor
    identity, which would have to repeat the refusal, or by a carrier-less arm from a
    production producer. The structural form is then the repair, taken with the next
    schema change to the mono view.

Better-typed realisations that are larger changes, `arch`, 2026-11-19 and 2026-11-20. Each
row stands as approved; none is widened.

- **B10-C2.** That a target's set lists the module holding its body is the producer's
  obligation. The structural form is a set type that only the binary's enumerator can
  build, which moves the enumeration's result type into a crate both sides see.
- **B15.** `Symbol` admits an empty string, so an empty subject stays constructible by
  hand. The structural form is a non-empty symbol type across the workspace.

- **ACT-1084.** With the variant gone, typecheck is the sole producer of `ResolutionGap`
  and the binary its sole consumer, and the binary depends on typecheck. Under
  [Principle 15](principles/15-facade-types-live-with-behavior.md) the sum could live in
  typecheck beside `CheckError`. That moves a public type between two baselines and
  changes every import of it.
- **Gap module.** A written qualifier and a resolved module share `ModuleFullPath`, so a gap
  naming an alias stays expressible and the rule is measured. The structural form is a
  distinct type for a written qualifier wherever source text carries one, which changes
  the AST in types and its readers in frontend, typecheck and the binary.
- **D13, `install_extern`.** Seven positional parameters remain, and `param_names` can
  disagree in length with the scheme's arity. The structural form is one extern spec
  value shared with the sibling `install_*` entries.

Escalated to the user, 2026-11-19:

- **A typed batch outcome for a `--link` refusal with no position**
  ([int §7.7](../int/int.md#77-one-generation-beside-an-entry-act-1083)). The delta is one
  variant of the root library's `BatchError` beside `MissingMain`, with one new arm in the
  binary's formatter. The answer to each of the three questions is yes. It is escalated because the rendering it
  serves needs a specification change: REPL §5.1 and §5.5 except only the missing-`main`
  refusal from the location requirement. The variant is approved when the user rules for
  that exception and is not built before.
