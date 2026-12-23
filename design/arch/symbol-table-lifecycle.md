# Symbol-table lifecycle

Current architecture contract owned by `arch`. This document explains the
shared lifecycle and publication responsibilities; exact signatures, error
variants and field layouts live in
[types source rustdoc](../../crates/cranelisp-types/src/module.rs) and
[the lifecycle records](../../crates/cranelisp-types/src/lifecycle.rs).
[BC §7](bounded-contexts.md) places this contract in the system.

The S121 implementation and API approvals are delivery history in
[the closed sprint](../../sprints/archive/sprint-121.md). The current
[executable-identity contract](s122-overload-reorder-publication.md) includes
S122's scheme-bearing key derivation and cross-class publication clarification.
Neither history nor this consolidation accepts outstanding sprint work.

## 1. Governing constraints

- One authored declaration has one canonical binding. Name exposures refer to
  that binding; they do not copy its lifecycle or compiled owner.
- A callable's scheme, lifecycle, slot and realization agree at settlement and
  publication. Non-concrete templates cannot supply executable slots or bodies.
- Types owns lifecycle and slot mutation. Integration owns language/ABI
  classification, transaction scheduling and executable-memory retention.
- Persisted indices survive cache restoration; process pointers and compiled
  owners do not serialize. Within one table, a published index cannot silently
  become a fresh slot; a whole-file rebuild starts a new table (§4.3).

These are the operative outcomes of the earlier clean-sheet exercise. Its
incumbent-model comparisons, rejected migration waypoints and source censuses
remain in Git, not as instructions for another implementation wash.

## 2. Actors and responsibilities

| Actor | Responsibility |
|---|---|
| Typecheck | Read a staging-first declaration view; settle checked bodies, generic demands, callee facts and ownership summaries in unpublished tables. |
| Types | Validate declaration/lifecycle combinations; derive keys and slots; perform atomic table transitions; return displaced owners. |
| Backend | Compile concrete typed targets and populate their prepared GOT slots. |
| Binary/int | Select publication policy, hold code owners through commit or rollback, restore cache state and settle dependent redefinition effects. |
| Primitives/platform | Supply their declared origin, signature and realization through the appropriate registration funnels. |

Context interiors remain in their owning `design/` documents. This contract
does not prescribe their work queues or duplicate their test plans.

## 3. Resolution and canonical bindings

Each private `SymbolEntry` holds an optional canonical `Binding` and terminal
`NameCandidate` references for one spelling. There is no parallel trait-method
name map. The binding owns a `Decl`: a direct callable, overload family, macro,
trait-method declaration, type, trait, implementation shell or special form.

Candidate references carry canonical source identity and local visibility, not
copied schemes or lifecycle payloads. Same-source exposure deduplicates with
public visibility dominating private; distinct sources remain candidates.
`all_name_candidates` exposes both visibilities for dependency discovery;
`public_name_candidates` is the public projection.

Types supplies keyed, scope-aware resolution. Typecheck owns selection from
viable candidates without contaminating shared inference state with rejected
alternatives. Qualification and import behavior remain governed by
[the module specification](../../spec/08-modules.md) and
[the typecheck boundary](bounded-contexts.md).

## 4. Callable state and publication

### 4.1 The record

A directly named `Callable` owns its origin, documentation, source order and
one `CallableArm`. An arm owns its scheme, parameter names and `Life`.
Overloaded and macro declarations own their complete arm rosters (§5.3–§5.4).
There is no family-level dummy scheme and no separately indexed child binding.

### 4.2 The state machine

| State | Capability |
|---|---|
| `Declared` | Unsettled body; may retain a prior slot claim but is not callable. |
| `Template` | Checked generic source or synthesis recipe; no executable slot or concrete view. |
| `Concrete` | Checked concrete scheme and slot, with its realization and optional instance link. |
| `Inline` | Backend lowering at concrete use sites; no table slot. |
| `HostPromised` | Host-provided by-name realization; no table slot. |

No state represents a broken callable. A redefinition that would leave a
dependent unable to typecheck is refused before publication
([session transaction §5](../int/session-transaction.md#5-no-broken-symbols)).

Origin/state legality is validated by the table; the Rust enums alone do not
prove every combination legal. `Concrete` body realizations carry their view;
compiled owners are runtime-only and may be absent before compilation.

### 4.3 Slot identity

Slot claims live in concrete arms, retained declaration priors, and private
retirement tombstones. Allocation derives its unavailable set from
these claims; a separate stored allocation cursor is not another authority.
The GOT is the single runtime home of callable pointers.

A staged table is an unpublished alternative world. Its provisional slot
numbers do not authorize live reuse. Integration supplies the semantic decision
and types derives the final slot plan. Published retirement preserves the old
index in tombstones; code-page retention is the separate integration half of
that same lifetime obligation. Manifest-backed platform slots share this index
space and remain tied to descriptor order.

**Capacity.** A table has `GOT_TABLE_SIZE` slots, and a slot is not a
callable symbol.

- One slot goes to each concrete callable arm: a concrete function, each
  arity of one, each macro clause, each constructor and accessor of a
  non-generic type, each impl method, each extern, the REPL's expression
  wrapper, and each instance. An instance is minted in the module that
  demands it, and is private there whatever its template is. A template takes none.
- A retirement holds its slot for as long as its table lives. A whole-file
  rebuild and a startup compile from source begin an empty table.
- A retirement is not persisted. A table decoded from a cache holds none,
  so a retirement does not outlive the session that made it
  ([boundary types, row TS-1](interfaces.md#a-retired-slot-is-not-persisted-row-ts-1)).
- Exhaustion is a refused mint, `GotExhausted`, never a write past the
  table. It names the key whose slot could not be minted, and it keeps its
  kind to the binary, as `CheckError::ModuleCapacity` and
  `CranelispError::ModuleCapacity`; the binary locates the diagnostic from
  the key.

**Whole-file rebuild.** Tombstones and claims are per table. A whole-source
reload of a module installs a new, empty table that keeps the module's
`GotTable`: the GOT base stays fixed for the module's lifetime, while slot
claims, tombstones and every other table fact restart from the saved source.
The new table may therefore reissue indices the displaced table published.
REPL increments keep the per-table rule above. Approved 2026-09-29.

Reissue is sound only while Binary/int holds two obligations:

- **Quiescent boundary.** A rebuild runs between completed REPL turns, after
  evaluation and IO finish and the result is released; a normal completion has
  already drained its detached strands (spec §10.12.7 item 6). Platform-held
  function values are excluded by spec §10.10.1: platform load refuses a
  function type in a parameter, result, type argument or ADT field, naming
  the function (`src/platform.rs::refuse_function_types`).
- **Complete invalidation.** Before evaluation resumes, every module whose
  compiled code references the rebuilt GOT is recompiled after it in the same
  plan or is in the error set (REPL spec §14.2 step 4, §14.4–§14.5).
  Qualified-reference edges count
  ([lookup dependencies](interfaces.md#qualified-lookup-dependencies)).

The mechanism, including the REPL spec §14.8 reference and retention of the displaced
table's owners, is
[session transaction §7.3](../int/session-transaction.md#73-the-watcher-and-reload-path).
Completeness of the dependent set is asserted with a falsifier: after a
successful reload cycle, an evaluation reaches compiled code that references
the rebuilt GOT and was neither recompiled in that cycle nor error-locked.

### 4.4 Enforcement and publication boundary

**Authoring.** Checked settlement updates the final scheme, AST/view and callee
facts together. A body change clears obsolete compiled, value-use and ownership
facts. `publish_body_ownership` accepts an uncompiled concrete target and updates
its annotated view and persisted summary together. Family installers take
slot-free drafts, validate the complete roster and mint its slots atomically;
callers cannot bypass slot ownership by constructing pre-slotted drafts.

Non-callable installation/removal and prior-free declaration discard remain
narrow operations. Metadata-only `set_function_docstring` accepts the canonical
local binding of a written function: a Plain callable in any legal lifecycle
state, or a declaration written with several signatures, whose docstring is the
declaration's own. It changes only the docstring and normal mutation revision,
not a slot, owner, arm or state; candidate-only spellings are not mutable
aliases.

Unpublished constructor/accessor replacement preserves candidate exposures.
The dedicated template/concrete operations require the same synthetic identity,
a null provisional GOT row and no compiled owner. They record no tombstone for
that unpublished displacement. Live replacement instead uses publication below.
Opaque retained-callable and staged-impl-shell tokens support unpublished
rollback; they cannot reclaim published code or overwrite an intervening change.
Trait-registration ordering is in §5.7.

**Publication.** Integration classifies the complete old/staged declaration;
types validates the requested decision and candidate before changing live state.
`publish_staged` accepts owner-free staging. `publish_compiled_staged` additionally
requires an exact `CallableTarget`-keyed owner for every staged concrete backend
body and no extra owners. Success publishes the complete module candidate in
one swap; failure preserves live state and returns all submitted owners through
`CompiledPublicationRejection::into_parts`.

- `PreserveAbi` reuses compatible slotted generations; overload matching follows
  complete language signatures, not generation-local ordinals.
- `ChangeAbi` retires prior slotted generations and gives slotted replacements
  fresh slots. An explicit decision can retire a live slotted binding to
  absence only when its key is wholly absent from staging.
- Omission alone never removes a live binding. Missing or incompatible targets,
  duplicate/incomplete decisions and invalid resulting candidates refuse the
  whole transaction.
- One `PublicationRecord` describes each affected binding. Its nested body
  records carry old/new targets, slots and every displaced owner, including
  removed family arms. Non-callable records have no body movements.

The types planner checks structural pairing, slot eligibility and the
synthesized-member layout invariant (§5.8). Integration
owns language/ownership ABI comparison; types does not repeat that comparison
as a second policy engine. Caller-free language-type changes, including
Plain/overloaded transitions, follow the existing retirement rule; they do not
qualify for cross-class `PreserveAbi` merely because machine arities match.
See the [identity contract](s122-overload-reorder-publication.md).

**Pointers and owners.** Backend writes the prepared GOT cells after batch
finalization. Integration snapshots touched cells before codegen. If subsequent
compiled publication refuses, integration recovers and holds every submitted
owner while restoring old pointers and nulling fresh cells. Only after pointer
compensation may those owners be released or retained for the session.
Successful publication transfers new owners into live bodies and displaced
owners into integration's retention pool. A fallible per-symbol owner loop
following a visible owner-free commit is not equivalent to this transaction.

`publish_compiled_owner` serves an already-concrete body and returns its previous
owner, or the submitted owner on refusal. Types never chooses executable-memory retention policy. Existing module cadence
serializes preparation/publication; this boundary adds no revision-token protocol.

### 4.5 Origins

Origin identifies declaration semantics such as a plain function, constructor,
accessor, trait implementation, Rust primitive or platform effect. It is
orthogonal to lifecycle. Overload arms and macro clauses obtain their parent
identity through nesting, not duplicated `group` fields.

### 4.6 Realization

A concrete realization identifies who populates its slot: backend body, Rust
extern shim, DLL or a facade over a uniform body. `codegen_targets` projects
concrete backend bodies and their typed targets. By-name host promises and
inline lowering are not mistaken for such bodies. A backend-native label is an
implementation artifact, not a second language or realization identity.

## 5. Declaration populations

### 5.1 Single-signature definitions

Checked source definitions settle through the common template/concrete funnels.
Their authoritative final scheme determines settlement; wrapping a residual
type in an unquantified scheme does not make it concrete.

### 5.2 Templates and instances

An instance is a new concrete realization with an `InstanceLink` to its selected
template. `MonoDemand` carries the same complete substitutions plus a diagnostic
site. The substitution and replay contract is
[the instance identity funnel](interfaces.md#instance-identity-funnel);
S122's [uniform executable identity](s122-overload-reorder-publication.md) owns
the scheme-bearing key derivation.

Typecheck rechecks in the defining scope and installs in the demanding module.
`install_instance` derives the storage key from the settled instance signature
and authored owner, stores the link, and returns the key and slot. Ordinary
concrete birth cannot inject an instance link. Install and restored-table
validation reject a key/signature mismatch. No consumer recovers this relation
from a written alias or a private backend label.

**Placement as built, and its faults.** A template has no slot and no code. Each
instance is a callable with one slot, in the table of the module that demanded it,
under a key that does not name that module. Two modules that use `m/f` at `Int`
therefore each compile and hold it. Three faults follow, each observed 2026-12-17:

- a redefinition at the prompt reaches only the edited module's instances (cell XM1,
  [binary design §23.5](../int/s130-src-defects.md#235-step-2-instances-held-by-another-module));
- a wildcard import of two such modules is refused, because each exports the instance
  under the same name;
- the same body is compiled once for each user.

**Ruled by the user, 2026-12-17 (Q-0069 A): one compiled copy of each instance, held
by no module.** The placement in source stays until that work, which opens S131
([ACT-1148](../../sprints/actions/ACT-1148-one-compiled-copy-of-each-instance.md)). Until
then cell XM1 is carried red, no notice is given at a redefinition, the update of
every holder (binary design §23.5, Route A) is not built, and nothing added records a
holder for an instance. The design is not made. What it must respect, read from
source:

- *A module's persisted table, object and cache entry are a function of its own
  source and its imports.* Its live table is not: a trait's home already holds the
  discovery shells other modules wrote, which no snapshot persists
  ([trait-impl cache carrier §5](trait-impl-cache-carrier.md#5-restore-time-contract-int)).
  That pattern carries a record and no code, and its writer is one module, fixed by
  source. An instance has many demanders and none is fixed by source.
- *A holder chosen by arrival is not reproducible.* A second demander would bake the
  first one's slot into its object, without importing it.
- *A holder chosen by rule over the homes does not always exist.* `list/map` at
  `option/Option` has a template and a type in two modules, neither of which imports
  the other. Placing it in either makes that module's object depend on its users.
- *So an instance is a unit of its own:* held by no module, keyed by its template and
  types, with its own slot and its own stored artifact.
- *An instance is not a name of any module.* No import carries one, wherever it lives.
- *A bound that only an instance decides is a fact of the template.* It is judged for
  each module that uses the template, by that module's import closure
  ([row IB-1](interfaces.md#a-check-is-told-its-modules-import-closure-row-ib-1)). A
  module that reuses an instance another made must still be judged.

The `InstanceLink` names each instance's template; a second index from template to
holders is not kept ([Principle 07](principles/07-single-source-of-truth.md)).

### 5.3 Declaration families

One authored overloaded declaration owns documentation, source order and its
whole ordered arm roster. Each arm has a checked generation-local ordinal and
its own scheme/lifecycle. Typecheck selects a `CallableTarget::OverloadArm`;
backend consumes that target rather than resolving a generated child name.

The entire family validates and publishes atomically. ABI-preserving overload
publication pairs complete alpha-normalized schemes and conserves their slots
and owners across reorder. Generic instance replay additionally remaps the old
selector to the corresponding new arm while retaining stable executable keys;
the S122 identity contract specifies that boundary. Declining a removed demand
does not silently preserve an incompatible old realization.

### 5.4 Macros

A macro declaration owns its source, documentation, patterns and compiled clause
roster. Macro order is semantic: matching uses pattern and ordinal rather than
overload signature correspondence. Clauses have no independent language names.
Shrinking or growing the roster publishes one aggregate and returns removed
owners through the same body records.

Only committed clauses may execute. A successful source-ordered checkpoint is
not undone by a later form, and dependency modules remain separate transactions.
The architecture is [macro availability](macro-availability-model.md); private
checkpoint-effect custody and dependent cure belong to Binary/int, with the
boundary recorded in [BC §6](bounded-contexts.md).
No receipt, temporary execution table or retry continuation crosses this types API.

### 5.5 Primitives

Primitives use the common born-settled registration funnels. Extern shims carry
concrete slots; inline and host-promised entries do not. Declared ownership
summaries survive extern/inline registration. Inline value-position wrappers
remain backend-local emission artifacts, not template instances or table entries.

`TemplateBody::UniformRust`/`Realization::FacadeOf` express an available generic
realization mechanism, not a claim about the current production roster. The
actual roster and its obligations belong to
[the primitives design](../primitives/primitives.md) and
[the backend release contract](../backend/non-concrete-release-contract.md).

### 5.6 Platform effects

Platform registration validates concrete signatures and claims descriptor-order
slots against the DLL's GOT. Origin records scheduling and polling facts;
`Realization::Dll` records pointer production. The platform ABI and IO layouts
are owned by [the platform interface](platform-interface.md) and platform source,
not by symbol-table cache migration history.

### 5.7 Trait declarations and implementations

A `TraitMethodRecord` is an unslotted resolution/type-inference terminal at the
canonical `Trait.method` key. Installing it atomically exposes the bare-name
candidate; it is not a permanently declared executable body. Its trait home is
read directly rather than reconstructed by scanning trait declarations.

Implementation bodies are ordinary callable entries in the writer module;
the trait-home discovery shell and writer-side `WrittenTraitImpl` persistence
remain distinct responsibilities. Their current contract is
[the trait-impl carrier](trait-impl-cache-carrier.md).

Fresh registration retains method priors, stages the shell, checks every method,
then upserts the writer record as its final fallible table act. Failure restores
methods and then the shell; the old writer record has not been changed.

**Only the declaring module replaces a pair's shell.** Staging and restore
enrolment both refuse a candidate whose pair is held by another module, before
they write or reserve anything at the key
([row IC-1](interfaces.md#impl-coherence-at-the-shell-key-row-ic-1)).

**A shell is published with its cluster.** Typecheck does not commit a shell
token. On success it leaves each token held by the staging table it checked
into, and whoever publishes that table commits them; whoever discards it rolls
each back in the trait home's live table, latest first. A shell is therefore
live but uncommitted from its staging until its cluster's publication or
discard, codegen included, and a second staging of its key is refused in that
time. Contract:
[row SH-1](interfaces.md#an-impl-shell-is-published-with-its-cluster-row-sh-1).

**A rollback that cannot take its home's table is parked there.**
`StagedImplShell::defer` parks it without taking the table, and the key stays
reserved. Every writer that can reach the shell's key applies the parked
rollback first, under the guard it already holds, so no write meets a pending
rollback. `SymbolTable::roll_back_deferred_impl_shells` applies a table's parked
rollbacks and returns each refusal; the binary calls it where its thread holds
no table guard. A home table that is dropped takes its shells and their parked
rollbacks with it.

Cache restoration uses conflict-checked enrollment instead
of the provisional staging operation. Mono bodies settle concrete; generic/HKT
bodies remain templates until their concrete demand settles.

### 5.8 Constructors and accessors

ADT synthesis supplies slot-free recipes or non-callable bindings through the
shared types builder. Concrete synthesized bodies use real concrete node types;
generic constructors/accessors retain synthesis recipes, not fabricated concrete
views. Product-type facets remain origin metadata; bare member exposures refer
to canonical constructor/accessor bindings. The types-owned field/layout
projections prevent backend or typecheck from rebuilding declaration policy.

A synthesized constructor or accessor republishes over a live one only with an
alpha-equivalent scheme; otherwise staged publication refuses the whole
transaction with `LifecycleError::WrongState`. The scheme fixes the field type
at each position, and values built under the prior layout stay live, so this
forbids changing a member's type in place. It does not cover name-to-position
identity: reordering same-typed fields keeps every scheme and passes. It is a
layout invariant, not a redefinition policy: full structural identity,
including field names, and whether a type may be redeclared
([REPL spec §18.5](../../repl/spec/18-redefinition.md)) are decided by
integration's redefinition guard.

### 5.9 Imports and candidates

Imports/re-exports expose resolved terminal identities through the same
per-spelling entry. They copy no lifecycle state and cannot orphan a callable's
slot merely by making a name ambiguous. Local candidate shape is validated by
types; cross-module terminal validation requires restored dependencies before
publication. Language collision/visibility policy remains with resolution and
its specification, not a second import-specific symbol map.

## 6. Enforcement

Private table mutation and slot construction prevent ordinary consumers from
bypassing settlement/publication. Complete candidate validation protects atomic
updates. These mechanisms do not make every illegal combination unrepresentable:
source rustdoc states each public operation's accepted states and refusals.
Historical impossibility tables and planned falsifiers are not current evidence.
Current assurance belongs to [the QA plan](../../tests/plan/PLAN.md).

## 7. Residual responsibilities

- Clone/serde can reproduce values without passing authoring funnels. Load and
  publication validation recheck lifecycle, key, slot and candidate consistency.
- `CallableSlot` is Copy; Rust does not prove conservation of a copied claim.
  Table transitions and claim/tombstone validation enforce conservation.
- Origin/state legality is a checked table invariant, not a per-origin enum.
- Unpublished rollback checks that a fresh slot has not acquired code or a
  non-null pointer; its token alone cannot prove transaction timing.
- Demander-local instances may exist in several modules. Their links preserve
  common provenance without introducing a global instance registry.

These are limits of the representation, not new debt waivers or a claim that
all concreteness and ownership findings are closed.

## 8. Boundary rationale

Keeping lifecycle beside its scheme avoids a second serialized symbol-to-slot
map. Separating pointer storage from persisted claims allows cache restoration
without serializing process addresses. Returning owners preserves integration's
retention authority while keeping live mutation inside types. Slot-free family
drafts avoid exporting an allocator merely to make public records constructible.

## 9. Migration provenance

The unified lifecycle replaced fragmented per-kind states and the public symbol
map. Completed source inventories, API forecasts, phase ordering and schema-window
instructions live in Git and the closed S121 outcome. They do not schedule a
second wash or override later schema versions. Source rustdoc and generated
baselines describe the implemented APIs; exact future API changes take the
[public-API gate](AGENTS.md#public-api-discipline). Active S122 identity work has its own retained
contract linked above.
