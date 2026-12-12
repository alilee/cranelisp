# Sprint 129 architecture review (Phase 2)

Working packet for the Phase 2 → Phase 3 checkpoint. `arch`, 2026-12-12, at
`main` `43a34ad3`. Retired at the S129 close, when its rows are reported. The
rows are listed in
[the public-API batch record](../design/arch/interfaces.md#approved-changes-not-yet-in-source-s124)
and cited by label: SR-1 to SR-6, UI-1.

- Nothing was built or run except source searches and the document checker.
  Every source reading below was made by opening the file named.
- The failing cells and their controls are `qa`'s
  ([S128 evidence delta §18](../tests/plan/s128-evidence-delta.md)), not
  `arch`'s.

## Verdict

Signed off for Phase 3, subject to the user's decisions in §9.

- **Outcome 1, the representation.** `cranelisp-types` derives one
  representation for each sum type from its constructors and one private
  policy. Producers and readers ask it. The threshold constant leaves the
  public surface, so a consumer that still compares with it does not compile.
  Six rows carry it (§3). The types rows are approved; the platform row is
  escalated and recommended.
- **ACT-1141's open sub-question still needs the user, in S129.** The
  encapsulation answers the mechanism: a type with both kinds of constructor
  whose field-less tags do not fit is held as blocks. That allocates for a
  field-less constructor, which
  [appendix C §C.6.2](../spec/appendix-c-nfr.md) forbids. The failing cells
  already require such a program to run, so a refusal would contradict the
  sprint's done condition. Decision D1.
- **The lead from the coordinator is accepted with three revisions** (§2.6).
- **Outcome 2, audit R2.** There is no current-use case for the linker axis.
  The exact subtraction is stated for the user's disposition (§6). Decision D4.
- **Outcome 3, audit R4.** The code changes to its contract. Row UI-1,
  approved (§7).
- **Outcome 4, audit R3 and ACT-0966.** `arch` carries both as one pass in
  Phase 3, on the types rustdoc and crate memory. Item 1 rewrites part of the
  same text, so the pass follows the types tranche (§8).

## 1. What the source says

### 1.1 The census

Code lines that test a word against the threshold or a predicate derived from
it, outside test files and comments:

| Crate | Files | What decides |
|---|---|---|
| types | `pipeline.rs` | Defines the constant and the slot-capacity assertion. |
| backend | `heap.rs`, `compiler/match_codegen.rs`, `drop_glue.rs`, `test_support.rs` | Emitted guards on retain and release, the two match arms for a type with both kinds of constructor, the generated release, and one unconditional guard in `emit_io_drop`. |
| intrinsics | `handle.rs`, `rc.rs`, `drop.rs`, `trace.rs`, `trace_format.rs` | One predicate, `is_tag_word`, called at 14 sites, and `Owned::is_nullary_tag`. Most are on a `String`, `Vec`, closure, `IO` node or trace record, none of which is ever a tag. |
| platform | `adt.rs` | `CLAdt::view` and `CLAdt::construct`. |
| binary | `src/display.rs`, `src/marshal.rs`, `src/session_v4/test_runner/run.rs` | Display of a value, the macro marshaller, the test runner's read of an `Option`. |

- Thirteen files test a word, and two in types define and re-export the
  constant. Eighteen files name it when rustdoc is counted; the sprint plan's
  nineteen was not reproduced.
- **Three derivations of one fact.** `HeapCategory::classify`, `is_mixed_adt`
  and `GlueShape::guard_nullary` each work out whether a type has both kinds of
  constructor. The first answers "mixed" when a constructor is not found; the
  second answers "not mixed".
- **Readers that bypass without naming the constant.** Primitives' marshaller
  ends its list walk on `raw_for_read() != TAG_SNIL`. Intrinsics' trace and the
  binary's marshaller build an empty list as the word `TAG_SNIL`. Removing the
  constant does not find these. They are correct only while `SList` keeps its
  field-less constructor as a tag.

### 1.2 What a constructor's word is today

- `build_adt_entries` numbers constructors by position with no bound.
- `emit_adt_construct` emits a field-less constructor as its position and a
  constructor with fields as a block that stores the position at
  `HeapAdt::TAG_OFFSET`.
- A match on a type with both kinds first compares the word with the
  threshold, then compares the word or the stored tag.
- The first three failing cells declare `C0` to `C1024` and one constructor
  with a field. `C1024` is the word 1,024 and reads as a block. Cells 6, 8 and
  10 declare field-less constructors only; the binary's display, the trace
  formatter and the platform view compare the word although every value of
  that type is a tag.

### 1.3 The specification

Four places describe the representation: §4 of
[expressions](../spec/04-expressions.md) (a field-less constructor evaluates to
its tag), §5.2 of [definitions](../spec/05-definitions.md), §12.1.4 of
[runtime](../spec/12-runtime.md) and appendix C §C.6.2. Only §C.6.2 is a MUST:
"Nullary ADT constructors MUST NOT allocate (bare tag representation)."

## 2. The representation

### 2.1 One value for each sum type

`cranelisp-types` owns a closed three-case value, `SumRepr`:

| Case | Every value of the type is | Given to |
|---|---|---|
| `Tags` | a tag, with no bound | a type with field-less constructors only |
| `Blocks` | a block's base; a field-less constructor is a block with no fields | a type with no field-less constructor, and a type with both kinds that the policy does not hold inline |
| `TagOrBlock` | a tag for a field-less constructor, a block otherwise | a type with both kinds whose highest field-less tag is below the policy's inline limit |

- Tags stay positional. Nothing renumbers, so stored tags, display
  descriptors, the marshal constants and platform schemas keep their values.
- **One derivation.** A private function takes the constructors' tags and
  field counts and a policy value and returns the case. It is the only place
  the limit is read.
- **Derived on demand from the table**, by `sum_repr(table, type)`, from each
  constructor's recorded tag and field count. Nothing is stored, so no persisted
  shape changes and no stored copy can disagree with its determinants
  ([Principle 07](../design/arch/principles/07-single-source-of-truth.md)).
  Storing it on `TypeDefInfo` was considered and declined: it adds a persisted
  field that deserialisation would have to re-derive to trust.
- **A miss is a refusal.** `sum_repr` returns `None` when the type or one of
  its constructors is absent. A consumer reports that; it does not choose a
  case ([Principle 24](../design/arch/principles/24-resolve-once.md)). This
  removes both of today's opposite fallbacks. Whether a miss is reachable today
  is not known; §5 requires it measured before the fallback goes.

### 2.2 The three questions a consumer asks

| Consumer | Question | Method |
|---|---|---|
| A producer building constructor *i* | Is a field-less constructor a word or a block? | `fieldless_is_tag()` |
| A reader in Rust | Is this word a tag or a block? | `classify(word)`, answering `SumWord::Tag(tag)` or `SumWord::Block` |
| An emitter | What comparison, if any, separates them? | `tag_bound()`: `Some(bound)` for `TagOrBlock` only |

- The bound is reachable only through a `SumRepr` value. It is a private
  constant stating that no block's base is below it, and the inline limit may
  not exceed it (a compile-time assertion).
- A constructor with fields is a block in every case. No method asks.
- `code()` and `from_code()` give the case one numeric encoding for the two
  places it is written down: the display descriptor and the platform schema.

### 2.3 The policy

The policy is one private value in `cranelisp-types`: the inline limit. Today
it is 1,024. Zero means no type with both kinds holds a tag.

- Revising the decision is an edit to that value. No producer or reader
  changes, because none holds the number.
- A type that does not fit becomes `Blocks`. There is no constructor limit and
  no refusal.
- Whether a second policy is selectable at build time is decision D2.

### 2.4 Types whose layout Rust code mirrors

`SList` is the one runtime-known type with both kinds of constructor.
`cranelisp-types` already owns its tag constants and exports its representation
beside them as `SLIST_REPR`, derived by the same function. Intrinsics,
primitives and the binary build and read an empty list through it. `Sexp` and
the `IO` node have constructors with fields only and are blocks under every
policy; that guarantee is stated on `SumRepr`.

### 2.5 Where the case travels

- **Emitted code** reads it at compile time from the table.
- **A trace's display descriptor** carries the case's code in its constructor
  table, written by the backend and read by intrinsics.
- **A platform** reads the case from its embedded schema. The schema generator
  writes each type's code into the type's entry, and the layout hash covers
  it. The platform crate then holds no policy: a platform whose schema was
  generated under another policy has another hash and is refused by the
  existing check.
- **A cached object** is refused when the policy differs. With a selectable
  policy the cache manifest carries the policy's identity, as it carries the
  ownership switch. With one policy, a revision steps `CACHE_SCHEMA_VERSION`
  under the existing obligation.
- **The one designed erasure** is the retain of a `Pure` node's payload
  (`force_pure_node` in `crates/cranelisp-intrinsics/src/io.rs`). Its witness
  names the release and says nothing of the retain. ACT-1141 requires a typed
  retain there. `arch` read the site: the witness is zero for a type that is
  never counted, so the present comparison is sound for every payload the
  witness marks counted. That is why this path is not among the failing cells.
  It does not discharge the requirement.

### 2.6 The coordinator's lead

Accepted: one types-owned value for each sum type, derived from the
constructors and a policy, which producers and readers ask. Revised in three
places:

1. **The platform reads the case from its schema** and compiles in no policy.
   The lead had the policy feed the hash; the case itself feeds it.
2. **The policy does not feed the version stamp** (row VA-1 of S128). The stamp
   steps once, 13 to 14, because the meaning of a crossing word changes.
3. **"Field base" is not a question.** A block's field offsets do not depend
   on the case; `HeapAdt` keeps them.

## 3. The rows

| Row | Crate | Change | Baseline expected |
|---|---|---|---|
| SR-1 | types | Add `SumRepr { Tags, Blocks, TagOrBlock }` with `classify`, `fieldless_is_tag`, `tag_bound`, `code`, `from_code`; `SumWord { Tag(u64), Block }`; `sum_repr<C, L>(&SymbolTable<C, L>, &FQTypeName) -> Option<SumRepr>`; `SLIST_REPR` | +15 |
| SR-2 | types | Remove `NULLARY_TAG_THRESHOLD` and the assertion relating it to `GOT_TABLE_SIZE`. Built first in Phase 5; every consumer that still names it stops compiling | −1 |
| SR-3 | platform | `CLAdt::view`, `read_tag`, `construct` and the count operations decide from the type's case in the embedded schema. `CLAdtView::Tag` means a value held as a tag; a field-less constructor of a `Blocks` type views as a block with no fields. `construct` with no fields builds a block for such a type and no longer refuses a tag by size. The schema text gains the case's code in each type entry. `ABI_VERSION` 13 → 14 | +0; meaning and ABI change |
| SR-4 | backend | The schema generator writes the case; the descriptor's constructor table carries it; `HeapCategory::classify` reads `sum_repr`; `is_mixed_adt` and `GlueShape::guard_nullary` go. `CACHE_SCHEMA_VERSION` +1. With D2's switch, `CacheManifest` gains the policy identity and `CacheInvalidReason` one case | +0, or +4 with the switch |
| SR-5 | intrinsics | Remove `Owned::is_nullary_tag`. The descriptor's constructor table gains one word, the case's code, after `single_match`. A reader of a sum-type word takes the case | −1, plus the reader `design` proposes |
| SR-6 | intrinsics | ACT-1141 tranche B: the untyped `rc::rc_inc` and `rc::consume_shallow` split by what the caller knows, and the `Pure` payload's typed retain. **Held:** the exact lines follow `design`(intrinsics) and the zero-word measurement (§5) | not stated |
| UI-1 | types | `Type::unwrap_io` returns the argument only of `primitives/IO`; any other type returns itself (§7) | +0; meaning change |

With D2's switch, SR-1 also adds one constant, the policy's identity, for the
cache manifest: +16.

### 3.1 The three questions

| Row and module | Bounded context | Simple API | Strongly typed |
|---|---|---|---|
| SR-1, types | Yes. Tag assignment and the constant are already types' data; the case joins its determinants. No dependency is added | Yes. One derivation replaces three consumer-side ones and one predicate copied in four crates | Yes. A closed sum, matched exhaustively; the bound exists only on a case |
| SR-2, types | Yes | Yes. One path remains | Yes. Comparing an arbitrary word with the constant can no longer be written |
| SR-3, platform | Yes, and its statement changes: the wrapper reads the case from the schema. **Escalated** for that reason | Yes. No signature changes | Yes. The field readers stay on the block alone |
| SR-4, backend | Yes | Yes. Two private derivations are deleted | Yes. No fallback case is chosen on a miss |
| SR-5, intrinsics | Yes | Yes. An untyped predicate leaves the surface | Yes |
| UI-1, types | Yes | Yes. Both callers' pre-check becomes unnecessary | Yes. The value has the one documented meaning |

- **Approved by `arch`, 2026-12-12:** SR-1, SR-2, SR-4, SR-5 and UI-1, each on
  three yes answers. Under the
  [delivery method §1.3](METHOD.md#13-where-cranelisp-overrides-the-package)
  their substance is §2, which the user approves or revises at the checkpoint.
- **Escalated, recommended:** SR-3. It changes what an out-of-tree platform
  author compiles against and the platform's statement in
  [bounded contexts](../design/arch/bounded-contexts.md).
- **Held:** SR-6.
- `SumRepr` and `SumWord` join the closed sums that are not
  `#[non_exhaustive]`: a new case must break every match
  ([Principle 18](../design/arch/principles/18-enforce-invariants-structurally.md)).
- No S129 row adds a public signature whose only new generic parameter use is
  the linker axis, except `sum_repr`, which follows its neighbours in
  `crates/cranelisp-types/src/heap.rs`.

### 3.2 Producers and consumers

| Surface | Produces | Consumes |
|---|---|---|
| types | The case, the bound, the encoding, `SLIST_REPR` | — |
| backend | Emitted constructors, match arms, guards, generated releases, descriptors, schema text | `sum_repr`, the three methods, `code` |
| intrinsics | Runtime readers and releases; the host's `alloc_with_tag` and release entries | The descriptor's code, `SLIST_REPR`, `classify` |
| primitives | Marshalled `SList` values | `SLIST_REPR` |
| platform | `CLAdt` views and constructed values | The schema's code through `from_code`, `classify` |
| binary | Display, the macro marshaller, the test runner, `/platform-schema` | `sum_repr`, `classify`, `SLIST_REPR` |
| In-repo platforms | — | ABI 14 for every platform, `qa`'s stdio and test-capture components included; a regenerated schema for the three that embed one, under `platforms/adt-probe`, `platforms/shapes` and `exemplar/platforms/web` |

### 3.3 Persistence and ABI

- **`ABI_VERSION` 13 → 14**, once, for SR-3 and for whatever SR-6 changes in
  the `Pure` node. There is one ABI and no accepted range.
- **`CACHE_SCHEMA_VERSION` +1**, in the backend change-set: descriptors change
  shape, and a type that does not fit is emitted differently.
- **Every platform's layout hash changes**, because the schema text gains the
  case. Each embedded schema is regenerated.
- **No serde-visible shape changes in `cranelisp-types`.**

## 4. Sequencing

1. **Phase 3, `arch`, types.** Row SR-1 lands additively with its unit tests,
   including the derivation at several limits, and row UI-1 with its failing
   test first. The tree keeps building, so `qa` and `test` can write evidence.
2. **Phase 3, `design`** for platform, intrinsics with primitives, backend and
   the binary, in that order. Intrinsics returns SR-6's exact lines to `arch`.
3. **Phase 5, `test` first**, then row SR-2, then consumers in dependency
   order: platform, intrinsics with primitives, backend, the binary, then the
   in-repo platforms' schemas. This is an
   [approved cross-crate migration](METHOD.md#23-gates-that-are-cranelisps-own):
   the workspace does not build between SR-2 and the binary's step, each
   crate's own gate runs once its dependencies are migrated, and the full
   suite closes the cascade.
4. **Checkpoint.** Baselines are regenerated once and compared with §3.

## 5. Assurance

| Claim | Grade sought | How |
|---|---|---|
| No consumer compares a word with the threshold | structural | The constant is private (SR-2). |
| A sum-type word is read as its type's case says | structural by convergence | One derivation, one `classify`, one bound. |
| No reader assumes a case without asking, for example by comparing with `TAG_SNIL` | measured, if D2 builds the switch; otherwise asserted, with the switch as its named falsifier | Under the second policy every type with both kinds is blocks, and any such reader fails across the suite. |
| A type that does not fit works | measured | The first three cells of `tests/generic_ctor_tag_threshold.rs`, and unit tests of the derivation at small limits. |
| No block's base is below the bound | asserted, with a named falsifier | An allocation returning an address below 1,024. No supported target maps that page. `arch` does not recommend a new check for it; `qa` may weigh one. |

- R25 keeps no grade until the work lands. Its row in the
  [safety register](../design/arch/safety-invariants.md#4-the-foundational-invariant-register)
  now records the decided correction.
- **Measured in the design window, before the code that depends on it:**
  - Whether `sum_repr` can miss on a type the backend classifies today. The
    present fallbacks hide a miss.
  - Whether a zero word reaches any guard that SR-6 removes.
  - Why `emit_io_drop` guards unconditionally.
  - Whether an in-repo platform uses `CLAdt` without an embedded schema; under
    SR-3 its `view` would end the process as a field read does today.
  - Whether a linked executable can meet a runtime archive built under another
    policy. If so, the linked start refuses it.

## 6. Audit R2: the linker axis

**There is no current-use case.** `arch` verified the audit's claim against
`crates/cranelisp-types/src/module.rs`:

- `SymbolTable.linker` is written at three sites, each `None`, and read
  nowhere in `crates/` or `src/`.
- `LinkerStore` has one blanket implementation and no method.
- The binary instantiates the parameter as `()`. Cached code retains its
  linker through the backend's `Code`.
- The parameter's own rustdoc says it is "reserved for future expansion".

**The exact subtraction**, if the user accepts it:

- Remove the trait `LinkerStore`, the field `SymbolTable.linker`, and the
  second parameter of `SymbolTable`, `SymbolTables`, `View`, `ResolutionScope`
  and every signature that threads it.
- Baseline lines that name the bound: types 24, typecheck 9, backend 9. In
  the types baseline 82 lines carry the parameter in some form; each changes.
- Source: the audit counted 184 lines in 60 files outside tests; `arch`
  counted 209 lines in 67 files with tests included.
- No persisted shape, schema or ABI changes: the field is skipped by serde.
- Consumers: typecheck's environments and entry points, the backend's compiler
  contexts and its public entries, six files of the binary. Every change is a
  deleted parameter or bound; no behaviour changes.
- Cost: large in lines, mechanical in kind. It is one migration in dependency
  order, types first.

`arch` recommends the subtraction, in a sprint whose focus module is not also
changing those signatures for another reason. It reopens if a load must retain
a linker that no callable owner references. Not implemented in S129.

## 7. Audit R4: `Type::unwrap_io`

**The code changes; the contract stands.** Row UI-1.

- The rustdoc says a type that is not `IO` returns itself. The match returns
  the first argument of any ADT with arguments.
- Both production callers (`src/result_owner.rs` and
  `src/session_v4/lifecycle.rs`) test `is_io` first and want exactly the
  documented meaning, so the contract is the one its read sites need.
- The corrected match is the one `ConcreteType::result_root` already makes: one
  hop, the `primitives` home, a non-empty argument list.
- No signature, schema or ABI changes, and no caller's behaviour changes.
- `qa` takes the intake in Phase 3. The existing test named for the non-`IO`
  case passes a bare `primitives/IO` and does not discriminate. The failing
  test first is a user type with an argument, and a user module's own `IO`.

## 8. Audit R3 and ACT-0966

`arch` carries both as one documentation pass in Phase 3, after row SR-1 is in
source, and deletes ACT-0966 when it is done (deleted in Wave 5; Git holds
it).

- **Scope:** the rustdoc of `cranelisp-types` and
  [its memory](../crates/cranelisp-types/AGENTS.md). Each item states its
  current contract; retired stages and consumer stories go. `public-api.txt`
  is unchanged by the pass.
- **Recommended disposition of ACT-0966 item 1:** accept as this bounded pass.
- **Interaction with item 1.** SR-1 and SR-2 rewrite the rustdoc of
  `pipeline.rs` and the heap predicates, add an entry to the memory's closed-sum
  list, and make its line on `ctor_field_types_at` current. The pass runs after
  them so that text is written once.
- **Not in the pass, and owned elsewhere.** Item 1 makes statements about the
  threshold stale in documents `arch` does not own. Each owner updates its own
  with its change-set: `design` for the backend, intrinsics, primitives,
  platform and binary designs; `dev` for the crate memories; `qa` for
  [the test memory](../tests/AGENTS.md); `docs` and `training` for the
  platform guides and lessons that describe the tag-or-block view.
- **`arch`'s own documents** change with the source, not before:
  [platform interface §5.6](../design/arch/platform-interface.md),
  [boundary types](../design/arch/interfaces.md),
  [bounded contexts](../design/arch/bounded-contexts.md) and R25.
- The typecheck facade lead stays with ACT-1098 R5, as the sprint plan says.

## 9. For the user

### D1. A type with both kinds whose field-less tags do not fit

- **Problem.** Such a type cannot hold its field-less constructors as tags.
  The user has ruled out a constructor limit, and three failing cells require
  the program to run.
- **Resolution recommended.** The type is held as blocks: each field-less
  constructor is a block with no fields. `spec` rewords §C.6.2 so that the
  rule covers a field-less constructor held as a tag, and names the inline
  range as implementation-defined and at least 1,024. The descriptive
  statements in §4, §5.2 and §12.1.4 gain the same qualification.
- **Trade-offs.** A field-less constructor of such a type allocates. Only a
  type with more than 1,024 constructors of which one has a field is affected.
  The alternatives: a refusal, which is a limit on such types; a shared
  static block for each field-less constructor, which avoids the allocation
  and needs a block that is never counted, a mechanism the runtime does not
  have; numbering field-less constructors among themselves, which moves the
  boundary and changes every stored tag without removing the case.
- **Needed in S129,** before Phase 3's specification work.

### D2. Is a second policy selectable in S129?

- **Problem.** The user asked that the inline optimisation be decidable later
  or switchable. With one policy, "no reader assumes a case" is checked only
  by a type of 1,025 constructors, and §1.1 found readers the compiler will
  not flag.
- **Resolution recommended.** A build-time feature of `cranelisp-types`
  selects a second policy with an inline limit of zero. It is a detector, not
  a supported product: it does not conform to §C.6.2. The policy is a
  compile-time value, so the runtime and linked executables need no switch of
  their own. `qa` decides how often evidence runs under it and classifies the
  cells that differ by design: allocation counts, emitted-code snapshots, the
  §C.6.2 cell and the committed platform schemas.
- **Trade-offs.** It costs a second build, a recurring run and a maintained
  list of expected differences. The alternative is one policy and a single
  measurement in Phase 5 with the limit edited to zero: cheaper, and nothing
  detects a reader added later. An environment variable was considered and
  declined: the runtime would read it on every word test, a linked executable
  would have to carry it, and a platform would have to negotiate it.

### D3. Row SR-3, the platform wrapper

- **Problem.** The wrapper decides a tag or a block from the word. That is
  wrong for a field-less type past the limit and for a type held as blocks.
- **Resolution recommended.** The wrapper reads the case from its embedded
  schema; ABI 14.
- **Trade-offs.** Every platform regenerates its schema and rebuilds. A
  platform that uses `CLAdt` must embed a schema. A view costs a schema lookup
  where it cost a comparison; `design`(platform) may cache it per type.

### D4. Audit R2, the linker axis

- **Problem.** An unused parameter is threaded through four contexts.
- **Resolution recommended.** Accept the subtraction of §6 and schedule it as
  its own migration; not in S129.
- **Trade-offs.** Large and mechanical. Declining keeps the weight and the
  audit's economy grade.

### Also for approval

The representation contract of §2, under which rows SR-1, SR-2, SR-4, SR-5
and UI-1 are approved.

## 10. Phase 3 work this review creates

- `spec`: D1's wording, once ruled.
- `arch`: rows SR-1 and UI-1 in types; the R3 pass; SR-6's gate when
  intrinsics returns it.
- `design`, one surface at a time: platform, intrinsics with primitives,
  backend, the binary. Each takes §5's measurements that fall on its surface.
- `qa`: the evidence plan, including R4's intake, the cells under D2's second
  policy if it is built, and whether the allocation floor earns a check.
- Carried unchanged: the 17 failing cells outside R25, with their owners.
