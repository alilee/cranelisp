# The case decides: tags, blocks or either

**Owner:** `design`, narrow-deployed to `cranelisp-backend`. Subordinate to
[backend.md](backend.md).

**Status:** designed in S129 Phase 3; built in `crates/cranelisp-backend/` in
S129 Phase 5, with `dev`'s review corrections. It is the backend side of
rows SR-2, SR-4, SR-4a and SR-6 in
[the public-API batch record](../arch/interfaces.md#approved-changes-not-yet-in-source-s124).
The representation contract is
[S129 review §2](../../sprints/s129-architecture-review.md#2-the-representation),
approved by the user on 2026-12-12; the defect is
[ACT-1141](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/actions/ACT-1141-the-type-decides-tag-or-block.md), and
its failing cells are `tests/generic_ctor_tag_threshold.rs`.

## Overview

Whether a word of a sum type is a tag or a block is a fact of the type.
`cranelisp-types` derives it once, as the type's case
(`SumRepr::{Tags, Blocks, TagOrBlock}`), from the constructors' tags and field
counts and one private policy. The backend holds no number and derives no
mixed-ness of its own. Every emitter and derivation that today decides from
field counts or compares a word with `NULLARY_TAG_THRESHOLD` asks the case
instead:

- **One read.** A decision reads `sum_repr` from the table of the type's own
  module, by the head type name. A refusal is a located codegen error; nothing
  chooses a case on a miss (§1).
- **Three questions.** Construction asks `fieldless_is_tag()`; every emitted
  comparison takes its bound from `tag_bound()`; a descriptor or schema writes
  `code()`. A constructor with fields is a block in every case and asks
  nothing (§2).
- **What changes in emitted code.** A field-less constructor of a `Blocks` type
  is a block with no fields: built, matched by its stored tag, released by its
  type's glue. `IO` loses guards it held only through a classification
  fallback. A `Pure` node's witness is stamped for the value (§3–§7).
- **What changes in artefacts.** A descriptor's constructor table and a schema
  entry each carry the case's code; `CACHE_SCHEMA_VERSION` steps once (§8).

| § | Topic |
|---|---|
| 1 | Reading the case |
| 2 | Each decision and what answers it |
| 3 | Classification and the guarded RC helpers |
| 4 | Construction |
| 5 | Match |
| 6 | Release: canonical glue and `IO` |
| 7 | The `Pure` witness, per value |
| 8 | Descriptors, the schema and the cache |
| 9 | Measurements |
| 10 | Sites the compiler will not find after row SR-2 |
| 11 | Public lines |
| 12 | Evidence, grades and golden acceptance |
| 13 | Potential extensions, with triggers |

## Open questions

None. The one line this design returned, `HeapCategory::classify`, is row
SR-4a, approved by `arch` on 2026-12-12 (§11).

## 1. Reading the case

- **Where.** `sum_repr(table, fqtn)` takes the table of `fqtn.module` and the
  head type's name. Tags and field counts do not depend on type arguments, so
  an instantiation reads its head type's case. Every site below already fetches
  that table for the same type, so the read adds no new keyed path.
- **A refusal is loud.** `None` means the type or one of its constructors is
  not recorded in its module's table, the keying-drift class
  [backend §2](backend.md#2-the-reading-discipline--a-pure-keyed-consumer)
  already reports. Each site that can locate it returns a keying-drift codegen
  error at its span. Today's two fallbacks, which choose opposite cases on a
  miss (`classify` answers `Mixed`, `is_mixed_adt` answers "not mixed"), are
  deleted with the derivations that hold them
  ([Principle 24](../arch/principles/24-resolve-once.md)).
- **The schema walk stays release-silent.** Its public entries return a
  `String`; a type whose case is refused is skipped under a debug assertion,
  as a type whose constructors are missing is today. A skipped entry changes
  the layout hash, which the platform load refuses
  ([trace codegen §3](trace-codegen.md#3-field-types-in-descriptors-and-the-schema-act-1062)).
- **Two ADTs are not sum types.** `primitives/Vec` and `primitives/IO` are
  ABI-layout types: intrinsics owns their layout, the table records no
  constructor for either, and every value is a block. The backend identifies
  them by their fully qualified identity before it asks for a case, through
  one crate-private predicate, `heap::AbiLayoutType` (row SR-4a). It decides
  every place the backend tells these two types from an ADT:
  - classification;
  - the glue shape;
  - the schema walk's `abi_layout_args`, and the schema's rendering of a
    `(Vec T)` field;
  - the trace baker's choice between a `Vec` and an ADT descriptor;
  - the Vec element type the value-position wrapper
    (`fn_as_value::vec_query_elem_from_fn_type`) and `vec_codegen`'s
    `vec_elem_type` recover.

  A user type named `Vec` or `IO` in another module therefore takes its own
  case everywhere. A `par` binding's payload type is `ConcreteType::result_root`,
  which already answers `IO` by full identity. `sum_repr` would answer
  `Blocks` for both types, because a type with no constructor is `Blocks`,
  but that is a property of an empty table entry, not the reason these
  values are blocks.
- **Cost.** `sum_repr` walks the constructors on every call, as
  `classify_from_ctor_names` does today; no lookup is added. A type of 1,025
  constructors is walked once per RC decision either way (§13).

## 2. Each decision and what answers it

| Decision | Before S129 | From the case |
|---|---|---|
| Heap category of an ADT | `classify_from_ctor_names` from field counts; `Mixed` on any miss or on no constructor | `Tags` → `NeverHeap`, `Blocks` → `AlwaysHeap`, `TagOrBlock` → `Mixed`; `Vec` and `IO` → `AlwaysHeap` by identity; a refusal is an error (§3) |
| Guard on a `Mixed` retain or release | `icmp ult word, NULLARY_THRESHOLD_I64` | the same shape, the bound from `TagOrBlock.tag_bound()` (§3) |
| A field-less constructor's value | always `iconst tag` | `fieldless_is_tag()`: the tag, or a block with no fields (§4) |
| A robust primitive's failure value | `iconst failure_tag` | as any field-less constructor, from the result sum's case (§4) |
| Match, field-less pattern | `is_mixed_adt`: pre-test with the threshold, else compare the word | `Tags`: compare the word; `TagOrBlock`: pre-test with `tag_bound()`, then compare the word; `Blocks`: load the stored tag and compare (§5) |
| Match, field-less arm entry | releases nothing | releases the scrutinee when the case holds the constructor as a block (§5) |
| Match, pattern with fields | `is_mixed_adt`: pre-test, then load the stored tag | `tag_bound()`: pre-test when `Some`, then load (§5) |
| Glue's outer guard | `GlueShape::guard_nullary`: any field-less constructor | `tag_bound()` of the type's case (§6) |
| `IO` glue's guard | unconditional | none (§6) |
| `Pure` witness | `Owned(glue)` for every counted payload type | per value for `TagOrBlock`; by type otherwise (§7) |
| Descriptor constructor table | `[n_ctors | single_match | entries]` | `[n_ctors | single_match | case | entries]` (§8) |
| Schema entry | `(key ctors…)` | `(key code ctors…)` (§8) |

## 3. Classification and the guarded RC helpers

`HeapCategory::classify` maps an ADT's case onto the three categories, after
the identity check for `Vec` and `IO`. The other `ConcreteType` arms are
unchanged. `Mixed` then means exactly *a `TagOrBlock` type*, and nothing else
produces it:

- **No fallback.** The table-less mode (`symbol_tables: None` → `Mixed`) has no
  caller in `crates/` or `src/`, read 2026-12-12; it goes with the miss
  fallbacks (row SR-4a, §11).
- **The guarded helpers ask the case.** `emit_rc_inc_guarded`,
  `emit_rc_dec_guarded` and their one prologue (`emit_tag_skip_guard`) are
  reached only for `Mixed`. The prologue takes its bound from
  `SumRepr::TagOrBlock.tag_bound()`, evaluated at compile time as
  `heap::MIXED_TAG_BOUND`, the one place in
  the crate where a bound becomes an `iconst` for these helpers. The emitted
  shape, block order and polarity are unchanged, so a frame whose types keep
  their case emits identical CLIF.
- **Every consumer of the category is unchanged:** the plain helpers for
  `AlwaysHeap`, nothing for `NeverHeap`, the guarded ones for `Mixed`. That
  covers capture retains (`capture_rc`), Vec element retains, spark and
  curry captures, and the binary's result owner.
- **What moves.** A `Blocks` type that has a field-less constructor becomes
  `AlwaysHeap` and loses guards that could never fire on its blocks. `IO`
  becomes `AlwaysHeap` (§6). A type with no constructors becomes
  `AlwaysHeap`; it has no values.

## 4. Construction

One construct emitter serves every construction, as
[compile-to-module §2.6.1](compile-to-module.md#261-one-construct-operation-several-call-shapes)
states: `fn_as_value::emit_adt_construct_into`, which `FnCompiler::emit_adt_construct`
calls over the current body's builder. What it stores is a `Construct`, a
value that is either non-empty owned fields or a field-less constructor's
case, so an empty field list without a case cannot be expressed
([Principle 20](../arch/principles/20-model-invariants-by-representation.md)):

- **With fields:** `Construct::fields(&[Value; N])`. `N == 0` does not compile.
  The emitter allocates, stores the tag and the fields, and asks nothing. The
  IO node builders and the robust forms' success node use it with their own
  tags.
- **Without fields:** `Construct::fieldless(SumRepr)`. `fieldless_is_tag()`
  chooses `iconst tag` or the same allocation with zero fields,
  `HeapAdt::payload_size(0)`, storing the tag.
- **A field list of any length:** `Construct::of(&[Value], case)`
  takes a slice and reads the case only when the slice is empty, so a
  constructor call with no arguments is built by its case, never as a
  zero-field block by default.
- **The callers and where each finds the case.**
  - A field-less constructor in value position (`literals::fieldless_constructor`):
    it returns the type with the tag, both from the same `ctor_meta_at`
    fetch. `CtorValueShape` keeps its role, telling a field-less constructor
    from a callable one; its variant `Fieldless` says what it is, a
    constructor with no fields, and promises no tag.
  - A constructor call and a `ConstrADT` body: the result ADT of the node or
    the fetched constructor.
  - A robust primitive's failure (`vec_codegen::emit_failure`): `RobustSum`
    carries its sum's case beside the two tags, read once by `robust_sum_at`.
    `primitives/Option` is `TagOrBlock` under the policy, so its failure stays
    the tag.

## 5. Match

The match reads the scrutinee type's case once, where it reads the pattern
constructor today, and decides both pattern kinds from it:

- **A field-less pattern.** Under `Tags` the word is compared with the tag.
  Under `TagOrBlock` it is first tested below `tag_bound()`, then compared.
  Under `Blocks` the stored tag is loaded and compared, as for a pattern with
  fields.
- **A field-less arm's entry.** Under [uniform counting §4](uniform-counting.md#4-lowering-by-construct)
  the scrutinee is dropped at a field-less arm's entry. A tag owes nothing, so
  under `Tags` and `TagOrBlock` the arm emits nothing, as today. Under
  `Blocks` the matched value is a block, and the arm releases it with
  `emit_typed_rc_dec`, the release every other arm uses. Without this the
  block leaks once per match.
- **A pattern with fields.** Under `TagOrBlock` the word is first tested at or
  above `tag_bound()`; under `Blocks` the stored tag is loaded directly. A
  pattern with fields cannot occur on a `Tags` type, whose constructors have
  none; meeting one is a keying error.
- Each pre-test keeps today's comparison shape, so a `TagOrBlock` frame emits
  identical CLIF. The bound is the case's; the match holds no number.

## 6. Release: canonical glue and `IO`

**ADT glue.** `GlueShape::Adt` carries its type's `tag_bound()` beside its
constructor shapes, read from the case when the shape is built. The outer
guard is emitted when it is `Some`. Its comparison has the guarded helpers'
prologue shape today, block order included, so it calls that prologue rather
than keeping a third copy of the comparison. The field walk is unchanged: it
loads the stored tag and discharges only constructors with fields, so a
`Blocks` type's field-less block matches no arm and is freed. That is the
release row SR-3 expects for such a type, and platform releases reach it
through the same registry ([platform releases](platform-releases.md) §3).
A `Tags` type never reaches glue: it is `NeverHeap`, and every request,
the Vec element adapter's and each child field's included, passes
`request_if_owning`'s category filter.

**`IO` glue has no guard.** `emit_io_drop` compares the word with the
threshold before its decrement. It came in with S121 (`992cb595b`), when the
IO shape was split from the ADT shape, as a copy of the inline decrement's
prologue; no design stated a reason. The inline sites guard `IO` for a
different reason: `classify` reaches `IO`'s table entry, finds no constructor
and returns `Mixed`, so every inline retain of an `IO` value is guarded too
(the CLIF of a function that retains its `IO` parameter shows the
comparison). Neither guard has a value to skip:

- every `IO` value is a node built by `runtime/alloc`, a combinator intrinsic
  or a platform's `CLIO` constructor;
- the platform-return stamp already loads the returned node's tag with no
  guard ([non-concrete release §5.5](non-concrete-release-contract.md#55-the-platform-return-adoption-stamp));
- §9.2 measured no small word at the `IO` glue, and intrinsics measured none at
  its `IO` releases.

So `IO` is `AlwaysHeap` by identity (§1), and its glue's body is the
decrement and, at zero, the fence and the call to `runtime/free_io_node`. A small word reaching either is a fault at an
address below 1,040, which stops the program rather than skipping a count.

## 7. The `Pure` witness, per value

Row SR-6 makes the witness a fact of the value: `Owned(glue)` only over a
block ([intrinsics ownership and disposal §6.1](../intrinsics/ownership-and-disposal.md#61-the-pure-payload-witness--retain-on-force)).
The backend's two writers keep their places
([non-concrete release §5.3](non-concrete-release-contract.md#53-the-stamp--a-closed-set-of-two-writers)):
the `Pure` node emitter and the platform-return adoption stamp. Both derive
the word from one crate-private function of the payload's type and value:

| Payload's static type | Witness |
|---|---|
| `NeverHeap`: a scalar or a `Tags` type | `0`, as today |
| `AlwaysHeap`, including a `Blocks` type | the glue's address, as today |
| `Mixed`, a `TagOrBlock` type | `0` when the payload is below `tag_bound()`, unsigned; otherwise the glue's address: one comparison and a `select` |

- The emitter has the payload in hand. The adoption stamp loads field 0 of
  the returned node inside its `Pure` arm, after the tag test that licenses
  the store.
- The witness stays derived from the type, never passed in; the value only
  selects between the type's two answers.
- `bind`'s input disposer and `select`'s result disposer keep the type's glue:
  they are releases, and the glue holds its own guard.
- The node's words, size and the platform's `0` sentinel do not change, so no
  `ABI_VERSION` step is owed beyond row SR-3's. The cache step of §8 covers
  stamps in cached objects.
- **Build order** ([SR-6 condition 5](../arch/interfaces.md#the-intrinsics-reader-and-mints-rows-sr-5-to-sr-8)):
  this change and intrinsics' force without a skip are never built and run
  apart. A force without the skip reading an old stamp over a tag would
  retain at address 8.

## 8. Descriptors, the schema and the cache

**Descriptor.** `bake_adt` writes one `i32` after `single_match`: the type's
`SumRepr::code()`. The table becomes
`[n_ctors | single_match | case | CtorEntry[n_ctors]]`, the layout on
`DisplayDescriptor`'s rustdoc that intrinsics reads
([trace runtime §9](../intrinsics/trace-runtime.md#9-the-case-in-the-descriptor-and-the-traces-lists-rows-sr-5-sr-6)).
Today a type with no type definition bakes an `Adt` descriptor with no name
and no table, and the walker renders the bare word. That walker now has no
case to read the word by, so the miss becomes the baker's located refusal, as
its constructor and field reads already are. §9.1 saw none.

**Schema.** Each entry's case is one decimal atom between the key and the
constructors, `SumRepr::code()` of the entry's head type
([platform design §6.2](../platform/platform.md#62-what-the-schema-says-about-a-types-case)).
The layout hash is computed over that text, so every platform's hash changes
once and each in-repo schema is regenerated at the REPL in Phase 5.
`tests/platform_schema_roundtrip.rs` pins the generator to the parser.

**Cache.** `CACHE_SCHEMA_VERSION` steps once, 43 to 44, in the change-set
that makes §3–§8 true. That single change-set covers what a cached object can
carry wrongly: a descriptor without the case word, a field-less constructor of
a `Blocks` type built as a tag, and a `Pure` witness stamped by type. Under
[module caching §14.2](module-caching.md) the pinned value in
`cache/serialize/tests.rs` moves with it. The inline limit is policy: revising
it steps `CACHE_SCHEMA_VERSION` again (row SR-3b).

## 9. Measurements

Both were taken in the design window on the debug build of `main` `43a34ad3`,
whose backend source is unchanged since that commit. The `gdb` scripts and raw
tallies are scratch, not repository evidence.

### 9.1 Can `sum_repr` refuse a type the backend classifies today?

*Method.* `gdb` broke, without stopping, at the entry of
`HeapCategory::classify_adt` and `is_mixed_adt`, decoded the type from the
argument registers, and broke at each fallback: no table, no constructor list,
and, by counting resolved constructors against the list's length, a list with
none or only some resolved. It broke at the descriptor baker's missing-type
arm and the schema walk's skip. The corpus: the 41 learning-sequence
programs (cold `--run`, the scripted inputs of `examples/AGENTS.md`), the
exemplar's `smoke.cl` and `tests.cl` with the standard library, and four probes: an enum with an `Option`-shaped type, an `IO`
value retained twice, and the 1,025-constructor type of the failing cells,
matched and released.

*Result.* 4,448 classifications of 57 types and 1,540 `is_mixed_adt` calls.

| Fallback | Hits |
|---|---:|
| No table for the type's module | 0 |
| No constructor list | 0 |
| A list with some or all constructors unresolved | 0 |
| A list with no constructors: `primitives/IO`, answered `Mixed` | 32 |
| `Vec` by bare name, before any lookup | 498 |
| `is_mixed_adt` with no constructor list | 0 |
| Descriptor for a type with no type definition | 0 |
| Schema walk skipping a type | 0 |

*Reading.* No type the backend classifies today makes `sum_repr` refuse. The
two arms that did fire are not misses: they are the two ABI-layout types,
which §1 identifies before the case is read. The instrument's live arms fired
530 times. Its miss arms are line breakpoints of the same kind and were not
proven against a planted miss.

*Limits.* `sum_repr` also refuses a constructor recorded as another type's.
The instrument cannot read that field without debug information, so this
check was not measured. Glue's `ctor_shapes` already refuses a constructor
whose result type is another type, for every owning type it releases. The
schema skip was reached only by platforms the corpus loads, and the trace
baker only by example 38 and the exemplar.

### 9.2 Does a small word reach the `IO` glue?

*Method.* Each corpus program of §9.1 and the probes were linked with
`--link`, and `gdb` broke, without stopping, at every `__cranelisp_drop_*`
symbol in the executable, counting calls and arguments below 1,024 per glue
function. Glue in a linked executable is the same CLIF the JIT runs
([JIT/object convergence](jit-object-convergence.md)).

*Result.* 47 programs, 393,453 glue calls.

| Glue | Calls | Words below 1,024 |
|---|---:|---:|
| `drop<IO T>`, every `T` | 20 | 0 |
| The glue functions that met a tag, all of `TagOrBlock` types: `Option Int` (three programs), `SList` of `Trace`, `String` and `Sexp`, a user `MaybeInt`, the exemplar's `SolveResult` | 80 | 34 |
| Every other glue function | 393,353 | 0 |

Every program exited with the same status linked as under `--run` in §9.1.

*Reading.* The positive leg is the 34 tags at `TagOrBlock` glues, where the
guard stays. `IO` glue saw none. Intrinsics measured none among 326
`consume_io_tree` and 143 `dec_shallow_io` calls
([ownership and disposal §2.1.4](../intrinsics/ownership-and-disposal.md#214-measurement-no-small-word-reaches-a-removed-test)).
An `IO` reference that a guarded inline retain counts is released by one of
those paths, so a small `IO` word would have appeared there.

*Limits.* Inline retains are not visible to this instrument. That claim rests
on the pairing above, and its falsifier is §12's.

## 10. Sites the compiler will not find after row SR-2

Row SR-2 makes every site that names the threshold stop compiling: the
threshold's alias in `heap.rs`, the prologue, the glue's outer guard and
`emit_io_drop`, the match's two pre-tests and `test_support`'s threshold read.
These sites assumed a case without naming the threshold, so they would have
compiled unchanged; each was converted by this list. `review` compares the
list with source.

| Site | Assumption it holds |
|---|---|
| `heap::HeapCategory::classify_adt`, `classify_from_ctor_names` | mixed-ness from field counts; `Mixed` on a miss or on no constructor; `Vec` by bare name |
| `heap::is_mixed_adt` | mixed-ness from field counts; "not mixed" on a miss |
| `crates/cranelisp-backend/src/schema.rs::abi_layout_args` | `Vec` by bare name |
| `crates/cranelisp-backend/src/schema.rs::Rendered::field_type`, `Vec` arm | `Vec` by bare name |
| `compiler/trace_codegen.rs::bake_descriptor`, the `Vec`-or-ADT choice | `Vec` by bare name |
| `compiler/control_flow/par_bind.rs`, the binders' payload type in the `par` body | `IO` by bare name; becomes `ConcreteType::result_root` |
| `drop_glue::GlueShape::guard_nullary` | a guard whenever a field-less constructor exists |
| `compiler/apply.rs::emit_adt_construct`, field-less arm | a field-less constructor is a tag |
| `compiler/control_flow/fn_as_value.rs::emit_adt_construct_into`, field-less arm | the same |
| `compiler/literals.rs::fieldless_constructor` and `context::CtorValueShape::Fieldless` (renamed by `dev` from `nullary_constructor_tag` and `BareTag`) | a field-less constructor's value is its tag |
| `compiler/apply.rs::compile_constr_adt` and the constructor-call arm | the same, through the emitter |
| `compiler/vec_codegen.rs::emit_failure` and `context::RobustSum` | the failure value is the bare tag |
| `compiler/match_codegen.rs::compile_nullary_pattern`, non-mixed arm | the word is compared with the tag |
| `compiler/match_codegen.rs::compile_nullary_pattern`, body entry | a matched field-less value owes nothing |
| `compiler/match_codegen.rs::emit_data_pattern_tag_check`, non-mixed arm | no word of the type is a tag |
| `compiler/io_nodes.rs::emit_pure_node` and `compiler/apply.rs::stamp_platform_return` | the witness is the type's |
| `compiler/trace_codegen.rs::bake_adt` | the table has no case word; a missing type bakes an empty descriptor |
| `crates/cranelisp-backend/src/schema.rs::emit_schema_body` | an entry has no case atom |
| `cache::CACHE_SCHEMA_VERSION` and its pin in `cache/serialize/tests.rs` | the cached format is unchanged |

Rustdoc and comments that describe the threshold, such as
`CtorValueShape`'s, `HeapCategory`'s and the literal tests' heap-pointer
check, change with the code they describe.

## 11. Public lines

- **Within the approved rows.** `CACHE_SCHEMA_VERSION`'s value (row SR-4);
  the meaning of `generate_schema` and `compute_layout_hash`, whose text gains
  the case (rows SR-3 and SR-4). No other line changes.
- **Row SR-4a, approved by `arch` on 2026-12-12**
  ([the backend's classifier](../arch/interfaces.md#the-backends-classifier-row-sr-4a)):
  `HeapCategory::classify` becomes
  `pub fn classify<C, L>(&ConcreteType, &DashMap<ModuleFullPath, SymbolTable<C, L>>) -> Option<HeapCategory>`,
  replacing the form that took `Option<&DashMap<…>>` and returned a category
  on every input. Backend −1 +1.
  - Its rustdoc states that `None` is given only for an ADT whose case
    `sum_repr` refuses; every other type has a category. `Mixed` means a
    `TagOrBlock` type and nothing else, and `primitives/Vec` and
    `primitives/IO` are `AlwaysHeap` by fully qualified identity.
  - The binary's two callers in `src/result_owner.rs` report the refusal
    through the error they already return; the backend's own callers map it
    to a located keying-drift error at their span. One function serves both.
  - The +0 alternative, a panic behind the unchanged line, was declined.

## 12. Evidence, grades and golden acceptance

**Module cells, for `qa` to allocate**, each with its discriminating control:

| Submodule | Cell |
|---|---|
| `heap` | Each case's category; `Vec` and `IO` `AlwaysHeap`; a user type named `Vec` takes its own case; a refused type refused, with a resolved control |
| `compiler/apply` (construction) | A `Blocks` type's field-less value is a block whose stored tag is the constructor's; a `TagOrBlock` field-less value is the tag |
| `compiler/vec_codegen` | A robust form whose sum is `Blocks` returns a block for its failure; `Option`'s stays the tag |
| `compiler/match_codegen` | A `Blocks` field-less pattern selects its arm by the stored tag, and the arm's release balances allocation; `Tags` and `TagOrBlock` arms unchanged |
| `drop_glue` | `Blocks` glue has no guard and frees a field-less block; `TagOrBlock` glue keeps the guard; `IO` glue has none |
| `compiler/io_nodes`, `compiler/apply` | A `TagOrBlock` payload stamped once as a tag (`0`) and once as a block (glue), at both writers (SR-6 condition 4); the existing two-writer census still passes |
| `compiler/trace_codegen` | The case word under each code; a type with no definition refused; a user type named `Vec` bakes an ADT descriptor (`a_user_type_named_vec_bakes_an_adt_neg`) |
| `schema` | Each entry's atom; the roundtrip with the platform parser; a user `Vec` field renders as its type's name (`a_user_vec_field_renders_as_its_type_name_neg`) |
| `compiler/control_flow/fn_as_value` | An empty field list is built by its case, never as a zero-field block by default (`an_empty_field_list_is_built_by_its_case_neg`) |

End to end, the first three cells of `tests/generic_ctor_tag_threshold.rs`
and their link legs turn green.

**Grades.**

| Claim | Grade |
|---|---|
| No backend site compares a word with a number of its own | *Structural* once row SR-2 lands: the bound is reachable only as `tag_bound()` |
| A decision about tag or block reads the type's case | *Structural by convergence* for each converted site; the §10 list is the residual until `review` has compared it with source. Falsifier: a `Blocks` cell of `tests/generic_ctor_tag_threshold.rs` failing |
| A refused case is never answered by a default | *Structural*: no site holds a fallback category |
| `sum_repr` does not refuse a type the backend reaches | *Asserted, with a named falsifier,* backed by §9.1's one-off measurement. Falsifier: a keying-drift codegen error naming a type's case. A refusal cannot pass silently, because no site holds a fallback |
| No `IO` word is a tag | *Asserted, with a named falsifier,* backed by §9.2's one-off measurement at the glue and intrinsics' at its `IO` releases. Falsifier: a fault at an address below 1,040 in an emitted retain or release of an `IO` value; it stops the program, never skips a count |

**Golden acceptance.** `tests/scripts/clif_golden.sh diff` is attributed when
every changed frame handles an `IO` value (guards removed), a `Pure` payload of
a `TagOrBlock` type (the stamp's comparison and select), or a value of a type
whose case moved from `Mixed` to `Blocks`. Descriptor and schema bytes are
data, outside the lane. Any other frame's diff is unattributed and blocks.

## 13. Potential extensions, with triggers

| Extension | Trigger |
|---|---|
| Reading each type's case once per compilation rather than at each decision | a profile in which `sum_repr` is a material share of compile time, likely only for types with very many constructors |
| A shared, never-counted block for each field-less constructor of a `Blocks` type, so it does not allocate | a workload where those allocations are material; the runtime has no uncounted block today ([S129 review §9 D1](../../sprints/s129-architecture-review.md#d1-a-type-with-both-kinds-whose-field-less-tags-do-not-fit)) |
| A switch-based match on a `Tags` type | a profile of a match on a type with many constructors |
