# Sum-type words in the binary

**Owner:** `design`, narrow-deployed to the binary (`src/`). Subordinate to
[int.md](int.md).

**Status:** built and current (S129). It is the binary's side of rows SR-1
to SR-8 and SR-4a in
[the public-API batch record](../arch/interfaces.md#approved-changes-not-yet-in-source-s124).
The representation contract is
[S129 review §2](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/s129-architecture-review.md#2-the-representation),
approved by the user on 2026-12-12; the defect is
[ACT-1141](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/actions/ACT-1141-the-type-decides-tag-or-block.md).

## Overview

Whether a word of a sum type is a tag or a block is a fact of its type.
`cranelisp-types` derives it as the type's case, `SumRepr`. The binary holds
no bound and no copy of the comparison. Every site that reads or builds a
sum-type word asks the case, and every other site decides from the value's
type that the word is a block:

| § | Topic |
|---|---|
| 1 | The rule and the kinds of site |
| 2 | Each reader and producer |
| 3 | The `to_owned` sites, for `review` (SR-6 condition 1) |
| 4 | The result owner's classifier (row SR-4a) |
| 5 | Bootstrap registration against the types constants (row SR-7) |
| 6 | Platform load with an unparseable schema (row SR-3c) |
| 7 | Regenerating an in-repo schema at the REPL |
| 8 | Sites the compiler will not find after row SR-2 |
| 9 | Public lines |
| 10 | Evidence and grades |

## Open questions

None for `arch`. The binary needs no public line beyond the approved rows (§9).

## 1. The rule and the kinds of site

Each binary site falls into one of three kinds:

- **A sum type known by name.** `macros/SList` through `SLIST_REPR`, and
  `primitives/Option` through `OPTION_REPR` with `TAG_NONE` and `TAG_SOME`.
  The site asks the constant.
- **A sum type known only from the session's tables.** The REPL display reads
  `sum_repr(table, type)` from the table of the type's own module. A refusal
  is reported. It never chooses a case.
- **A value whose type is never a tag.** `String`, `primitives/Vec`, closures,
  `IO` and `macros/Sexp`. All eight of `Sexp`'s constructors have fields, so
  `Sexp` is `Blocks` under every policy, as `SumRepr` states. The site tests
  nothing.

A word is read through `Borrowed::classify(repr)`. It answers
`SumWord::Tag(tag)` or `SumWord::Block` and reads the word unsigned
([intrinsics ownership and disposal §2.1](../intrinsics/ownership-and-disposal.md#21-the-tag-or-block-test)).
A block's constructor comes from its stored tag. That is also how a
field-less constructor of a `Blocks` type is read: as a block with no
fields. A reader that dispatches on the stored tag is correct in every case
without asking which case applies.

## 2. Each reader and producer

| Site | The word | Decided by |
|---|---|---|
| `src/display.rs::push_adt_value_form` | a value of any user or built-in ADT except `Vec` and `IO`, which are routed first | the case from `recorded_sum_type`, which reads the type definition and `sum_repr` from the type's own module table, then `classify`. `Tag(t)` names the constructor with tag `t`. `Block` goes to the heap reader. With no recorded case it renders `<unrecorded-type:{module/Type}>` and reads no word |
| `src/display.rs::push_adt_heap_value` | a block | the stored tag. A constructor with no fields is a legitimate block of a `Blocks` type and displays as `Type.Ctor` |
| `src/display.rs::push_vec_elements` | a `Vec` | its type: a block, with no word test, then its length and data pointer |
| `src/display.rs::push_field_value`, `String` arm | a `String` | its type: a block, with no word test and no invalid-string rendering, as in intrinsics' trace formatter |
| `src/marshal.rs::take_clause_result` | a clause result: `Sexp` | its type: a block. No small-word refusal; `InvalidClauseResult` has the one variant `TooDeep` |
| `src/marshal.rs::Unmarshal::read` and `read_node` | a `Sexp` | its type: the stored tag is read unconditionally |
| `src/marshal.rs::Unmarshal::read_slist` | an `(SList Sexp)` | `classify(SLIST_REPR)` for the tag, or the stored tag of a block; `TAG_SNIL` ends the walk and `TAG_SCONS` is read, as primitives' list reader does ([primitives §2.7](../primitives/primitives.md#27-sum-type-words)) |
| `src/marshal.rs::empty_slist(repr)` | the empty list it produces | `repr.fieldless_is_tag()`: the tag `TAG_SNIL`, or a block with no fields that stores `TAG_SNIL`. `build_runtime_slist` calls it with `SLIST_REPR` |
| `src/marshal.rs::alloc_sexp_cell`, `alloc_sexp_pair`, `alloc_scons` | blocks with fields | nothing to ask |
| `src/session_v4/test_runner/run.rs::observe` | a test's `(Option String)` result | `classify(OPTION_REPR)` for the tag, or the stored tag of a block. `TAG_NONE` passes; `TAG_SOME` fails with the reason read from field 0; any other tag is an invariant violation |
| `src/session_v4/test_runner.rs::alloc_heap_adt` | `discover-tests`' `Pair` | a product, so a block with fields; nothing to ask |

The binary holds no copy of the word comparison: the only comparison is
`SumRepr::classify`, reached through `Borrowed::classify`.

- **The test runner reads `OPTION_REPR`, not `sum_repr`** (SR-7's question).
  The test's scheme is exactly `(Fn [] (Option String))`, so the type is
  known by name. The constant needs no table lookup and has no refusal
  path. §5 measures that it agrees with the registered type.
- **The display keeps one miss arm.** A missing type definition and a refused
  case both mean that the type is not recorded in its own module's table.
  `recorded_sum_type` answers both as absent, and one marker,
  `<unrecorded-type:{module/Type}>`, serves both. Neither guesses a case.
- **The empty-list producer takes the case as a parameter,** so its block arm
  has a unit test even though `SList` is `TagOrBlock` in-repo and no program
  reaches that arm.
- **`marshal.rs`'s raw layout helpers are unchanged.** They read and write
  blocks at `HeapAdt` offsets. Rule 5 of
  [macro-turn ownership](macro-turn-ownership.md#rule-5--srcmarshalrs-owns-no-rc-primitive)
  still holds.

**There is no macro-result refusal of a small word.** The clause ABI declares a `Sexp` result,
and every value of `Sexp` is a block. So no well-typed clause can return a
small word, and the check never fires. Intrinsics measured its 226 calls in
the corpus and found no small word
([ownership and disposal §2.1.6](../intrinsics/ownership-and-disposal.md#216-what-the-neighbours-need-from-this-design)).
A refusal would repeat a decision that `SumRepr` already guarantees. The
result path is adoption, the unmarshalling copy, the depth refusal and one
`consume_sexp`.

## 3. The `to_owned` sites, for `review`

Row SR-6 condition 1 requires that the binary list its `Borrowed::to_owned`
sites with the type each holds. `Borrowed::to_owned` requires a block.
The binary has no sum-typed mint, so it calls no `to_owned_as`.

| Site | The word | Its type | Mint |
|---|---|---|---|
| `src/marshal.rs::marshal_clause_call`, the `hold` closure | an argument symbol's name | `String` | `to_owned` |
| `src/marshal.rs` tests, `held_call`'s probes (test-only) | the same names | `String` | `to_owned` |
| `src/marshal.rs` tests, `held_argument_names_are_released_once_on_success` (test-only) | field 0 of the argument list's first `SCons` | `Sexp` | `to_owned` |

Production source has one site; the other two are in `src/marshal.rs`'s
`#[cfg(test)]` module. The list covers `src/` and
`crates/cranelisp-exe-bundle/src/`; the other `to_owned()` calls there are
Rust's `str` and `OsStr` methods. `review` compared it with source in S129
and found no important finding.

Other adoption and release sites, listed for completeness:

- **`Owned::from_abi`** adopts a clause result (`Sexp`) and each fresh block.
  The empty list is adopted inside its producer. `from_abi` keeps "or a tag"
  ([§2.1.2](../intrinsics/ownership-and-disposal.md#212-the-rc-split-row-sr-6)).
- **`rc::consume_shallow`** releases only held `String` names, including the
  test probes.
- **`drop::consume_sexp` and `drop::consume_slist`** release `Sexp` blocks
  and `SList` values. Intrinsics decides the latter through `SLIST_REPR`.

## 4. The result owner's classifier (row SR-4a)

`HeapCategory::classify` takes the tables by reference and returns
`Option<HeapCategory>`
([row SR-4a](../arch/interfaces.md#the-backends-classifier-row-sr-4a)).

- **Both production callers report a refusal through one function.**
  `ReleasePlan::new` and `startup_result_exit` (`src/result_owner.rs`) call
  the private `classify_result`. It passes the tables and turns `None` into a
  located invariant error naming the module and the type, of the kind each
  caller already returns for a release key it cannot obtain. A refusal is
  never read as a category.
- **The arms are unchanged.** `NeverHeap` is inert and asks for no target.
  `AlwaysHeap` and `Mixed` take the owning arm. The match stays exhaustive.
- **What the categories mean for the binary.** `Mixed` means exactly a
  `TagOrBlock` type. `primitives/IO` is `AlwaysHeap`, and `result_root` strips
  one `IO` before classification in any case; both categories own. A user type named `Vec` takes its own case. A `Blocks` type with a
  field-less constructor is `AlwaysHeap`, and its glue frees a field-less
  block ([backend sum representation §6](../backend/sum-representation.md#6-release-canonical-glue-and-io)).
- **The unit test `mixed_category_adt_is_owning_not_inert`** expects
  `Some(Mixed)` for its `TagOrBlock` fixture. Its claim stands: a `Mixed`
  result owns, and the glue decides a tag from a block.

[Result owner §1.1](result-owner.md#11-classification-is-a-shared-predicate-not-an-absence-test)
states the contract.

## 5. Bootstrap registration against the types constants

`src/bootstrap.rs` registers `primitives/Option` and `macros/SList` and
`macros/Sexp` by constructor position. `cranelisp-types` holds those types'
cases and tags as constants, which the binary, primitives and intrinsics
read. Agreement between the two is not structural: registration numbers
constructors by position, and the constants are written by hand.

- **The order stays,** and so do the registration helpers. Reordering a
  constructor list changes a tag that compiled code, stored descriptors and
  marshal constants already hold.
- **Bootstrap unit tests measure agreement** (rows SR-7 and SR-1): the three
  `registered_*_agrees_with_its_mirror` tests in `src/bootstrap.rs`. After
  bootstrap they check three things:
  - `sum_repr` of `primitives/Option` equals `OPTION_REPR`, and the tags of
    `None` and `Some` equal `TAG_NONE` and `TAG_SOME`;
  - `sum_repr` of `macros/SList` equals `SLIST_REPR`, and the tags of `SNil`
    and `SCons` equal `TAG_SNIL` and `TAG_SCONS`;
  - `sum_repr` of `macros/Sexp` is `Blocks`, and each constructor's tag
    equals its `TAG_SEXP_*` constant.

  The third check measures the premise that §2 builds on: no macro-result
  refusal and no small-word test in the reader. Each test caught a planted
  swap of two constructors in its registration.
- *Declined: registering with explicit tags.* Registration goes through the
  types crate's positional numbering. An explicit-tag path would be a public
  line, and its only use would be to protect three bootstrap lists that one
  test already measures.

## 6. Platform load with an unparseable schema

Under row SR-3c, `declare_platform!`'s entry installs no schema when the
embedded text does not parse, and loading continues. The binary has no source
of its own for this.

- **The load order puts the gate after the parse.** `load_platform_dll`
  (`src/platform.rs`) reads the stamp, then calls the entry (which parses),
  and then reads the layout-hash export. The entry returns on a parse
  failure, and the layout-hash gate
  ([io integration §2.5](io-integration.md#25-layout-hash-gate)) decides.
  The hash is computed from the bytes at build time, so it exists whether or
  not the text parses.
- **The REPL warns and loads.** A text that no longer parses was generated
  under an earlier grammar, so its hash is stale. The REPL prints the existing warning, which names
  `/platform-schema <name>` and the rebuild, and loads the platform. That
  remedy covers both causes. `/platform-schema` then works, because it needs
  only the loaded platform's table.
- **`--run`, `--link` and a linked start refuse** with
  `PlatformError::LayoutHashMismatch`, as for any stale artifact.
- **A loaded platform with no schema** ends the process at its first `CLAdt`
  operation, with the no-schema remedy. That is the platform's behaviour, not
  the binary's ([platform §4.5](../platform/platform.md#45-adt-words-a-tag-or-a-block)).
- **Residual, accepted:** the gate accepts an empty host hash. A platform
  whose signatures reach no ADT, and which embeds an unparseable text, loads
  with no schema in every mode. Such a platform has no ADT value to read, so
  no operation reaches the missing schema.

## 7. Regenerating an in-repo schema at the REPL

The three embedded schemas, the
[adt-probe](../../platforms/adt-probe/src/probe.platform-schema),
[shapes](../../platforms/shapes/src/shapes.platform-schema) and
[web](../../exemplar/platforms/web/src/web.platform-schema) artifacts, are
regenerated with no hand edit to the generated text. S129 regenerated all
three this way when the schema gained the case atom
([S129 sequencing](../arch/interfaces.md#the-platform-wrapper-at-abi-14-rows-sr-3a-to-sr-3c)).

1. Rebuild the platform with its current text. The build-time key scan
   reads only each entry's first token, so a stale text builds
   ([platform §6.2](../platform/platform.md#62-what-the-schema-says-about-a-types-case)).
2. In a scratch project, put the platform's type module beside an entry
   module that holds only `(platform <name>)`. Pipe `/platform-schema <name>`
   into the REPL with `CRANELISP_PLATFORM_PATH` set to the build's target
   directory. Pass `--no-color --no-cache --no-agent`. A stale text makes
   the load warn on stderr (§6).
3. Take stdout from the `;; layout-hash:` text on the first prompt line up to
   the line before the next prompt. That text is the generated region.
4. In the committed file, replace everything from its `;; layout-hash:` line
   to the end with that region. The comment preamble that `shapes` and `web`
   carry above the header is the author's text. The hash does not cover it,
   and it stays.
5. Rebuild the platform. `--run` now passes the gate.

*Measured* (debug build, 2026-12-12, ABI 13, before the case atom existed):

- **Positive leg.** Steps 2–3 reproduce the generated region of all three
  committed files byte for byte: `shapes` 4 lines, `adt-probe` 1,048 and
  `web` 10.
- **Negative leg.** A third field added to `shapes/Rectangle` produces a
  different hash and body, and the load prints the mismatch warning on stderr.

The script and its output are scratch, not repository evidence. The probe
used a fully qualified copy of `shapes.cl`, as the e2e fixtures do, because
the scratch project has no prelude.

*Potential extension:* `/platform-schema` writing the artifact to a named
file, so that no output has to be cut from REPL stdout. That is a REPL
surface change, which `spec` owns. Its trigger is a regeneration that this
cut gets wrong, or an author reporting that the cut is a barrier.

## 8. Sites the compiler will not find after row SR-2

Rows SR-2 and SR-5 make every site that names the threshold or
`Owned::is_nullary_tag` fail to compile. The sites below assumed a case
without naming either, so the compiler could not find them; each was converted
by this list, which `review` compared with source in S129 (no important
finding).

| Site | The assumption it held | As built |
|---|---|---|
| `src/marshal.rs::build_runtime_slist` | the empty list is the word `TAG_SNIL` | calls `empty_slist(SLIST_REPR)` |
| `src/marshal.rs` tests, `a_refused_clause_result_is_released_without_recursing_per_level` | the same | builds its empty lists through `empty_slist` |
| `src/marshal.rs` tests, the empty-list assertion | the same | asserts through `classify(SLIST_REPR)`; `empty_slist_follows_the_case` covers the block arm under `SumRepr::Blocks` |
| `src/marshal.rs` tests, `collect_cell_rcs` and `collect_slist_rcs` | a small word is not a cell | read `Sexp` and `String` as blocks, and `SList` through `SLIST_REPR` |
| `src/marshal.rs` tests, `held_argument_names_are_released_once_on_a_refused_result` | a clause can return `TAG_SNIL` | rebased on a result refused as too deep; it still proves that the held names are released on a refused result |
| `src/display.rs` tests, `builtin_vec_displays_as_vector` | a `Vec` can be the word 0 | displays a real empty `Vec` |
| `src/result_owner.rs`, the owning arm's comment and `mixed_category_adt_is_owning_not_inert` | cited the backend's removed glue guard | state that the glue decides a tag from a block (§4) |

## 9. Public lines

The binary is a binary crate with no public API baseline. It adds consumer
edges that the approved rows already name:

- `sum_repr`, `SumRepr`, `SumWord` and `SLIST_REPR` (row SR-1);
- `OPTION_REPR`, `TAG_NONE` and `TAG_SOME` (row SR-7);
- `Borrowed::classify` (row SR-5);
- the changed line of `HeapCategory::classify` (row SR-4a).

The binary has no consumer edge on the removed threshold constant (row SR-2)
and on `Owned::is_nullary_tag` (row SR-5). It adds no stamp between the
compiler and the runtime archive (row SR-8). `src/exe.rs::find_bundle_lib` is
unchanged. [ACT-1143](../../sprints/actions/ACT-1143-linked-runtime-archive-not-stamped-against-the-compiler.md)
carries the residual.

## 10. Evidence and grades

**Module cells,** each with its discriminating control:

| Module | Cell |
|---|---|
| `display` | A `Tags` value at tag 1,024 displays its constructor; a `Blocks` field-less block displays `Type.Ctor`; a `TagOrBlock` tag and block display as today; a refused case renders the marker and reads no word |
| `marshal` | The empty-list producer under `SumRepr::Blocks` returns a block whose stored tag is `TAG_SNIL`, which `read_slist` reads as empty and `consume_slist` frees, so allocation balances; under `SLIST_REPR` it returns the tag |
| `marshal` | `read_slist` ends on a block stored with `TAG_SNIL` |
| `test_runner::run` | `observe` passes a `None` tag and a `None` block, and fails a `Some` with its reason |
| `result_owner` | A refused `classify` is the located error, and no target is resolved |
| `bootstrap` | §5's agreement test, with its planted swap |

End to end, `fieldless_generic_constructor_at_1024_displays_repl` in
`tests/generic_ctor_tag_threshold.rs` observes the display, with its 1,023
control. The cells and their acceptance are condition 59 and 61 of
[the S129 evidence delta](../../tests/plan/s129-evidence-delta.md#143-adequacy).

**Grades.**

| Claim | Grade |
|---|---|
| No binary site compares a word with a bound | *Structural:* the threshold is private to `cranelisp-types` (row SR-2), and `Owned::is_nullary_tag` is gone (row SR-5) |
| A sum-type word is read as its type's case says | *Structural by convergence* for each converted site. §8's list, compared with source by `review`, is the residual: a new site that assumes a case without naming the threshold is not stopped by the compiler |
| The registered `Option`, `SList` and `Sexp` agree with the types constants | *Measured* by §5's tests, each proven to detect by its planted swap |
| A `String`, `Vec` or `Sexp` word reaching the binary is a block | *Asserted, with a named falsifier,* backed by intrinsics' measurement at the matching sites. Falsifier: a fault at an address below 1,040 in the REPL display or the macro unmarshaller. A tag there stops the program; it is never misrendered silently |
| A refused case is never answered by a default | *Structural:* the display's miss arm and the result owner's error hold no category or case |
