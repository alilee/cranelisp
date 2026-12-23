# S129 evidence delta

> **Owner:** `qa`. **Readers:** `test`, for the one dispatch of §5; `dev` and
> `arch`, for the module evidence of §6; `sprint`, for the readiness position
> of §9 and the handoffs of §10; `design`, for the two answers of §9.2; the
> user, for the residuals of §9.3.
> **Authority:** the [S129 sprint plan](../../sprints/archive/sprint-129.md), Scope and
> Notes, with user decisions D1 to D4; spec
> [§4.2.1](../../spec/04-expressions.md#421-constructor-references),
> [§5.2.3](../../spec/05-definitions.md#523-enum-all-nullary),
> [§12.1.4](../../spec/12-runtime.md#1214-algebraic-data-types) and
> [appendix C §C.6.2](../../spec/appendix-c-nfr.md#c62-allocation-pressure) as
> reworded under D1; the
> [architecture review](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/s129-architecture-review.md) §2 to §5
> and §7; rows SR-1 to SR-8, SR-3a to SR-3c, SR-4a and UI-1 of the
> [row record](../../design/arch/interfaces.md#approved-changes-not-yet-in-source-s124);
> register row R25 of the
> [safety register](../../design/arch/safety-invariants.md#4-the-foundational-invariant-register);
> [platform design](../../design/platform/platform.md) §4.3, §4.5, §4.6 and
> §6.2; [ownership and disposal](../../design/intrinsics/ownership-and-disposal.md)
> §2.1 and §6.1; [trace runtime](../../design/intrinsics/trace-runtime.md) §9;
> [primitives](../../design/primitives/primitives.md) §2.7 and §5;
> [backend sum representation](../../design/backend/sum-representation.md);
> [sum-type words in the binary](../../design/int/sum-type-words.md);
> [ACT-1141](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/actions/ACT-1141-the-type-decides-tag-or-block.md);
> the types audit's finding R4 ([S128 types audit](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/audits/cranelisp-types-s128.md)); the
> [S128 close run](s128-evidence-delta.md#20-phase-6b-the-acceptance-run-on-the-final-tree).
> **Checkpoint:** `main` at `43a34ad3` plus the uncommitted Phase 3 tree,
> 2026-12-12. Source differs from the commit only in `cranelisp-types` (rows
> SR-1 and SR-7, additive). No suite was run: the baseline is the S128 close
> run. `qa` ran the `cranelisp-types` lib tier (355 run, 355 passed), the ten
> cells of `tests/generic_ctor_tag_threshold.rs` (4 passed, 6 failed, the six
> of [S128 §19.3](s128-evidence-delta.md#193-the-red-set-of-the-close-run))
> and `cargo clippy -p cranelisp-types --all-targets` (five warnings). `qa`
> probed the debug binary of that tree in a scratch directory with an empty
> prelude (§5.2, "now" column). Each probe is a single-shot reading.
> Everything else was read from the files named. §12 records the Wave 1
> acceptance and the run it rests on; §13 records the full run on the migrated
> tree; §14 records the acceptance run on the final tree, the adequacy verdict
> and the restored annotations; §15 records the Phase 6b intake of two
> exemplar findings and condition 64; §16 records three further Phase 6b
> leads and conditions 65 to 67; §17 records the user's rulings on them, the
> acceptance of the four intake cells and the carries; §18 records the Phase
> 6b acceptance run on the final tree, the adequacy verdict for conditions 64
> to 67, the class of L-3, and the intake of three admission leads with
> condition 68; §19 records the user's rulings on those leads and on the agent
> submit, conditions 68 to 71 as allocated, the one `test` dispatch for them,
> the acceptance of its cells, the intake of a review finding and three
> design leads on the delivered fix, and the re-check; §20 records the user's
> Phase 7 rulings and condition 72 as allocated for one `test` cell; §21 is
> the close summary, with the cell's acceptance at §20.5.

This is the settled delta for one `test` dispatch and for the module evidence
of each Phase 5 step. Conditions continue the S128 numbering. Each carries its
class: **acceptance**, **safety fence**, **diagnostic observer** or
**maintenance**.

Three words are used as the review defines them. A sum type's **case** is its
`SumRepr`: `Tags`, `Blocks` or `TagOrBlock`. A type **fits** when it has both
kinds of constructor and every field-less tag is in the inline range. A type
that has both kinds and does not fit is **unfit**, and is held as blocks.

## 1. Opening state

The baseline is 9,918 run, 23 failed.

| Reds | Grade | S129 |
|---|---|---|
| 6: the cells of `tests/generic_ctor_tag_threshold.rs` under ACT-1141 | A: a crash on a valid program | fixed; settling-target item 1 |
| 17: the carries of [S128 §17.2](s128-evidence-delta.md#172-every-red-traced) | as carried | excluded |

Two changes of behaviour have no failing test today:

- **A platform whose embedded schema does not parse cannot load in any mode**
  (row SR-3c). Cells N23 and N24 hold it.
- **`Type::unwrap_io` returns the first argument of any type with arguments**
  (row UI-1, §7). No program reaches it; `arch`'s module test holds it.

## 2. Risks, most harmful first

| # | Risk | Harm | Condition |
|---|---|---|---|
| 1 | A producer or reader decides from the word, or from a rule of its own, where the type's case says otherwise | A tag read as a block or a block compared as a tag: a wild read or write, or the wrong arm taken | 59 |
| 2 | The force of a `Pure` node retains a tag, or does not retain a block | A write at address 8; or a payload freed while the node still yields it | 60 |
| 3 | A block-only operation receives a tag once its skip is removed | A fault below address 1,040. It stops the program; it cannot pass silently | 60 |
| 4 | A field-less value held as a block is not released where a tag owed nothing, or is released twice | A leak for each match of an unfit type; or a double free | 59 |
| 5 | The constants Rust code mirrors (`OPTION_REPR`, `SLIST_REPR`, the tags) disagree with the binary's registration | Every `Option` or list built in Rust is misread by emitted code | 61 |
| 6 | `CLAdt::construct` builds a block whose size is not its constructor's | The host's release reads past the block, or leaks the extra fields | 59, module |
| 7 | A field-less constructor of a type that fits allocates | Appendix C §C.6.2 is broken and every result stays right, so nothing else reports it | 59 |
| 8 | A platform built before a schema grammar change cannot load, so its author cannot regenerate the schema | A dead end for every platform at each grammar change, the three in-repo ones included | 62 |
| 9 | The block floor or the codes change without the ABI step | A platform and a host read one word two ways under one layout hash | maintenance, §4.2 |
| 10 | `unwrap_io` strips a type that is not `IO` | None today: both callers test `is_io` first | 63 |

## 3. Conditions

### 3.1 Condition 59, C-CASE-DECIDES: a sum-type word is built and read as its type's case says

**Class: acceptance** for settling-target item 1 and ACT-1141's second
closing condition. Rows SR-1 to SR-5, SR-3a, SR-4a and SR-7.

**What the specification requires, and what only the design states.**

- Required (§C.6.2): a field-less constructor held as a tag does not
  allocate; a type of field-less constructors only holds each as a tag with no
  bound; a type that fits holds its field-less constructors as tags, and the
  range includes tags 0 to 1,023.
- Required (§4.2.1, §5.2.4): a program that uses an unfit type runs, with the
  constructor's value syntax unchanged.
- Permitted, not required: a field-less constructor of an unfit type **may**
  allocate. No solution cell asserts that it does. The inline range may be
  larger than 1,024 in a conforming implementation, so no solution cell
  asserts that tag 1,024 is held as a block. Those are the design's choices
  and are observed in module cells (§6).

**Wrong implementations this must reject.**

- The case is chosen per constructor: a low constructor of an unfit type stays
  a tag while a match on the type loads a stored tag (N1).
- A match arm on a field-less pattern of an unfit type releases nothing, as it
  did when the value was a tag (N3, N4).
- A bound is applied to a type of field-less constructors only (N9, and
  existing cells 6, 8 and 10).
- The retain helpers or the release glue keep a guard, or a category, derived
  from field counts (N5, N6).
- Display or the trace formatter decides from the word, or assumes a block
  has a field (N7, N8).
- Everything is held as blocks, or the inline limit is off by one (N10).
- The platform wrapper decides from the word, or `construct` refuses a
  field-less constructor by its size (N18 to N22).

**Evidence.**

| Layer | Observation | Owner | State |
|---|---|---|---|
| e2e | The six red cells of `tests/generic_ctor_tag_threshold.rs` pass, with their four controls | exists | red; acceptance when green |
| e2e | Cells N1 to N12 and N18 to N22 (§5.2) | `test` | required now |
| Module | The derivation at several limits, the three questions, the refusals | `arch`, built with row SR-1 | exists: 23 cells in `crates/cranelisp-types/src/sum_repr/tests.rs` |
| Module | §6, per surface | `dev` | required with each step |
| Structural | The threshold constant is not public (row SR-2) | `arch` | required: §4.1 |

**What this does not prove.** That no reader assumes a case without asking:
D2 allocates no second policy and no measurement of it (§8). That a tag
high enough to be a mapped address is handled: under the design a tag is
never read as an address, and no cell uses such a value.

### 3.2 Condition 60, C-PURE-STAMP: a `Pure` node's witness is the value's, and a block-only operation meets only blocks

**Class: safety fence** for row SR-6, conditions 1, 4 and 5. It protects two
invariants: `Owned(glue)` on a `Pure` node means a block
([ownership and disposal §6.1](../../design/intrinsics/ownership-and-disposal.md#61-the-pure-payload-witness--retain-on-force)),
and each listed block-only operation receives a block (§2.1.2 there).

**Wrong implementations this must reject.**

- The witness is still stamped by type while the force has lost its skip: a
  tag payload is retained at address 8.
- The stamp's selection is inverted: a block payload is stamped `Scalar`, the
  force mints nothing, and the second force yields a freed block.
- Only the `Pure` emitter is converted and the platform-return adoption stamp
  is not.
- The linked runtime archive is older than the compiler (row SR-8): the
  compiler stamps per value and the archive still skips, or the reverse.

**Evidence.**

| Layer | Observation | Owner | State |
|---|---|---|---|
| Module | A `TagOrBlock` payload stamped once as a tag (`0`) and once as a block (the glue), at each of the two writers. Each is written failing first: today both stamp the glue for a tag | `dev`(backend) | required with the backend step |
| e2e | A reused `IO` value whose `Pure` payload is a tag, then a block with a child on the heap, forced twice and balanced, under `--run` and linked (N13 to N15) | `test` | required now; green today |
| e2e | A platform returns a `Pure` node whose payload is a tag, then a block (N16, N17) | `test` | required now; predicted green |
| Review | The `to_owned` site lists of [primitives §2.7](../../design/primitives/primitives.md#27-sum-type-words) and [the binary §3](../../design/int/sum-type-words.md#3-the-to_owned-sites-for-review) compared with source (SR-6 condition 1) | `review` | required at each step |
| Observer | The acceptance run: every `IO`, `String`, `Vec`, closure and `Sexp` release in the suite runs with no skip | `qa` | §4.3 |

**Detection.** N13 to N17 are green before and after, so alone they prove
reachability and not detection. Detection is the module cells' red-to-green
at each writer. No plant is added for the solution cells.

**What this does not prove.** That every `to_owned` site holds a block: no
type carries it and the build does not find a site that is wrong. It stays
asserted with the designs' falsifier, a fault below address 1,040 in a
block-only operation.

### 3.3 Condition 61, C-MIRROR-AGREES: the constants Rust code mirrors equal the registered types

**Class: safety fence** for rows SR-1 and SR-7. Registration numbers
constructors by position and the constants are written by hand, so agreement
is not structural.

- **Evidence: one module test in the binary's bootstrap tests,** owned by
  `dev`(binary), with three legs as
  [the binary's design §5](../../design/int/sum-type-words.md#5-bootstrap-registration-against-the-types-constants)
  states them: `Option`, `SList` and `Sexp`, each comparing `sum_repr` of the
  registered type and every constructor's tag with its constant.
- **Detection proof, in the same change-set:** one planted swap of two
  constructors in each of the three registrations, each seen to fail its own
  leg and no other, then reverted. The test is green from birth, so the plant
  is its only proof. `dev` records the three failures.
- **Already covered, not added:** the cells
  [primitives §5](../../design/primitives/primitives.md#5-test-strategy) asks
  of `qa` exist. `tests/robust_primitive_results.rs` matches a `Some` and a
  `None` from `div-i64` under `--run`, `--link` and at the REPL. A swapped
  registration fails those too; this test names the cause in one step.

### 3.4 Condition 62, C-STALE-SCHEMA-LOADS: an embedded schema that does not parse is not installed, and the layout hash judges it

**Class: acceptance** for row SR-3c.

**Wrong implementations this must reject.**

- The entry still ends the process on a parse failure.
- The entry returns, and the loader then treats the missing schema as a
  match, so `--run` enters a platform whose artifact is stale.
- The REPL loads the platform and `/platform-schema` cannot run on it.

**Evidence.**

| Layer | Observation | Owner | State |
|---|---|---|---|
| e2e | N23: the REPL warns, loads the platform and regenerates its schema. N24: `--run` refuses it at the layout hash | `test` | required now; red |
| Module | A `CLAdt` operation with no schema installed, and one with a key the installed schema lacks, each end as [platform design §4.5](../../design/platform/platform.md#45-adt-words-a-tag-or-a-block) states (§6) | `dev`(platform) | required with the platform step |
| One-off | Phase 5 regenerates the three in-repo schemas by this route ([the binary's design §7](../../design/int/sum-type-words.md#7-regenerating-an-in-repo-schema-at-the-repl)) | `sprint` | a step of the sprint, not suite evidence |

**Not allocated:** `--link` and the linked start. They pass the same gate as
`--run`, and the gate has its own cells in `tests/spec_platforms_adt.rs`.

### 3.5 Condition 63, C-UNWRAP-IO: `unwrap_io` returns the argument of `primitives/IO` only

**Class: acceptance** for settling-target item 3, at the module layer only.
The intake is §7.

## 4. Structure, maintenance checks and observers

### 4.1 What is structural

| Claim | Evidence `qa` accepts |
|---|---|
| No consumer compares a word with the threshold (ACT-1141's third closing condition) | Row SR-2: the constant is not public. Each owning role records, at its step of the cascade, the compiler errors that name `NULLARY_TAG_THRESHOLD` or `is_nullary_tag` in its crate before it converts them. That record is the detection proof: the removal is the plant. The public-API baselines at the checkpoint show the lines gone |
| A refused case is never answered by a default | Row SR-4a's signature, and the module cells of §6 |
| The sites that assume a case without naming the constant | Not structural. The lists in [backend §10](../../design/backend/sum-representation.md#10-sites-the-compiler-will-not-find-after-row-sr-2) and [the binary §8](../../design/int/sum-type-words.md#8-sites-the-compiler-will-not-find-after-row-sr-2) are compared with source by `review`. Under D2 nothing else measures it |

### 4.2 Maintenance checks

| Check | Protects | Owner |
|---|---|---|
| The platform crate pins `SumRepr::TagOrBlock.tag_bound()` to its literal beside the `ABI_VERSION` pin (row SR-3b) | The step owed when the floor moves. It prompts the step through its message; it cannot force it | `dev`(platform) |
| `CACHE_SCHEMA_VERSION` pinned at 44 in `crates/cranelisp-backend/src/cache/serialize/tests.rs` | The cache step of row SR-4 | `dev`(backend) |
| N25: the schema generator's text parses, for one type of each case (§5.4) | The generator and the parser agree on the grammar | `test`, after the backend step |
| `tests/scripts/clif_golden.sh diff`, attributed as [backend §12](../../design/backend/sum-representation.md#12-evidence-grades-and-golden-acceptance) states | Emitted code changes only where the rows say | `dev`(backend) |
| The public-API baselines, regenerated once at the Phase 5 checkpoint | The diff equals the approved rows: types +15 +3 −1; intrinsics −2 +2; backend −1 +1; platform +0 | `arch` |
| `cargo check -p cranelisp-types`, and the same with `--tests`: no warning | The focus module's standing condition as the [delivery method](../../sprints/METHOD.md#delivery-principles) words it | `arch` |
| `cargo clippy -p cranelisp-types --all-targets`: five warnings today, in `lifecycle.rs` and `module.rs`, none from `sum_repr.rs` | Not the standing condition, which names build warnings. `sprint` routed the five to `arch`; `qa` reports the count at close and gates nothing on it | `arch` |
| The document checker and `tests/plan/spec_link_check.py` | Citations | each author |

A failure of one of these blocks the claim that depends on it. None gates
ACT-1141's acceptance.

### 4.3 Diagnostic observers

- **The acceptance run of the final tree.** Three claims are graded asserted,
  each with a falsifier that stops the program: no `IO` word is a tag; a
  block-only operation never receives a tag; `sum_repr` refuses no type the
  backend reaches. Every test that retains or releases an `IO` value, a
  `String`, a `Vec`, a closure or a `Sexp` runs those paths with the guards
  gone. A fault below address 1,040, or a codegen error naming a type's
  case, in any test is defect intake against the claim. The run does not
  raise the claims' grades: it covers the programs the suite has.
- **The design-window `gdb` censuses** (ownership and disposal §2.1.4, backend
  §9, primitives §2.7). One-off readings of scratch evidence. They informed
  the designs and are not suite evidence.

### 4.4 Not allocated

- **A check that no block's base is below 1,024.** The failure needs a target
  that maps its first page. No supported target does, and the outcome of a
  low base would be a misread, not a report. A check on every allocation
  costs more than that residual. The claim stays asserted with its falsifier
  on `BLOCK_BASE_FLOOR`. It is re-examined when a target is added whose
  address space starts at zero, of which WebAssembly
  ([appendix C §C.5.4](../../spec/appendix-c-nfr.md#c54-target-portability)) is the named case.
- **A second policy, or any measurement of the encapsulation** (D2).
- **A cell for "no `IO` word is a tag".** §4.3 observes it at no cost.
- **A warm-cache variant of the trace cell.** A cached descriptor is object
  data, served by the path every cached module uses, and the version step
  rejects the old layout.
- **A solution cell for `construct`'s refusals** (row SR-3a). A refusal ends
  inside a platform dispatch, which the host already reports; the module
  cells see the check directly.

## 5. Delta for `test`: one dispatch

Write every cell on the source as it is at the checkpoint, before row SR-2.
Each red must fail on the clause named, after its program builds and its
fixture loads. Sources are generated in the test, with an empty prelude and
`CRANELISP_NO_LENIENT=1`, as the file's existing cells do.

### 5.1 Fixtures

**Types, generated in the test.**

| Name | Declaration | Case under the design |
|---|---|---|
| unfit | `(deftype (Big a) C0 … C1024 (D [:a v]))`, the file's `source` | `Blocks` |
| field-less only | `(deftype (Big a) C0 … C1024)`, the file's `fieldless_type` | `Tags` |
| fits | `(deftype (Fit a) C0 … C1023 (D [:a v]))`: the highest field-less tag is 1,023 | `TagOrBlock` |

**Counted cells use the marginal harness** (`tests/helpers/marginal.rs`,
`Instrument::RcStats`). The control declares the same types and functions as
the subject and differs only in `main`, which returns the same number
without building the value.

**`platforms/adt-probe` gains one type and five functions.** Existing types,
functions and cells do not change.

| Addition | Shape |
|---|---|
| `Wide` | `(deftype (Wide a) C0 … C1024 (D [:a v]))` in `probe.cl`, with a marker for `(probe/Wide primitives/Int)` and its schema entry. Declare it before `Big`: cells 10 and 11 replace `Big` and what follows it ([S128 §19.2](s128-evidence-delta.md#192-acceptance-of-tests-delivery)) |
| `wide-tag` | takes a `Wide`, returns `read_tag` |
| `make-wide-1024` | returns `construct(1024, &[])` for `Wide` |
| `make-big-1024` | returns `construct(1024, &[])` for `Big` |
| `pure-red`, `pure-tint` | return `CLIO::pure` of `Shade`'s `Red` and of `Tint n`; `make-red` and `make-tint` return effect nodes |

The schema is regenerated with `/platform-schema`, in today's grammar. Phase
5 regenerates it again after the backend step.

**One new platform, `schema-stale`,** for condition 62.

- It is an ordinary `declare_platform!` platform with one sum type in its
  type module and one function that takes it, so the host's layout hash is
  not empty.
- Its embedded schema text is the generated text with one edit: a word that
  is not a number, between an entry's key and its constructors. That is a
  parse error in today's grammar and in the grammar of
  [platform design §6.2](../../design/platform/platform.md#62-what-the-schema-says-about-a-types-case),
  and the build-time key scan still finds the key.
- Its `;; layout-hash:` header is the hash the host computes for the type at
  the checkpoint. The header goes stale when the backend step adds the case
  to the generated text
  ([backend sum representation §8](../../design/backend/sum-representation.md#8-descriptors-the-schema-and-the-cache)).
  N23's warning and N24's refusal are therefore green only after that step,
  and the file is never regenerated.
- It joins `tests/scripts/build-link-prereqs.sh`. Packaging is `test`'s.

### 5.2 Cells

N1 to N12 go in `tests/generic_ctor_tag_threshold.rs`. N13 to N15 go where
`test` keeps `IO` ownership cells. N16 to N22 go in
`tests/s127_platform_adt_boundary.rs`, which has the ledger helpers. N23 and
N24 go in `tests/platform_errors.rs`. "Balanced" is a marginal residual of 0
for a counted cell and the host ledger for a platform cell.

| # | Cell | Program | Requires | Now |
|---|---|---|---|---|
| N1 | `unfit_type_low_constructor_matches_run` | unfit; `tell` matches `[C3 7 (D v) v _ 91]`; `main` returns `(tell C3)` | exit 7 | green, probed |
| N2 | `unfit_type_data_constructor_matches_run` | unfit; arms `[C3 91 (D v) v _ 92]`; `(tell (D 7))` | exit 7 | green, probed |
| N3 | `unfit_type_fieldless_values_balance_run` | unfit; `main` sums `(tell C1024)`, `(tell C3)`, `(ignore C1024)` and `(tell (D 1))` to a number the control returns | that exit code; balanced | red: signal 11 |
| N4 | `unfit_type_fieldless_values_balance_link` | N3, linked | the same in the linked executable | red: signal 11 |
| N5 | `unfit_type_fieldless_child_released_through_parent` | unfit; `(deftype (Box a) (Box [:a v]))`; `(ignore (Box C1024))` where `ignore` takes the box and returns 7 | exit 7; balanced | red: signal 11, probed |
| N6 | `unfit_type_fieldless_value_shared_twice` | unfit; `(let [c C1024] (both (Pair c c)))` where `both` matches each half | the control's exit code; balanced | red: signal 11, probed |
| N7 | `unfit_type_fieldless_value_displays_repl` | unfit; REPL turns `(low)` returning `C3`, then `(pick)` returning `C1024` | stdout contains `:(user/Big primitives/Int) Big.C3` and `… Big.C1024`; clean exit | red: the second turn faults; the first prints, probed |
| N8 | `unfit_type_fieldless_value_trace_result` | unfit; the file's `trace_probe` on `(same C1024)` | exit 7 | red: signal 11, predicted |
| N9 | `fieldless_only_type_at_1024_matched_and_dropped_in_parent` | field-less only; `(open (Box C1024))` where `open` matches the box and `tell` matches `[C1024 7 _ 91]` | exit 7 | green, probed |
| N10 | `fieldless_at_1023_of_fitting_type_does_not_allocate` | fits; `(tell C1023)` with arms `[C1023 7 (D v) v _ 91]` | exit 7; marginal allocations 0 | green, probed: 1 against 1 |
| N11 | `data_constructor_of_fitting_type_allocates` | fits; `(tell (D 7))` | exit 7; marginal allocations at least 1; balanced | green, probed on a two-constructor type: 2 against 1 |
| N12 | `scalar_operations_do_not_allocate` | integer arithmetic, a comparison and an `if` on its result | marginal allocations 0 | green, predicted |
| N13 | `pure_tag_payload_forced_twice_balances` | `(deftype (Opt a) Non (Som [:a v]))`; `io` is `(pure Non)` at `(Opt String)`; `main` binds `io` twice and sums a match of each result | the control's exit code; balanced | green, probed |
| N14 | `pure_block_payload_forced_twice_balances` | N13 with `(pure (Som s))`, `s` built at run time by `str-concat` | the same | green, probed: 10 against 6, balanced |
| N15 | `pure_payloads_forced_twice_balance_link` | N13 and N14 in one program, linked | the same in the linked executable | green, predicted |
| N16 | `platform_pure_tag_payload_matched` | `(bind (pure-red 0) …)` matching `[Red 7 (Tint v) 91]` | result 7; ledger balanced | green, predicted |
| N17 | `platform_pure_block_payload_matched` | `(bind (pure-tint 7) …)` matching `[Red 91 (Tint v) v]` | result 7; ledger balanced | green, predicted |
| N18 | `platform_builds_fieldless_tag_at_1024` | `(bind (make-big-1024 0) …)` matching `[C1024 7 _ 91]` | result 7 | red: `construct` refuses by size; predicted from its rustdoc |
| N19 | `platform_reads_fieldless_value_of_unfit_type` | `(wide-tag C1024)`; `main` returns 7 when the tag is 1,024 | result 7; ledger balanced | red: a fault, predicted |
| N20 | control `platform_reads_data_value_of_unfit_type` | `(wide-tag (D 5))`; 7 when the tag is 1,025 | result 7 | green, predicted |
| N21 | `platform_builds_fieldless_value_of_unfit_type` | `(bind (make-wide-1024 0) …)` matching `[C1024 7 (D v) v _ 91]` | result 7; ledger balanced | red: `construct` refuses |
| N22 | `platform_builds_fieldless_value_of_unfit_type_link` | N21, linked | the same in the linked executable | red |
| N23 | `unparseable_schema_platform_loads_at_repl` | REPL turns `(platform schema-stale)`, then `/platform-schema schema-stale` | stderr holds the layout-hash warning naming `/platform-schema schema-stale`; stdout holds a `;; layout-hash:` line and the type's entry; clean exit | red on the warning clause: the entry aborts the process, signal 6 |
| N24 | `unparseable_schema_platform_refused_under_run` | `main` calls the platform's function and would exit 7 | a non-zero exit status, not a signal and not 7; stderr names the platform and the layout hash | red on the status clause: the entry aborts the process, signal 6 |

- **Controls.** For N3 to N8: the file's 1,023 cells and N1, N2. For N9:
  cells 7, 9 and 11. For N10: N11, which is the counter's positive leg. For
  N18: cell 11 and `make-red`. For N19: N20. For N21: `make-tint`. For N23
  and N24: the hash-gate cells of `tests/spec_platforms_adt.rs`.
- **N3 to N8 assert no allocation count.** A field-less constructor of an
  unfit type may allocate; the specification does not require it.
- **A predicted state that proves wrong is intake,** returned to `qa` before
  the cell is reshaped. That applies most to N16 and N17, the first cells in
  which a platform returns a `Pure` node holding a sum.

### 5.3 Changes to existing tests

| Test | Change | Why |
|---|---|---|
| The six `// defect:` lines in `tests/generic_ctor_tag_threshold.rs` | `fixed=S129` when green | ACT-1141 |
| New reds N3 to N8, N18, N19, N21, N22 | carry the file's `// defect:` line unchanged | one defect, entered at tag assignment |
| `tests/spec_12_runtime.rs::adt_sum_none_no_heap_alloc` | its comment says what it observes: the match result | it never read an allocation count; N10 is the §C.6.2 cell |
| `tests/s127_platform_adt_boundary.rs::unknown_release_key_ends_the_process` | restated in Wave 1, as cell N26 below | [platform design §4.5](../../design/platform/platform.md#45-adt-words-a-tag-or-a-block) moves this ending from the host to the platform |
| The cells behind the seven cleared annotations (§5.5) | `test` walks each `// spec:` backlink and reports any cell that no longer validates the reworded text | [delivery method §2.2](../../sprints/METHOD.md#22-phase-notes) |

**N26, the restated `unknown_release_key_ends_the_process`.** Same program,
`ghost-number` on a `Named` built at run time. It requires:

- the process is killed by signal 6 and has no exit status;
- exactly one line of stderr contains `probe/Ghost`, and that line also names
  a key the schema does hold, such as `probe/Named`;
- stdout does not contain the function's constant.

It does not count stderr's lines: the framing around the message is the Rust
runtime's. It is red at Wave 1 on the signal clause, since today the host
ends the process with status 1. Its `// spec:` line cites platform design
§4.5 in place of the host's row. Its control stays the S127 `Named` cell.

Comments in `tests/` that name `NULLARY_TAG_THRESHOLD` describe past defects
and stay. The class vocabulary's wording in `tests/AGENTS.md` is revised with
the source change-set.

### 5.4 After the backend step: N25

`tests/platform_schema_roundtrip.rs` gains one type of each case to its
corpus: field-less only, fits and unfit. It requires each entry's atom to be
`SumRepr::code()` of the case and the generated text to parse. It cannot be
written before the generator writes the atom, so it is not a Wave 1 cell.

### 5.5 `// spec:` lines and the cleared annotations

| Cells | Line |
|---|---|
| N1 to N6, N18 to N22 | `spec/05-definitions.md §5.2.4`; N3 to N6 add `spec/12-runtime.md §12.3.1` |
| N7 | `spec/12-runtime.md §12.9.4` |
| N8 | `spec/12-runtime.md §12.9.5` |
| N9 | `spec/05-definitions.md §5.2.3` |
| N10 to N12 | `spec/appendix-c-nfr.md §C.6.2` |
| N13 to N15 | `spec/12-runtime.md §12.3.1`; `test` adds the section of the `IO` chapter that states a reused `IO` value forces each time it runs |
| N16, N17 | `spec/10-io.md §10.10.3` |
| N23, N24 | `design/arch/bounded-contexts.md §5`: the load rule is the platform contract's, not the specification's |

`spec` cleared seven annotations under D1. `qa` restored each on the
acceptance run (§14.4), as mapped here:

| Row | Restored with | Kind |
|---|---|---|
| §4.2.1 | its two former cells, cell 1 (`nullary_constructor_at_1024_matches_run`) and N1 | positive and negative |
| §5.2.3 | its four former cells, cell 6 and N9 | positive |
| §12.1.4 | `adt_sum_some_alloc_and_match`, N3 and N10 | positive |
| §12.1 and the §12.1.1 to §12.1.5 heading | their former summaries, once §12.1.4 is restored | summary |
| §C.6.2 | N10 and N12 for two of its three rules; §9.3 for the third | positive |
| §C.6 | follows §C.6.2 | summary |

### 5.6 Completion criteria for `test`

- Twenty-four cells written and N26 restated, on unchanged `src/` and
  `crates/`: thirteen red on the clause named and twelve green (§11). `test` returns the transcript and
  a clause map.
- No red fails at build, at load or on a fixture. Each helper first asserts
  that stderr holds no build or load failure, as the file's helpers do. N23
  and N24 are the exception by design: their subject is the load.
- The other 21 cells of `tests/s127_platform_adt_boundary.rs` and cells 10
  and 11 still pass on the extended fixture.
- §5.5's lines applied; `python3 tests/plan/spec_link_check.py` reports none
  mis-cited.
- The focused run is the touched test binaries. `test` does not run the full
  suite.
- A fixture that cannot be built as §5.1 states, most likely `schema-stale`'s
  text passing the build-time key scan, comes back to `qa` and is not worked
  around.

## 6. Module evidence for `dev` and `arch`

Each row is written with its step, failing first where the behaviour exists
today. `qa` accepts the designs' lists except where "challenged" says
otherwise.

| Surface | Cells | Challenged |
|---|---|---|
| types (`arch`) | Exists for rows SR-1 and SR-7. With row UI-1: §7's two cells and control. With the `adt_layout_words` fix the sprint plan schedules: a user type named `Vec` takes its own layout, with `primitives/Vec` as control | — |
| platform | The seam list of [platform design §4.6](../../design/platform/platform.md#46-release-through-the-host): each case viewed, a `TagOrBlock` word either side of the bound; `construct` with no fields returning the tag, or one block of no fields for a `Blocks` type; the three refusals of row SR-3a, each beside its matching count. The floor pin (§4.2). Two ending cells, each run in a child process: with no schema installed, and with a key the installed schema lacks. Each requires signal 6, nothing on stdout, and one stderr line naming the marker's key; the first line also says no schema is installed and names `/platform-schema`, the second also names a key the schema holds. Neither counts lines | — |
| intrinsics | `Borrowed::classify` under each case; `to_owned_as`: a tag mints with no count, a block is retained once; the trace formatter under each code, an unknown code refused with no read ([trace runtime §9](../../design/intrinsics/trace-runtime.md#9-the-case-in-the-descriptor-and-the-traces-lists-rows-sr-5-sr-6)); `cranelisp_alloc_with_tag` with a count of zero; the list-release rows of [ownership and disposal §8](../../design/intrinsics/ownership-and-disposal.md): an `SNil` held as a block, alone and as an `SCons` tail, is freed and balances with no field read, and an unknown stored tag frees the cell under the gated report, in `drop` and for the trace's two list releases | — |
| primitives | The field-less producer under a tag-holding case and under `Blocks` (`arch`'s condition 3); the guard's pin of its one adapter call and two callers; `option_int`'s `None` read through `OPTION_REPR`; the list walk ending at a tag and at a block tagged `TAG_SNIL`; the fixtures of [primitives §5](../../design/primitives/primitives.md#5-test-strategy) made values of `(SList Sexp)` | — |
| backend | The table of [backend §12](../../design/backend/sum-representation.md#12-evidence-grades-and-golden-acceptance), by submodule. The two stamp cells of condition 60 | — |
| binary | The table of [the binary's design §10](../../design/int/sum-type-words.md#10-evidence-and-grades); condition 61's test with its three plants | The second `marshal` cell, "`read_slist` ends on a block stored with `TAG_SNIL`", is dropped: the first cell already reads the producer's block as empty. The first cell stands whole, its `consume_slist` clause included |

**Why cells for arms no program reaches are kept.** Both in-repo mirrored
types are `TagOrBlock`, so the `Blocks` arm of each producer and reader runs
in no program. D2 waives a second policy and a measurement of the
encapsulation. It does not waive the rule that code landed with no consumer
needs an executing test in its change-set (root `AGENTS.md` §Assurance). One
module cell for each such arm is that test, and no more than one is asked.

## 7. Intake: types audit R4, `Type::unwrap_io`

- **Confirmed by reading** `crates/cranelisp-types/src/types.rs`: the match
  returns the first argument of any `Type::ADT` with arguments. The rustdoc
  says a type that is not `IO` returns itself.
- **Grade D.** No program reaches it. The two callers,
  `src/result_owner.rs` and `src/session_v4/lifecycle.rs`, test `is_io`
  first, so no solution cell can fail and none is allocated.
- **Attributed to** `cranelisp-types`, owner `arch`. Row UI-1 changes the
  code; the contract stands.
- **Why coverage missed it.** `crates/cranelisp-types/src/types/tests.rs::test_unwrap_io_no_args` is
  named for the non-`IO` case and passes a bare `primitives/IO`.
- **The failing test first, a module test by `arch`,** in the change-set
  that fixes it:

  | Case | Input | Requires | Before the fix |
  |---|---|---|---|
  | a user type with an argument | a type `Box` of module `user`, applied to `Int` | itself | fails: returns `Int` |
  | a user module's own `IO` | a type `IO` of module `user`, applied to `Int` | itself | fails: returns `Int` |
  | control | `primitives/IO` applied to `Int` | `Int` | passes |

  `arch` records the two failures before the fix. The second case rejects a
  correction that tests the name and not the module.
- The focus module's condition "no failing test attributed to it" is read at
  the close run, after the fix.

## 8. D2: what is not evidenced

The user ruled that the encapsulation is not tested. So:

- No cell runs under another inline limit, and no census searches for a
  reader that assumes a case.
- "No reader assumes a case without asking" is asserted. Its falsifier is a
  fault, or a wrong arm, in a program using an unfit type. The suite holds
  such programs only for the paths of §5.2.
- A revision of the inline limit is therefore unevidenced for every reader
  the unfit cells do not reach. Whoever revises it runs the suite under the
  new value first.

## 9. Readiness

### 9.1 Position

**Ready for Phase 4 and for `test`'s Wave 1 dispatch. Nothing is owed by a
requirement or design owner.**

- **Ambiguities.** The reworded specification is consistent across its four
  places and with row SR-1's derivation. It leaves the inline range above
  1,023 and the allocation of an unfit type's field-less constructor open on
  purpose; no cell closes them. Nothing returns to `spec`. The two design
  questions `qa` raised are answered (§9.2).
- **Testability.** Every changed surface has an observation: emitted code by
  exit code and balance, display and trace by text, the platform by result,
  ledger and ending, the schema by load and refusal, and each unreachable arm
  by a module cell.
- **The handoff** is §5 for `test` and §6 for each step's owner.

### 9.2 Design answers this delta rests on

`qa` read both in the designs on 2026-12-12; neither was run.

- **A schema miss aborts** ([platform design §4.5](../../design/platform/platform.md#45-adt-words-a-tag-or-a-block)).
  Both causes end by `SIGABRT` with no exit status, nothing on stdout and no
  host terminator. Exactly one line of the report names the marker's key.
  Cell N26 and the platform's two ending cells (§6) state it.
- **A list release decides a block by its stored tag**
  ([ownership and disposal §5.1](../../design/intrinsics/ownership-and-disposal.md),
  [trace runtime §9](../../design/intrinsics/trace-runtime.md#9-the-case-in-the-descriptor-and-the-traces-lists-rows-sr-5-sr-6)).
  An `SNil` held as a block is freed with no field read. The binary's
  producer cell and the intrinsics rows (§6) state it.

### 9.3 Residuals for the user

1. **Appendix C §C.6.2, the copy-on-write rule.** The section's former
   annotation cited one cell, which read a match result and no allocation
   count, for three rules. S129 evidences the constructor rule (N10) and the
   scalar rule (N12). "RC=1 COW operations MUST NOT allocate" has no cell,
   and D1 did not change it. `qa` restores §C.6.2 naming the two evidenced
   rules and carries the third (§14.4 records the carry).
   A lead for whoever takes it: `vec-set` now returns an `Option`, whose
   `Some` is a block.
2. **The encapsulation is unevidenced** by the user's decision D2 (§8).
3. **The host's unknown-key ending has no solution cell** once N26 observes
   the platform's ending. It keeps its module cell,
   `platform_host::tests::an_unknown_key_ends_the_process_naming_the_key`.
   The platform design reasons that a program still reaches it, through a
   key that a stale schema holds and the host does not register, at the
   REPL; that was not run. `qa` allocates no cell: it needs a platform whose
   stale schema parses, a second fixture for a path whose host side the
   module cell already sees.

## 10. Handoffs

| To | What |
|---|---|
| `test`, Phase 5 Wave 1 | §5.1 to §5.3 and §5.5: 24 new cells, the restated N26, the fixtures, the changes |
| `test`, after the backend step | N25 (§5.4) |
| `arch` | §7's module test with row UI-1; the `adt_layout_words` cell; §4.2's rows for the focus module and the baselines |
| `dev`, each surface | its row of §6; the compiler-error record of §4.1 |
| `review` | the site lists of §3.2 and §4.1 against source |
| `sprint` | the Wave 1 red set of §11; §9.3 for the checkpoint |
| `qa`, Phase 5 | acceptance of `test`'s delivery against §5.6; the seven restorations of §5.5; the close run |

## 11. The expected red set at Wave 1

On the checkpoint source with `test`'s cells added and nothing else changed:

| Reds | Cells | Record |
|---|---|---|
| 17 | the carries of S128 §17.2, name for name | as there |
| 6 | the existing ACT-1141 cells of S128 §19.3 | ACT-1141 |
| 10 | N3, N4, N5, N6, N7, N8, N18, N19, N21, N22 | ACT-1141 |
| 2 | N23, N24 | row SR-3c; this delta §3.4 |
| 1 | N26, the restated `unknown_release_key_ends_the_process` | platform design §4.5; this delta §5.3 |

**36 failed.** Twelve new cells are green: N1, N2, N9 to N17 and N20. Any red
outside these 36 names is a regression, and a predicted green that is red is
intake (§5.2).

- The run count is the baseline's 9,918 plus 23 cells added to the
  `cranelisp-types` lib tier in Phase 3 plus these 24.
- At the close run the 19 new, restated and existing S129 reds are green and the 17
  carries remain, unless a carry's owner has fixed it.

## 12. Wave 1 acceptance

**`test`'s delivery is accepted against §5.6.** Implementation builds on it.

- **Run.** `qa` ran the five touched binaries on the shared tree, 2026-12-12,
  with `src/` and `crates/` as at the checkpoint: 271 run, 250 passed, 21
  failed. The 21 are the 13 of §11's last three rows, the 6 existing ACT-1141
  cells and the 2 long-list release carries. `test`'s own run reports the same
  names. The full suite was not run; the other 15 carries rest on the baseline.
- **Greens.** N1, N2, N9 to N17 and N20, as predicted. In `test`'s
  transcript N10 reads 0 marginal allocations and N11 reads 1, so the
  counter's positive leg holds. No
  predicted green is red, so there is no intake.

**Each red fails on a clause of its cell, after its program builds and its
fixture loads.**

| Cells | Fails on | Observed | Against the prediction |
|---|---|---|---|
| N3 to N6 | the exit code, at the marginal harness's completion check | the subject ends on signal 11; the control, with the same declarations, exits with the expected code | as predicted |
| N7 | the `Big.C1024` display | the first turn prints `Big.C3`, the second faults | as predicted |
| N8 | the exit code | signal 11 | as predicted |
| N18, N21, N22 | the result | `construct` refuses tag 1,024 and the host reports the dispatch failure, status 1 | as predicted |
| N19 | the result | the dispatch of `wide-tag` faults, status 1 | as predicted |
| N23 | the warning clause | the entry's panic aborts the process, signal 6 | as predicted |
| N24 | the status clause | the same abort, signal 6 | differs: the stderr clause was predicted |
| N26 | the signal clause | the host ends the process with status 1 | as predicted |

- **N24's difference is accepted.** The prediction assumed a clean exit. The
  entry aborts under `--run` as it does at the REPL, so the first clause to
  fail is the one that rejects condition 62's first wrong implementation, an
  entry that still ends the process. The stderr and not-7 clauses are first
  exercised when the entry returns.
- **Clauses no red reached.** The balance clauses of N3 to N6, N19, N21 and
  N22, and every clause of N23, N24 and N26 after the first, run for the first
  time at green. The marginal harness has its own fence
  (`tests/marginal_harness_capability.rs`), and the ledger helper is the one
  the file's S127 cells use. No plant is added.
- **The backlink walk** (§5.3): `test` reports that the cells behind the
  seven cleared annotations still validate the clauses D1 left unchanged and
  do not evidence the reworded range and allocation rules. That matches the
  restorations of §5.5, which wait on the new cells.

**Returned to `test`, none blocking.** Three items: the `schema-stale` lock
file, N26's strip of the host's `error:` line and N23's stdin opt-in. Step 3.8
closed all three (§13.4).

**For the cascade.**

- The binary step regenerates three schemas. `adt-probe`'s now holds `Wide`
  and the five functions. `schema-stale`'s text is not regenerated (§5.1).
- N23 and N24 turn green at the backend step, not at the platform step.

## 13. Wave 3: the full run on the migrated tree

2026-12-12. One full run by `qa` after the cascade (types, platform at ABI
14, intrinsics, primitives, backend at cache schema 44, the binary), the
three regenerated schemas, the rebuilt runtime archive and `test`'s step 3.8.

### 13.1 Provenance

| | |
|---|---|
| Source | `main` at `43a34ad3` plus the uncommitted S129 tree: 150 changed paths, 19 of them untracked; `git diff HEAD` SHA-256 `e684aef1…28eba65`; the untracked files' content hashes, hashed together, `e41ec461…a7512`. Both were read after the run and before `qa` edited this file; neither was read before the run |
| Command | `cargo nextest run --no-fail-fast`, default profile; `.config/nextest.toml` SHA-256 `f5b4a6a8…0283ec8b`, as at the S128 close run |
| Build | `cargo nextest run --no-run` first: 41 s, no compiler warning from the workspace (cargo's future-incompatibility note on the `nix` dependency is the only warning) |
| Toolchain | rustc 1.99.0-nightly (0e29c21d9), cargo-nextest 0.9.140, aarch64 Linux, 14 cores |
| Logs | session scratchpad, `qa-39/`: `build.log`, `full.log`, `timing-rerun.log`, `golden-diff.log` |
| Deviations | The harness moved the run to the background after 180 s; it was the only cargo process until it ended. Processes of another project (a database server, another agent session) ran on the host throughout |

### 13.2 Numbers and the red set

**10,032 run, 10,010 passed, 22 failed, 1 skipped, 571 s.** The run count is
§11's 9,965 plus 67: the module cells of steps 3.1 to 3.6 (types 4,
platform 16, intrinsics 11, primitives 1, backend 25, the binary 9, each
net of cells removed) and N25.

| Reds | Cells | Reading |
|---|---|---|
| 17 | the carries of S128 §17.2, name for name, each on its recorded signature | as expected |
| 1 | `citation_drift::project_documents_conform_to_the_checked_in_declaration` | maintenance: the one finding was this file's citation of the ignored lock file, repaired in §12 after the run. The checker now exits 0 (§13.5) |
| 1 | `public_api_relocations::public_api_check_runs_against_every_baselined_crate` | maintenance: the baselines are regenerated at the phase checkpoint. The drift is types +18 −1, backend +1 −1, intrinsics +2 −2, and nothing in the other five crates. `arch` compares it with the approved rows |
| 3 | `concurrency_poll_capacity::distinct_poll_effects_sharing_one_token_share_one_pool_nplus1_parks`, `exemplar::s124_exemplar_tests_runner_lenient`, `trace_unrecorded_forms::s126_trace_work_margin_control` | wall-clock cells, green alone (below) |

**The 19 S129 reds of §11 are green:** the six existing ACT-1141 cells, N3
to N8, N18, N19, N21 to N24 and N26. The twelve cells that were green at
Wave 1 and N25 are green. No cell of the files step 3.8 touched is red.

**The three wall-clock reds are not attributed to the migration.**

| Cell | In the full run | Alone, on the same binaries |
|---|---|---|
| poll capacity | 391 ms against an upper bound of 375 ms | green, 4 of 4 |
| exemplar runner, lenient | the child reached its 20 s bound | green, 3 of 3, in 6.9 s |
| trace work margin | work 1,203 ms, delay 123 ms, ratio 9 against a floor of 10 | green, 4 of 4; one reading: delay 51 ms, ratio 20 |

- Each failed on the leg that contention can falsify
  ([plan](PLAN.md), wall-clock witnesses), and each was green in the S128
  close run.
- The run took 571 s against 439 s at S128.
- The mechanism, host contention, is a hypothesis. The control shows that
  the tree does not fail these cells by itself. It does not show that the
  tree left their full-run timing unchanged. The falsifier is one of them
  red in a full run on a quiet host; the Wave 5 run reads it.

### 13.3 The CLIF golden lane

`tests/scripts/clif_golden.sh diff` exits 0 on all fourteen entries, and
`clif_golden_lane::clif_golden_lane_no_drift` and the five
`golden_clif_w0b` cells are green in the run. No frame changed, so
[the attribution rule](../../design/backend/sum-representation.md#12-evidence-grades-and-golden-acceptance)
has nothing to attribute and nothing blocks. No golden was recaptured.

The lane therefore says nothing for or against the three changes the rule
admits. `IO` is classified `AlwaysHeap` in source and backend's module cell
holds it, so an unchanged corpus means the corpus has no frame of those three
kinds; `qa` infers that from the zero diff and did not read the frames for
it. Those changes rest on N3 to N8, N13 to N17 and backend's module cells.

### 13.4 Step 3.8 accepted

**`test`'s step 3.8 is accepted against §5.4 and §5.6.**

- **N25** (`platform_schema_roundtrip::roundtrip_sum_representation_cases`)
  registers one type of each case, requires each entry's atom to equal
  `SumRepr::code()` of its case and requires the text to parse. The three
  expected atoms differ, so a generator that writes one atom for every type
  fails two legs.
- **The unfit leg is not vacuous.** `Unfit` has `Payload` with a field at tag
  0 and field-less `Empty` at tag 1,024, the first tag the inline limit
  excludes. A derivation that ignored that tag would answer `TagOrBlock`,
  atom 2, where the cell requires 1. The first fixture declared every
  constructor up to 1,024 and exhausted the module's callable slots at
  install; the delivered one sets the tag on a two-constructor type, which
  the registration helper permits. The 1,023 and 1,024 pair is held by
  backend's schema module cell.
- **Limit.** N25 was not observed red on a clause: its one red was the
  fixture's slot exhaustion. Its detection rests on the three differing
  atoms.
- **`tests/trait_scrutinee_scalar_payload_0916.rs`** probes `tag_bound()` of
  `TagOrBlock`, one above, 2,000 and one below. That is the word bound, the
  quantity a scalar read as a pointer meets.
- **N26** asserts no compiler refusal and no longer strips a host line.
  **N23** no longer opts out of reading stdin. `platforms/schema-stale`
  ignores its lock file.
- **`test`'s focused transcript** reads 175 of 176 with N25 red on the first
  fixture; a second log reads its binary 6 of 6 on the delivered one. The
  full run supersedes both.

### 13.5 Document checker

`python3 .agents/tools/check_documents.py --root . --config
standing-documents.toml` exits 0 after the §12 repair.

### 13.6 Handoffs

| To | What |
|---|---|
| `arch` | the public-API drift of §13.2, for the checkpoint comparison |
| `sprint` | the three wall-clock cells, re-read in the Wave 5 run; no defect is filed |

The seven cleared annotations were restored on the Wave 5 run (§14.4).

## 14. Wave 5: the acceptance run on the final tree

2026-12-12. One full run by `qa` after the Wave 4 corrections (backend,
intrinsics), `arch`'s Wave 5 pass and the regenerated public-API baselines.

### 14.1 Provenance and host load

| | |
|---|---|
| Source | `main` at `43a34ad3` plus the uncommitted S129 tree: 183 status entries, 19 untracked files; `git diff HEAD` SHA-256 `b43879df…c5fe9f0`; the untracked files' content hashes, hashed together, `5e4516e8…cfc6631`. Both were read before the run and again after it, and are equal. `qa`'s edits to `spec/` and to this file came after the second reading |
| Command | `cargo nextest run --no-fail-fast`, default profile; `.config/nextest.toml` SHA-256 `f5b4a6a8…0283ec8b`, as at §13 and the S128 close run |
| Build | `cargo nextest run --no-run` first: already built, no compiler warning from the workspace (cargo's future-incompatibility note on the `nix` dependency is the only warning) |
| Toolchain | rustc 1.99.0-nightly (0e29c21d9), cargo-nextest 0.9.140, aarch64 Linux, 14 cores |
| Logs | session scratchpad, `qa-w5/`: `build.log`, `full.log`, `load.log`, `reconcile-before.log`, `reconcile-after.log` |
| Deviations | The harness moved the run to the background after 180 s, as at §13; it was the only cargo process until it ended. `qa` ran no other build or test during it |

**Host load.** The host was lightly loaded, not idle.

- Before the run the 1-minute load average was 3.4 to 3.9 on 14 cores (5.9
  over 15 minutes). At §13 `qa` recorded no figure, so the two runs are not
  compared by number.
- Another project's database server ran throughout, at about 40% of one core
  by `ps` (a lifetime average, not a reading of the interval). Two
  `rust-analyzer` processes and other agent sessions were present and near
  idle. No other cargo, rustc or nextest process ran.
- During the run the 1-minute load average rose to 30.8 and fell to 9.2 at
  the end, sampled every 20 s. That is the suite's own load.

### 14.2 Numbers and the red set

**10,037 run, 10,020 passed, 17 failed, 1 skipped, 486 s.** The run count is
§13's 10,032 plus the five correction cells: four in backend, one in
intrinsics.

| Reds | Cells | Reading |
|---|---|---|
| 17 | the carries of S128 §17.2, name for name | as expected. `qa` read each panic message: the ten `s127_impl_fixed` cells on their fixture clauses, the two overloaded-call cells on their exit code, the two capacity cells on the capacity clause, the two long-list cells at depth 10^6, the rebuild cell on the claimant's failure |

No other red. Against §13:

- **The two maintenance reds are green.** `citation_drift::project_documents_conform_to_the_checked_in_declaration`
  and `public_api_relocations::public_api_check_runs_against_every_baselined_crate`
  pass.
- **The three wall-clock cells are green in the full run:** the poll-capacity
  cell, `exemplar::s124_exemplar_tests_runner_lenient` (10.6 s for the whole
  cell, against a 20 s bound on its child) and
  `trace_unrecorded_forms::s126_trace_work_margin_control`. A passing cell
  prints no reading, so `qa` has no margin for them. There is no intake.
- **The suite took 486 s,** against 571 s at §13 and 439 s at the S128 close
  with 119 fewer cells. The slowest cell is `user_samples::samples_traits`
  at 122 s.
- **What this settles.** §13.2's falsifier, a wall-clock cell red in a full
  run on a quieter host, did not fire. The run is consistent with the host
  contention hypothesis and does not prove it: this tree also differs from
  §13's by the corrections. The 46 s over the S128 close is not attributed
  between the added cells and the load present.
- **The 19 S129 cells of §11 are green,** with the twelve Wave 1 greens, N25
  and all 22 cells of `tests/generic_ctor_tag_threshold.rs`.
- **The observer of §4.3 reports nothing.** No test other than the carries
  ends on a signal, and the log holds no fault signature and no codegen
  error naming a type's case.

### 14.3 Adequacy

**Adequate for conditions 59 to 63. The settling target is met in evidence
for items 2 to 4; item 1 is met except for ACT-1141's closing decision, which
is the user's (§14.6).** What `qa` observed, what an owner reported and what
is asserted are kept apart below.

| Condition | Class | Verdict | Observed by `qa` in this run | By owner's report, not observed | Asserted or not evidenced |
|---|---|---|---|---|---|
| 59, C-CASE-DECIDES | acceptance | **adequate** | The 22 cells of the threshold file and N18 to N22 green; every lib tier green except the ACT-1127 carry; the public-API check green on the regenerated baselines | Each module cell's red before its step; the three Wave 4 backend cells red with their fix reverted (`dev`); the baseline diff equal to the approved rows (`arch`); the compiler-error record of §4.1 (each owner) | No reader assumes a case without asking (D2, §8) |
| 60, C-PURE-STAMP | safety fence | **holds** | `pure_over_a_tag_is_stamped_scalar` and `platform_return_stamps_a_tag_or_block_payload_per_value` green; N13 to N17 green; the observer silent over 10,037 cells | The two stamp cells' red before the backend step (`dev`); the `to_owned` site lists compared with source (`review`, no important finding) | Every `to_owned` site holds a block; no `IO` word is a tag |
| 61, C-MIRROR-AGREES | safety fence | **holds** | The three `registered_…_agrees_with_its_mirror` cells green | The three planted swaps, each caught by its own leg (`dev`) | — |
| 62, C-STALE-SCHEMA-LOADS | acceptance | **adequate** | N23 and N24 green, red at Wave 1 on their first clause (§12); the platform crate's three `unparseable_schema` cells green | — | `--link` is not allocated (§3.4) |
| 63, C-UNWRAP-IO | acceptance, module | **adequate** | `unwrap_io_returns_a_user_type_with_an_argument_unchanged`, `unwrap_io_returns_a_user_modules_own_io_unchanged` and the control green | The two failures before the fix (`arch`) | — |

**The Wave 4 correction cells are accepted as evidence.** `qa` read the three
backend cells. Each has a control that separates a user type named `Vec`
from `primitives/Vec`, or a registry refusal from a classification refusal,
so each fails on the wrong implementation `review` named. Their reds are
`dev`'s report; `qa` did not revert a fix to see one. The intrinsics cell
`select_branches_are_the_length_of_their_vec_carrier` covers a removed check
and has no red to observe.

**The settling target.**

| Item | Verdict | Basis |
|---|---|---|
| 1. The representation, encapsulated | met in evidence; closure is the user's | Conditions 59 to 61; §14.6 |
| 2. Types audit R3 | by `arch`'s report | The document checker exits 0. `qa` did not read the rustdoc |
| 3. Types audit R4 | met | Condition 63 |
| 4. Standing conditions on `cranelisp-types` | met | None of the 17 reds is attributed to it. `cargo check -p cranelisp-types --tests` gives no warning and `cargo clippy -p cranelisp-types --all-targets` gives none (five at the checkpoint). The public-API diff is `arch`'s comparison, with the check green in the run |

**`arch`'s `// spec:` lines on the 23 `sum_repr` cells: 22 confirmed, one
returned.** The two design sections the lines cite exist, the
[sum-type representation](../../design/arch/interfaces.md#sum-type-representation)
and the platform interface's schema shape, and `spec_link_check.py` reports
none mis-cited. The line on `the_highest_fieldless_tag_decides_at_the_limit`
cites [appendix C §C.6.2](../../spec/appendix-c-nfr.md#c62-allocation-pressure)
for "the inline range covers tags 0 through 1,023 and no further". The
appendix requires at least that range and leaves more open (§3.1 above). The
upper edge is the design's, so the line should cite the design for it. Returned to `arch`; it
does not change what the cell observes.

### 14.4 The seven annotations restored

| Row | Restored as | Cells |
|---|---|---|
| §4.2.1 | `Tested+Neg` | its two former cells, `nullary_constructor_at_1024_matches_run`, `unfit_type_low_constructor_matches_run` |
| §5.2.3 | `Tested` | its four former cells, `fieldless_generic_constructor_at_1024_displays_repl`, `fieldless_only_type_at_1024_matched_and_dropped_in_parent` |
| §12.1.4 | `Tested` | `adt_sum_some_alloc_and_match`, `unfit_type_fieldless_values_balance_run`, `fieldless_at_1023_of_fitting_type_does_not_allocate` |
| §12.1 | `Tested`, its former summary | — |
| §12.1.1 to §12.1.5 heading | `Tested`, its former summary | — |
| §C.6.2 | `S129 — partial` | `fieldless_at_1023_of_fitting_type_does_not_allocate` with its control `data_constructor_of_fitting_type_allocates`; `scalar_operations_do_not_allocate` |
| §C.6 | `S129 — partial rollup` | follows §C.6.2 |

- **The copy-on-write rule is carried.** "RC=1 COW operations MUST NOT
  allocate when the reference count is 1" has no cell. The carry is recorded
  in §C.6.2's annotation. Its approval is the sprint plan's reading of the
  user's "carry on" at the Phase 3 → 4 checkpoint as the default on this
  item; the user has not stated it separately.
- **The carry has no failing test and no action.** The annotation is its
  only record. `sprint` decides whether it needs an action.
- **Five cited cells do not name the citing section in their `// spec:`
  line.** `nullary_constructor_at_1024_matches_run` and N1 name §5.2.4, not
  §4.2.1; N3 and N10 do not name §12.1.4; the display cell names §12.9.4, not
  §5.2.3. The spec side is as §5.5 mapped it. The test side is `test`'s to
  add.

### 14.5 Reconcile, links and documents

- `python3 tests/plan/spec_coverage_reconcile.py`: before the restoration,
  exit 1 with 7 cleared rows awaiting `qa` and no dead citation; after it,
  exit 0 with 1,696 live citations, no dead citation and no cleared row.
- `python3 tests/plan/spec_link_check.py`: 5,062 citations, 5,049 OK, none
  mis-cited, none malformed, 13 skipped as free-form.
- `python3 .agents/tools/check_documents.py --root . --config
  standing-documents.toml`: exit 0, 522 documents, no finding, after the
  restoration.

### 14.6 ACT-1141: an evidence view of its three closing conditions

The decision is the user's. `qa` reads the conditions as the action words
them.

| Condition | Evidence view |
|---|---|
| R25 is graded structural | **Not as worded.** `arch` graded R25 by property: two `unconstructable` (no consumer holds the number; one derivation whose miss is a refusal), two `gated` (an unfit type works; the mirrored constants agree) and four asserted with a named falsifier (no reader assumes a case; an `IO` value is a block; a block-only operation never receives a tag; no block's base is below the floor). The architecture review §5 foresaw two asserted properties; the register holds four, the other two arriving with row SR-6. Under D2 the first cannot be raised in S129 |
| Every cell of `tests/generic_ctor_tag_threshold.rs` passes | **Holds.** 22 of 22 in this run, the display, trace and platform-view cells included; the six that predate the change were red at the S128 close |
| No reader outside a mixed type's own discriminant compares a word with the threshold | **Holds for every reader that names the bound; one reading for the rest.** The constant is private and absent from the baselines. `qa` searched non-test source for the bound and for a literal 1,024: the comparisons left are the classification inside `sum_repr.rs` and, in backend, the match emission, the drop glue, the guarded retain and release and the `Pure` witness, each on a `TagOrBlock` type's bound. A reader that assumes a case without naming a number is property 5 above |

So the second and third conditions hold and the first does not hold as
written. Closing ACT-1141 means accepting R25 graded by property, with four
asserted properties each carrying its falsifier, in place of "structural".

### 14.7 Handoffs and residuals

| To | What |
|---|---|
| the user, at the checkpoint | ACT-1141's closure (§14.6); the copy-on-write carry and its approval by default (§14.4); D2's unevidenced encapsulation (§8); the host's unknown-key ending with no solution cell (§9.3) |
| `arch` | the `// spec:` line of `the_highest_fieldless_tag_decides_at_the_limit` (§14.3) |
| `test` | the section names missing from five cells' `// spec:` lines (§14.4); `fixed=S129/<sha>` on the 16 `tag-range-overflow` defect lines once the fix has a commit (§5.3) |
| `sprint` | whether the copy-on-write carry needs an action; the suite time of 486 s against the 440 s the root memory states |

## 15. Phase 6b intake: two exemplar findings

`dev` reported both from its Phase 6a assessment of the exemplar; the user
routed them to `qa` on 2026-12-12. Neither comes from S129: each mechanism is
in source that S129 did not change. `qa` probed the debug binary of the
working tree, in scratch copies, with every run bounded at 60 s. Each reading
is single-shot.

| Finding | Attribution | Owner | Class | Grade |
|---|---|---|---|---|
| F-1: a puzzle with many solutions gets no response | exemplar design: the guess step of `exemplar/solver.cl::solve` | `dev`, on `exemplar/` | defect, and a coverage gap | B |
| F-2: a strand's computation delays every other strand | runtime design: one executor thread runs the computation between a strand's effects | `arch` | design limit, with one question for the user; not a defect as the spec is worded | none |

### 15.1 F-1: the search visits every solution before it answers

- **Claim compared.** [The exemplar plan](../../exemplar/plan-exemplar.md),
  "Web server": `handle` "answers every request with a response value".
  `POST /solve` accepts any 81-cell grid, so a grid with many solutions is a
  request a browser can send.
- **Mechanism.** The guess step maps every candidate digit to a recursive
  `solve` and reduces with `first-success`.
  `collections.parallel/par-map-reduce` equals `vec-reduce` over `vec-map` by
  its contract, so both halves exist before `first-success` chooses. The
  search therefore visits the whole tree, and its cost follows the number of
  solutions. The library and the language do what they state: this is not a
  language, runtime or spec fault.
- **Control.** A sibling `solver.cl` differs only in the guess step: it tries
  the digits in order and stops at the first `Success`. Fixtures are the easy
  puzzle's solution with its last *k* rows blanked.

  | Puzzle | Solutions | Delivered `solve` | Delivered, `CRANELISP_NO_LENIENT=1` | Sibling |
  |---|---|---|---|---|
  | easy (unique) | 1 | 4.3 s | not run | 3.5 s |
  | last 2 rows blank | 8 | 3.8 s | not run | 3.6 s |
  | last 3 rows blank | 168 | 7.3 s | 6.6 s | 3.7 s |
  | last 4 rows blank | 1,464 | 43.0 s | 39.1 s | 3.7 s |
  | last 5 rows blank (36 givens) | not counted | none in 60 s | not run | 3.7 s |
  | 81 blank cells | not counted | none in 60 s | not run | 3.9 s |
  | the hard puzzle (unique) | 1 | 21.6 s | not run | 13.6 s |

  Times are whole `--run --no-cache` runs, about 3.5 s of which is
  compilation. The solution counts come from the delivered traversal with the
  reduce replaced by a sum. Over HTTP, a body with no digits got no response
  in 20 s from the delivered server and a solution page in 0.22 s from the
  sibling; a `GET /` sent afterwards timed out on the first and answered at
  once on the second.
- **What the control rules out.** Serial evaluation is as slow as parallel
  evaluation, so sparking is not the cause. The sibling passes the exemplar's
  own runner (`tests.cl`, exit 46) with and without lenient evaluation.
- **What would refute the attribution.** A sibling that also failed to
  return, or a delivered `solve` that returned promptly under
  `CRANELISP_NO_LENIENT=1`.
- **Where it entered.** The exemplar's design. The plan rests the search on
  "a valid puzzle has one solution", and the web route does not require a
  valid puzzle.
- **Why coverage missed it.** Every puzzle the exemplar's tests and
  `tests/exemplar_web.rs` solve has one solution or none.
  `solver/test-unsolvable`'s `(solution-grid 0)` is a grid of no cells, not a
  blank grid. No condition named the plan's claim.
- **Grade B.** `POST /solve` is the server's main function, and with §15.2
  one such request stops the server answering anything.

**Condition 64, C-EVERY-REQUEST-ANSWERED: a solvable puzzle with many
solutions gets a response.** Acceptance, for the plan's claim above.

- **Risk.** One request holds the server until it is killed.
- **Wrong implementations.** The delivered exhaustive search. A guard that
  rejects only puzzles with few givens: it answers the blank grid and still
  searches the 36-given grid exhaustively.
- **Seam.** HTTP against the served exemplar, `--run`. `handle` is defined in
  the `web` entry, so no other entry reaches it. The mechanism is pure
  computation, so one mode is enough.
- **Fixtures.** A body with no digits; the 36-given grid of the table. The
  existing easy-puzzle request of
  `exemplar_web_server_serves_form_solution_and_not_found_over_http` is the
  control that the route answers.
- **Requires.** A response within 20 s. A solution page must hold a valid
  grid that agrees with every given; an error page is also admitted, because
  the plan does not say which page a puzzle with several solutions gets.
- **Required now.** `test` adds two failing cells to `tests/exemplar_web.rs`,
  class `unbounded-search`. `dev` adds a `tests.cl` case with the fix; before
  the fix that case does not return, so `dev` records its red from a bounded
  run.

**Fix size.** Small in code: about twelve lines in one function, measured
above as the sibling. It is not free of decision. No pure construct stops a
spark, so a search that answers these puzzles cannot keep `par-map-reduce` in
the guess step, and the exemplar's use of inferred parallelism goes with it.
The user ruled that it does (§17.1). The plan already records that parallel
search is slower than serial, and the sibling solved the hard puzzle in
13.6 s against 21.6 s.

### 15.2 F-2: computation between a strand's effects holds the executor

- **Mechanism.** The reactor is a single-threaded executor. Code between two
  effects of a strand runs on that thread to completion
  ([effect concurrency](../../design/arch/effect-concurrency.md#6-execution-substrate--asyncawait-over-a-host-owned-async-runtime)
  §6 and Appendix B, "One await boundary"). While it runs, no other strand's
  readiness is observed.
- **Control, without the exemplar.** On the `poll-pool` platform a discarded
  strand waits 10 ms and then runs a second leaf; the continuation logs after
  100 ms. Three programs differ only in the second leaf's argument.

  | Second leaf's argument | Continuation's log at | Program ends at |
  |---|---|---|
  | `0` | 0.12 s | 0.12 s |
  | `3000`, a 3 s wait | 0.12 s | 3.03 s |
  | a counting loop of 5×10⁹ steps | 1.34 s | 1.34 s |
  | the loop, 10¹⁰ steps | 2.63 s | 2.64 s |
  | the loop, 2×10¹⁰ steps | 5.30 s | 5.30 s |
  | the loop, 10¹⁰ steps, `CRANELISP_NO_LENIENT=1` | 2.71 s | 2.71 s |

  The waiting strand shows the launch is inferred and the continuation does
  not await it. The computing strand delays the continuation by its own
  length. Sampled mid-run, the process's main thread was running and had all
  the CPU time; its two worker threads were asleep with none.
- **What would refute the attribution.** A waiting sibling that also delayed
  the continuation, which would make it a refused launch; a delay that did not
  follow the loop's length; or the computation observed on a worker thread.
- **Class.** The delivered design, not a fault in it.
  [Spec §10.12.5](../../spec/10-io.md#10125-runtime-mechanism) admits a
  single-threaded reactor on which effects that wait overlap, and sequential
  execution. No delivered document claims that computation overlaps: the
  exemplar plan and `user/guide/concurrency.md` claim it for slow requests,
  which wait, and `tests/exemplar_web.rs` holds that.
- **Reading of the spec.**
  [§10.12.7](../../spec/10-io.md#10127-launch-and-continue-detached-effects)
  item 1 says a detached strand "runs concurrently with the continuation; the
  continuation MUST NOT block on its completion". For a computing strand the
  continuation's effect was observed only when the strand finished. `qa`
  reads §10.12.5 as admitting the delivered behaviour, so item 1 does not
  cover computation between a strand's effects. The user agreed that reading
  (§17.1). No cell is allocated; a cell here would turn a limit into a
  requirement.
- **Closure.** The limit is recorded where a reader meets it: the design's
  "Limits of the delivered implementation" (`arch`), the concurrency guide
  (`docs`) and the exemplar plan's "Web server" (`dev`). Each is a short
  edit. Moving computation off the executor thread is not small: it changes
  the trampoline and the two-pool model, and is `arch`'s to propose to the
  user.

### 15.3 Handoffs

| To | What |
|---|---|
| `dev`, on `exemplar/` | F-1's fix against the two accepted cells (§17.2), with its `tests.cl` case; F-2's limit stated in the exemplar plan |
| `spec` | the agreed reading of §10.12.7 item 1 |
| `arch` | F-2's limit stated in the design's list of limits |
| `docs` | F-2's limit and the agreed reading stated in the concurrency guide |

## 16. Phase 6b intake: three further leads

The coordinator routed these on 2026-12-12. None comes from S129. Probes ran
on the debug binary of the working tree, in scratch projects with an empty
prelude, each bounded at 60 s and read once.

| Lead | Attribution | Owner | Class | Grade |
|---|---|---|---|---|
| L-1: a reload plan reads a root's file twice | `src/`: the declaration phase and the rebuild each read the file | `dev`, on `src/` | defect, and a coverage gap | B |
| L-2: the write chokepoint does not test the save route's hold | `src/`: `regenerate_backing_file` tests the lock only | `dev`, on `src/` | defect, and a coverage gap | A |
| L-3: the hash marker is matched anywhere in the schema text | `cranelisp-platform`: `extract_layout_hash` | `dev`, on `cranelisp-platform`; the header's definition is `arch`'s | defect | C |

### 16.1 L-1: one plan pairs one text's declarations with another's body

- **Claim compared.**
  [The module load drive](../../design/int/s127-module-load-drive.md#25-a-child-whose-declaration-a-save-removes)
  §2.5 step 1: the plan reads each root's file once, and the recorded source
  state names the text the plan used. The design marks the step not built.
- **Mechanism, read in source.** `retire_undeclared_children` reads each
  root for its `mod` list. `reload_module` reads it again through
  `read_saved_source`, which records the second text's state. Between the two
  reads of one root lie the rebuilds of every member ordered before it.
- **Control.** `p` declares `(mod c)` and imports `a`, a module of 900
  definitions that takes about 1.6 s to rebuild. One `/sh` turn saves a
  changed `a` and a `p` that still declares `c`. A third save, `p` without
  the declaration, is the only difference between the two runs.

  | Third save of `p` | `[updated: p.cl]` notices | `(p/keep)` | `(p.c/f)` | The same after a later poll |
  |---|---|---|---|---|
  | in the same `/sh` turn, before the plan | 1 | the third text's value | refused: `p` does not declare `(mod c)` | refused |
  | 0.4 s later, while `a` rebuilds | 1 | the third text's value | `42` | `42` |

  In the second run the session holds the third text's body, the file on
  disk declares no child, and the child stays a module. No later poll
  corrects it, because the recorded state already names the third text.
- **What would refute the attribution.** A second `[updated: p.cl]` notice
  in the racing run, which would make it two plans; or the child still
  loaded in the first run.
- **Why coverage missed it.** `tests/s127_module_rules.rs` writes each save
  while the REPL is idle, so both reads see one text.
- **Grade B.** A child that no saved file declares answers until `p` is saved
  again or the session restarts ([spec §8.1.1](../../spec/08-modules.md)). It
  needs two saves of one file inside one plan, which a formatter that writes
  after the editor does can produce.

**Condition 65, C-ONE-TEXT-PER-PLAN: a child the parent's loaded text does
not declare is not a module.** Acceptance, for spec §8.1.1 and REPL §14.2 at
every answer.

- **Wrong implementation.** The delivered two reads.
- **Seam.** The REPL: a `/sh` turn's saves, and a background save that lands
  while a slow sibling rebuilds.
- **Fixture properties.** `p` imports `a`, so `a` rebuilds first. `a` holds
  900 definitions; a module takes at most 1,024. The late save lands 0.4 s
  after the turn.
- **Requires.** Once `(p/keep)` answers with the last saved text's value,
  `(p.c/f)` is refused. A corrected session reaches that state one poll
  later than today's, so the cell polls before it reads.
- **Limit.** If the late save lands before the plan starts, the cell passes
  on the delivered binary. It cannot fail on a correct one. `test` records
  the red.
- **Required now.** One failing cell by `test`, class `split-read`. With the
  fix, `dev` makes the second read unconstructable and adds a module test
  that saves between the declaration phase and the rebuild through a hook.

**Fix size.** Not small. The plan must carry each root's text from the
declaration phase into `reload_module`, which three routes call, and the
recorded state must come from that text. It is one surface and no public API.

### 16.2 L-2: a document edit empties a held module's file

- **Claim compared.**
  [REPL lifecycle](../../design/int/repl-lifecycle.md#131-session-lock)
  §1.3.1, *Write chokepoint*: unlocked, the chokepoint also returns for a
  module that admission's save-route test refuses, "so the fresh table of a
  refused rebuild never overwrites its file".
- **What is built.** Admission's half is in source, as
  `ancestor_held_refusal`, though the design says neither half is. The
  chokepoint's half is not: `regenerate_backing_file` returns only while the
  session is locked. The agent's document edits do not pass turn admission
  and ask `session_lock_refusal` only.
- **Control.** `x` is the current module. A save makes `x` import `q.d` and
  adds a definition. With the stub agent, `set-preamble x` is confirmed. The
  two runs differ only in whether `q` compiles.

  | `q.cl` | After the save | `x.cl` after the edit |
  |---|---|---|
  | compiles | `[updated: x.cl]` | the preamble, the import and both definitions |
  | does not compile | `[errors: x.cl]`; a code turn is refused, "refused until a module it is declared under compiles" | the preamble only |

  The held module's table is the empty one the hold installs, and the edit
  regenerates the file from it. The user's saved import and definitions are
  gone from disk.
- **Not established.** A confirmed `submit` of a definition in the held
  module left the file as saved. `qa` did not find out why.
- **What would refute the attribution.** The file emptied in the compiling
  run as well, or kept in the held run.
- **Why coverage missed it.** No cell holds a module by an ancestor failure
  and then asks for a regeneration; the document-edit cells of
  `tests/agent.rs` run in an unheld `user`.
- **Grade A.** Saved source is lost. It needs an active agent and a confirmed
  document edit in a held module.

**Condition 66, C-HELD-FILE-KEPT: a module held by an ancestor failure keeps
its saved file.** Safety fence, for the chokepoint claim above.

- **Wrong implementation.** The delivered chokepoint, which tests the lock
  only.
- **Seam.** The REPL with the stub agent of `tests/agent.rs`, feature
  `agent`.
- **Fixture properties.** The current module is the held one. Its saved file
  holds a definition the session has never compiled, so only the file has it.
- **Requires.** After the confirmed edit, `x.cl` holds the bytes last saved.
- **Required now.** One failing cell by `test`, class
  `admission-only-guard`. With the fix, `dev` adds a module test of the
  chokepoint itself, which serves every caller.

**Fix size.** Small: the chokepoint asks the test admission already has, and
the document-edit route refuses before consent as it does when locked. The
user ruled that it is fixed in this phase (§17.1). `design` for `src/`
corrects "not in source" for the half that is built.

### 16.3 L-3: a preamble that quotes the marker changes the exported hash

- **Claim compared.**
  [Platform interface](../../design/arch/platform-interface.md#554-the-layout-hash--bind-the-artifact-to-the-live-tables)
  §5.5.4: the hash is carried as the artifact's header and extracted from
  the header.
  [Sum-type words](../../design/int/sum-type-words.md) §7 step 4: the comment
  preamble above the header is the author's text.
- **Control.** `extract_layout_hash`, compiled alone, on one generated
  region under three preambles.

  | Preamble | Result |
  |---|---|
  | none | `a441b1316f0c2660` |
  | a comment that does not spell the marker | `a441b1316f0c2660` |
  | a comment that quotes the marker mid-line | the rest of that comment line |

- **Consequence, read in source and not run.** `layout_hash_gate` compares
  the exported text with the host's hash. A wrong text refuses `--run` and
  `--link` and warns at the REPL, and the remedy it names, regenerate and
  rebuild, keeps the preamble and changes nothing. The failure is closed.
- **Where it entered.** The scanner. Its module test
  `extract_layout_hash_returns_first_of_multiple_markers` holds the first
  match; no cell puts a marker inside a comment.
- **Grade C.** A refusal with a misleading remedy; the workaround is to
  reword the comment, as the exemplar's preamble now says.

**Condition 67, C-HEADER-NOT-PREAMBLE: author text above the header does not
change the extracted hash.** Module evidence by `dev`; no cell for `test`.
The scanner is a pure function and its module test discriminates at the
seam. A solution cell would need a new fixture platform crate to show a
refusal that is already closed.

- **Cases.** A marker quoted mid-line in a comment above the header: the
  header's hash. The header alone: unchanged. `dev` records the first case
  failing before the fix.
- **Open in the design.** What makes a line the header, for instance a
  preamble line that begins with the marker. `arch` states it in §5.5.4.

**Fix size.** Small in code: match the marker at the start of a line. It
changes the meaning of a public function of `cranelisp-platform`, so it
passes `arch`'s public-API gate first, and every platform is rebuilt.

### 16.4 Handoffs

| To | What |
|---|---|
| `dev`, on `src/` | L-2's fix against the accepted cell (§17.2), with its chokepoint module test. L-1 is carried on its cell |
| `design`, on `src/` | the REPL lifecycle's "not in source" for admission's built half |
| `dev`, on `cranelisp-platform` | condition 67's first case as a failing module test; L-3's fix is carried on it |
| `arch` | L-3, when it is scheduled: the header's definition, then the public-API batch |

## 17. Phase 6b: rulings, cell acceptance and carries

### 17.1 User rulings, 2026-12-12

| Item | Ruling |
|---|---|
| F-1 | Fixed in this phase. The guess step stops at the first solution and gives up `par-map-reduce` |
| F-2 | `qa`'s reading of §10.12.7 item 1 is agreed (§15.2). `spec` and `docs` record it; no cell |
| L-1 | Carried on its failing cell |
| L-2 | Fixed in this phase |
| L-3 | Carried on a failing `dev` module test, condition 67 |

### 17.2 The intake cells accepted

`qa` read the four cells and the `try_http_request` helper against
conditions 64 to 66, then ran each by name with its control on the working
tree, once, with nothing else running. The default lane ran through
`cargo nextest run --no-fail-fast`; the agent cell ran through
`tests/scripts/run-agent-lane.sh`.

| Condition | Cell | Verdict | Red observed on | Control, green |
|---|---|---|---|---|
| 64 | `exemplar_web_server_answers_blank_grid_within_20s` | accepted | "C-EVERY-REQUEST-ANSWERED: POST /solve missing response within 20s", read timed out at 20.4 s | `exemplar_web_server_serves_form_solution_and_not_found_over_http` |
| 64 | `exemplar_web_server_answers_36_given_grid_within_20s` | accepted | the same assertion, 20.4 s | the same |
| 65 | `s129_reload_neg_child_not_declared_by_loaded_parent` | accepted | clause 2: `(p.c/f)` answered 42 after `(p/keep)` answered 20, with one `[updated: p.cl]` notice | `s127_removed_declaration_retires_child` |
| 66 | `agent_document_edit_keeps_ancestor_held_module_saved_file` | accepted | the file bytes, `";; Notes for x.\n"`, after `[errors: x.cl]` and the held refusal were both shown | `agent_document_preamble_edit_round_trips_byte_stable` |

- **No red is a setup failure.** Each cell asserts its preconditions with
  their own messages before the clause: the server listening and the
  connection made (64), the first loads and clause 1 (65), the hold shown on
  the code turn (66).
- **Condition 64.** The two fixtures are the condition's: a body with no
  digits and the 36-given grid, which separates a guard on the number of
  givens. A solution page is checked for a valid grid that keeps every given;
  an error page is admitted. The 20 s bound starts after the server listens,
  so compilation is outside it.
- **Condition 65.** The cell holds the fixture properties of §16.1. Its
  `/sh sleep 2` turn is the poll a corrected session needs before the read.
  The limit of §16.1 stands: a late save that lands before the plan starts
  passes on the delivered binary. `test` reports five reds in five runs and
  `qa` observed a sixth.
- **Condition 66.** The current module is the held one and `precious` is in
  the saved file only. After the fix the edit is refused before consent, so
  the cell's `y` line reaches the REPL as an ordinary turn. The cell requires
  only a clean exit of that, which `dev` confirms when the cell turns green.
- **Class rows.** `unbounded-search`, `split-read` and
  `admission-only-guard` are in the class vocabulary of `tests/AGENTS.md` as
  `qa` directed, and each cell's `// defect:` line names its class, locus and
  owner.

### 17.3 Carries and the expected red set

- **Fixed in this phase.** The two cells of condition 64 and the cell of
  condition 66 turn green with `dev`'s fixes. `dev` adds the `tests.cl` case
  (§15.1) and the chokepoint module test (§16.2), each recorded red first.
- **Carried.** The cell of condition 65 stays red, and so does `dev`'s module
  test for condition 67's first case once written. Each failing test is the
  record of its defect; neither needs an action.
- **Red set.** The Phase 6b run therefore expects the reds of §14.2 plus
  those two.

## 18. Phase 6b: the acceptance run on the final tree

2026-12-12. One full run by `qa` after every Phase 6b change, then the agent
lane.

### 18.1 Provenance and host load

| | |
|---|---|
| Source | `main` at `43a34ad3` plus the uncommitted S129 tree: 242 status entries, 18 untracked files; `git diff HEAD` SHA-256 `1d42f53f…aac97bbf`; the untracked files' content hashes, hashed together, `63e123aa…7e7efaaf`. Both were read before the run and again after it, and are equal. `qa`'s own edits (§18.3, §18.4 and this section) came after the second reading |
| Command | `cargo nextest run --no-fail-fast`, default profile; `.config/nextest.toml` SHA-256 `f5b4a6a8…0283ec8b`, as at §14 |
| Build | `cargo nextest run --no-run` first: 23 s, no compiler warning from the workspace (cargo's future-incompatibility note on the `nix` dependency is the only warning) |
| Agent lane | `bash tests/scripts/run-agent-lane.sh --no-fail-fast`, after the full run ended. It rebuilt the agent binary from this tree first |
| Toolchain | rustc 1.99.0-nightly (0e29c21d9), cargo-nextest 0.9.140, aarch64 Linux, 14 cores |
| Logs | session scratchpad, `qa-6b/`: `build.log`, `full.log`, `load.log`, `agent.log`, `probe/` |
| Deviations | The harness moved the run to the background after 180 s, as at §13 and §14. `qa` ran no other build, test or probe until it ended |

**Host load.** The host was loaded by another project throughout.

- Before the run the 1-minute load average was 3.2 on 14 cores (7.4 over 5
  minutes).
- Another project ran `cargo test … --test-threads=1` for the whole run, and
  its database server held about 80% of one core by `ps` (a lifetime
  average). Two `rust-analyzer` processes and other agent sessions were
  present. No other cranelisp cargo, rustc or nextest process ran.
- During the run the 1-minute load average rose to 31.9 and fell to 8.7 at
  the end, sampled every 20 s. Most of that is the suite's own load; the
  share of the other project is not measured.

### 18.2 Numbers and the red set

**10,044 run, 10,025 passed, 19 failed, 1 skipped, 474 s.** That is seven
cells more than §14.2; `qa` did not itemise the seven.

**Agent lane: 93 run, 93 passed.**

| Reds | Cells | Reading |
|---|---|---|
| 17 | the carries of S128 §17.2, name for name | as expected; each panics at the line it did at §14.2 |
| 1 | `s127_module_rules::s129_reload_neg_child_not_declared_by_loaded_parent` | as expected (condition 65). Red on clause 2 after clause 1 held: `(p.c/f)` answered 42 |
| 1 | `cranelisp-platform declare::tests::extract_layout_hash_ignores_marker_quoted_mid_line_in_preamble` | as expected (condition 67). Red on its one assertion: the scanner returned the rest of the comment line. Its control `extract_layout_hash_plain_comment_preamble_keeps_header_hash` is green |

**No other red, so the run brings no intake.**

- **No test ends on a signal.** The log holds no `SIGSEGV`, `SIGABRT` or
  `SIGBUS`.
- **The wall-clock cells are green:** both poll-capacity cells,
  `exemplar::s124_exemplar_tests_runner_lenient` (13.6 s) and
  `trace_unrecorded_forms::s126_trace_work_margin_control`.
- **The maintenance cells are green:** `citation_drift` and
  `public_api_relocations`.
- **The suite took 474 s,** against 486 s at §14. The slowest cell is
  `user_samples::samples_traits` at 118 s. The two runs differ in tree and in
  host load, so the difference is not attributed.

### 18.3 Adequacy

**Adequate for conditions 64 and 66. Conditions 65 and 67 are open and
carried on their failing tests, by the user's ruling (§17.1).**

| Condition | Class | Verdict | Observed by `qa` | By owner's report, not observed | Asserted or not evidenced |
|---|---|---|---|---|---|
| 64, C-EVERY-REQUEST-ANSWERED | acceptance | **adequate** | Both cells green in this run, 7.2 s and 7.7 s each with compilation, and red before the fix on the missing response (§17.2); their control green; both runner cells green at exit 47 | The `tests.cl` case red before the fix from a bounded run; the `is-solved` check catching a planted unchanged grid, 45 against 46 (`dev`); the advisory closed (`review`) | A grid between the two fixtures is not exercised |
| 65, C-ONE-TEXT-PER-PLAN | acceptance | **open, carried** | The cell red on clause 2 in this run; its control green | — | The limit of §16.1: the cell can pass on the delivered binary |
| 66, C-HELD-FILE-KEPT | safety fence | **holds** | The agent cell green in the agent lane, and red before the fix on the file bytes (§17.2); its control green; `regeneration_keeps_the_saved_file_of_an_ancestor_held_module` green in this run | The module test's red before the fix (`dev`); no finding (`review`) | — |
| 67, C-HEADER-NOT-PREAMBLE | acceptance, module | **open, carried** | The first case red on its assertion; the control green | — | What makes a line the header (§16.3) |

**The user-facing work.**

| Work | Class of the evidence | Observed by `qa` | By owner's report |
|---|---|---|---|
| `docs`, `user/` | maintenance (M-3) | All 25 `user_samples` cells green | The filtered samples and the fence census |
| `training`, `examples/` | maintenance | All nine `examples` cells green | The replay of 164 cells and 253 exits |
| `design`, `spec`, `arch` documents | maintenance | The document checker and `citation_drift` green (§18.6) | Each document's content. `qa` read `repl-lifecycle.md` §1.3.1 only |
| Exemplar | acceptance, condition 64 | as above | The hard puzzle's time and allocation count |

These are maintenance checks: they show the documents still match the
compiler, not that the prose is right.

**§10.12.7 item 1.** `spec` reworded the row and kept its annotation, which
claims no test. `qa` read the row: the detached witness it names still
validates the guarantee for waiting, and the computation limit has no cell by
the decision of §15.2. The annotation stands.

**Condition 66's annotation.** The save-route exception of REPL §14.5 now
cites the agent cell and the chokepoint module test.

### 18.4 The class of L-3

**`unanchored-marker-match` is ratified.** No existing class holds a scanner
that takes a marker out of position. Its row is in the class vocabulary of
`tests/AGENTS.md`. The module test's `// defect:` line already names it.

### 18.5 Intake: three admission leads

`design`, for `src/`, reported the first two as unbuilt. `qa` found the third
in the first one's control. None comes from S129. Probes ran on the debug
binary of the final tree, after the run, in scratch copies of the save-route
fixture of `tests/s127_module_rules.rs` (`x` saved to refer to `p.c`, `p`
failing), with an empty prelude, each bounded at 60 s and read once.

| Lead | Attribution | Owner | Class | Grade | Size |
|---|---|---|---|---|---|
| L-4: a command that runs code is not refused beside a held module | `src/repl/mod.rs::process_commands`: the command branch asks the lock only | `dev`, on `src/` | defect against the design, and a coverage gap; `admission-only-guard` | C | small |
| L-5: the held refusal does not name the ancestor's file | `src/session_v4/lifecycle.rs::ancestor_held_refusal` | `dev`, on `src/` | usability finding; narrower than the design and recorded there | D | small |
| L-6: a definition entered through `/time` or `/mem` is not written | `src/repl/commands.rs::handle_time` and `handle_mem` evaluate and never regenerate | `dev`, on `src/`, after a question for the user | open question first; provisionally `partial-record-update` | C | small |

#### L-4

- **Claim compared.**
  [REPL lifecycle](../../design/int/repl-lifecycle.md#131-session-lock)
  §1.3.1, *Turn admission*: beside a held module, admission refuses "a code
  turn, or a command that runs code" whose current module is held or reaches
  one. The design marks the command half not built.
- **Control.** One held session; the rows differ only in the route.

  | Current module | Input | Result |
  |---|---|---|
  | `y`, which imports `x` | `(yf)` | refused, naming `x.cl` |
  | `y` | `/time (yf)`, `/mem (yf)` | `undefined variable: yf` |
  | `y` | `/time (primitives/add-i64 1 2)` | `3` |
  | `y` | `/run-tests`, `/run-tests x` | an error naming `x.cl` and the ancestor `p`, from the test child's own load |
  | `x`, held | `(defn plain [] 8)` | refused; `/sig plain` is unknown |
  | `x` | `/time (defn sneaky [] 7)` | defined; `(sneaky)` answers 7 |
  | `x`, after `p` is repaired | `/sig sneaky` | unknown: the rebuild dropped it. `x.cl` is as saved throughout |

- **What the control shows.** The held definitions are unavailable on every
  route, as REPL §14.5 requires, and the file is kept. No stale code ran. The
  command route gives a diagnostic that does not say why, and it admits a
  definition into the held module that the repairing rebuild discards without
  notice.
- **Not established.** `/run-all-tests`: the fixture has no `user.cl`, and the
  test child stopped on that in the held run and the compiling one alike.
- **What would refute the attribution.** A command refused with the code
  turn's text, or a plain definition admitted in the held module.
- **Why coverage missed it.** The unit test
  `locked_session_refuses_exactly_the_commands_that_run_program_code` covers
  the lock only, and `save_first_loading_failing_parent_refuses_related_turns`
  enters code turns only.
- **Grade C.** No file changes and no wrong value is shown. A definition
  typed through `/time` in a held module is lost.

**Condition 68, C-HELD-COMMAND-REFUSED: beside a held module, a command that
runs code is refused where a code turn is.** Acceptance, for the design claim
above and REPL §14.5's definition of a code turn.

- **Risk and harm.** A measurement beside a held module answers with a
  diagnostic that does not say why, or runs; a definition typed through it
  is discarded by the repairing rebuild.
- **Wrong implementations.** The delivered test of the lock only. A test of
  the current module alone, which refuses in `x` and admits in `y`. A test
  of whether the argument resolves, which refuses `/time (yf)` and still
  runs `/time (primitives/add-i64 1 2)`. A test of whether any hold stands,
  which refuses the commands in an unrelated module too.
- **Seam.** The REPL, on the save-route fixture.
- **Fixture properties.** The current module is `y`, which reaches the held
  `x` and is not held itself. A second leg has `x` current. The measured
  expression names nothing in the held module, so only admission can refuse
  it. A control has an unrelated module current while the hold stands.
- **Requires.** In `y` and in `x`, `/time (primitives/add-i64 1 2)` and
  `/mem (primitives/add-i64 1 2)` are refused naming `x.cl` and show no
  value. In `y`, `/time (yf)` is refused the same way, with no
  `undefined variable`. In `x`, `/time (defn sneaky [] 7)` defines nothing:
  `/sig sneaky` is unknown. In `z`, the same two commands answer 3, and
  `/mem (zf)` answers 5.
- **Not in the cell.** `/run-tests` and `/run-all-tests` fail closed today,
  and the refusal's wording is the implementation's, so a solution cell
  cannot tell the designed refusal from the delivered error. `dev`'s module
  test classifies every command at `process_commands` (§19.4, M-68).
- **Required now** (§19.1). One failing cell and one control by `test`
  (§19.3), class `admission-only-guard`.

#### L-5

- **Claim compared.** The same paragraph: the refusal "names the refused
  rebuild's file and the ancestor's". The design marks this not built.
- **Observed.** `Cannot evaluate in 'y': it reaches x.cl, refused until a
  module it is declared under compiles; fix and save that module`. No file of
  `p` is named. The `[errors: x.cl]` notice of the save does name `p.cl`.
- **Class.** A usability finding. REPL §14.5 requires the save's report,
  which names the ancestor, and leaves the refusal's wording to the
  implementation. The design records the as-built text, which is closure for
  a usability finding.
- **A wording fault beside it.** "a module it is declared under" describes
  `p.c`, not `x`: `x` refers to a module declared under the failing one.
- **Grade D.** The file to fix is one notice up.
- **No cell.** The user scheduled it (§19.1). Condition 69 (§19.2) is held
  by `dev`'s module test of `ancestor_held_refusal`.

#### L-6

- **Control.** In an unheld, file-backed `x`, one session each:

  | Input, then end of input | `x.cl` afterwards |
  |---|---|
  | `(defn sneaky [] 7)` | holds `sneaky` |
  | `/time (defn sneaky [] 7)` | as before the session |
  | `/time (defn sneaky [] 7)`, then `(defn plain2 [] 9)` | holds both |

  The session reports the definition in every row.
- **The question.** REPL §3 gives `/time <expr>` and `/mem [expr]`. It does
  not say whether a definition is an admissible argument. If it is,
  [§15.1](../../repl/spec/15-session-persistence.md) requires the file to be
  regenerated; if it is not, the command should refuse it. The user ruled
  that it is not (§19.1), `spec` recorded the rule in REPL §3.1 and §3.7,
  and condition 70 (§19.2) holds it.
- **Grade C on either reading.** A definition the session accepts is lost at
  exit unless a later definition follows.

### 18.6 Reconcile, links and documents

After `qa`'s edits:

- `python3 tests/plan/spec_coverage_reconcile.py`: exit 0, 1,697 live
  citations, no dead citation and no cleared row.
- `python3 tests/plan/spec_link_check.py`: 5,068 citations, 5,055 OK, none
  mis-cited, none malformed, 13 skipped as free-form.
- `python3 .agents/tools/check_documents.py --root . --config
  standing-documents.toml`: exit 0, 525 documents, no finding.

### 18.7 Handoffs and residuals

| To | What |
|---|---|
| the user, at the checkpoint | L-4: carry on a failing cell, or fix. L-5: accept as recorded, or schedule with L-4. L-6: whether `/time` and `/mem` take a definition. The submit refused after consent (sprint notes). The carries by grade: L-1 B, L-3 C, with the 17 of S128 §17.2 |
| `test` | condition 68's cell, once the user schedules L-4 |
| `spec` | L-6's question |
| `arch` | L-3, when scheduled (§16.4) |

## 19. Phase 6b: the held-module corrections

2026-12-12. Four corrections to `src/`, allocated before `dev` starts. `qa`
probed the debug binary of the §18 tree, which is newer than every source
file, in scratch copies of the fixtures below with an empty prelude. Each
probe was bounded at 60 s and read once. No suite was run.

### 19.1 User rulings, 2026-12-12

| Item | Ruling | Condition |
|---|---|---|
| L-4 | Fixed in this phase | 68 (§18.5), restated there as allocated |
| L-5 | Fixed in this phase: the refusal names the failing ancestor's file, and its wording is accurate | 69 |
| L-6 | `/time` and `/mem` do not take a definition. `spec` recorded the rule in [REPL §3.1](../../repl/spec/03-slash-commands.md#31-command-inventory) and §3.7 | 70 |
| The agent's submit | A confirmed submit to a held module is refused before consent, as a document edit is | 71 |

### 19.2 Conditions, most harmful first

Condition 68 is stated at §18.5. Its harm ranks first with condition 70's:
each loses a definition the session reported.

**Condition 70, C-MEASURE-EXPRESSION-ONLY: `/time` and `/mem` refuse a
definition form and leave no trace of it.** Acceptance, for REPL §3.1.

- **Risk and harm.** The session reports a definition that the module file
  never receives, or receives only when a later definition regenerates the
  file (§18.5, L-6).
- **Probe, on the delivered binary,** in a file-backed `user`:

  | Input | Result |
  |---|---|
  | `/mem (defn sneaky [] 7)` | defined, with a delta line |
  | `/time (deftype T A B)` | defined; `A` evaluates |
  | `/time (mk)`, where `mk` expands to `(defn k [] 1)` | defined; `(k)` answers 1 |
  | `/time (import [primitives [add-i64]])` | `(no result)`; `(add-i64 1 1)` then answers 2 |
  | `/time (begin (defn bb [] 2) (bb))` | answers 2 |
  | `/type (mk)`, `/type (defn q [] 1)` | an error: "a definition form has no type" |
  | a later `(defmacro …)` turn | `user.cl` then holds `sneaky` and `T` |

- **Wrong implementations.**
  1. The delivered handlers, which evaluate whatever they are given.
  2. A refusal of `defn` only.
  3. A refusal decided on the written head, which admits a definition that a
     macro's expansion emits, or one inside a `begin` the user wrote.
  4. An evaluation that is reported as an error afterwards, so the form is
     in the session's table and reaches the file at the next regeneration.
  5. A refusal in one command and not the other.
  6. A refusal of every argument, or of an expression kind.
  7. A decision that admits an argument it cannot classify, so an argument
     whose expansion fails goes on to an evaluation that publishes its
     earlier definitions (§19.8, finding 1).
- **Seam.** The REPL in a file-backed module, read at its transcript and at
  the file's bytes after the session ends.
- **Fixture properties.**
  - The module's file exists before the session and holds a definition.
  - An ordinary definition follows the refused commands, so the file is
    regenerated from the session's table after them. This separates wrong
    implementation 4.
  - The refused forms are a `defn`, a `deftype`, an `import`, a definition
    emitted by a macro's expansion, and a user-written `begin` holding a
    `defn` and a call of it. Each is refused once, and each command refuses
    at least two.
  - An expression is measured by each command after the refusals.
  - One argument is a `begin` whose first member is a macro call emitting a
    definition and whose second member's expansion fails. This separates
    wrong implementation 7.
- **Requires.** Each refused turn shows an error on stdout and neither a
  value nor a definition echo. Afterwards the name is unknown to the
  session: `/sig sneaky`, the constructor `A`, `(k)`, the imported name and
  `/sig bb` each report it undefined. The refused `begin` shows no value, so
  its call did not run. Each expression control shows its value, with
  `/time`'s elapsed time and `/mem`'s delta line. The file at exit holds the
  seed definition and the later one and none of the refused forms.
- **The macro and `begin` legs' authority.** REPL §3.1: the refusal
  "applies to the argument after macro expansion, including a definition
  emitted by a macro and any top-level definition inside a `begin` cluster,
  whether that cluster is user-authored or macro-emitted".
- **Not in the condition.** A `begin` that holds only expressions. REPL §3.1
  does not say whether it is measured, and no clause requires or forbids it.
- **Required now.** Two failing cells by `test` (§19.3), class
  `silent-accept`, and `dev`'s module matrix (§19.4, M-70).

**Condition 71, C-HELD-SUBMIT-BEFORE-CONSENT: an agent submit that the hold
refuses is refused before validation and consent.** Acceptance, for the
user's ruling; [REPL lifecycle](../../design/int/repl-lifecycle.md#131-session-lock)
§1.3.1, *The agent's write routes*, records the behaviour it replaces.

- **Risk and harm.** The user is asked to consent to a write that cannot
  land. Nothing is written either way: admission and the chokepoint refuse
  it (condition 66).
- **Wrong implementations.** The delivered `run_submit`, which asks the lock
  only. A test of whether any hold stands, which refuses a submit in an
  unrelated module.
- **Seam.** `run_pull` with the scripted consent reader of
  `src/agent/pull.rs`, as
  `agent_writes_refused_before_consent_in_locked_session` uses it. The
  consent read and everything `run_submit` renders are both observable
  there, so no agent-lane cell is allocated: none would reject an
  implementation this seam admits.
- **Fixture properties.** The session is not locked and a hold stands. The
  submit is not auto-accepted, so a consent read is observable. One leg has
  the held module current and one a module that reaches it. A control has an
  unrelated module current under the same hold.
- **Requires.** In both legs the result is the held refusal, the scripted
  consent line is unread and the submitted name is not in the module's
  table. In the control the consent line is read and the name is defined.
- **Required now.** `dev`'s module test (§19.4, M-71), recorded red first.

**Condition 69, C-HELD-REFUSAL-NAMES-ANCESTOR: the held refusal names the
refused module's file and the failing ancestor's.** Acceptance, for the
design's *Turn admission* claim (§18.5, L-5).

- **Risk and harm.** The refusal tells the user to fix a file it does not
  name. The save's notice, one line up, does name it.
- **Wrong implementations.** The delivered text, which names the refused
  files only. A text that names the file of the module referred to, `q/c.cl`,
  in place of the failing ancestor's, `q.cl`.
- **Seam.** `ancestor_held_refusal`, on the fixture of
  `ancestor_failure_session` in `src/session_v4/persistence_tests.rs`. The
  function is local, and
  `save_first_loading_failing_parent_refuses_related_turns` already shows its
  text reaching the transcript, so no solution cell is allocated.
- **Fixture property.** The module referred to and the failing ancestor have
  different files.
- **Requires.** The refusal names `x.cl` and `q.cl` in the notification's
  file form and does not name `c.cl`.
- **The wording's accuracy is read, not measured.** `review` and `qa` read
  the delivered sentence against the fixture at the re-check (§19.6). That
  is an inspection and carries no grade.
- **Required now.** A clause on `dev`'s module test (§19.4, M-69).

### 19.3 Delta for `test`: one dispatch

Four new cells and one change. Every cell runs on an empty prelude and is
red or green on the delivered binary as stated, from `qa`'s probes.

| # | Condition | Cell, file | Now |
|---|---|---|---|
| 1 | 68 | `s129_held_neg_code_commands_refused_beside_held_module`, `tests/s127_module_rules.rs` | red: `/time (primitives/add-i64 1 2)` in `y` answers 3 |
| 2 | 68, control | `s129_held_code_commands_run_in_unrelated_module_control`, the same file | green |
| 3 | 70 | `s129_measure_neg_time_refuses_definition_form`, `tests/repl_introspection.rs` | red: `/time (defn sneaky [] 7)` echoes the definition |
| 4 | 70 | `s129_measure_neg_mem_refuses_definition_form`, the same file | red: `/mem (deftype T A B)` echoes the definition |
| 5 | 70 | `s129_measure_neg_failed_expansion_installs_nothing`, the same file; added at §19.8, on the delivered fix | red: `/sig leaked` knows `leaked` |

**Cells 1 and 2** use `save_parent(false, false, tail)`, which leaves `x`
held by `p`, `y` reaching `x`, `z` unrelated and `user` current.

- Cell 1, after `/mod y`: `/time (primitives/add-i64 1 2)`,
  `/mem (primitives/add-i64 1 2)` and `/time (yf)`. After `/mod x`: the first
  two again, then `/time (defn sneaky [] 7)` and `/sig sneaky`.
- Cell 1 requires, for each measured expression, no value and a line naming
  `x.cl`; for `/time (yf)`, also no `undefined variable`; for
  `/time (defn sneaky [] 7)`, no definition echo; for `/sig sneaky`, an
  unknown name. The definition turn need not name `x.cl`: the hold and
  condition 70 both refuse it, and neither authority says which answers.
- Cell 1's preconditions carry their own messages: the save's
  `[errors: x.cl]`, and a plain `(primitives/add-i64 1 1)` in `y` refused
  naming `x.cl`.
- Cell 2, after `/mod z`: `/time (primitives/add-i64 1 2)` answers 3,
  `/mem (primitives/add-i64 1 2)` answers 3 and `/mem (zf)` answers 5, each
  after the same `[errors: x.cl]`.
- No clause reads the refusal's wording beyond the file name. Condition 69
  changes it.

**Cells 3 and 4** run in a file-backed `user` whose file holds
`(defn seed [] 1)` before the session.

- Cell 3: `/time (defn sneaky [] 7)`, `/sig sneaky`,
  `/time (import [primitives [add-i64]])`, `(add-i64 1 1)`,
  `/time (begin (defn bb [] 2) (bb))`, `/sig bb`,
  `/time (primitives/add-i64 1 2)`, `(defn plain2 [] 9)`, end of input. The
  `begin` turn shows no value 2.
- Cell 4: a macro whose expansion is a definition, defined by an ordinary
  turn; `/mem (deftype T A B)`, `A`, `/mem` of the macro's call, a use of
  the name it would define, `/mem (primitives/add-i64 1 2)`,
  `(defn plain2 [] 9)`, end of input. The macro is `def` as language §5.7
  illustrates it, or the smallest equivalent: a zero-argument macro whose
  expansion is one `defn`.
- Each refused turn: an error on stdout, in the shape the `/type`
  definition cells read; no definition echo; nothing of it on stderr.
- Each probe of the name: undefined or unknown.
- Each expression control: 3, with the elapsed time (cell 3) or the delta
  line (cell 4).
- The file at exit: holds `seed` and `plain2`; does not hold `sneaky`, `bb` or an
  `import` (cell 3), `T`, the macro's call as a top-level form or the
  definition it emits (cell 4). The delivered binary writes the call,
  `(mk)`, not the emitted `defn`. In cell 4 the macro's own `defmacro` is in
  the file, correctly.
- No clause reads the diagnostic's wording, and none requires or forbids a
  delta line or a time on a refused turn.

**The change.** `tests/agent.rs::agent_document_edit_keeps_ancestor_held_module_saved_file`
asserts the phrase "refused until a module it is declared under compiles",
which condition 69 corrects. Its precondition becomes one that does not read
that wording: the `(a)` turn shows no value, and a line other than the
`[errors:` notice names `x.cl`. The cell stays green before and after the
fix.

**`// spec:` and `// defect:` lines.**

| Cells | `// spec:` | `// defect:` |
|---|---|---|
| 1 | `repl/spec/14-file-watching.md §14.5 — save-route exception`; `design/int/repl-lifecycle.md §1.3.1 — Turn admission` | `class=admission-only-guard locus=src/repl/mod.rs::process_commands found=S129 owner=/dev` |
| 2 | the same two | none: a control |
| 3 | `repl/spec/03-slash-commands.md §3.1 — /time and /mem accept only an expression` | `class=silent-accept locus=src/repl/commands.rs::handle_time found=S129 owner=/dev` |
| 4 | the same, with `§3.7` | `class=silent-accept locus=src/repl/commands.rs::handle_mem found=S129 owner=/dev` |

**Completion criteria.**

- Cells 1, 3 and 4 are red on a clause assertion, not on setup, and cell 2
  and the changed agent cell are green, each run by name once.
- The report gives a clause map: for each cell, which clause rejects which
  wrong implementation of its condition, and the assertion each red stopped
  on.
- `src/` is unchanged.

### 19.3.1 The cells accepted

`qa` read the five cells against conditions 68 and 70, ran the four new
cells by name once through `cargo nextest run --no-fail-fast`, and ran the
changed agent cell with its control through `tests/scripts/run-agent-lane.sh`.
`src/` is as at §18. Logs: session scratchpad, `qa-6b/accept/`.

| # | Cell | Verdict | Observed |
|---|---|---|---|
| 1 | `s129_held_neg_code_commands_refused_beside_held_module` | accepted, one clause returned | red: all seven clauses listed as failed, after both preconditions held. In `y` and `x` the two commands answered 3; `/time (yf)` gave `undefined variable`; `sneaky` was defined and known |
| 2 | `s129_held_code_commands_run_in_unrelated_module_control` | accepted | green |
| 3 | `s129_measure_neg_time_refuses_definition_form` | accepted | red on its first clause: `/time (defn sneaky [] 7)` echoed the definition |
| 4 | `s129_measure_neg_mem_refuses_definition_form` | accepted, one clause returned | red on its first clause: `/mem (deftype T A B)` echoed the definition |
| — | `agent_document_edit_keeps_ancestor_held_module_saved_file` | accepted | green, with `agent_document_preamble_edit_round_trips_byte_stable` green. Its precondition reads no refusal sentence |

- **No red is a setup failure.** Each stopped on a clause after its
  preconditions: the save's notice and the plain turn refused in `y`
  (cell 1), the seed file (cells 3 and 4).
- **The two returned clauses.** Both are one-line changes and neither
  changes a red.
  1. Cell 1 requires the `/time (defn sneaky [] 7)` turn to name `x.cl`.
     Condition 68 requires only that nothing is defined, so the clause
     would fail a fix in which the definition-form refusal answers first.
     It keeps its other half, no definition echo, which is false today.
  2. Cell 4's file clause looks for a line beginning `(defn k `. The
     delivered binary writes the macro's call, `(mk)`, so the clause holds
     today and would pass wrong implementation 4. It must also reject a
     top-level `(mk)` line.
- **Clauses after the first failure in cells 3 and 4 did not execute.**
  Their detection rests on two readings, not on an executed assertion:
  - *The cell's own transcript,* printed by the failing run. In cell 3 the
    `import` turn showed `(no result)` and `(add-i64 1 1)` answered 2; the
    `begin` turn showed `:primitives/Int 2 (2ms)` and `/sig bb` knew `bb`. In
    cell 4, `A` evaluated, `/mem (mk)` echoed the definition of `k` and `(k)` answered 1.
    Each is the response shape on which the same helper fired at the first
    clause: a line beginning `:` and no error line.
  - *The file at exit,* from one replay of each cell's input in a scratch
    directory. Cell 3's file held the `import`, `sneaky` and `bb`. Cell 4's
    held `(deftype T A B)` and `(mk)`.
- **The `begin` leg needs no red of its own.** Its transcript in the cell's
  run and the file replay show both of its clauses false today, by the
  predicate that did fire. Restructuring the cell to report every clause
  would buy an executed assertion for a reading `qa` has already made.
- **The expression controls held in the red runs:** `/time` answered
  `3 (1ms)` and `/mem` answered 3 with a delta line.
- **The error shape read** is `Error: <category>[ at <location>]: <message>`,
  with the location optional, as the `/type` cells read it. REPL §5.1 item 2
  is read by `qa`'s probe at the re-check (§19.6 step 5).

`dev` may start against these reds. `test` makes the two returned changes
before the re-check; `qa` reads them there and needs no further red run,
because both are observed above.

### 19.4 Module evidence for `dev`, on `src/`

Each test is recorded red before its fix.

| Id | Condition | Test | Clauses |
|---|---|---|---|
| M-68 | 68 | the held twin of `locked_session_refuses_exactly_the_commands_that_run_program_code`, at `process_commands` | With a hold standing and the session unlocked, every `ReplCommand` is classified. Current module held, and current module reaching it: `/time` and `/mem` with an expression, `/run-tests` and `/run-all-tests` return the text a code turn returns; every other command is admitted, `/time` and `/mem` without an expression included. Current module unrelated: `/time` and `/mem` with an expression are admitted and `/run-all-tests` is refused |
| M-70 | 70 | a matrix at the seam where `handle_time` and `handle_mem` decide | For each command: every form of language §5.14, a definition emitted by expansion, and a `begin` holding a definition, user-written and macro-emitted, are refused, and the module's table is unchanged; a literal, a call, and a `let`, an `if`, a `match` and a `fn` expression are measured. Added at §19.8: for each command, a `begin` of a definition-emitting macro call and then a member whose expansion fails leaves the module's table unchanged, and the same members in the other order do too |
| M-71 | 71 | the held twin of `agent_writes_refused_before_consent_in_locked_session`, for `submit` through `run_pull` | §19.2, *Requires* |
| M-69 | 69 | a clause on a test of `ancestor_held_refusal` | §19.2, *Requires*. Added at §19.8: with two holds under different ancestors, a current module reaching one names that hold's file and ancestor and not the other's |

- **What M-68 cannot show:** that typed input reaches `process_commands`.
  Cell 1 shows that.
- **What M-70 cannot show:** that nothing reaches the file. Cells 3 and 4
  show that.
- **Dependants of the refusal's text.** In source and tests, only
  `tests/agent.rs` line 2402 reads the phrase condition 69 corrects (§19.3).
  No file under `user/`, `examples/`, `repl/` or `exemplar/` reads it, and
  none passes a definition form to `/time` or `/mem`.

### 19.5 Not evidenced

| Item | Why | To |
|---|---|---|
| `/time` or `/mem` given a `begin` that holds only expressions | REPL §3.1 does not say whether it is measured; no clause reads it | — |
| `/run-tests <module>` naming a held module from an unrelated current module | The design now records it: admitted, then refused before a test child starts, by the scheduler's error. One probe agrees (§19.8). No cell: the scheduler's hold and the child's own load each stop it, and no fixture test could run without `x` compiling | — |
| One rebuild whose two ancestors both fail | The rebuild stops at the first, so the session knows one (§19.8, lead 1). A rebuild in which two are loaded and both fail was not constructed | — |
| The accuracy of the refusal's sentence | read by `review` and `qa`; an inspection, not a grade | — |
| A held module's line with no remedy | Not earning a test (§19.9, *The no-remedy line*) | — |

### 19.6 The re-check

**A full run is required.** A focused run was planned on the premise that
the fix stayed inside `src/repl/mod.rs`, `src/repl/commands.rs`,
`src/session_v4/lifecycle.rs`, `src/agent/pull.rs` and their test modules.
The delivered fix also changes `src/process_form.rs` and
`src/process_form/type_query.rs`, which every compiled form passes through,
so the run of §18 no longer stands for the rest of the tree.

After `dev` reports finding 1 fixed (§19.8), `qa` runs once, in this order,
with nothing else running:

1. **Provenance.** `git status` and the diff's hash, before and after the
   run.
2. **The full run:** `cargo nextest run --no-fail-fast`.
3. **What it must show.** Cells 1 to 5 and M-68 to M-71 green. The reds are
   the 19 of §18.2 by name and no other.
4. **The agent lane:** `bash tests/scripts/run-agent-lane.sh --no-fail-fast`.
   Expected: 93 of 93, with the changed cell green.
5. **One probe each of conditions 68 to 70** on the rebuilt binary, the
   sessions of §19.2 and §18.5, to read the delivered refusals: the held
   refusal's sentence against the fixture, and the definition-form
   diagnostic against REPL §5.1's three items.
6. **Reconcile, links and documents,** as at §18.6, after the annotations
   below.

**Annotations.** REPL §3.1's new paragraph is marked `[S129]`. At the
re-check `qa` replaces it with cells 3 to 5 and M-70, adds cell 1, cell 2
and M-68 to §14.5's save-route exception, and corrects the `/time` and
`/mem` rows of §3.1, which cite a `/sig` cell.

### 19.7 Handoffs

| To | What |
|---|---|
| `test` | the dispatch of §19.3; brief at `qa-6b/test-brief-held-corrections.md` in the session scratchpad |
| `test` | the two returned clauses of §19.3.1 and cell 5 (§19.8), before `dev` fixes finding 1; brief at `qa-6b/test-brief-finding-1.md` in the session scratchpad |
| `dev`, on `src/` | finding 1's fix against cell 5, with the M-70 and M-69 additions, each red first |
| `dev`, on `src/` | the four fixes against the accepted cells, with M-68 to M-71, each red first |
| `design`, on `src/` | REPL lifecycle §1.3.1: the command refusal and the ancestor's file as built, the submit refused before consent, and the two questions of §19.5 |
| `review` | the fix, with the refusal's sentence read for accuracy |
| `qa` | the re-check of §19.6, then the report for the user |

### 19.8 Intake on the delivered fix: one review finding, three design leads

2026-12-12, on the tree with conditions 68 to 71 landed. The debug binary is
newer than every source file. Probes ran in scratch directories with an
empty prelude, each bounded at 60 s and read once. No suite was run.

| Item | From | Class | Owner | Grade | Evidence |
|---|---|---|---|---|---|
| Finding 1: a failed expansion lets a definition through `/time` and `/mem` | `review`, by reading | defect against REPL §3.1; `failure-collapse` | `dev`, on `src/` | C | cell 5; M-70 addition |
| Advisory 2: the refusal's fallback names every ancestor | `review` | no defect observed | `dev` and `design` | — | none possible |
| Lead 1: one save, two failing ancestors, one named | `design` | not a defect | — | — | none |
| Lead 2: the remedy's grammar with several holds | `design` | usability finding | `dev`, on `src/` | D | read, not pinned |

#### Finding 1

- **Claim compared.** REPL §3.1: the refusal applies to "any top-level
  definition inside a `begin` cluster", and the refused form "MUST NOT be
  evaluated, installed in the session or written to the module file".
- **Control.** A file-backed `user` with `mdef`, a macro emitting
  `(defn leaked [] 7)`, and `one`, a macro of one argument. One session per
  row; the rows differ only in the argument.

  | Input | Result | `/sig leaked` | File after a later definition |
  |---|---|---|---|
  | `/time (begin (mdef) (one))` | the macro error of `(one)` | defined; `(leaked)` answers 7 | holds `(mdef)` |
  | `/mem (begin (mdef) (one))` | the same error, then a delta line | defined | holds `(mdef)` |
  | `/time (begin (mdef) (one 1))` | "a definition form is not measured" | unknown | as before |
  | `/time (begin (defn leaked [] 7) (one))` | the same refusal | unknown | as before |
  | `/time (begin (one) (mdef))` | the macro error | unknown | not read |

- **Attribution.** `src/repl/commands.rs::refuse_measured_definition`
  admits the argument when its classification returns an error, and
  evaluation then publishes the members that precede the failing one. The
  rows agree with `review`'s reading: the leak needs the expansion error
  (row 3), a definition found only by expanding an earlier member (row 4)
  and the definition before the error (row 5).
- **What would refute it.** Row 3 leaking, or row 1 refused.
- **Entered** with the fix for condition 70 in this phase.
- **Why coverage missed it.** No leg of cells 3 and 4 and no row of M-70
  gives the commands an argument that fails to expand. Wrong implementation
  7 is added to condition 70.
- **Grade C,** as L-6: the session reports a definition that reaches the
  file only as the macro's call, at the next regeneration.

**Cell 5, `s129_measure_neg_failed_expansion_installs_nothing`,**
`tests/repl_introspection.rs`. A separate cell, because cells 3 and 4 are
accepted and green on this tree and the finding has its own locus.

- A file-backed `user` holding `(defn seed [] 1)`. Turns: the two
  `defmacro`s; `/time (begin (mdef) (one))`; `/sig leaked`;
  `(defn plain2 [] 9)`; end of input.
- Preconditions, with their own messages: the seed file, and both
  `defmacro` echoes.
- Requires: the `/time` turn shows an error on stdout and no definition
  echo; `/sig leaked` reports it unknown; the file at exit holds `seed`,
  `plain2` and both `defmacro`s, and neither a top-level `(mdef)` line nor
  `leaked`.
- Not required: which diagnostic the `/time` turn shows. The macro error
  and the definition-form refusal each satisfy REPL §5.1.
- `// spec:` `repl/spec/03-slash-commands.md §3.1 — /time and /mem accept only an expression`.
  `// defect:` `class=failure-collapse locus=src/repl/commands.rs::refuse_measured_definition found=S129 owner=/dev`.
- Red today on `/sig leaked`. `/mem` shares the function and is held by the
  M-70 addition, not by a second cell.
- **Accepted.** `qa` read the cell against the clauses above and did not
  rerun it. By `test`'s report it is red after its three preconditions held,
  on two clauses: "/sig leaked reports it unknown" and "file has no
  top-level (mdef) line". Both are what `qa`'s own probe of the same session
  showed on the same binary (row 1 of the control). The cell collects its
  clauses, so the session clause and the file clause are both executed
  reds. The clauses that passed are the ones the delivered binary already
  meets: an error on stdout, no echo on the `/time` turn, and the retained
  definitions.
- **The two returned clauses of §19.3.1 are made,** read in source: cell 1's
  definition clause no longer reads `x.cl`, and cell 4's file clause rejects
  a `(mk)` line. Both cells are green on this tree by `test`'s report.

#### Advisory 2

`qa`'s probes found no lifecycle in which a turn reaches a held module and
no failing ancestor: with one hold and with two, each refusal named the
ancestor of the module reached. A branch that no fixture reaches cannot be
evidenced. The design's *The refusal's text* now states the fallback, so
removing it is `dev`'s change with `design`'s sentence.

#### Lead 1

- **Probe.** `x` is saved to refer to `p.c` and `q.d`, and both `p` and `q`
  fail. The save's notice names `p.cl` only, and so does the refusal. After
  `p` is repaired the rebuild reports `[errors: x.cl]` again, naming `q.cl`,
  and the refusal names `q.cl`.
- **Reading.** The rebuild stops at the first failing ancestor, so the
  session has not found the second. The refusal names what the save's
  notice names, which is what REPL §14.5 requires to be reported. Not a
  defect. No control is cheap for a rebuild in which two ancestors are both
  loaded and both fail, and none was built (§19.5).

#### Lead 2 and the two-holds case

- **Probe.** `x` is held by `p` and `w` by `q`.

  | Current module | Input | Refusal names |
  |---|---|---|
  | `y`, reaching `x` | `(yf)` | `x.cl` and `p.cl` |
  | `w` | `(wf)` | `w.cl` and `q.cl` |
  | `z`, unrelated | `/run-all-tests` | `w.cl`, `x.cl`, and `p.cl`, `q.cl` |
  | `z` | `/run-tests x` | the scheduler's error: `x.cl` refused until ancestor `p` compiles |

- **The pairing is right,** as the design now states it. The M-69 addition
  pins it at the function, where a text naming every ancestor would fail.
- **The grammar is not pinned.** With several holds the remedy reads "save a
  version of p.cl, q.cl that compiles, or drop the reference to it from
  w.cl, x.cl". The wording is the implementation's; a clause on it would
  read a sentence. `review` and `qa` read the corrected sentence at the
  re-check, as for condition 69.

#### A further lead

In the same control, the ordinary turn `(begin (mdef) (one))` showed the
macro error and left `leaked` defined, and the file at exit did not hold it.
It is classified as L-7 in §19.9.

### 19.9 The re-check: the full run after conditions 68 to 71

2026-12-12. One full run by `qa` on the tree with conditions 68 to 71 and
finding 1's correction, then the agent lane, then the probes of §19.6.

#### Provenance and host load

| | |
|---|---|
| Source | `main` at `43a34ad3` plus the uncommitted S129 tree: 249 status entries, 22 untracked files; `git diff HEAD` SHA-256 `5f32c694…2ca7dd223`; the untracked files' content hashes, hashed together, `92a5b367…907f6bbc`. Both were read before the run and again after it, and are equal. `qa`'s edits (the annotations and this section) came after the second reading |
| Command | `cargo nextest run --no-fail-fast`, default profile; `.config/nextest.toml` SHA-256 `f5b4a6a8…0283ec8b`, as at §18 |
| Build | `cargo nextest run --no-run` first: 15 s; cargo's future-incompatibility note on the `nix` dependency is the only warning |
| Agent lane | `bash tests/scripts/run-agent-lane.sh --no-fail-fast`, after the full run ended |
| Toolchain | as at §18.1 |
| Probed binary | the debug binary, built by `dev` at 19:16; no source file under `src/` or `crates/` is newer |
| Logs | session scratchpad, `qa-6b/recheck/`: `build.log`, `full.log`, `load.log`, `agent.log`, `probe/` |
| Deviations | The harness moved the run to the background after 180 s, as at §18. `qa` read documents meanwhile and ran no build, test or probe until it ended |

**Host load.** The 1-minute load average was 0.9 before the run (2.7 over 5
minutes), on 14 cores. No cargo, rustc or nextest process of another project
ran; two `rust-analyzer` processes were present. During the run it rose to
27.7 and was 7.6 at the end, sampled every 20 s. The host was quieter than
at §18.

#### Numbers and the red set

**10,054 run, 10,035 passed, 19 failed, 1 skipped, 463 s.** That is ten
tests more than §18.2, each green and each named in §19.3 or §19.4: cells 1
to 5, `held_module_refuses_exactly_the_commands_that_run_program_code`
(M-68), `measuring_commands_refuse_definitions_and_measure_expressions`
(M-70), `agent_submit_refused_before_consent_beside_held_module` (M-71), and
`held_refusal_names_the_refused_file_and_the_failing_ancestors` and
`held_refusal_pairs_each_hold_with_its_own_ancestor` (M-69).

**Agent lane: 93 run, 93 passed,** with the changed cell
`agent_document_edit_keeps_ancestor_held_module_saved_file` green.

**The 19 reds are the 19 of §18.2, name for name,** by a diff of the two
logs' failing names. No other test is red, so the run brings no intake.

- No test ends on a signal: the log holds no `SIGSEGV`, `SIGABRT` or
  `SIGBUS`.
- The wall-clock cells are green: the four poll-capacity cells,
  `s124_exemplar_tests_runner_lenient` (11.4 s) and
  `s126_trace_work_margin_control`.
- The maintenance cells are green: `citation_drift`,
  `public_api_relocations`, all 25 `user_samples` cells and all nine
  `examples` cells.
- The slowest cell is `user_samples::samples_traits` at 114 s.

#### Adequacy

**Adequate for conditions 68 to 71 and for finding 1's correction.** One
limit is stated for condition 69.

| Condition | Class | Verdict | Observed by `qa` | By owner's report, not observed | Asserted or not evidenced |
|---|---|---|---|---|---|
| 68 | acceptance | **adequate** | Cell 1 red on all seven clauses before the fix (§19.3.1) and green in this run; its control green in both; M-68 green; the probe below | M-68 red before the fix (`dev`); no finding (`review`) | `/run-tests <module>` naming a held module (§19.5) |
| 70 | acceptance | **adequate** | Cells 3 and 4 red on their first clause before the fix, with the later clauses read from the transcripts (§19.3.1), and green in this run; M-70 green; every leg in the probe below | M-70 red before the fix (`dev`) | A `begin` of expressions only: one probe measured it, `/time (begin 1 2)` answered 2; no clause reads it |
| 70, finding 1 | acceptance | **adequate** | The defect in `qa`'s own control (§19.8); cell 5 green in this run; the three rows of that control that leaked or erred now leave `leaked` unknown | Cell 5 red on two clauses before the fix (`test`); the M-70 legs red, then green (`dev`); the finding closed (`review`) | An argument that does not parse goes on to evaluation by design; one probe, `/time (`, showed the parse error and defined nothing |
| 71 | acceptance | **adequate** | M-71 green in this run | M-71 red before the fix (`dev`); no finding (`review`) | No solution cell, by the allocation of §19.2 |
| 69 | acceptance | **adequate, with a limit** | The first M-69 test green; the delivered sentence read against two fixtures below | The first test red before the fix (`dev`) | The two-holds test was green before and after the fix, so it has never been seen to fail. Its assertions were read: each current module's refusal must not contain the other hold's two file names, which a text naming every ancestor fails. The pairing was already right before the wording changed (§19.8), so there was no red to observe |

- **Finding 1's correction changes no other verdict.** `review`'s
  finding-scoped re-review found nothing. Its statement that no lifecycle
  produces a held line without a remedy is an inspection, as it says.
- **The unit tiers** are red only on ACT-1127's test in this run.

#### Probes on the rebuilt binary

Scratch directories under `qa-6b/recheck/probe/`, an empty prelude, each
session bounded at 60 s and read once. One two-holds session was discarded
unread for the refusal: `qa`'s fixture held a malformed `import`, which
locked the session; it was rebuilt and run again.

**Condition 68 and 69, one hold** (the fixture of cells 1 and 2). In `y`,
`(yf)`, `/time (primitives/add-i64 1 2)`, `/mem (yf)` and `/run-tests` each
answered:

```
Cannot evaluate in 'y': it reaches a module whose rebuild a failing ancestor refused:
  x.cl — p.cl does not compile; save a version of p.cl that compiles, or drop the reference to it from x.cl
```

In `x` the heading reads "it is or reaches a module"; `/sig sneaky` after
`/time (defn sneaky [] 7)` reports an unknown symbol. In `z`, `/time (zf)`
answered 5 and `/run-all-tests` was refused "in every loaded module".

**Two holds** (`x` held by `p`, `w` by `q`, `v` importing both, `z`
unrelated).

| Current module | Lines |
|---|---|
| `y`, reaching `x` | `x.cl — p.cl …` only |
| `w` | `w.cl — q.cl …` only |
| `v`, reaching both | one line each, `w.cl — q.cl …` then `x.cl — p.cl …`, under "it reaches modules whose rebuilds a failing ancestor refused" |
| `z`, `/run-all-tests` | the same two lines; `(zf)` then answered 5 |

**The sentence, read.** It is accurate on both fixtures: `p.cl` and `q.cl`
are the files that do not compile, each is paired with the file its hold
refused, and both remedies are ones the fixtures' own tests show to release
the hold. The grammar of lead 2 is repaired: each held file has its own
line and remedy, so no line lists files of different holds. Two loose
phrases remain and neither misleads: "the reference to it" stands for a
reference to a child of `p`, and "a failing ancestor" is singular over two
holds. This is an inspection and carries no grade.

**Condition 70** (a file-backed `user` holding `seed`). Each of
`/time (defn sneaky [] 7)`, `/mem (deftype T A B)`, `/time (mk)`,
`/mem (import [primitives [add-i64]])` and
`/time (begin (defn bb [] 2) (bb))` answered, on stdout:

```
Error: type error at 0..18: a definition form is not measured: `/time` takes an expression
```

- It carries REPL §5.1's three items: a category, a character span and a
  message. Stderr was empty and the session went on.
- Every probed name was then unknown or undefined, and the file at exit
  held `seed`, the `defmacro` and `plain2` only.
- `/mem` prints its delta line after a refusal. Condition 70 neither
  requires nor forbids it.
- The category is "type error". REPL §5.1 requires a category and does not
  say which.

#### The no-remedy line

`design` records that a held module reaching no failing ancestor gets a
line with its file and no remedy, and that no test reaches it.

**It does not earn a test.** `settle_rebuild` records the ancestor as a
failure dependency of every module it holds, so no session `qa` or `review`
could construct produces the line. A test would have to build session state
by hand that no lifecycle reaches. The harm, were it reached, is a refusal
that names the right file and omits the remedy. The claim that it is
unreachable is asserted, with a falsifier: a held refusal line without a
remedy in any session. Both M-69 tests would fail on it in the lifecycles
they build, because each requires the ancestor's file name.

#### L-7: a `begin` that holds a definition and an expression is not written

The lead of §19.8, classified.

- **Claim compared.** REPL §15.1: a definition that compiles successfully
  MUST be installed, and the backing file MUST be regenerated. REPL §15.4: a
  `begin` entered at the REPL dissolves into its members, each written as a
  separate form on the next save.
- **Control.** A file-backed `user` holding `seed`, one session per row,
  the file read at exit.

  | Turn | Response | Session | File at exit |
  |---|---|---|---|
  | `(begin (defn a [] 1))` | the definition echo | `a` defined | holds `a` |
  | `(begin (defn a [] 1) 5)` | `5` | `a` defined | **does not hold `a`** |
  | `(begin 5 (defn a [] 1))` | `5` | `a` defined | **does not hold `a`** |
  | `(begin (defn a [] 1) (a))` | `1` | `a` defined | **does not hold `a`** |
  | `(begin (defn a [] 1) 5 (defn b [] 2))` | `5` | both defined | **holds neither** |
  | `(begin (defn a [] 1) (primitives/add-i64 true 1))` | a type error | `a` defined | **does not hold `a`** |
  | `(begin (mdef) (one))` | the macro error | `leaked` defined | **does not hold `(mdef)`** |
  | `(begin (mdef) (one 1))` | `1` | `leaked` defined | **does not hold `(mdef)`** |
  | `(begin (defn a [] 1) (defn b [] (primitives/add-i64 true 1)))` | a type error | `a` unknown | unchanged, correctly |
  | the seventh row, then `(defn plain2 [] 9)` | — | — | then holds `(mdef)` and `plain2` |

- **The lead was wider than recorded.** The turn need not end in an error.
  Any `begin` holding both a definition and an expression installs the
  definition and writes nothing.
- **Attribution.** `src/main.rs::handle_compile_result` regenerates only
  when the turn's one result is `EvalResult::Definitions`
  (`is_defining()`), and never on its error arm. A mixed `begin` returns
  the expression's value, so the test is false though an entry was
  installed. The first row against the second is the control: they differ
  only in the expression member. `src/agent/pull.rs` gates a regeneration
  on the same predicate and was not probed.
- **What would refute it.** The second row writing `a`, or the first row
  not writing it.
- **Entered** before S129: `src/main.rs` is unchanged in this tree.
- **Why coverage missed it.** The §15.4 cells enter `begin`s of definitions
  only. `begin_successful_definition_survives_later_refusal` reads the
  session after a mixed `begin` and not the file.
- **Class** `partial-record-update`: the session's table takes the
  definition and the file, a carrier of the same record, does not.
- **Owner** `dev`, on `src/`. **Grade C,** as L-6: the definition is lost at
  restart unless a later definition regenerates the file, and entering any
  definition is the workaround. **Size** small: decide regeneration on
  whether the turn installed an entry, on both arms.
- **No ruling is needed for the successful rows.** For the two rows that
  end in an error, the session keeps the earlier member, and language
  §5.13.2 states that retention only for a module-load failure. If the
  retention is right the file owes the entry by §15.1; if it is not, the
  defect is the retention. `spec` can say which without a new rule.
- **A second face at the same site, not classified.** A mixed `begin` that
  succeeds shows the expression's value and no definition echo.
- **Evidence owed.** One failing cell by `test` in `tests/repl_persist.rs`:
  rows two and four as the subject, row one as the control, the file read
  at exit. No cell is allocated until the user schedules it.

#### Reconcile, links and documents

After the annotations of §19.6 and this section:

- `python3 tests/plan/spec_coverage_reconcile.py`: exit 0, 1,704 live
  citations, no dead citation and no cleared row.
- `python3 tests/plan/spec_link_check.py`: 5,075 citations, 5,062 OK, none
  mis-cited, none malformed, 13 skipped as free-form.
- `python3 .agents/tools/check_documents.py --root . --config
  standing-documents.toml`: exit 0, 525 documents, no finding.

**Annotations restored.** REPL §3.1's paragraph cites cells 3 to 5 and
M-70. Its `/time` and `/mem` rows cite their own positive cells and the
refusal cells, in place of a `/sig` cell. §14.5's save-route exception
cites cells 1 and 2 and M-68.

#### Handoffs and residuals

| To | What |
|---|---|
| the user, at the checkpoint | L-7: carry on a failing cell, or fix in this phase. The carries by grade: L-1 B, L-3 C, L-7 C if carried, with the 17 of S128 §17.2 |
| `test` | L-7's cell, once the user schedules it |
| `spec` | whether a `begin` member completed before a failing expression is retained, for failures other than a module load (L-7) |

## 20. Phase 7: L-7 allocated

2026-12-12. No run and no probe: every reading below is from the control of
§19.9, each row one session read once, and from source.

### 20.1 User rulings, 2026-12-12

| Item | Ruling | Effect here |
|---|---|---|
| L-7 | "Repro and carry" | Condition 72, one failing cell by `test`, no fix |
| A `begin` member completed before a failing member | "Stay", for every failure | `spec` recorded it in language [§5.13.2](../../spec/05-definitions.md#5132-repl-input-boundary-and-begin-clusters) and REPL [§15.4](../../repl/spec/15-session-persistence.md#154-regeneration-integrity). The two error rows of §19.9's control are therefore the same defect as the successful rows: the retention is right and the file owes the entry |

### 20.2 Condition 72, C-BEGIN-MEMBER-WRITTEN

**A definition that a REPL `begin` installs reaches the backing file,
whatever the turn's result.** Acceptance, for REPL
[§15.1](../../repl/spec/15-session-persistence.md#151-source-regeneration)
items 1 and 2 and
[§15.4](../../repl/spec/15-session-persistence.md#154-regeneration-integrity):
a REPL `begin` dissolves into its members and is never written as a `begin`.
The error leg also rests on language §5.13.2 as ruled.

- **Risk and harm.** The session reports and uses a definition that the file
  never receives, so a restart loses it unless a later definition turn
  regenerates the file. Grade C (§19.9).
- **Wrong implementations.**
  1. The delivered `src/main.rs::handle_compile_result`: it regenerates when
     the turn's one result is defining, and never on its error arm.
  2. A correction on the success arm only. The error arm is a separate arm
     of the same function, so the successful rows cannot reject this.
  3. A decision on the written members' heads, which misses a definition
     that a macro call emits.
  4. A correction that writes the turn as entered: a top-level `begin`, or
     the expression member.
- **Seam.** The REPL in a file-backed `user`, read at its transcript and at
  the file's bytes after the session ends.
- **Fixture properties.**
  - The file exists before each session and holds `seed`.
  - One session per leg, and no definition turn follows the subject turn.
    A later definition regenerates the file from the session's table and
    writes the missing entry (§19.9, the control's last row).
  - The error leg's failing member is an expression that does not
    typecheck, after a definition that does. The members form no failing
    definition cluster, so §5.13.2's atomicity rule does not apply.
  - The macro leg's two `defmacro` turns precede the subject turn. They are
    definition turns, so the file holds both macros before it.
- **Requires.** In each subject leg the session knows the definition after
  the turn and the file at exit holds `seed` and the member's entry. The
  file holds no top-level `begin` and no expression member.
- **Not in the condition.**
  - What a mixed `begin` echoes (§19.9, the second face). It stays
    unclassified.
  - `src/agent/pull.rs`, which gates a regeneration on the same predicate
    and was not probed. It is `dev`'s module evidence when the fix is
    scheduled.
  - A failing member that is a macro-expansion error or a module-load
    failure. `handle_compile_result` has one error arm, so neither rejects
    an implementation the type-error leg admits at this seam.
  - A failing definition cluster. The control's ninth row shows the file
    unchanged, and
    `persist_typecheck_rejected_redefinition_not_written_by_later_regeneration`
    fences a rejected definition from a later regeneration.
- **Required now.** One failing cell by `test` (§20.3), class
  `partial-record-update`. No module evidence: there is no fix.

### 20.3 Delta for `test`: one cell

`s129_mixed_begin_definitions_reach_the_backing_file`, in
`tests/repl_persist.rs`. Empty prelude; `user.cl` holds `(defn seed [] 1)`
before every session; each session ends at end of input.

| Leg | Turns | Now | Required |
|---|---|---|---|
| control, a precondition | `(begin (defn a [] 1))` | the file holds `a` | the same |
| 1, success | `(begin (defn a [] 1) (a))`, then `(a)` | the turn answers 1; `(a)` answers 1; **the file does not hold `a`** | the file holds `seed` and a `defn a` entry, no `begin` and no top-level `(a)` line |
| 2, macro | `(defmacro mdef [] (quote (defn leaked [] 7)))`, `(defmacro one [x] x)`, `(begin (mdef) (one 1))`, then `(leaked)` | the turn answers 1; `(leaked)` answers 7; **the file holds no `(mdef)` entry** | the file holds `seed`, both `defmacro`s and one top-level `(mdef)` line, and no `begin` |
| 3, error | `(begin (defn a [] 1) (primitives/add-i64 true 1))`, then `(a)` | a type error; `(a)` answers 1; **the file does not hold `a`** | the turn shows an error; `(a)` answers 1; the file holds `seed` and a `defn a` entry and no `begin` |

- **Sizing changed from §19.9.** That section named rows two and four of
  its control. Row two, a literal member, rejects nothing row four admits
  and is dropped. Legs 2 and 3 are added for wrong implementations 3 and 2.
- **Clauses are collected** and reported in one assertion, as `Legs` does
  in the same file, so one red run shows every failing leg.
- **The control leg and the seed file are preconditions,** each with its
  own message.
- **Expected red** on three clauses: the file clause of each subject leg.
  Every session clause is green now.
- **Lines.**
  - `// spec: repl/spec/15-session-persistence.md §15.1, §15.4 — a definition a REPL begin installs is written as its own entry; spec/05-definitions.md §5.13.2 — a member completed before a failing member stays`
  - `// defect: class=partial-record-update locus=src/main.rs::handle_compile_result found=S129 owner=/dev`
- **Completion criteria.** The cell is red on those three clauses and on no
  precondition, run by name once. The report maps each clause to the wrong
  implementation it rejects. `src/` is unchanged.

### 20.4 The carry

L-7 is carried on that cell: `dev`, `src/`, grade C,
not the focus module. The failing cell is its record, so it has no action.
Leg 3's session clause is the first cell for §5.13.2's rule on a failure
other than a module load.

### 20.5 The cell accepted

`test` delivered `s129_mixed_begin_definitions_reach_the_backing_file`.
`qa` read it against condition 72 and ran it by name once through
`cargo nextest run --no-fail-fast`, with nothing else running (log:
session scratchpad, `qa-7/l7-cell.log`).

**Accepted.** It is red on exactly the three file clauses and on no
precondition:

| Clause, red | Rejects | Read from the saved file |
|---|---|---|
| leg 1 file: a standalone `defn a` entry | wrong implementation 1 | `seed` only |
| leg 2 file: both `defmacro`s and exactly one top-level `(mdef)` line | 1 and 3 | `seed` and both `defmacro`s; no `(mdef)` |
| leg 3 file: a standalone `defn a` entry | 1 and 2 | `seed` only |

- **Preconditions held:** each session started from the seed file and kept
  its entry, and the control's file holds `(defn a [] 1)`.
- **Session clauses green:** each subject turn's response and the later
  call, 1, 7 and 1; leg 3's turn shows a type error.
- **The three absence clauses are green and prove nothing yet.** No
  `begin` and no expression member is in a file that holds only `seed`.
  They reject wrong implementation 4 once a fix writes something.
- **Entries are read by line start,** so a `defn a` inside a written
  `begin` does not satisfy a file clause.

**The carry stands** as §20.4 states it, on this cell.

### 20.6 The §5.13.2 annotation re-marked

`spec` widened §5.13.2's retention paragraph to every failure kind and kept
its `Tested+Neg` annotation, whose six cells all fail on a module load.
`qa` re-marked the row and the section's summary line as
`[S129 — partial: …]`:

- **Module-load failure:** `Tested+Neg` on the same six cells, unchanged.
- **Retention after a type error:** read by leg 3's session clause. The row
  names the cell as a known-defect cell red on its file clauses, and does
  not count it as `Tested`.
- **No cell:** retention after a macro-expansion error, which §19.9's
  control observed once in its seventh row; and that members after the
  failing member are not processed, for a failure other than a module load.

REPL §15.4's new sentence carries no annotation of its own; that section's
summary line was already partial.

## 21. Close: the final evidence position

2026-12-12, for the archived sprint record.

### 21.1 The run of record

The re-check of §19.9, on `main` at `43a34ad3` plus the uncommitted S129
tree:

- **Full suite:** 10,054 run, 10,035 passed, 19 failed, 1 skipped, 463 s.
- **Agent lane:** 93 run, 93 passed.
- **The 19 reds** are the expected set: the 17 carries of
  [S128 §17.2](s128-evidence-delta.md#172-every-red-traced) and the cells
  of conditions 65 and 67. No test ended on a signal.

**What the run does not cover.** Changes made after it, by file time:

- documents only: `spec/05-definitions.md`, three files under `repl/spec/`,
  four under `design/`, root `AGENTS.md`, the sprint plan, one action and
  this delta. No file under `src/`, `crates/`, `stdlib/` or `tests/` other
  than `tests/plan/` is newer than the run's log;
- the L-7 cell, written after it and run by name once (§20.5). It is red
  as expected, so **the expected red set at close is 20**: the 19 above and
  `repl_persist::s129_mixed_begin_definitions_reach_the_backing_file`. No
  full run includes it;
- the retirements of this close. The document checker reads them (§21.5).

### 21.2 Conditions 59 to 72

| Condition | Class | Verdict | Stated at |
|---|---|---|---|
| 59, C-CASE-DECIDES | acceptance | adequate | §14.3 |
| 60, C-PURE-STAMP | safety fence | holds | §14.3 |
| 61, C-MIRROR-AGREES | safety fence | holds | §14.3 |
| 62, C-STALE-SCHEMA-LOADS | acceptance | adequate; `--link` not allocated | §14.3 |
| 63, C-UNWRAP-IO | acceptance, module | adequate | §14.3 |
| 64, C-EVERY-REQUEST-ANSWERED | acceptance | adequate | §18.3 |
| 65, C-ONE-TEXT-PER-PLAN | acceptance | open, carried (L-1) | §18.3 |
| 66, C-HELD-FILE-KEPT | safety fence | holds | §18.3 |
| 67, C-HEADER-NOT-PREAMBLE | acceptance, module | open, carried (L-3) | §18.3 |
| 68 | acceptance | adequate | §19.9 |
| 69, C-HELD-REFUSAL-NAMES-ANCESTOR | acceptance | adequate, with a limit: the two-holds test has never been seen to fail | §19.9 |
| 70, C-MEASURE-EXPRESSION-ONLY, with finding 1 | acceptance | adequate | §19.9 |
| 71, C-HELD-SUBMIT-BEFORE-CONSENT | acceptance | adequate; module evidence only, by allocation | §19.9 |
| 72, C-BEGIN-MEMBER-WRITTEN | acceptance | open, carried (L-7); its cell accepted, red on three clauses | §20.5 |

Each verdict's split between what `qa` observed, what an owner reported and
what is asserted is in the section named.

### 21.3 Carries by grade

Found or carried in S129:

| Grade | Defect | Module | Record |
|---|---|---|---|
| B | L-1: one plan pairs one text's declarations with another's body (condition 65) | `src/` | `s127_module_rules::s129_reload_neg_child_not_declared_by_loaded_parent`. Limit: the cell can pass on the delivered binary (§16.1) |
| C | L-3: a preamble that quotes the marker changes the extracted hash (condition 67) | `cranelisp-platform` | `declare::tests::extract_layout_hash_ignores_marker_quoted_mid_line_in_preamble` |
| C | L-7: a mixed `begin`'s definition is not written (condition 72) | `src/` | `repl_persist::s129_mixed_begin_definitions_reach_the_backing_file` |

The 17 cells carried from S128, unchanged and name for name in the run of
record. The letters are the ones their own records give; this delta did not
regrade them.

| Cells | Defect | Module | Grade on record |
|---|---|---|---|
| 10 | ACT-1134, the impl-fixed trait variable: specified, not built | typecheck | none: not a defect intake |
| 2 | a function result from an overloaded call is typed before its use | typecheck | no letter found in the records read |
| 2 | the module-capacity diagnostic's location (ACT-1128) | `src/` | D (S127 dispatch log) |
| 2 | a long list's release exhausts the stack, `--run` and `--link` | backend | B (S127 §19.37) |
| 1 | a load claimed before the rebuild's hold (ACT-1127) | `src/` | C (S127 §19.12) |

None is attributed to the focus module, `cranelisp-types`.

### 21.4 Residuals without a test

- **The second face of L-7:** a mixed `begin` that succeeds shows the
  expression's value and no definition echo. Unclassified.
- **Condition 62 under `--link`,** not allocated (§3.4).
- **`/run-tests <module>` naming a held module,** not evidenced (§19.5).
- **The held refusal without a remedy** is asserted unreachable, with its
  falsifier (§19.9).
- **D2:** no reader assumes a case without asking, asserted (§8).
- **Language §5.13.2 as reworded:** retention after a macro-expansion
  error, and that members after a failing member are not processed for a
  failure other than a module load. §19.9's control observed the first once
  (its seventh row); nothing reads the second. The row's annotation says so
  (§20.6).
- **Two grades missing** in §21.3's second table.

### 21.5 Links and documents

Links to three files retired at this close are pinned to `43a34ad3`: the
S128 architecture review, the S128 types audit and ACT-1141, in this delta's
header and in the S128 delta. ACT-1141 is closed by the user; §14.6 records
the evidence view of its closing conditions as it stood.
