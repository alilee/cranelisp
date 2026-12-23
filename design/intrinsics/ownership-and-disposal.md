# Runtime heap ownership and disposal

Owner: `/design` (intrinsics). The interior design for how this crate holds,
mints and releases counted references to runtime heap values, and how it tears
the two tag-directed node families down.

**Status.** Built: every mechanism below is in source. Extensions that are not
built are §9's.

Consumes without restating: [intrinsics bounded context](../arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics), invariants 2
(intrinsics owns the runtime heap layout) and 3 (the atomic-RC discipline and
its per-site ordering table); `design/runtime/s119-typed-consume-funnel.md` (the
cross-pair typed-handle contract); `design/runtime/s118-structural-embedding-ownership.md`
(the consume-owner contract the producer seams are written against);
`spec/12-runtime.md` §12.3 (reachability and teardown); `spec/appendix-c-nfr.md`
§C.4.1 (the RC-ordering floor); `design/arch/total-concreteness.md` §3.4 (the
approved `Effect` surface) and `design/platform/platform.md` §4.2 (the
repeatable-thunk interior this crate discharges).

Out of scope here: reactor scheduling and executor lifetime
([`reactor.md`](reactor.md)), the emitted counterpart
(`design/backend/io-trampoline.md`), the primitives producer seams
(`design/primitives/`), the diagnostic and fault-plant surface
([`diagnostic-modes.md`](diagnostic-modes.md)).

---

## 1. Invariants

1. Every live counted reference in this crate's Rust bodies is an `Owned`, a
   `Borrowed` read view, or a raw word at a seam the trusted-base enumeration
   names (§2).
2. RC increment has exactly one extern-Rust entry point (§3).
3. One teardown walk per node family. The tag decodes once into a closed enum;
   the walk over that enum is exhaustive with no catch-all; a field is read only
   under the arm whose tag declares it, and only after the zero-observing
   decrement (§4).
4. An IO node is deallocated in exactly one place (§6).
5. The trampoline never inspects a reference count to choose an ownership story
   (§7).
6. Forcing a published node leaves it in the ownership state it had before. A
   `Pure` force *mints* the consumer's reference rather than moving the node's
   own (§6.1); an `Effect` force *borrows* the thunk rather than consuming it
   (§6.2); a `Launch` force *mints* the strand's reference to its sub-tree
   (§6.3). No node word is written after publication. `EffectPoll` writes no
   node word either, and each force polls its own copy of the state closure's
   environment (§6.4).
7. Releasing a `Sexp` or `SList` value uses stack that does not grow with the
   value's nesting depth (§5.1).
8. Whether a word is a tag or a block is decided from the value's type, by
   asking `cranelisp_types::SumRepr`. A value whose type has no field-less
   constructor held as a tag reaches only block operations, which test
   nothing (§2.1).
9. Releasing a value uses stack that does not grow with its depth, whatever
   mix of generated glue and runtime walks its release passes through. A final
   release of an ADT, a closure or an IO node that owns children is handed to
   this thread's drain, never run beneath another discharge's frame (§4.1,
   §6.5). The `Sexp` walk keeps its own work list (invariant 7). The trace
   walk is the one exception (§9).

## 2. The typed handle vocabulary

`crates/cranelisp-intrinsics/src/handle.rs` publishes two types with closed
operation sets, which are not widened here:

- `Owned::{from_abi, into_raw, as_borrowed, raw_for_read}` —
  transparent, `#[must_use]`, neither `Copy` nor `Clone`, with a debug-only,
  unwind-safe drop bomb. Discharge it by consuming it, by storing it into a
  structure whose glue will discharge it, or by returning it across an ABI shim.
  The move checker enforces *not twice*; the drop bomb reports *not never*.
- `Borrowed<'a>::{from_abi, field, classify, to_owned, to_owned_as,
  raw_for_read}` — the copyable read view, with no discharge operation.
  `classify` and `to_owned_as` take the value's `SumRepr` (§2.1).

**No public function returns a `'static` borrow of a runtime value** (row
[B18](../arch/interfaces.md#the-typed-intrinsics-batch-row-b18) part 5):

- `Borrowed::from_abi` takes the variable that holds the raw word and returns
  a borrow that cannot outlive it.
- `Borrowed::field` reads a child word at an offset and returns a borrow
  scoped to the parent's. It is the one parent-borrow projection, replacing
  the three private copies in primitives, the binary and this crate's `io`.
- `heap_string::read_string_as_str` takes the `Borrowed` that reached the
  string and returns bytes that live as long as it. `heap_string::string_read`,
  which handed out the same bytes with no lifetime, is removed.
- The Vec-of-String pair takes and yields handles (below).

All stay `unsafe`: a `Borrowed` does not say which layout it points to.

**Emitted-call entries take the handles** (row B18). An entry that receives a
counted reference states it as `Owned` or `Borrowed<'_>` in its Rust
signature, and one that returns a fresh value returns `Owned`. Both are
ABI-identical to the word, so the emitted code does not change; what changes
is that the entry's body starts from a handle, and adoption at the entry is
no longer a site the trusted base enumerates. The allocation and teardown
entries stay raw words until
[ACT-0959](../../sprints/actions/ACT-0959-public-allocation-api-redesign.md)
gives them vocabulary.

**The Vec copy and drop entries come in scalar and counted pairs** (row B18
part 3). The backend chooses the entry from the element's category instead of
passing a glue word that may be zero.

- **One body per operation.** Each pair shares one copy, push or drop body,
  parameterised in Rust by its element policy: a scalar element is a word the
  Vec stores and never reads; a counted element is retained on copy and
  released on drop through the non-null glue function the entry receives. The
  pair differs only in that policy, so the copy loop and the growth rule exist
  once ([Principle 07](../arch/principles/07-single-source-of-truth.md)).
- **The index is in range.** `vec_set_copy_*` take an index the emitting site
  has already checked against the length, because the robust `vec-set`
  returns `None` before any entry is called (row
  [RP-1](../arch/interfaces.md#robust-primitive-schemes-row-rp-1)). The
  entries state that obligation in their rustdoc and check it with a debug
  assertion; they report no failure.
- **The drop entries keep the allocation as a word.** Their count has reached
  zero, so it is neither `Owned` nor `Borrowed` (ACT-0959's question).

Nine consuming entries take `Owned`: `rc::consume_shallow`;
`drop::{consume_slist, consume_sexp, consume_vec_with, consume_vec_of_string,
consume_io_tree, consume_closure, dec_shallow_io}`; `trace::consume_trace_call`.
Each but `consume_slist` takes a block (§2.1.2).
`consume_vec_with` additionally takes a `fn(Owned)` element callback; its only
producers are `rc::consume_shallow` (Vec-of-String) and `drop::consume_io_tree`
(`Select`'s Vec-of-IO carrier), and no callback alias is published.

`free_io_node` stays raw. It sits *beneath* the handle abstraction with
`atomic_dec_rc`: its precondition is a count already at zero, while `Owned`
models a live counted reference.

`ResultDisposer` remains a compiler-provided raw `extern "C" fn(i64)` drop-glue
address, distinct from the Rust element callback. JIT closure calls, poll
functions and platform signatures likewise stay raw.

**The trusted base is enumerated executably, not in prose.**
`crates/cranelisp-intrinsics/src/handle/tests.rs::typed_handle_trusted_base_matches_the_approved_intrinsics_allow_list`
holds the exact function-and-count allow-list for `Owned::from_abi`,
`Borrowed::from_abi`, the parent-borrow projection, `.to_owned()` and
`mem::forget` (the latter being exactly `Owned::into_raw` and
`OwnedCWaker::wake`). A new mint, projection or `mem::forget` is a `/review`
rejection unless the approved enumeration moves with it in the same change-set.
Adapt only at an existing source-stated ownership handoff; do not reshape the
trampoline, trace representation or callback ABIs to create one.

**The honest grade.** This is a lexical structural guard: it makes the unsafe
assertions enumerable and detects a moved adoption, but it does not prove the
provenance of the permitted raw words or semantic correctness inside an allowed
function.

**The Vec-of-String boundary.** `vec_runtime::{vec_strings_from_owned,
with_vec_strings}` are the purpose-specific crossing of
[intrinsics bounded context](../arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics),
invariant 17; their rustdoc states the caller obligations. Construction takes
the String references as `Owned` handles and returns the Vec as `Owned`; it
owns every unpublished allocation from entry, writes `len` last, and its
unwind guard releases each exactly once. The read view takes the Vec as a
`Borrowed`, validates `len`/`cap`/`data_ptr`, and hands its callback a slice of
`Borrowed` elements scoped to the callback; it performs no RC action. Row B18
makes both take handles; primitives' wrapper that converted handles to words
and back is deleted. A generic erased-`i64` Vec builder is rejected: partial
cleanup cannot recover the element drop operation from a word.

The primitives half of the pair — its produced-owner adapter, its
parent-lifetime child borrow and its owner-into-raw-storage exits — is designed
in `design/primitives/` against the same cross-pair contract and is not
redefined here.

### 2.1 The tag-or-block test

A word this crate holds for a value is a tag or a block's base because of the
value's type, and only the type says which
([S129 review §2](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/s129-architecture-review.md#2-the-representation)).
`cranelisp-types` derives one `SumRepr` for each sum type; this crate asks it
and holds no number of its own. Every site falls into one of three kinds:

- **Always a block.** A `String`, `Vec`, closure, `IO` node, `TraceCall`,
  `Par` result buffer, IVar cell and `Sexp` node. None is a sum type with a
  field-less constructor (`Sexp`'s eight constructors all have fields, so it
  is `Blocks` under every policy, as `SumRepr` states). An operation on one
  tests nothing.
- **A sum type the code knows by name.** `macros/SList`, held as
  `cranelisp_types::SLIST_REPR`, is the one such type here. Its readers ask
  `SLIST_REPR`, and its producer asks it whether `SNil` is a word or a block.
- **A sum type the code knows only by a record.** A trace value of an ADT
  reads its case from the display descriptor (row SR-5;
  [trace runtime §9](trace-runtime.md#9-the-case-in-the-descriptor-and-the-traces-lists-rows-sr-5-sr-6)).
  A `Pure` payload's witness is stamped for the value, not the type (§6.1), so
  the force needs no case.

No comparison with a bound is written in this crate. The one comparison is
`SumRepr::classify`, reached through `Borrowed::classify`, which reads the
word unsigned. Signed and unsigned forms differ only on a negative word, which
only corruption produces; read unsigned, such a word is a block, so the first
header access faults or a debug build's liveness check names it
([diagnostic modes §5](diagnostic-modes.md#5-seam-checks-a1a5)), rather than
a count being silently skipped.

#### 2.1.1 Every reader and producer

| Site | The value | Decided by |
|---|---|---|
| `rc::consume_shallow` | a block: `String`, `TraceCall` field, `Par` buffer | its type; no test |
| `rc::rc_inc`, the crate-private retain behind `to_owned` | a block | its caller (§3); no test |
| `Borrowed::to_owned_as` | a word of a sum type | `repr.classify`; a tag mints with no count |
| `drop::{consume_vec_with, consume_vec_of_string, consume_io_tree, dec_shallow_io, consume_closure}` | a block | its type; no test |
| `drop::consume_sexp` and the walk's `Sexp` items | a `Sexp` block | `Blocks` under every policy; no test |
| `drop::consume_slist` and the walk's `SList` items (§5.1) | an `SList` value | `SLIST_REPR.classify`: a tag is the no-op `SNil` |
| `rc::rc_dec_check` | the word an emitted decrement is about to release | every emitting site calls it in its block arm, after the type's own test; no test |
| `trace::consume_trace_call` | a `TraceCall` block | its type; no test |
| `trace`'s two list releases and `take_field` on `params` and `children` | an `SList` value | `SLIST_REPR` |
| `trace`'s list builder | an `SList` value it produces | `SLIST_REPR.fieldless_is_tag()`: `SNil` is the word, or a block with no fields |
| `trace_format`'s `String` and `Vec` arms | a block | its descriptor kind; no test, and no `<invalid-string>` rendering |
| `trace_format`'s ADT arm | a value of any ADT | the case in its descriptor (row SR-5) |
| `io`'s force of a `Pure` node | its payload | the witness, stamped per value (§6.1): `Owned` means a block |
| `io`'s `Launch` and `EffectPoll` mints, and `read_bind_transition` | an `IO` node or a closure | its type; no test |
| `io::read_select_branches`, field 0 of a `Select` node | the branch carrier, a `Vec (IO a)` block | its type; no test. It tests no carrier word for zero (§2.1.2) |
| `cranelisp_alloc_with_tag` | a block of a constructor the platform builds | the platform, from its schema's case (row SR-3); a field count of zero builds a field-less constructor's block |

#### 2.1.2 The rc split (row SR-6)

The untyped helpers split by what the caller knows
([ACT-1141](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/actions/ACT-1141-the-type-decides-tag-or-block.md)
tranche B):

- **The caller knows a block.** `Borrowed::to_owned`, `rc::consume_shallow`
  and the consuming entries that each take one layout (`consume_sexp`,
  `consume_vec_with`, `consume_vec_of_string`, `consume_io_tree`,
  `consume_closure`, `dec_shallow_io`, `consume_trace_call`) each require a
  block and skip nothing.
- **The caller knows a sum type's case.** `Borrowed::to_owned_as(repr)` mints
  a reference to a word of a type held as `repr`: a tag is returned as an
  `Owned` with no count taken, a block is retained. It is the one mint for a
  word that may be a tag; the classified tag came from a live borrow of a value
  of that type, so it is a valid owned value. `consume_slist` is the release
  for the one sum type this crate releases, and decides through `SLIST_REPR`.
- **`rc::rc_inc` is crate-private and block-only.** It is the retain behind
  both mints and `io`'s raw sites (§3). Outside the crate a retain is minted
  through `Borrowed`.
- **No public sum-typed shallow release.** Every external `consume_shallow`
  call releases a `String` (primitives' string and `Int` operations, the
  binary's held names and probes).
- **`Owned::from_abi` and `Borrowed::from_abi` keep "or a tag".** A tag is a
  valid value of a type that holds it as a tag; adoption does not test it.
- **`read_select_branches` does not test the carrier for zero.** Field 0 is a
  `Vec`, which is always an allocated block: the backend's `compile_select`
  always stores a built vector, and nothing writes the node after
  publication. So `0` is not a state of the row (Principle 20), as for the
  `Launch` sub-tree (§6.3). A test would hide a defect rather than refuse it:
  a zero carrier would make the select never complete (the no-branch rule).
  Its `data_ptr == 0` test stays: it is the `Vec` layout's own fact, a null
  buffer at capacity zero, not a tag-or-block decision.
- **The trusted-base allow-list (§2) enumerates `to_owned_as` beside
  `to_owned`**: it is a mint.

#### 2.1.3 Public-API lines for `arch`

Rendered as `public-api.txt` renders them; `SumRepr` and `SumWord` print
through the types crate's private module path, as `HeapHeader` does.

| Row | Line | Change |
|---|---|---|
| SR-5 | `pub fn cranelisp_intrinsics::handle::Owned::is_nullary_tag(&self) -> bool` | removed |
| SR-5 | `pub fn cranelisp_intrinsics::handle::Borrowed<'a>::classify(self, cranelisp_types::sum_repr::SumRepr) -> cranelisp_types::sum_repr::SumWord` | added: the reader |
| SR-6 | `pub fn cranelisp_intrinsics::rc::rc_inc(i64)` | removed: crate-private |
| SR-6 | `pub fn cranelisp_intrinsics::handle::Borrowed<'a>::to_owned_as(self, cranelisp_types::sum_repr::SumRepr) -> cranelisp_intrinsics::handle::Owned` | added: the sum-typed mint |
| SR-6 | `Borrowed<'a>::to_owned`, `rc::consume_shallow`, `drop::{consume_sexp, consume_vec_with, consume_vec_of_string, consume_io_tree, consume_closure, dec_shallow_io}`, `trace::consume_trace_call` | meaning: a block; no line changes |
| SR-5 | `DisplayDescriptor`'s rustdoc: the constructor table gains the case's code after `single_match` | layout of a documented ABI; no line changes |

Intrinsics nets +0 lines: two removed, two added. The new consumer edge is
intrinsics' signatures naming `SumRepr` and `SumWord`; intrinsics already
depends on `cranelisp-types`. No catalog row, emitted symbol, schema or node
layout changes.

- **One reader on `Borrowed`, not on `Owned`.** An `Owned` holder reads
  through `as_borrowed()`, so there is one path, and the word's unsigned read
  happens in one place.
- **Two mints rather than one taking a case for every value.** A `String`
  is not a sum type; passing `SumRepr::Blocks` for one would stretch the
  types crate's meaning and make every block mint name a case it does not
  have.
- *Rejected: a public "tag" constructor on `Owned`.* It cannot know that the
  number is a tag of the caller's type. `to_owned_as` takes the word from a
  live borrow, so it can.

#### 2.1.4 Measurement: no small word reaches a removed test

*Method.* `gdb` (aarch64 debug build of `main` `43a34ad3` plus the additive
row SR-1) broke on every call of the crate's one predicate,
`handle::is_tag_word`, without stopping the program. It tallied each call by
its calling site, counted words below 1,024 read unsigned, and kept every
distinct five-frame path for those. The corpus: the 41 learning-sequence
programs (cold `--run`, the scripted inputs of `examples/AGENTS.md`), `--test`
on example 19, the exemplar's `user.cl`, `smoke.cl` and `tests.cl` with the
standard library, and one probe tracing a `String`, a `Vec`, an enum, an
`Option` of `String` and of an enum, and a one-constructor record. Every
program reached its documented exit. The script and the raw tallies are
scratch, not repository evidence.

*Result.* No small word reached a test §2.1.2 removes:

| Site whose test goes | Calls | Small words |
|---|---:|---:|
| `rc::consume_shallow` | 28,490 | 0 |
| `drop::consume_io_tree` | 326 | 0 |
| `drop::consume_closure` | 315 | 0 |
| `drop::dec_shallow_io` | 143 | 0 |
| `trace::consume_trace_call` | 26 | 0 |
| `trace_format`'s `String` arm | 11 | 0 |
| `trace_format`'s `Vec` arm | 6 | 0 |
| `drop::consume_vec_with` | 8 | 0 |
| the walk's `Sexp` items and `Sexp`-kind fields | shared with `SList`: 16,707 decrements, 18,667 queued children | 0 |

Every small word that was seen is a value whose type decides it, at a site
that keeps a decision:

- word 0, an `SNil`, at the walk's `SList` items (3,203 times, through
  `sconcat` and the binary's clause-result release), at `trace`'s two list
  releases (41) and at `to_owned` reached from `sconcat`'s `shallow_rc_inc`
  (51) and `take_field` on `params` and `children` (2);
- words 0 and 1, enum and `Option` tags, at `trace_format`'s ADT arm (14);
- word 0 once at `io::force_pure_node`, in example 40's `select`: a `Pure`
  payload of a type with both kinds whose witness names its glue. This is why
  the force needs §6.1's per-value stamp, and why removing that test alone
  would retain at address 8.

The small words seen are the instrument's positive leg. Where they occurred
it fired 3,300 times, and it stayed silent at the sites above, which ran
about 29,300 times besides the walk.

*Limits.* `rc::rc_dec_check` runs only under `CRANELISP_RC_DEC_CHECK` and was
not exercised. Its claim rests on its four emitting sites, each in a block
arm (`crates/cranelisp-backend/src/heap.rs`, `drop_glue.rs` twice,
`compiler/vec_codegen.rs`). `consume_vec_with` had 8 calls. Emitted guards are
not visible to this instrument.

#### 2.1.5 Grades

| Claim | Grade |
|---|---|
| No reader in this crate compares a word with a bound | *Structural*: the threshold is private to `cranelisp-types`, and the one comparison is `SumRepr::classify` |
| An `SList` or ADT word is read as its type's case says | *Structural by convergence:* each such site asks `SLIST_REPR` or the descriptor's case |
| A block-only operation never receives a tag | *Asserted, with a named falsifier,* backed by §2.1.4's measurement. Falsifier: a fault at an address below 1,040 inside one of §2.1.2's block operations, or a debug liveness assertion there naming a word below 1,024. A tag there fails stopped, never silently |
| A `Pure` payload whose witness names a release is a block | *Asserted, with a named falsifier* (§6.1) |

*Rejected: keeping the skips as cheap defence.* A skip is a decision taken
without the type. It turns a wrong word into a silent missed count where the
absence of a skip fails stopped, and it hides the next reader that assumes a
case. The measurement found no traffic for it to absorb.

#### 2.1.6 What the neighbours need from this design

Each is in source.

- **Primitives** reads and mints `SList` words through `classify` and
  `to_owned_as` with `SLIST_REPR`, and builds a field-less constructor as
  `SLIST_REPR` or `OPTION_REPR` says. It uses `to_owned` and
  `consume_shallow` for `String`s only.
- **The backend** stamps each `Pure` payload per value at its two writing
  sites (§6.1), writes the case into an ADT descriptor (row SR-4), and calls
  `rc_dec_check` only in a block arm.
- **The binary** classifies through `Borrowed::classify`. A macro clause's
  result is a `Sexp`, so `take_clause_result` adopts it as a block untested.

## 3. `rc_inc` — the blessed inc entry point

`rc::rc_inc(ptr: i64)` is the single extern-Rust RC-increment, the inc-half
mirror of `rc::consume_shallow`'s dec: a block's base only, as for the dec
(§2.1.2), the same RC field derived from `HeapHeader::RC_OFFSET`, an atomic
`fetch_add(1, Release)`, and `rc_trace("inc", ptr, new_count)`. It is
crate-private and tests no word. Release is the
NFR §C.4.1 floor and is no weaker than the backend's inline SeqCst `atomic_rmw`
inc, so a value incremented on both paths sees one consistent discipline. Its
env-gated seam validation runs as a *precheck*, per
[`diagnostic-modes.md`](diagnostic-modes.md) §7.5.

`Borrowed::to_owned` mints a reference to a block and `Borrowed::to_owned_as`
one to a word of a sum type; both delegate here for a block. `io.rs` keeps
direct raw calls for a closure, an `IO` node and a `Pure` payload whose witness
names a release, each a block by its type or its stamp (§2.1.1, §6.1).

One deliberate, owned divergence: `ivar.rs`'s spark inc keeps SeqCst, because
the IVar cell's RC and state transitions share one uniform total order
(Decision 13). The canonical per-site ordering policy is
[intrinsics bounded context](../arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics), invariant 3; this document does not
re-rule it.

## 4. The structural discharge mechanism

Three collaborating pieces per family:

- **A closed tag enum with one fallible decode.** One `i64 → Tag` site per
  family. `Unknown(i64)` is a *named* variant handled by exactly one arm, not a
  fall-through. In an ordinary build it discharges no guessed fields and still
  deallocates the outer node; under the existing `CRANELISP_RC_DEC_CHECK` gate it
  raises the crate's located seam message and hard-fails before deallocation.
  There is no unconditional debug assertion. Its original reason, that
  teardown could follow a recovered language error, lapsed once faults ended
  the process: no teardown follows a fault
  ([`process-lifecycle.md`](process-lifecycle.md) §1). Whether to add the
  assertion is a separate, open decision.
- **A per-tag declared field list** — data, not control flow: for each tag, the
  fields it owns as `(offset, kind)`, where the kind names the discharge the
  field needs (shallow, `SList`, `Sexp`, closure, IO sub-tree, an IO branch
  block or vector, or scalar). `Par`'s variadic branch block and `Select`'s
  carrier `Vec` are two declared kinds, not two hand-rolled loops.
- **One dispatcher** that reads a declared field and performs its discharge. It
  owns the sole raw-to-`Owned` transfer on the teardown path (`drop.rs`'s
  `owned_field`); `consume_vec_with`'s element loop is the only other mint in
  the module, and recursive fields, SList tails, inline `Par` branches and the
  `Select` carrier all flow through those two sites.

**Grade.** Exhaustiveness *over the declared enum* is structural — a missing arm
does not compile. Completeness *of the enum against the published tag constants*
is measured, because Rust cannot make a `match` on `i64` exhaustive: a new
constructor added in `cranelisp-types` without a matching variant would decode
as `Unknown`. The falsifier is the per-family decode-coverage row beside the
constants' own cardinality pins.

**What this must not become.** Not a cross-crate table — the tag *constants* are
`cranelisp-types`' (`Sexp`) and `cranelisp-platform`'s (`IO`), while the
discharge shape is this crate's. Not a header type-word. Not a generic visitor:
two families, two tables, one dispatcher shape; a third family is the trigger to
generalise, not a reason to pre-generalise.

### 4.1 The release drain (row DG-1)

One per-thread record of pending discharges, entered through
`runtime/drain_discharge`, lets a value's release spend stack that does not
grow with its depth. The requirement and the backend's half are
[transitive drop glue §3.5](../backend/transitive-drop-glue.md#35-release-at-any-depth-the-drain-row-dg-1);
the entry's contract is the conventions table and invariant 16 of
[bounded contexts §4b](../arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics).
This section is the runtime's interior.

**The entry.** `drain_discharge(block, discharge)` lives in `drop.rs`,
crate-private, exported under the row's name, with one catalog row whose
classes derive from its type ([intrinsics table
§2.1](intrinsics-table.md#21-the-classes-are-derived-from-the-functions-type)).
`block` stays a raw word, as `free_io_node`'s does (§2): its count is spent,
so it is neither `Owned` nor `Borrowed`, and the trusted-base allow-list does
not move. `discharge` is the typed `extern "C" fn(i64)` that releases what the
block owns and frees it.

- If no drain is active on the calling thread, the call *is* the thread's
  drain: it runs `discharge(block)`, then takes pending pairs, last recorded
  first, and runs each until none remain, then returns.
- If a drain is active, the call appends the pair and returns.

That is the whole behaviour. The drain reads no field, tag or count of a block
([bounded contexts
§4b](../arch/bounded-contexts.md#4b-intrinsics--cratescranelisp-intrinsics),
invariant 16); what a block owns is its discharge's knowledge. The guarantees
below are stated over pairs and hold for every caller alike. "A zero-count
block" is what an emitted caller and a runtime walk pass, not a condition the
entry checks: a Rust-path caller in this crate may hand a word its own
discharge owns, as the release callback does ("Retention across a deferral").

**The record lives in the outermost drain's frame.** The thread-local state
is one pointer cell, const-initialised with no destructor, holding the active
drain's record or null: the shape `io_guard`'s armed jump context already
uses. The outermost call owns a growable array of pairs in its frame,
publishes its address in the cell, and clears the cell before it returns,
through a guard that restores the previous value. The case for this shape
over a retained per-thread array:

- *Callable at thread teardown, by representation.* A thread-local with no
  destructor is never torn down, so the entry reaches it from any thread at
  any point: a thread-local destructor running at thread exit, and a thread a
  platform started that releases a value through the host's `release`
  callback. A retained array would need a destructor, and the entry would
  have to detect a destroyed record. The entry still reads the cell through
  the non-panicking accessor and runs the discharge directly if it is
  refused; under this representation that branch is not expected to run, and
  it costs nothing.
- *No capacity is retained.* The array is freed when the outermost drain
  returns, so a large release leaves nothing behind on a long-lived worker.
- *The published address has a retention owner*
  ([Principle 22](../arch/principles/22-published-pointers-have-retention-owners.md)):
  the outermost drain's extent. The cell is cleared before that frame ends,
  and nothing else keeps the address.
- *Cost.* An outermost drain whose discharge records nothing allocates
  nothing. One that nests allocates its array once, growing by doubling. That
  is one Rust allocation and free for each outermost release that nests,
  beside the release's own frees: a constant factor, not a gate
  ([Principle 27](../arch/principles/27-dev-tier-optimises-only-against-blow-up.md)).

**Aliasing.** No Rust reference to the array is live across a discharge
call. The drain takes a pair, ends its borrow, then calls; a nested call
appends through the cell under the same rule. The `// SAFETY:` comments on
the cell's two uses state this.

**The guarantees, as realised.**

| Guarantee (DG-1) | How the runtime meets it | Module row (`drop/tests.rs`) |
|---|---|---|
| Call: two words, no result | The exported function's type; the catalog's classes derive from it | the catalog's closed-name guard, +1 name |
| Exactly once | A pair is appended once and taken once; the outermost drain loops until the array is empty | `drain_runs_each_pair_once` |
| Before the outermost drain returns, on the recording thread | The array is the outermost frame's; nothing else can reach it | `drain_completes_before_outermost_returns`, `drain_record_is_per_thread` |
| Order: last recorded, first discharged | The array is a stack | `drain_discharges_last_recorded_first` |
| Memory outside the counted heap | An ordinary Rust allocation, outside `alloc_with_rc` | `drain_record_is_outside_the_counted_ledgers` |
| Scope per thread | The cell is thread-local | `drain_record_is_per_thread` |
| Reentry is unconditional | An active cell records whatever the caller: glue, a runtime teardown, a host callback | `drain_records_from_a_runtime_teardown` |
| Callable at thread teardown | The cell has no destructor; a refused read runs the discharge directly | `drain_runs_during_thread_teardown` |
| Rust-path callers admitted | `free_io_node` and the closure discharge (§6.5); the release callback's retention (below) | §6.5's rows; platform host §8 |

**Faults and allocation.** A discharge cannot unwind: it is `extern "C"`,
and a fault ends the process from the faulting thread
([process lifecycle §1.2](process-lifecycle.md#12-threads)). Pairs pending at
that point are never discharged; they are leaks `spec/12-runtime.md` §12.7.8
permits. The array's growth takes Rust's allocation-failure path
([process lifecycle §1.10](process-lifecycle.md#110-allocation-failure)).
Being outside `alloc_with_rc`, it is invisible to the alloc counters,
`CRANELISP_RC_STATS` and the M1–M3 ledgers
([diagnostic modes](diagnostic-modes.md) §3), so a release's balance is
unchanged. A pending block stays allocated with count zero until its
discharge frees it; the A3 liveness check sees it live, and nothing
decrements it, because nothing holds it.

**Ordering other code relies on.** Deferral moves a child's discharge later
inside the same outermost release call, never past its return and never to
another thread. An ordering established against a release call's return is
therefore unchanged: the bridge join's ([reactor
§2.21](reactor.md#221-the-rayonreactor-bridge-join)), a balance check's, the
trampoline's release of a fresh `Bind`'s parent (§7). The zero-observing
decrement and its Acquire fence precede the recording on the same thread, so a
discharge needs no further fence.

**Retention across a deferral.** A holder that keeps code mapped only for the
extent of one release call now keeps it for less than that release's work,
because the call can return with the block's discharge still pending.
Generated releases on runtime threads hold no such owner: their code's
retention is the session's, and redefinition does not run inside a release
([transitive drop glue
§3.5.2](../backend/transitive-drop-glue.md#352-identity-retention-and-the-registry)).
The one holder is the host's `release` callback, whose in-flight clone exists
because a platform can release on a thread of its own while the binary
replaces the code ([platform host
§4](platform-host.md#4-the-release-callback-entered-at-zero)). It hands its
retention to the drain as a pair recorded *before* it enters the release, so
the retention's drop is taken after the block's discharge and everything that
discharge records. Every other caller of a release on this surface holds no
retention; a new one that does follows the same rule.

**Who calls the entry.** The backend's `drop<T>` of a deferring shape and its
closure free path. In this crate, the IO walk's two last-reference paths
(§6.5) and the release callback. The `Sexp` walk keeps its private
work list (§5.1): its items are typed handles before their decrement, which a
`(block, discharge)` pair cannot carry, and nothing a `Sexp` owns is released
through glue, so it never meets the drain.

**The bound.** A release holds on the native stack at most the drain, one
discharge, the runtime teardown that discharge calls (a Vec's element loop, an IO node's field walk, a platform thunk's
destructor through the host callback), one release entry and the drain entry,
whatever the value's depth. The record never holds more pairs than there are
pending blocks, and a pending block is at least four words, so the record
stays under half the unreleased value's memory. A Vec released inside a
drain records one pair for each element that owns something; that is the
bound's worst ordinary case, not an exception to it.

**Grade: measured.** The depth row executes the entry at a depth that
exhausts a small stack under direct recursion; the order, once-only and
thread rows observe the record's behaviour. *Falsifier:* a release that
faults on stack exhaustion at a depth whose record fits in memory, or a
discharge observed twice, never, or on another thread.

**Module rows**, in `drop/tests.rs`, each driving the entry with test
discharges over `alloc_with_rc` blocks that count their calls:

- `drain_runs_each_pair_once` and `drain_completes_before_outermost_returns`:
  a discharge that records three further pairs; each runs exactly once, all
  before the outermost call returns, and the ledger balances.
- `drain_discharges_last_recorded_first`: the observed order is the reverse
  of the recording order.
- `drain_nested_call_records_and_returns`: inside a discharge, the nested
  call returns before its discharge has run.
- `drain_record_is_per_thread`: two threads drain at once; every discharge
  runs on the thread that recorded it, and a call on a thread with no active
  drain runs at once though another thread's drain is active.
- `drain_releases_a_synthetic_chain_at_depth`: a chain of 1,000,000 blocks,
  each discharge releasing the next through the entry, released on a thread
  with a 256 KiB stack; allocations equal frees, and the test-only peak of
  the record is one pair. **Detection proof:** under a plant in which an
  active entry runs the discharge instead of recording it, the depth rows
  overflow the stack and the order, nested-return, peak and
  teardown-reentry rows fail; the rows whose property the plant keeps stay
  green ([S130 evidence delta](../../tests/plan/s130-evidence-delta.md) §11).
- `drain_record_peak_is_constant_for_a_last_field_chain`: blocks with two
  owning fields, discharged last field first, reach a peak of two pairs
  whatever the chain's length.
- `drain_records_from_a_runtime_teardown`: a discharge releases a Vec through
  `consume_vec_with`, whose element callback enters the entry; the elements
  are recorded, then discharged, and the ledger balances.
- `drain_runs_during_thread_teardown`: a thread-local whose destructor
  releases a chain through the entry at thread exit; every discharge runs and
  the thread joins without a panic.
- `drain_record_is_outside_the_counted_ledgers`: around a nested drain, the
  allocation and free counts and the current bytes move only by the test
  blocks' own.

The negative leg is the existing release rows in `drop/tests.rs`,
`drop/rc_balance.rs` and `io/tests.rs`, which stay green.

## 5. The `Sexp` family

`consume_sexp` is: decrement, fence, one exhaustive walk, deallocate. Every
`Sexp` constructor has a field, so a `Sexp` value is a block under every
policy and the entry tests no word (§2.1). There is no pre-decrement field snapshot, because the premise that
justified one — that every heap-allocated `Sexp` constructor is unary — is false
for `SexpAnnotated`.

| Tag | Constructor | Declared owned fields |
|---|---|---|
| 0/1/2 | `SexpInt` / `SexpFloat` / `SexpBool` | none — field 0 is a scalar |
| 3/4 | `SexpStr` / `SexpSym` | field 0: `HeapString`, shallow |
| 5/6 | `SexpList` / `SexpBracket` | field 0: `SList<Sexp>` |
| 7 | `SexpAnnotated` | field 0 (`stype`) **and** field 1 (`sform`), both `Sexp` |
| — | `Unknown(n)` | none; located, gated report (§4) |

Field 1 is readable only under the tag-7 arm: every other heap `Sexp` node is a
one-field, 32-byte allocation, so reading offset 32 on one is out of bounds.
Each `Annotated` half is a `Sexp`, so a block.

### 5.1 Release at any depth

A `Sexp` value can nest past any stack, and some must still be released: a
macro result refused by the compilation nesting limit
([row NL-1](../arch/interfaces.md#the-compilation-nesting-limit-row-nl-1),
spec appendix C §C.7) is a runtime value the binary hands back, and the binary
interprets no tag to release it
([bounded contexts §6](../arch/bounded-contexts.md#6-binary--int--src--cratescranelisp-exe-bundle),
[Principle 07](../arch/principles/07-single-source-of-truth.md)). Both entries
therefore release through one private iterative walk with an explicit
worklist. The `Sexp`/`SList` cycle is a single walk, so neither entry calls the
other.

**The walk.** A work item is a pending `Sexp` or a pending `SList`, each
holding exactly one `Owned` reference. `consume_sexp` starts the walk with a
`Sexp` item and `consume_slist` with an `SList` item; their signatures do not
change. Each item is processed with the steps §5 already states, and its
children become new items instead of calls:

- *`Sexp` item:* decrement, fence and the one tag decode. A
  `Shallow` field (`SexpStr`, `SexpSym`) is discharged in place through
  `rc::consume_shallow`, which cannot reach another `Sexp`. An `SList` field
  becomes an `SList` item and a `Sexp` field (both `Annotated` halves) becomes
  a `Sexp` item. Then the node is freed.
- *`SList` item:* classified by `SLIST_REPR`; a tag is `SNil` and ends the
  item. A block is decremented and fenced, and on the last reference its
  stored tag decides, as for a `Sexp` node: `SCons` yields the head as a
  `Sexp` item and the tail as an `SList` item; `SNil` held as a block (a
  `Blocks` case, as primitives and the binary build it) has no fields to
  read. Either way the cell is then freed. A block is never assumed to be a
  cons cell: under `TagOrBlock` every block is `SCons`, but only the stored
  tag says so under every case, and reading fields of a field-less block
  would read past it.
- *A non-last decrement ends the item.* Its fields are not read.
- *The unknown tag*, of either family, keeps §4's handling: no fields, gated
  report, the node freed. `SList`'s decode is closed over `SNil`, `SCons` and
  the unknown tag, beside `Sexp`'s.

**Exactly once, and only at zero.** Every counted reference has one holder at
a time: the caller's handle, then the item built from it. A child becomes an
item only after its parent's zero-observing decrement, and it moves out of the
parent through `owned_field`, which stays the walk's one raw-to-`Owned` mint
(§4). It is never retained. A shared child is therefore decremented once for
each parent that releases it, and freed only by the item whose decrement
observes the last reference; two threads releasing the last two references are
ordered by the atomic decrement and the Acquire fence as before. The binary's
stopgap retains each child before consuming its parent, because it reads fields
it does not own; the walk owns the decrement, so it moves instead and adds no
count traffic.

**Order and memory.** The walk holds one item in hand and a stack of deferred
items:

- the first child a node yields is the next item, and any further child is
  pushed (an `SCons` tail, an `Annotated` `sform`); the next item is otherwise
  popped;
- an `SList` child that `SLIST_REPR` classifies as a tag (an `SNil` tail or
  an empty `SexpList`) is discharged as the no-op it is, never queued. A
  `Sexp` child is always queued.

The stack then holds at most one deferred item for each open list or annotated
level above the item in hand, so its peak is bounded by the value's nesting
depth and does not grow with a list's length. An item is two words. A value in
which no node has two heap children allocates no stack. Nodes are freed parent
first; nothing observes free order, since a `Sexp` has no finalizer and every
field is moved out before its node is freed.

**Allocation and accounting.** The deferred stack is an ordinary Rust
allocation, not an `alloc_with_rc` block. It is invisible to `alloc_count`,
`dealloc_count`, `bytes_current` and the M1–M3 ledgers
([`diagnostic-modes.md`](diagnostic-modes.md) §3), so a release's balance is
unchanged. Its failure takes the process's allocation-failure path
([`process-lifecycle.md`](process-lifecycle.md) §1.10). Every decrement still
runs through `atomic_dec_rc`, so the A3 precheck, the stale-decrement
assertion, the counters and the fault-plant funnel see each release as
before.

**Public surface: +0.** `consume_sexp` and `consume_slist` keep their
signatures; the walk and its item type are private. Their rustdoc gains the
depth guarantee as a stated outcome.

**Not chosen.**

- *Pointer reversal* (Deutsch–Schorr–Waite) needs no extra memory but writes
  link words into nodes being freed and needs a visit mark for the two-field
  `Annotated`. It adds unsafe writes on the teardown path to save two words
  per open level.
- *Threading deferred items through dying nodes*, by keeping a node's field
  word as the stack link and freeing it when popped, also allocates nothing,
  at the same cost in unsafe writes.

  Either becomes worth its cost if a profile shows the stack's allocation, or
  if a release must run where Rust may not allocate.

**As built.** The decrement-and-fence step is one private helper,
`take_last_reference`, which both item kinds share with `consume_io_tree` and
`consume_closure`. A test-only, thread-local record
of the deferred stack's peak lets the module rows assert the depth bound
directly; it is absent from non-test builds.

**Grade: measured.** The depth rows and the source scan of §8 keep the walk
free of recursion, and the balance and shared-child rows measure exactly-once. *Falsifier:* a `Sexp` or `SList` release
that faults on stack exhaustion at a depth whose deferred stack fits in
memory, or a deep release whose allocation and free counts differ.

## 6. The IO family

`free_io_node(p)` is the single teardown tail: its precondition is that the
caller has decremented this node's count to zero and fenced; it discharges every
field the tag declares and deallocates. It is the only place an IO node's fields
are released and the only place an IO node is deallocated. Its callers are
`drop::consume_io_tree` (`Structural`), `drop::dec_shallow_io`
(`SpineTransferred`), and the backend-emitted `drop<IO T>` through the
`runtime/free_io_node` catalog row, which is fixed to `Structural`. The
disposition is an in-crate parameter and never crosses the ABI.

The disposition makes the caller's ownership story a value rather than a rustdoc
assertion. It differs in exactly one row — `Bind`'s, whose two fields are the
only fields a caller ever transfers out of a node before releasing it. Every
other row, `Pure` and `Effect` included, is a plain declared field list under
§4's mechanism:

| Tag | Owned fields | `Structural` | `SpineTransferred` |
|---|---|---|---|
| `Pure` (0) | payload@24, witness@32 | discharge an `Owned(glue)` witness | **identical** — the payload is never transferred |
| `Effect` (1) | thunk@24, token@32 | discharge the thunk through the platform (§6.2); the token is scalar | **identical** — the thunk is never transferred |
| `Bind` (2) | inner@24, cont@32 | discharge both | **none** — both transferred to `current` / `cont_stack` |
| `Par` (3) | count@24, branches@32.. | branch block | branch block |
| `EffectPoll` (4) | state closure@24 | closure | closure |
| `Launch` (5) | sub-tree@24 (the disposer@32 is a scalar address) | sub-tree (§6.3) | **identical** — the sub-tree is never transferred |
| `Select` (6) | carrier `Vec`@24 | branch vector | branch vector |

### 6.1 The `Pure` payload witness — retain on force

A reused IO value forces each time it runs ("Task Tree Construction" in
`spec/10-io.md`), so forcing a `Pure` node must leave the node able to yield
its payload again.

The ABI-10 `Pure` node carries a witness word at field 1 describing what this
node's field 0 owes: `Scalar` (`0`) — a payload owing nothing — or
`Owned(glue)`, the canonical `drop<T>` address for the payload's concrete type,
the same glue every other release site calls. No IO-specific releaser symbol is
minted.

**The witness is stamped for the value, not the type** (row SR-6). A tag owes
nothing, so the stamp writes `Scalar` for a payload that is a tag and
`Owned(glue)` only for one that is a block. The two stamping sites, the
backend's `pure` construction and its platform-return adoption stamp, each
hold the payload's static type:

- a type that is never counted (scalars, `Value`-flattened ADTs and `Tags`
  types) stamps `Scalar`, as today;
- a `Blocks` type, or a counted type that is not a sum type, stamps
  `Owned(glue)`, as today;
- a `TagOrBlock` type stamps by its case: the emitted code compares the
  payload with the case's `tag_bound()`, the type's own discriminant, and
  writes `Scalar` below it and the glue otherwise.

So `Owned(glue)` means field 0 is a block, and the force's retain tests no
word. The type is not lost at the force; it was applied where it is known.
The consumer's disposal is unchanged: the edge disposer is the type's glue,
which keeps its own discriminant. No node word, size or platform write
changes: a platform still writes the `0` sentinel and the host still stamps
it. Example 40's `select` is the measured case: a `TagOrBlock` payload that was
a tag, stamped `Owned(glue)` and retained only because `rc_inc` skipped it
(§2.1.4). `1` is reserved and emitted by nothing. It decodes to a *named*
`Reserved` variant so the word can never become a call target or an increment
target:

- **Teardown** is the single reporting point, on the §4 `Unknown` precedent:
  discharge nothing, located report under the existing gate.
- **Force** treats it as `Scalar`: it hands field 0 on with no RC operation and
  no report. A report here would duplicate teardown's for the same node and
  add a branch to the hot path. This is safe only while `1` stays unemitted: a
  `Reserved` word stamped over an owning payload would give each force an
  unminted reference, and a second force would under-count. The teardown
  report is therefore the detector for that fault, not decoration.

*Grade:* no emitter is asserted, with the falsifier "any construction or
adoption stamp that writes `1`". The teardown report is a gated instrument whose
detection is proven by the reserved-word mutation cells (§8).

**No writer after publication.** Both words are written only by the
construction emitters and the backend's platform-return adoption stamp, while
the node is fresh and unpublished. Nothing in this crate writes either word
afterwards, so both are ordinary field reads under the `Pure` arm, published to
every later reader by the same edge that already publishes field 0. There is no
post-publication modification order to linearise and no claim to arbitrate.

- **Run lane — force mints, it does not move.** The trampoline reads field 0 and
  the witness. For `Owned(glue)` it takes its own counted reference to the
  payload, a block, through the blessed inc entry point (§3) and hands *that*
  reference to the consumer; the node keeps its own. For `Scalar` it hands the word on with
  no RC operation. Either way the consumer receives exactly what it received
  before — one reference it discharges through the edge disposer — so every
  downstream path (continuation call, terminal result, `ProducedValue`'s armed
  drop, `Select`-loser disposal) is unchanged. Forcing the same node again is an
  ordinary repeat of the same reads and the same mint.
- **Teardown, both dispositions.** The payload is a declared field in §4's table
  with a glue-witnessed discharge kind: read the witness, call `glue(payload)`
  for `Owned(glue)`, do nothing for `Scalar` or `Reserved`. Because the node
  never transfers the payload, the `Structural` and `SpineTransferred` cells are
  the same operation, and the teardown tail needs no `Pure` special case — the
  field returns to the declared-list mechanism invariant 3 states for every
  other field.

**Why removing the guard alone is not the correction.** Under the claim rule the
node *hands over* its single reference; delete the arbitration and two forces
each hand over the same one reference and teardown discharges a third time. The
mint is what makes the second force legitimate. Following Principle 20, the
node's representation has no claim state for a referee to arbitrate. The grades
below record that no rule stops a future writer from adding one.

**Ownership proof for the mint.** The forcing lane holds a live reference to the
node across the whole force: frame-owned for a fresh node, the caller's tree for
a non-fresh one, and the branch's caller-owned root for a `Par`/`Select` branch
under its structured join. A live `Pure` node holds one counted reference to an
`Owned(glue)` payload, so the payload's count is at least one when the inc runs
— the mint is on a live object, and it needs no ordering beyond the node
publication that already makes reading field 0 sound.

**A cancelled blocking branch keeps the precondition.** When a `Select` loser
is cancelled while its rayon worker is still walking the branch, the caller's
tree reference stays live until that worker's lease drops
([`reactor.md`](reactor.md) §2.21), so the worker never reads a node the root
has torn down. The bridge-join lifecycle cell measures the hold, and its
early-lease-release plant proves the cell detects a premature teardown (both
in `crates/cranelisp-intrinsics/src/reactor/tests.rs`). *Residual:* the join is a live count,
not a type, so it is measured rather than structural. A worker blocked in a
non-pre-emptible foreign call delays teardown without bound; that is a
liveness cost, not a lifetime hazard.

**The mint is the exact inverse of the discharge.** Read at source, 2026-09-21.
`DropGlueRegistry::request_if_owning` declines exactly `NeverHeap` and `Value`,
so an `Owned(glue)` payload is `String`, a closure, a `Vec`, a nested IO node,
or an ADT held as blocks or as tag-or-block. All five emitted glue shapes share
one skeleton: the type's own tag test where its case has one, one atomic
decrement at `HeapHeader::RC_OFFSET`, and *every* structural act — element
decs, capture decs, field decs, the IO teardown tail, `dealloc` — reached only
from the `old_rc == 1` branch, in place or in the discharge that branch hands
to the drain (§4.1). The per-value stamp hands the force only a
block, which the glue's tag test also classes a block. So one `rc_inc` adds one
reference at `+8` and one `drop<T>` removes one, for every payload that can
carry `Owned(glue)`. This is not a new balance premise: it is the
same inc/dec pairing every `let`-bound heap value already uses, and adopting it
here *removes* a distinct ownership story rather than adding one.

Two categories that might look like exceptions are not. An **IVar** cell can
never be a `Pure` payload — `ConcreteType` has no IVar variant, so classification
never sees one and no glue is ever minted for one — which is why §3's deliberate
SeqCst divergence does not reach this path. A **`Value`-flattened** ADT is
classified `NeverHeap`-equivalent, stamps `Scalar`, and is handed on untouched.

**Grades.**

| Property | Grade |
|---|---|
| A force mints the consumer's reference and the node keeps its own | *Measured*: the retain cells of §8 were observed failing on a force without the mint |
| Teardown discharges the payload once under both dispositions | *Measured*: §8 |
| No write to a published node's words | *Asserted, with a named falsifier.* It is an as-built fact: the claim writer was deleted and `review` confirmed its absence at source once. Nothing enforces it against re-introduction, so it is **not** structural. Falsifier: any new write to a published `Pure` node's field 1 |
| One `rc_inc` inverts one `drop<T>` | *Asserted, with a named falsifier*: a `GlueShape` whose emitted body discharges owned substructure or deallocates on a path its `old_rc == 1` branch does not reach, itself or through the drain. That observation belongs to the backend's own glue evidence; this crate depends on the property no more than every inline release site already does |
| `Owned(glue)` is stamped only over a block (row SR-6) | *Asserted, with a named falsifier*: a force faulting at an address below 1,040 in the retain, or the debug A1 check naming a word below 1,024 there. The stamp's discriminating evidence is the backend's: a `TagOrBlock` payload stamped once as a tag and once as a block |

**Cost, derived rather than measured.** Counting atomic read-modify-writes over
a node's life, this rule is never worse than the claim rule and is strictly
cheaper for two of the three cases, so no corpus benchmark is warranted:

| Case | Claim rule | This rule |
|---|---|---|
| heap payload, forced once | swap at force, swap at teardown, consumer dec — **3** | inc at force, glue dec at teardown, consumer dec — **3** |
| scalar payload | swap at force, swap at teardown — **2** | two plain loads — **0** |
| unforced node (`Select` loser, unrun `Bind` sub-tree) | swap at teardown, glue dec — **2** | glue dec — **1** |

Reuse adds one inc and one dec per extra force, which is new capability rather
than a regression on an existing path. The trigger that would justify measuring
is a `Pure`-dense corpus regression attributable to this seam; none is predicted
by the table. The trampoline must not recover the old move by testing the node's
count — invariant 5.

**Nothing observes a claim.** The claim state, its refusal and the detectors
that observed it — including the former A6 seam check — are gone, because the
condition each observed has no representation: no payload transfer for a
shallow release to catch, no duplicate claim to record. `dec_shallow_io`'s
safety precondition covers only *transferred* fields; a `Pure` payload is never
transferred and is discharged by the same declared field as the structural
walk.

### 6.2 The `Effect` thunk — borrowed on force, discharged at teardown

The ABI-11 surface is `total-concreteness.md` §3.4. The platform owns the thunk's representation, its per-force wrapper and its
destructor containment (`design/platform/platform.md` §4.2). This crate decides
when the thunk is called and when it is discharged. It never names the stored
type.

**The node owns the thunk; the node's count is the thunk's count.** The
thunk word is a declared field of the `Effect` row with its own discharge kind,
under both dispositions (§6 table). Teardown reads the word under the `Effect`
arm, after the zero-observing decrement and fence, and calls
`drop_effect_thunk` on it exactly once before the node is deallocated
(invariants 3 and 4). The word is never transferred, so `Structural` and
`SpineTransferred` perform the same operation. The token word is scalar and
owes nothing. `Unknown(_)` stays field-less.

A null thunk word is not a state: every constructor writes a live pointer, and
the design adds no null skip for one. The `Launch` row's `0` is a documented
sentinel. `Effect` has none.

**Lifetime during a force.** A forcing lane calls the thunk only while it holds
a counted reference to the node, as it does for `Pure` (§6.1): frame-owned for a
fresh node, the caller's tree for a non-fresh one, and the branch's caller-owned
root under the structured join for a `Par` or `Select` branch, including a
blocking branch on a rayon worker. So a force never overlaps discharge. The
node's count cannot reach zero while any lane can still call. Concurrent forces
of one node from two branches each hold their own reference. The platform's
`Send + Sync` bound, not a lock here, makes the shared call sound.

Each lane's last use of the node comes before its decrement, and the teardown
fence acquires every such decrement. Teardown also runs only after the bridge
join has ordered a worker's exit ([`reactor.md`](reactor.md) §2.21). Together
these order every force's effect on the captures before the capture destructors
run, on whichever thread releases the node. A cancelled blocking branch is
covered by the same bridge join and carries the same residual as §6.1.

**The guard handoff.** `io_guard`'s protected force keeps its call and its
signal guard unchanged. Its safety precondition changes from "a thunk not yet
forced" to "a live thunk, borrowed for this call, whose node the caller holds".
The trampoline's force comment changes the same way. After a recovered trap or
a caught panic, the thunk is intact and still owned by the node. Only teardown
discharges it.

**Failure behaviour.**

- A capture destructor that panics is contained DLL-side by the platform. Teardown
  sees an ordinary return and deallocates the node.
- A hardware trap inside a capture destructor is **consciously unprotected**.
  Teardown runs outside the signal guard, and guarding every `Effect` teardown
  would put a `sigsetjmp` on a release path to protect captures that are today
  only `i64`s and `CLOwned` host references. *Trigger:* a platform capture that
  owns a foreign resource whose destructor can trap.
- A fault ends the process without releasing the frame's owners (§7), so a
  fresh node's thunk and captures are never discharged. That is a permitted
  leak (`spec/12-runtime.md` §12.7.8), never a double discharge.

**Grade.** The one-discharge rule is structural where §4's mechanism is: one
declared field, one dispatcher, one teardown tail. That no force overlaps
discharge is *asserted* from §6.1's lane-lifetime argument; its one
cross-thread case, a cancelled blocking branch, is *measured* by the bridge-join
cells of §6.1. The module evidence is listed in §8.

### 6.3 The `Launch` sub-tree — minted on force

A reused IO value forces each time it runs (`spec/10-io.md` §10.8.1; safety
register R20), so a `Launch` force must leave the node able to detach its
sub-tree again.

**The rule is §6.1's.** The node owns one counted reference to its sub-tree
for its whole life. A force takes a *new* reference for the supervised strand
and leaves field 0 untouched:

1. After the global-budget admission and the strand mint
   ([`reactor.md`](reactor.md) §2.11 steps 1–2), the arm reads field 0 and the
   result disposer at field 1.
2. It takes one counted reference to the sub-tree through the blessed inc entry
   point (§3), as the `Pure` force does, and hands that reference to
   `supervisor.spawn`. The strand holds that reference in a drop guard and
   releases it exactly once, whether it completes or is dropped first
   ([`reactor.md`](reactor.md) §2.12).
3. It writes nothing to the node.

Teardown discharges field 0 under both dispositions through the declared-field
mechanism of §4, with the same kind as `Bind`'s inner tree. The row has no
zero test: the backend always constructs the node with a live sub-tree
(`compile_launch`), and no runtime writer leaves a zero, so `0` is not a state
of this row (Principle 20). The `Launch` row is a plain declared field list,
like `Pure` and `Effect`.

**Ownership proof for the mint.** The forcing lane holds a counted reference to
the node across the whole arm, including the admission park in step 1, so the
node's own reference keeps the sub-tree's count at least one when the inc runs.
The `Launch` arm runs only on the reactor thread (`reactor.md` §4: the
synchronous stepper does not interpret it), so two forces of one node are
interleaved on one thread, never parallel. Each takes its own reference; with
no write there is nothing to order between them.

**The strand needs no new rule.** The trampoline never reads a count to pick an
ownership story (invariant 5), so a sub-tree with count above one runs as any
caller tree does: fresh-`Bind` descent acquires before it releases (§7). The
strand and the node each release their own reference, in either order.

**Cost, derived.** One atomic increment per launch, and one decrement when the
node's teardown releases its reference. That is the price of a conforming
force (`spec/10-io.md` §10.8.1). The trigger to measure is a launch-dense corpus
regression attributable to this arm.

**Grades.**

| Property | Grade |
|---|---|
| A second force of one `Launch` node runs the sub-tree again | *Measured* by T-F3 and by the module cells of §8 |
| The node and each strand discharge the sub-tree once each | *Measured* by the §8 balance cells |
| No write to a published `Launch` node | *Asserted, with a named falsifier*: any non-construction store to a `Launch` node's field in intrinsics (R20's falsifier). The arm makes none |

### 6.4 The `EffectPoll` state closure — copied per force

`await_poll_node` writes no node word. It takes one extra counted reference to
the state closure for the life of the effect, and each force polls its own
copy of the closure's environment, so a force of a reused leaf starts from the
constructed state (row
[PR-1](../arch/interfaces.md#per-force-poll-leaf-state-row-pr-1);
[`reactor.md`](reactor.md) §2.5 is the mechanism), so a leaf that keeps its
phase in the result slot never finds a previous force's phase (safety register
R20).

- **Ownership of the copy.** The per-force block is not a counted value. It
  holds the result slot, borrowed argument words and scratch; the closure's
  reference, kept by the keep-alive, owns the arguments. The block is freed,
  with no drop glue, when the keep-alive reference is released. A heap result
  the poll function wrote is read from the block on `Ready` and transferred to
  the consumer exactly as before.
- **The failing guards** close with it:
  `tests/spec_10_io.rs::run_mode_reused_poll_leaf_suspends_on_each_sequential_force`
  and `tests/spec_10_io.rs::run_mode_reused_poll_leaf_in_flight_capacity_one_serialises`.
  The control is
  `tests/spec_10_io.rs::run_mode_reused_read_line_reads_each_input_with_fresh_control`.
  The refutation `qa` named stands: a build that gives each force its own
  zeroed state and still prints the wrong log refutes the mechanism.
- **Module rows** in `io/tests.rs`: two sequential forces of one node each see
  a zero result slot on their first poll; two forces in flight hold distinct
  blocks; the node's closure bytes are unchanged after a force; and allocations
  balance after a force completes and after one is dropped while pending.

### 6.5 The IO walk at depth

**The problem.** A `Bind` inner tree, `Par` branch, `Launch` sub-tree or
`Select` branch released by a call from `consume_io_tree`'s own frame, and
capture glue run in `consume_closure`'s, would spend frames for each level of
a `bind` chain, and of a chain that alternates `IO` nodes and the closures
they hold. The backend's deferral cannot reach either: the recursion would be
inside these two functions
([transitive drop glue §3.5.4](../backend/transitive-drop-glue.md#354-not-chosen)).

**The shape.** The two last-reference paths defer through the entry of §4.1:

1. **`consume_io_tree`**, after its zero-observing decrement and fence, calls
   the entry with the node and `free_io_node`. `free_io_node` is already a
   discharge: an `extern "C" fn(i64)` whose precondition is a count at zero,
   which releases the fields the tag declares and frees the node. Every node
   defers, without reading its tag first: every tag but the unknown one
   declares a field, so the test would almost never say no, and making it
   would read the field table in a second place ([Principle
   07](../arch/principles/07-single-source-of-truth.md)).
2. **`consume_closure`**, on its last reference, frees a box whose glue word
   is zero in place, and hands a box with glue to the entry with
   **the closure discharge**: read the glue word, call it, free the box. It
   performs the backend's closure discharge
   ([transitive drop glue §3.5.1](../backend/transitive-drop-glue.md#351-the-shape))
   in Rust, as `consume_closure` already mirrors the backend's closure
   release.

**What deferral leaves alone.**

- `free_io_node_with_disposition` stays the one place an IO node is freed
  (invariant 4), the field table and the two dispositions are as §6 states,
  and the trampoline's transitions are as §7 states. The trampoline releases
  outside any drain, because a discharge runs no IO, so each of its releases
  is an outermost drain and is complete when it returns.
- `dec_shallow_io` does not defer. Only the trampoline calls it, never a
  discharge, so its frame is the bottom of the stack, and the fields it
  releases defer through (1) and (2).
- The backend's `drop<IO T>` keeps calling `runtime/free_io_node` in place on
  its own last reference. Inside a drain that is one frame of a discharge;
  the node's children defer through (1) and (2).
- **Public surface: +0.** `consume_io_tree` and `consume_closure` keep their
  signatures; their rustdoc states the depth outcome, as §5.1's entries' does.
  The trusted base does not move: the closure discharge reads the glue word
  through `heap_access`, as `consume_closure` does, and mints nothing.

**Order and the record.** The field table lists `Bind`'s inner before its
continuation, so the inner is recorded first and taken last. A chain deep
through its inner trees, which repeated `bind` on an accumulated action
builds, holds two pairs plus what one continuation needs, whatever its
length. A chain deep through continuations that capture the next action
holds one pending inner node for each level, within §4.1's memory bound. A
`Par` node records one pair for each branch.

**Evidence.** Module rows in `drop/tests.rs`, in §5.1's form: each value is
built iteratively and released on a thread with a 256 KiB stack at a depth of
100,000, and allocations equal frees.

- `io_bind_chain_through_inner_released_at_depth`, whose record peak is at
  most two pairs.
- `io_closure_chain_released_at_depth`: each `Bind`'s continuation is a
  closure whose glue releases a captured node through `consume_io_tree`.
- `io_every_recursive_field_released_at_depth`: `Par`, `Launch` and
  `Select` nesting, alternating, beside `Bind`.
- `io_shared_node_survives_a_deep_release`: a node with count two at the
  bottom of a deep chain is live with count one afterwards, and its second
  release frees it and balances.
- `closure_capturing_closure_chain_released_at_depth`: closures capturing
  closures with no node between, whose record peak is one pair. The
  closure-chain row above alternates nodes and closures, so
  `consume_io_tree`'s deferral alone bounds it; only this row discriminates
  `consume_closure`'s.
- **Detection proof:** §4.1's plant overflows these depth rows.
- The negative leg is §8's IO rows: the fresh-`Bind` pair, the `Select`
  loser, the `Effect` lifetimes, the `Launch` cells and the `Pure` witness
  rows.

**End to end**, in `tests/spec_12_runtime.rs`, each chain built iteratively so
that construction spends no stack, at sizes up to 10^6:

- `unforced_bind_chain_release_does_not_exhaust_the_stack_run` and its
  `_link` twin: a chain of `bind` on an accumulated action, dropped unrun;
- `forced_bind_chain_does_not_exhaust_the_stack_run`: the same chain run, then
  released;
- `unforced_continuation_deep_bind_chain_release_does_not_exhaust_the_stack_run`:
  continuations each capturing the next action, dropped unrun.

**Grade: measured,** by these rows and cells. *Falsifier:* §4.1's.

## 7. Trampoline ownership transitions

`current_is_fresh` means the trampoline owns one continuation-produced
reference. It does **not** mean the node has only one reference.

**Fresh `Bind` descent.** Before descending through a fresh `Bind`, the
trampoline establishes its own references to the inner IO node and to the
continuation while its parent reference is still live, then releases that parent
with structural `consume_io_tree`. The inner owner becomes `frame.current`; the
continuation owner enters `frame.cont_stack`; the disposer word stays scalar
metadata. Acquiring both field references before the structural parent release
is the single rule for RC=1 and RC>1 — with RC=1 the teardown releases the
parent's two field references while the newly acquired ones carry the traversal;
with RC>1 the retained parent keeps its field references and the traversal later
releases only what it acquired. Anything that reads the count to pick between
two stories is a normal-completion breach of `spec/12-runtime.md` §12.3.1.

`io.rs::read_bind_transition` applies this once for both the synchronous and the
asynchronous dispatcher. It materialises the frame-owned parent as `Owned` and
uses the parent-borrow projection `Borrowed::field` from the live parent,
immediately discharged through `Borrowed::to_owned`. The `SpineTransferred` release remains correct for
fresh nodes whose fields have already transferred under their own rules, but it
is not the fresh-`Bind` descent operation.

**Non-fresh caller-tree `Bind`** retains the borrowed descent: no child
increment, no parent release; the caller's final structural walk remains the
owner.

**Cancellation needs no second rule.** After fresh-`Bind` descent the frame owns
the current node and every fresh continuation independently, so `TrampolineFrame`'s
drop guard can discharge them if the future is cancelled, and normal completion
discharges the same owners through `feed_continuation`.

**A forced node needs no second rule either**, which is the trampoline-side
consequence of §6.1 and §6.2. A node the loop has already forced is in the same ownership
state as one it has not: the frame's reference still carries every obligation
the node holds. So the three release seams reached after a force — the shallow
release in `feed_continuation`, the drop guard's structural release of a
cancelled frame's fresh current, and the caller's terminal tree walk — each stay
one plain release of one reference, and a value already handed to a consumer is
balanced by that consumer's own disposer. The pairing is symmetric on the
cancelled path too: the frame's release discharges the node's reference while
`ProducedValue`'s armed drop discharges the minted one.

**No fault path returns through the loop.** An arm that faults ends the
process ([`process-lifecycle.md`](process-lifecycle.md) §1.3), so the frame
never releases its owners on a fault, and no arm may return after one. Values a terminated process never releases are leaks, which
`spec/12-runtime.md` §12.7.8 permits.

**Result-handoff disposal authority.** A tree does not own a value already
returned by an entered foreign call, so the disposal authority rides the
handoff edges rather than platform `Effect` nodes: `Bind` carries the disposer
for the value its inner `IO a` hands to the continuation; `Par` carries one
disposer beside each branch pointer, and its result buffer owns every
initialized slot until the buffer is transferred; `Select` carries the common
branch-result disposer, used only for cancelled losers; `Launch` carries the
detached sub-tree's result disposer, because the supervisor discards that
result. `ProducedValue` represents only the two valid states — armed ownership
after production, and explicit transfer — and invokes the carried disposer
exactly once if dropped while armed. `TrampolineOutcome` keeps `Completed(value)`
distinct from `Stopped`, so cancellation and fault sentinels cannot acquire
disposal authority. The disposer words are non-owning function addresses, so the
teardown walk skips them while still reclaiming each node's authored heap
fields.

## 8. Evidence

The release drain's rows and the IO walk's are listed with their designs
(§4.1, §6.5). The other module-tier evidence and its detection limits:

- the handle drop-bomb triplet in `handle/tests.rs` — a deliberate leak fires
  with the located prefix, the same fixture consumed through `consume_shallow`
  is silent and balanced, and an unrelated unwind stays survivable;
- the trusted-base allow-list guard (§2), armed by a same-count move of an
  approved adoption into an unauthorized helper;
- the case readers of §2.1 in `handle/tests.rs`: `Borrowed::classify` under
  each case on `0`, the bound less one, the bound, a live block and a
  negative word, the last read as a block; `to_owned_as` on a tag takes no
  count and on a block takes one, with the allocation ledger unchanged;
- the `SList` decode rows in `drop/tests.rs`: the `SNil` tag is a no-op
  through `SLIST_REPR`; an `SNil` built as a block with no fields, alone and
  as an `SCons` tail, is freed and balances with no field read; an unknown
  stored tag frees the cell under the gated report. `trace/tests.rs` covers
  the block `SNil` and the unknown tag for `trace`'s two list releases;
- the `Sexp` decode-coverage, declared-field, `Annotated`, scalar-tag and
  unknown-tag rows in `drop/tests.rs`, with the balance walk in
  `drop/rc_balance.rs`;
- the §5.1 depth rows in `drop/tests.rs`. Each builds its
  value iteratively and releases it on a thread with a 256 KiB stack, at a
  nesting depth of 100,000.
  The recursive walk spends at least one frame of at least 16 bytes for each
  level, 1.6 MB at that depth, so it exhausts the stack at least six times
  over. Each row asserts that allocations equal frees:
  - nested `SexpList`s, released through `consume_sexp`;
  - the same nesting entered through `consume_slist`;
  - `Annotated` nested through `sform`, and separately through `stype`;
  - a flat list of 100,000 elements, whose recorded deferred-stack peak is
    exactly one item. It cannot fail first: the old `consume_slist` already
    looped over tails, so it guards the stack bound, not the recursion;
  - a shared subtree with count 2 at the bottom of a deep value: after the
    deep release the subtree is live with count 1, and its second release
    frees it and balances;
  - three rows `qa` added: mixed list and `Annotated` alternation; deep and
    wide, four siblings at every level, with a peak of exactly the depth; and
    every recursive field in the decode table released at depth.

  `dev` reports eight of the ten seen red against the recursive walk, the flat
  row excepted, and both plants caught: a walk queuing a child after a
  non-last decrement, and one omitting the `sform` item, each removed in the
  same change-set. The source-scan row
  `release_walk_calls_no_recursive_release` fails if the walk's section calls
  `consume_sexp`, `consume_slist` or `discharge_sexp_field`, or calls
  `release_walk` itself; it was armed by a planted call. The two exact-peak
  rows fail when the peak update is removed. Adequacy is `qa`'s
  [§19.38](../../tests/plan/s127-evidence-delta.md#1938-adequacy-of-the-depth-independent-release);
- the `Pure` witness and `free_io_node` disposal rows in `drop/tests.rs`,
  covering the scalar and `Owned(glue)` teardown arms and the shared-reference
  release (`dec_shallow_io_preserves_shared_reference`);
- the `Pure` retain-on-force cells in `io/tests.rs`: a forced node keeps its
  payload and its shallow release discharges it; unforced and forced nodes
  balance under structural release; a shared node forced twice yields its
  payload each time and balances; the scalar twin makes no RC operation; and
  a tag payload, stamped `Scalar` under row SR-6, touches no count on either
  force or at teardown. The first two were observed
  failing on a force without the mint. They live beside the force seam rather
  than in `drop/rc_balance.rs`, because each pair spans the module-private
  force and the teardown, and reuses the same allocation ledger;
- the `Reserved` teardown cell in `drop/tests.rs` and the `reserved-pure`
  leg of the gated unknown-tag harness: the unowned payload remains live, only
  the node is freed, and the located report fires when armed. Removing the
  reserved decode arm made both checks fail; the arm was restored;
- the four `Effect` lifetime cells in `io/tests.rs`: unforced structural
  release, two forces followed by final release, shallow final release, and
  release of one of two references. Capture-destructor counters observe exactly
  one final discharge; all four failed on the old field-less teardown row;
- `Effect` fixtures in `io/tests.rs` and `reactor/tests.rs` construct through
  `CLIO::effect*` using the shared `test_effect_node` helper and the host
  allocation callback. Fault fixtures use panicking closures. Nodes are freed
  through the teardown tail, without restating the private thunk type;
- the deterministic `Select`-loser release test in `io/tests.rs`, which holds a
  worker at a test-only post-send barrier, drops the loser future without
  re-polling the ready receiver, and proves the queued nonzero-disposer payload
  was released once with its exact value, against a winner control; and
- the unique-parent and shared-parent fresh-`Bind` pair in `io/tests.rs`, which
  must return `73`, free the unique parent and its fields, observe the retained
  parent and both fields live before final release, and balance; and
- the bridge-join lifecycle cell and its early-release plant in
  `reactor/tests.rs` (§6.1); and
- the `Launch` cells in `io/tests.rs`: a node forced twice runs its sub-tree
  in each of two strands and balances; a node forced once balances under
  structural release, with the unforced leg in `drop/tests.rs`; and a strand
  dropped before it completes releases only its own reference, both with the
  node still live and after the node's release.

Module attribution and public acceptance are distinct, and both belong to
[`qa`'s plan](../../tests/plan/s122-evidence-delta.md). For IO reuse:

- IOR-1 (a reused `Pure` yields its value on each force) and IOR-2 (it
  balances, with zero marginal residual) pass.
- Effect reuse passes. Its unforced-capture safety fence keeps a host owner so
  the final free is visible to host counters, and fails with teardown
  deliberately omitted.

## 9. Potential extensions, with triggers

- **The trace walk at depth.** The trace module's `consume_slist_of_trace`
  recurses for each trace level. Trigger: a released trace deep enough to
  exhaust the recording thread's stack. Its children are typed handles, so
  §5.1's private walk is the shape to reuse, not the drain.
- **Inline capacity for the drain's record.** A few pairs in the outermost
  drain's frame before the array allocates (§4.1). Trigger: the record's
  allocation measured as material in a release-heavy profile.
- **Deriving the hand-written extern shims.** The crate's extern shims carry
  their ownership facts as rustdoc rather than deriving them; the natural
  derivation home is `intrinsics_table()`
  ([`intrinsics-table.md`](intrinsics-table.md)). Trigger: a second hand-mirror
  defect between a shim and its declared facts.

## 10. Cross-references

- `design/arch/bounded-contexts.md` §4b — the bounded context, the heap-layout
  and RC invariants, and the per-site ordering table.
- `design/runtime/s119-typed-consume-funnel.md`,
  `design/runtime/s118-structural-embedding-ownership.md` — the cross-pair
  contracts this interior implements.
- `design/backend/io-trampoline.md` — the emitted counterpart: the reified IO
  data and the RC/drop discipline this crate interprets.
- [`reactor.md`](reactor.md) — executor lifetime, cancellation and the bridge
  join that orders a worker's last use of a branch node before teardown.
- `design/platform/platform.md` §4.2 — the `Effect` thunk's representation,
  wrapper and destructor containment.
- [`diagnostic-modes.md`](diagnostic-modes.md) — the RC/alloc seam checks, their
  precheck ordering and the fault-plant protocol.
