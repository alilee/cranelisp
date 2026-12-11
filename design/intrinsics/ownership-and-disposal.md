# Runtime heap ownership and disposal

Owner: `/design` (intrinsics). The interior design for how this crate holds,
mints and releases counted references to runtime heap values, and how it tears
the two tag-directed node families down.

**S126 status:** the anchored borrows and typed entries of §2 (row B18) are in
the uncommitted tree (read 2026-12-01), as is the per-force poll-leaf state of
§6.4 (row PR-1).

**S127 status:** the depth-independent `Sexp` release of §5.1 is built,
uncommitted, as `drop.rs`'s private `release_walk` (read 2026-12-09). The
binary's temporary releaser is deleted: `src/marshal.rs` releases a refused
macro result through `consume_sexp`. `qa` rules the evidence adequate
([S127 evidence delta §19.38](../../tests/plan/s127-evidence-delta.md#1938-adequacy-of-the-depth-independent-release)).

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
8. A word is a tag or a block by one predicate, `handle::is_tag_word`, which
   compares unsigned as emitted code does (§2.1).

## 2. The typed handle vocabulary

`crates/cranelisp-intrinsics/src/handle.rs` publishes two types with closed
operation sets, which are not widened here:

- `Owned::{from_abi, into_raw, as_borrowed, raw_for_read, is_nullary_tag}` —
  transparent, `#[must_use]`, neither `Copy` nor `Clone`, with a debug-only,
  unwind-safe drop bomb. Discharge it by consuming it, by storing it into a
  structure whose glue will discharge it, or by returning it across an ABI shim.
  The move checker enforces *not twice*; the drop bomb reports *not never*.
- `Borrowed<'a>::{from_abi, field, to_owned, raw_for_read}` — the copyable
  read view, with no discharge operation.

**No public function returns a `'static` borrow of a runtime value** (row
[B18](../arch/interfaces.md#the-typed-intrinsics-batch-row-b18) part 5; in the
uncommitted tree, which no longer has a `Borrowed<'static>` return):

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

Every word this crate holds for a counted value is either a field-less
variant's tag or a heap block's base. One crate-private predicate,
`handle::is_tag_word`, decides which: the word, read as unsigned, is below
`cranelisp_types::NULLARY_TAG_THRESHOLD`. `Owned::is_nullary_tag` and every raw
seam that skips a tag call it — the consuming entries of `drop` and `rc`
(`consume_shallow` among them), `rc_inc`, the liveness check in `rc`, `trace`
and `trace_format` — and the crate's source keeps no other comparison against
the threshold. Row TP-1 of the
[S128 architecture review §12.2](../../sprints/s128-architecture-review.md#122-row-tp-1-one-unsigned-tag-or-block-test-approved)
approved this form; it is built, uncommitted (read 2026-12-11).

- **Why unsigned.** Emitted code's guard and the generated releases compare
  with `icmp ult` (`crates/cranelisp-backend/src/heap.rs`, `drop_glue.rs`), and
  the platform wrapper's view compares unsigned
  ([platform design §4.5](../platform/platform.md#45-adt-words-a-tag-or-a-block)).
  One fact stated in two forms across the runtime is what
  [Principle 07](../arch/principles/07-single-source-of-truth.md) forbids.
- **What it decides on a corrupt word.** Signed and unsigned forms differ only
  on a negative word, and no tag or user-space base is negative, so no program
  observes the choice. On such a word, which only corruption produces, a
  signed form would class it a tag and skip it: a count silently not taken or
  not released. The unsigned form classes it a block, so a debug build's
  liveness check reports it
  ([diagnostic modes §5](diagnostic-modes.md#5-seam-checks-a1a5)), and
  otherwise the first header access faults and the process ends on the signal.
  Failing stopped is the crate's rule for a broken precondition
  ([platform host §6](platform-host.md#6-failure-behaviour)).
- **Public meaning.** `Owned::is_nullary_tag`, which the binary's macro
  marshalling reads, and the public consuming entries skip a word that, read
  as unsigned, is below the threshold; their rustdoc says so. The public-API
  baseline carries no line for it.
- *Rejected: a signed form.* It is cheaper by a handful of casts, and leaves
  two forms of one test across the runtime and a silent skip on corruption.
- *Rejected: a public predicate in `cranelisp-types` beside the constant.*
  Emitted code cannot call it, and primitives and the platform already read
  the constant. It becomes worth an `arch` row when a third Rust crate needs the
  test.

**Grade.** *Asserted, with a named falsifier:* a comparison against the
threshold in this crate's non-test source outside the predicate, found by a
source search (`review` runs it on the change-set). The predicate's own
verdict is measured by a module cell (§8).

## 3. `rc_inc` — the blessed inc entry point

`rc::rc_inc(ptr: i64)` is the single extern-Rust RC-increment, the inc-half
mirror of `rc::consume_shallow`'s dec: the same `NULLARY_TAG_THRESHOLD` skip for
bare tags, the same RC field derived from `HeapHeader::RC_OFFSET`, an atomic
`fetch_add(1, Release)`, and `rc_trace("inc", ptr, new_count)`. Release is the
NFR §C.4.1 floor and is no weaker than the backend's inline SeqCst `atomic_rmw`
inc, so a value incremented on both paths sees one consistent discipline. Its
env-gated seam validation runs as a *precheck*, per
[`diagnostic-modes.md`](diagnostic-modes.md) §7.5.

`Borrowed::to_owned` is the single typed mint and delegates here; `io.rs` and
`trace.rs` retain direct raw calls (§9).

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

## 5. The `Sexp` family

`consume_sexp` is: nullary guard, decrement, fence, one exhaustive walk,
deallocate. There is no pre-decrement field snapshot, because the premise that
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
Either `Annotated` half may itself be a bare nullary `Sexp` tag.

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

- *`Sexp` item:* nullary guard, decrement, fence and the one tag decode. A
  `Shallow` field (`SexpStr`, `SexpSym`) is discharged in place through
  `rc::consume_shallow`, which cannot reach another `Sexp`. An `SList` field
  becomes an `SList` item and a `Sexp` field (both `Annotated` halves) becomes
  a `Sexp` item. Then the node is freed.
- *`SList` item:* nullary guard, decrement, fence. The head becomes a `Sexp`
  item and the tail an `SList` item, and the cell is freed.
- *A non-last decrement ends the item.* Its fields are not read.
- *The unknown tag* keeps §4's handling: no fields, gated report, the node
  freed.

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
- a bare nullary child (an `SNil` tail, a nullary `Annotated` half) is
  discharged as the no-op it is, never queued.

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

**As built.** The build follows this section. The decrement-and-fence step
is one private helper both item kinds share. A test-only, thread-local record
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

The ABI-10 `Pure` node carries a witness word at field 1 describing what field 0
owes: `Scalar` (`0`) — a scalar or value-flattened payload owing nothing — or
`Owned(glue)`, the canonical `drop<T>` address for the payload's concrete type,
the same glue every other release site calls. No IO-specific releaser symbol is
minted. `1` is reserved and emitted by nothing. It decodes to a *named*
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
  payload through the blessed inc entry point (§3) and hands *that* reference to
  the consumer; the node keeps its own. For `Scalar` it hands the word on with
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
or an `AlwaysHeap`/`Mixed` ADT. All five emitted glue shapes share one skeleton:
an optional nullary-tag skip, one atomic decrement at `HeapHeader::RC_OFFSET`,
and *every* structural act — element decs, capture decs, field decs, the IO
teardown tail, `dealloc` — strictly inside the `old_rc == 1` branch. `rc_inc`'s
threshold skip has the same polarity as the glue's, and the glue emits its skip
exactly for the `Mixed` types whose payload can be a bare tag. So one `rc_inc`
adds one reference at `+8` and one `drop<T>` removes one, for every payload
category that can carry a witness. This is not a new balance premise: it is the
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
| One `rc_inc` inverts one `drop<T>` | *Asserted, with a named falsifier*: a `GlueShape` whose emitted body discharges owned substructure or deallocates outside its `old_rc == 1` branch. That observation belongs to the backend's own glue evidence; this crate depends on the property no more than every inline release site already does |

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

Module-tier evidence and its detection limits:

- the handle drop-bomb triplet in `handle/tests.rs` — a deliberate leak fires
  with the located prefix, the same fixture consumed through `consume_shallow`
  is silent and balanced, and an unrelated unwind stays survivable;
- the trusted-base allow-list guard (§2), armed by a same-count move of an
  approved adoption into an unauthorized helper;
- the tag-or-block predicate (§2.1), in `handle/tests.rs`
  (`a_word_is_a_tag_exactly_when_unsigned_below_the_threshold`): zero and a
  word one below the threshold are tags; the threshold itself, `-1` and
  `i64::MIN` are blocks; and `Owned::is_nullary_tag` gives the predicate's
  verdict on the negative word. *Detection proof, reported by `dev` (S128
  Wave 3):* the predicate planted in its signed form classes the negative word
  a tag and fails the cell;
- the `Sexp` decode-coverage, declared-field, `Annotated`, nullary-half,
  scalar-tag and unknown-tag rows in `drop/tests.rs`, with the balance walk in
  `drop/rc_balance.rs`;
- the §5.1 depth rows in `drop/tests.rs` (S127, uncommitted). Each builds its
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
  glue over a bare nullary tag touches no count. The first two were observed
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

- **The IO walk at depth.** `consume_io_tree` recurses for each `Bind` inner
  tree, `Par` branch and `Launch` sub-tree, and the trace module's
  `consume_slist_of_trace` for each trace level. Nothing bounds their depth
  today. Trigger: a released IO tree or trace deep enough to exhaust a
  worker's stack, which the row SD-1 report would show. The §5.1 walk is the
  shape to reuse.

- **Deriving the hand-written extern shims.** The crate's extern shims carry
  their ownership facts as rustdoc rather than deriving them; the natural
  derivation home is `intrinsics_table()`
  ([`intrinsics-table.md`](intrinsics-table.md)). Trigger: a second hand-mirror
  defect between a shim and its declared facts.
- **Narrowing `rc_inc` to `pub(crate)`.** Possible once `io.rs` and `trace.rs`
  stop calling it raw; it is a published item, so it moves through `arch` and the
  baseline gate.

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
