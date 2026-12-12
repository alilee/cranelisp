# The trace runtime — the form bracket, the recording thread and the root

**Owner:** `design`, narrow-deployed to the primitives + intrinsics surface.
**Subordinate to:** [tracing](../arch/tracing.md) §3.3–§3.6 (the emitted
sequence and the root's result), §4 (the runtime family, its stack and the
trace role), §6 (nested trace) and §7 (strict evaluation within the trace
extent).

**Status:** the S126 design for rows
[B18](../arch/interfaces.md#the-typed-intrinsics-batch-row-b18) (the trace
family),
[TR-1](../arch/interfaces.md#display-markers-in-a-trace-row-tr-1) and
[TR-2](../arch/interfaces.md#the-forms-start-row-tr-2) and
[TR-3](../arch/interfaces.md#the-swap-owns-the-sites-buffers-row-tr-3), and for
ACT-1110 (resolved in S126; Git history is the record).
Rows B18 (the trace family), TR-1, TR-2 and TR-3 are in the uncommitted tree
(read 2026-12-01): the bracket, the wrapper and collect entries, the markers,
§2, and the six-parameter swap of §7.3 that fills `originals` for a recording
form only, with the backend's emitted sequence passing it the site's buffers.
§5 lists the rows. §9 is the S129 design for rows SR-5 and SR-6, not in
source.

**Authority:** spec §4.12.2, §4.12.3, §4.12.5 and §4.12.6, and §12.9.1 for the
markers; tracing §6 and §7 rules 1–4;
[BC §4b](../arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)
invariants 6 and 12 and the named-intrinsic convention rows. The backend's half
is [trace codegen](../backend/trace-codegen.md) and
[lenient evaluation](../backend/lenient-eval.md) §2.3.

## Overview

A trace form is one bracket: `begin`, a swap per covered table, the body, the
restores, one `collect`. `begin` decides once whether the form records, and
returns a `TraceForm` that the form's swaps and collect read. Nothing in the
runtime works out which form a call belongs to from thread state. A thread
records exactly when it holds the trace role, which only a recording form's
`begin` takes and only its `collect` releases. A recording form's swap is the
one writer of the site's `originals` buffer, the words its wrappers call
through; an unrecorded form writes nothing. Wrappers hand each value to the
runtime once; the runtime formats it only on the recording thread.

| § | Topic |
|---|---|
| 1 | The one recording predicate |
| 2 | Rule 1: spark admission declines on the recording thread |
| 3 | Rule 2: values are formatted only on the recording thread |
| 4 | What stays concurrent during a trace |
| 5 | Evidence |
| 6 | Public surface and documented contracts |
| 7 | The form bracket, the stack and the root |
| 8 | Display markers |

---

## 1. One recording predicate

- **A thread records exactly when it holds the trace role**, that is, when
  `TRACE_THREAD_ID` holds the calling thread's id (tracing §4.2).
- **One crate-private predicate answers it** (`trace::this_thread_records`).
  Its readers are `cranelisp_trace_enter`, the `cranelisp_trace_param_*` and
  `cranelisp_trace_exit_*` entries (§3) and spark admission (§2). Spark
  admission makes `ivar` depend on `trace` inside the crate.
- **Two writers.** `cranelisp_trace_begin` takes the role with a
  compare-and-swap from 0 when it starts a recording form, and that form's
  collect clears it (§7). No other code writes the role word, and the collect
  entry decides what to do from its form, not from the predicate.
- **A relaxed load is sufficient.** A thread compares the role word with its
  own id. Only that thread writes its id there or clears it, and a thread
  always observes its own writes. A stale view of another thread's change
  reads 0 or a foreign id, and both mean "not recording".

## 2. Rule 1 — spark admission declines on the recording thread

- **The decision.** `cranelisp_spark_budget_try_reserve` consults the predicate
  before the depth and budget checks. On the recording thread it declines
  without reserving. The create-gate then takes its direct arm, the site's
  sequential lowering, which allocates nothing. Under row B18 the entry's
  result is a truth value; the caller's obligation for a decline is unchanged.
- **Per thread, not "while any trace is active".** The extent is the
  evaluation reached from the body. No spark is admitted on the recording
  thread, so the extent never leaves it. Evaluation on other threads is outside
  the extent and keeps its parallelism, including the body of a form that
  another thread enters and that does not record (tracing §7 rule 4).
- **The extent starts at `begin`.** The role is taken there, before the first
  swap, so no spark from the form's own sequence is admitted.
- **Complete because it is the only admission point** (asserted, with a named
  falsifier). An IVar is created and sparked only in the lenient arm of a
  granted reservation, which the backend reaches only through
  `emit_create_gate`. A waiting force does not run other pool work: the
  `ivar_force` wait loop spins, yields and sleeps, and never helps the pool, so
  no unrelated spark body runs on the recording thread. *Falsifier:* an IVar
  creation or pool spawn reachable from evaluation without a granted
  reservation, or a wait path that executes pool tasks.
- **The decline is counted separately.** With spark statistics on, a trace
  decline increments `trace_declines`, the final field of the `[SPARK_STATS]`
  line, and not `serial_continues`, so evidence can tell a trace decline from a
  budget or depth decline. The line carries counts only.

## 3. Rule 2 — values are formatted only on the recording thread

A wrapper calls `cranelisp_trace_enter` with the frame's name, then one
`cranelisp_trace_param_*` per argument, then the original, then one
`cranelisp_trace_exit_*` with the result (row B18). Each takes the value, and a
descriptor where the representation needs one; none returns anything to the
wrapper.

- **The decision.** Each entry reads the predicate first. Off the recording
  thread it returns at once: it pushes nothing, formats nothing and allocates
  nothing. On it, enter pushes a frame (§7.1), a param entry renders the value
  and appends the String to the top frame's parameters, and an exit entry
  renders the result, pops the frame, builds its `TraceCall` and appends it to
  the parent's children.
- **Rule 2 holds by construction.** A wrapper never holds a String, so a
  wrapper reached on any thread cannot allocate before there is a consumer.
  The formatting entry, its 0 result and the wrapper's parameter array are
  gone with it.
- **One formatter per representation.** The `_int`, `_float` and `_bool`
  entries render through the same per-kind formatters that the descriptor walk
  uses for an `Int`, `Float` or `Bool` descriptor, so a scalar renders the same
  whether it is a root, an argument or a field. `_described` renders through
  the walk (`trace_format::format_with_descriptor`), which reads only the baked
  descriptor and the borrowed heap value: no symbol table and no role state
  (BC §4b invariant 12). The collect entries (§7.3) are the walk's other
  caller.
- **A described value is borrowed.** The param and exit entries read the value
  through the `Borrowed` they are given and take no reference; the wrapper
  keeps its own ownership story for arguments and the result.
- **Consistency within one wrapper call** (asserted, with a named falsifier).
  Enter, every param call and the exit of one wrapper call read the predicate
  separately, and the reads agree. The role changes on a thread only inside a
  form that the same thread opens and closes (§7), so a form run inside the
  original call has released any role it took before the original returns,
  and a form entered on a thread that already records does not record.
  *Falsifier:* a recorded frame with a missing parameter or an empty result,
  or a frame left on the stack after its form's collect.

**Rejected.**

- *A query entry and an emitted branch on recording state.* It adds an export
  and makes the backend a second reader of a fact this crate owns.
- *Gating on "a trace is active anywhere".* A thread that loaded a wrapper
  pointer before the restore can run the wrapper after the collect, and would
  then format with no consumer.

## 4. What stays concurrent during a trace

- **Callers outside the extent may run installed wrappers.** Examples: the
  sibling of a sparked binding whose initializer contains the trace form, a
  spark started before the trace began, or the body of a form another thread
  entered, which does not record. Their calls are unrecorded and allocate
  nothing (§3). That is correct, because they are outside the extent.
- **Residual — a force of an IVar created outside the extent** (asserted; the
  falsifier is in [trace codegen](../backend/trace-codegen.md)). If the
  recording thread claims the cell, the thunk runs there and is recorded. If a
  worker claimed it first, those calls are unrecorded. The tree then depends on
  scheduling, against tracing §7 rule 3. Nothing leaks in either case.

## 5. Evidence

The module rows `dev` writes with the change, in
`crates/cranelisp-intrinsics/src/trace/tests.rs` and
`crates/cranelisp-intrinsics/src/trace_format/tests.rs`, all in the uncommitted
tree. Of row TR-3's three swap rows, the fill and empty-slot rows were written
first and seen to fail against the five-parameter swap. The write-nothing row
cannot fail against that swap, which had no `originals` to write; its proof is
the planted mutation below (filling `originals` for an unrecorded form).
`qa` allocates the
end-to-end cells, and adds none for row TR-3
([S126 evidence delta](../../tests/plan/s126-evidence-delta.md) §12.4).

| Seam | Positive | Negative and control |
|---|---|---|
| Spark admission (in source) | On the recording thread it declines, the in-flight count is unchanged, and `trace_declines` advances under stats | The same call on a thread that does not record, with budget available, reserves |
| `begin`, free role | Returns a recording form; the predicate holds; the stack holds one `::trace::` root | — |
| `begin`, role held elsewhere | Returns an unrecorded form; the foreign owner keeps the role; the stack depth is unchanged | — |
| `begin` on the recording thread | A second `begin` returns an unrecorded form; the role and the stack are unchanged | Its collect returns `::untraced::`; the outer form's collect then returns `::trace::` with the frames recorded between |
| S124-Q18 | Inside an open unrecorded form on this thread, `begin` returns an unrecorded form even after the foreign owner has released the role | With no unrecorded form open, the same `begin` returns a recording form |
| Swap and restore | A recording form's swap installs the wrappers and its restore puts the table back | An unrecorded form's swap leaves the table byte-for-byte unchanged and its restore does nothing |
| Recording swap fills `originals` (TR-3) | Over a GOT the test owns, with `originals` pre-filled with a sentinel, each `originals[i]` equals the table's entry at `slots[i]` before the swap, which is the saved table's entry | The `wrappers` buffer is byte-for-byte unchanged |
| Unrecorded swap writes nothing (TR-3) | — | `originals` keeps its sentinel and `wrappers` is unchanged, as well as the table |
| Empty slot (TR-3) | Among `slots`, one whose table entry is empty: after the swap that entry is still empty, and every non-empty slot holds its wrapper | Its `originals` word is the empty entry, not the sentinel; restore leaves the table equal to the saved one |
| Unrecorded collect | `::untraced::`, no parameters, no children, the body's value rendered, elapsed time from `begin` | The role, the stack and a planted foreign frame are unchanged |
| Recorded collect | `::trace::` with its children and the value rendered; afterwards the predicate is false and the stack is empty | A heap value's count is unchanged by the call; after the node is consumed, allocations balance |
| Enter, param and exit off the recording thread | — | No frame pushed and the allocation count unchanged |
| Markers | An `Io` descriptor renders `#io`; a `Fn` descriptor renders `#closure` | An ADT descriptor still renders its constructor |

- Recorded rows take the role through the public `begin` path on a GOT the
  test owns, as `RecordingRole` does today; foreign-owner rows install the
  owner on a second thread.
- **Detection proofs.** Dropping the unrecorded-depth check flips the
  S124-Q18 row; deciding the kind from the predicate in collect flips the
  second-`begin` row's control; letting an unrecorded swap install flips the
  swap row; dropping the render flips both collect rows. For row TR-3: filling
  `originals` from the installed copy instead of the saved table flips the
  fill row (each word is then the wrapper); filling it for an unrecorded form
  flips the write-nothing row; installing at every slot flips the empty-slot
  row.
- **Not a module row.** That a site's wrapper never reaches itself on
  re-entry is an emitted-sequence property, held by `qa`'s condition 23
  (evidence delta §11.3) and the backend's re-entry row.
- **ACT-1110 closed on these rows**: its completion evidence is the
  unrecorded-collect row.

## 6. Public surface and documented contracts

- **Signatures and catalog rows** are `arch`'s: rows B18, TR-1, TR-2 and TR-3
  state them. Their rustdoc states the contracts this document realises.
- **Contracts the rustdoc carries:**
  - `cranelisp_trace_begin` is called once per form, before any swap. The
    returned `TraceForm` is passed to every swap of the form and to exactly
    one collect, on the same thread, and is invalid after it.
  - A swap for an unrecorded form reads and writes nothing, neither the table
    nor either buffer; its `SavedGot` is still passed to restore.
  - A recording form's swap writes `originals[i]` from the table it saves for
    every `i`, before it installs, and installs `wrappers[i]` only at a slot
    whose saved entry is not empty. `wrappers` and `slots` are read-only
    program-lifetime arrays; `originals` is the site's, `n_slots` long.
  - A collect closes the form it is given and returns a fresh `TraceCall`
    owned by the caller. The value is borrowed. A recording form's collect
    ends the role.
  - Enter, param and exit do nothing off the recording thread.
  - `cranelisp_spark_budget_try_reserve` declines, reserving nothing, on the
    recording thread; `[SPARK_STATS]` ends with `trace_declines`.

## 7. The form bracket, the stack and the root

### 7.1 Who touches the trace stack

- **Only the role holder pushes or pops `TRACE_STACK`.** A recording `begin`
  pushes the root while it holds the role, enter and exit push and pop call
  frames on the recording thread, and the recording collect pops the root
  before it releases the role. The stack therefore holds exactly the recording
  form's frames, and its bottom frame is that form's root. This is what makes
  tracing §4.2's "the single stack stays coherent" true.
- **Calls inside an unrecorded form on the recording thread** go through the
  recording form's wrappers and push their frames above whatever frame is open,
  so they appear in the recording form's tree (spec §4.12.5). The unrecorded
  form itself pushes nothing.
- **A frame owns what it holds.** A frame's parameters, its result and its
  children are owned references in the handle vocabulary
  ([ownership and disposal](ownership-and-disposal.md#2-the-typed-handle-vocabulary)),
  and every frame is consumed into exactly one `TraceCall`.

### 7.2 `begin` decides once

`cranelisp_trace_begin` is the form's first call and its only decision.

1. If the calling thread has an unrecorded form open, the form is unrecorded
   (S124-Q18).
2. Otherwise it tries to take the role, 0 to this thread's id. On success the
   form records: the root frame is pushed under the role.
3. Otherwise the role is held, by another thread or by this one, and the form
   is unrecorded.

An unrecorded form increments the thread's **open unrecorded depth**; its
collect decrements it. The depth is the one per-thread fact the bracket keeps,
and only `begin` reads it. Unrecorded forms on one thread close in reverse
order of opening, because a form's body is evaluated on the thread that
entered it and runs to completion before the collect.

**What a `TraceForm` holds.** The form's kind and its start time, in a record
`begin` allocates and the collect frees. The word is a pointer to that record.

- The record is the form's whole state, so a swap or a collect reads the kind
  from the value it is given (row TR-2, *strongly typed*).
- The kind is a two-variant sum, recording or unrecorded, with no third state
  for "not yet decided" or "swapped nothing".
- The record is an ordinary Rust allocation, outside the counted heap and the
  allocation-parity ledger, like the saved GOT buffers.
- **Rejected: a tag word with the start time kept per thread.** It avoids the
  allocation, but the unrecorded start would be read from thread state in
  opening order, which is the inference row TR-2 removes.

### 7.3 Swap, restore and collect

| | Recording form | Unrecorded form |
|---|---|---|
| Swap | Saves the table, fills `originals` from it, installs the wrapper copy over it in one copy, returns the saved table | Reads and writes nothing; returns a `SavedGot` that holds no table |
| Restore | Copies the saved table back and frees it | Does nothing |
| Collect | Stamps the elapsed time, pops the root, releases the role; then renders | Decrements the open unrecorded depth; then renders |
| Root | `::trace::`, no parameters, the recorded children | `::untraced::`, no parameters, no children |
| Result | The body's value rendered (§3) | The same |
| Elapsed | From `begin` | From `begin` |

- **Elapsed is stamped before rendering,** so a root's `nanos` measures the
  form's swaps, body and restores, not the display of its value.
- **Popped before release,** so no other thread can take the role and push
  while this form's root is still on the stack.
- **Rendered after release.** The walk touches no shared or role state.
- **One build.** Both kinds supply a root frame, popped or made fresh, and the
  one node builder marshals it. The rendered value is the frame's result
  String.
**The recording swap, in order (row TR-3).**

1. Save the whole table into a fresh allocation.
2. For every `i`, write the saved entry at `slots[i]` to `originals[i]`,
   including an empty entry.
3. Build the installed copy from the saved table, putting `wrappers[i]` at
   `slots[i]` only where the saved entry is not empty
   ([tracing §5](../arch/tracing.md#5-discovery--swap-every-symbol-table)).
4. Issue a release fence, then copy the installed copy over the table in one
   copy.
5. Return the saved table.

- **Why the saved table holds no wrapper.** Only the role holder installs,
  the role is held from `begin` to collect, and every restore precedes the
  collect. A recording form's swap therefore saves a table its own and every
  earlier form have restored, and `originals` receives the slots' bodies. A
  re-entered site, or a form at the same site on another thread, is
  unrecorded and writes nothing, so it cannot store a wrapper as an original.
  *Grade:* the single writer is structural, since emitted code holds no
  store; the wrapper-free saved table rests on the backend emitting every
  restore before the collect.
- **Refilled on every recording.** A same-type REPL redefinition reaches the
  next recording because step 2 reads the live table each time.
- **The empty-slot rule lives here, not in emitted code.** The swap reads the
  saved entry it already holds; emitted code reads no slot.
- **Originals before install.** Steps 2 and 4 make every `originals` word
  written before any wrapper is reachable through the table, on this thread;
  §7.6 states the cross-thread reading.
- **The swap's tables go through the allocation-error path.** The saved and
  installed tables are ordinary Rust allocations, so a failed allocation ends
  with Rust's one-line report (row SD-1's allocation reading). `originals`
  and `wrappers` are the site's static data and are never allocated here.

### 7.4 What the bracket removes

The boundary flag, the swapped-base set, the skip mark and the arbitration
that read them; the nested-trace panic; the collect entry's unswapped state
with its elapsed time of 0; the `::skipped::` root with its empty result; and
`cranelisp_trace_format`. A form that swaps no slot still has a start and a
root, so it needs no special case.

### 7.5 Residual (asserted, with a named falsifier)

**A form is collected once, on the thread that began it.** The runtime cannot
check this without thread state, and the emitted sequence guarantees it: the
backend emits one collect last in every form, and a pure body runs to
completion on its thread. *Falsifier:* a body that suspends across threads, for
example a future change that forces IO inside a pure expression on a worker;
it would show as a role released by a thread that does not hold it.

### 7.6 Residual: a wrapper on another thread (asserted, with a named falsifier)

**A wrapper reached on another thread reads its original after it was
written.** A thread outside the extent may load an installed wrapper from the
table and call it (§4); the wrapper loads its `originals` word with a plain
load. Step 4's release fence orders the writes on the swapping thread, but the
reading thread takes no acquire, so on a weakly ordered target only the
indirect call separates its two loads. The window is the first recording at a
site, when the word is still empty; a later recording rewrites the same body
unless the slot was redefined. *Falsifier:* a call through an empty
`originals` word, or a superseded body, on a thread outside the extent while a
recording form's swap runs. The reading side is the backend's emitted wrapper.

## 8. Display markers (row TR-1)

- **`DescriptorKind::Io`** renders `#io` with no children and no payload read.
  The backend bakes it for any `IO` type, so the walk never treats an IO node
  as an ADT.
- **`DescriptorKind::Fn`** renders `#closure`.
- Row TR-1 did not change the descriptor layout; row SR-5 does (§9). The kind
  is listed at `trace::` and `trace_format::`, the two paths the enum already
  has.
- The REPL's display shares the format, not the code (tracing §3.4).

## 9. The case in the descriptor and the trace's lists (rows SR-5, SR-6)

The trace runtime reads and builds sum-type words only as their type's case
says ([ownership and disposal §2.1](ownership-and-disposal.md#21-the-tag-or-block-test)).

**The descriptor carries the case.** An ADT descriptor's constructor table
gains one `i32` after `single_match`: the type's `SumRepr::code()`, written by
the backend from `sum_repr` (row SR-4). The table becomes
`[n_ctors | single_match | case | CtorEntry[n_ctors]]`, and the entries move
one word on. The layout is stated on `DisplayDescriptor`'s rustdoc, the
cross-crate ABI the backend writes against; the backend's
`CACHE_SCHEMA_VERSION` step covers cached descriptors.

**The ADT arm decides from it.**

- The walk decodes the case with `SumRepr::from_code`. A code it does not
  know renders `<unknown-repr:N>` and reads no heap word: without the case the
  word's meaning is undecided, so the walk refuses, as it renders
  `<unknown-tag:N>` for a tag the table lacks.
- Otherwise it asks `Borrowed::classify`. A tag is the constructor's tag. A
  block's tag is read at `HeapAdt::TAG_OFFSET`.
- A constructor with no fields renders its name and reads no field, whether
  it was a tag or a block. A field-less constructor of a `Blocks` type is a
  block with no fields, and the trace cell at 1,024
  (`tests/generic_ctor_tag_threshold.rs::fieldless_generic_constructor_at_1024_trace_result`)
  is a `Tags` type, whose every value is a tag with no bound.

**The `String` and `Vec` arms test nothing.** The descriptor's kind says the
value is a block, so the `<invalid-string:N>` and empty-`Vec` renderings of a
small word are removed with the test.

**The trace's lists ask `SLIST_REPR`.** A `TraceCall`'s `params` and
`children` are `SList`s:

- the list builder produces `SNil` as the word when
  `SLIST_REPR.fieldless_is_tag()`, and otherwise as a block with no fields;
- the two list releases and `take_field` on those two fields classify through
  `SLIST_REPR`; a tag ends the list. A block is released and, on its last
  reference, its stored tag decides: `SCons` releases its head and continues
  with its tail, `SNil` held as a block has no fields and ends the list, and
  an unknown tag frees the cell with the gated report of
  [ownership and disposal §4](ownership-and-disposal.md#4-the-structural-discharge-mechanism).
  This is the walk's `SList` rule (§5.1 there). The `name` and `result`
  fields are `String`s and mint with `to_owned`;
- a `TraceCall` has one constructor with fields, so `consume_trace_call` tests
  no word.

**Evidence.** Module rows with the change, in `trace_format/tests.rs`: one
ADT descriptor under each case code, including a `Blocks` type's field-less
constructor built as a block, which renders its name; an unknown code, which
renders the refusal and reads nothing (a descriptor over a word that is not a
valid base shows the read); and the existing nullary-enum row. Traffic on
these sites in a probe and the learning sequence is
[ownership and disposal §2.1.4](ownership-and-disposal.md#214-measurement-no-small-word-reaches-a-removed-test).
