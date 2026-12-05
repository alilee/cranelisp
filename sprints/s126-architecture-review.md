# Sprint 126 architecture review (Phases 2 and 3)

Working packet for the Phase 2 → Phase 3 checkpoint. Standing documents cite
the batch rows by label (RP-1, PN-1, SD-1, PR-1, TR-1, B18) in
`design/arch/interfaces.md` §Approved changes not yet in source; they do not
link here. `arch`, 2026-11-28, at `main` HEAD `cfb2eae1` with no source change
since the S125 close. Retired at the S126 close, when its rows are reported.

No test was run for this review. Every reading of source below was made by
opening the file named. §1 to §9 are the Phase 2 review as the user saw it on
2026-11-28, with the rulings since marked in place. §10 is the Phase 3 work.

## Verdict

Signed off for Phase 3, with one architecture decision for the user (§3), six
normative choices the design depends on (§4), and the scope adjustments in §6.

- **Four batches are decided.** RP-1 (primitive schemes) is approved in
  shape. PN-1 (the panic entry removed) is approved and built last. PR-1
  (per-force poll-leaf state) is approved. SD-1 (the exhaustion diagnostic)
  has its owner and constraints; one item returns in Phase 3.
- **Two earlier rows are scheduled:** TR-1 and the ADT layout edge (ACT-1114).
- **Row B18 (ACT-1111) is still the user's.** `arch` now recommends approving
  it.
- **Row TG-1 is closed** by S125-Q12 item 6.
- **Nothing else in the focus band changes a crate's public API** (§2.6).
- **One bounded-contexts statement changes, reported here and not escalated.**
  BC §4b invariant 13 becomes "a fault ends the process". It carries out
  ruling item 3 and adds nothing to it.
- **The largest risk is not an interface.** A `vec-set` that returns its
  vector inside a failure type must keep a uniquely held vector's update loop
  linear, and that has to be measured in Phase 3, before the shape is built
  (§5.1).

## 1. Where the ruling lands

The ruling (spec appendix D, S125-Q12): every primitive reports failure
through its type; runtime panics are removed as a category; stack exhaustion
and allocation failure get a one-line diagnostic where the platform permits;
a defect may end the process on its signal.

Every site that raises a language panic today:

| Raiser | Site | After the ruling |
|---|---|---|
| Zero divisor, emitted inline | the backend's inline checked division in `crates/cranelisp-backend/src/primitives_inline.rs` (removed) | Gone with RP-1 |
| Zero divisor, extern body | the raising division body in `crates/cranelisp-primitives/src/ring0.rs` (removed) | Gone with RP-1 |
| Index out of bounds, `vec-get` and `vec-set` | `crates/cranelisp-backend/src/compiler/vec_codegen.rs` | Gone with RP-1 |
| Match safety net | `crates/cranelisp-backend/src/compiler/match_codegen.rs` | `spec`'s choice (§4, N5) |
| Empty `select` | `crates/cranelisp-intrinsics/src/io.rs` | `spec`'s choice (§4, N3) |
| Nested trace | `crates/cranelisp-intrinsics/src/trace.rs` | `spec`'s choice (§4, N4) |
| Unknown tag in `quote-sexp` | `crates/cranelisp-primitives/src/marshal.rs` | A defect, not a language failure; ends as one |
| A test platform's deliberate fault | `platforms/poll-pool/src/lib.rs`, by link name | Drops the import (§6.4) |

What stays: the one terminator, `crates/cranelisp-intrinsics/src/panic.rs::terminate`,
with its other fault kinds (platform dispatch fault, runtime defect, expired
backstop, configuration fault). Ruling item 5 keeps the dispatch-fault report
as implementation behaviour, so the terminator and the platform trap guard
are not removed.

## 2. Batches

The exact delta, consumers, schema effect, expected baseline and the three
questions for each row are in `design/arch/interfaces.md`. In summary:

### 2.1 RP-1 — primitive schemes — approved in shape

- `primitives/div-i64`, `primitives/vec-get` and `primitives/vec-set` change
  scheme. No Rust item changes; every baseline is +0. It is a gate change
  because the meaning of `PRIMITIVES_TABLE`'s rows changes.
- The result types and names are `spec`'s (§4, N1 and N2).
- `arch` attaches three conditions:
  1. **One realisation of division.** The extern body stays; the backend's
     inline copy goes
     ([Principle 07](../design/arch/principles/07-single-source-of-truth.md)).
     The local memory of `cranelisp-primitives` records that the two "must
     agree" today.
  2. **The backend reads the failure type's constructors by key**, from its
     codegen tables, for the inline `Vec` forms
     ([Principle 24](../design/arch/principles/24-resolve-once.md)).
  3. **One spelling per operation.** `checked-quot` already has the type a
     robust `div-i64` would take.

### 2.2 PN-1 — the panic entry removed — approved, built last

- Intrinsics loses `panic::runtime_panic` (export `runtime/panic`), its
  catalog row, `panic::PANIC_REPORT_PREFIX` and `panic::PANIC_EXIT_STATUS`.
  Intrinsics baseline −3; every other baseline +0. `CACHE_SCHEMA_VERSION` +1.
- The backend's raise module (`raise.rs`, now removed) is deleted. The
  binary's test runner, `src/session_v4/test_runner/child.rs`, stops
  classifying a panic line.
- It cannot land until N3, N4 and N5 are settled and built. If one of them
  keeps a report that emitted code raises, the row returns to `arch`.

### 2.3 SD-1 — the exhaustion diagnostic — owner and constraints decided

- **Owner: intrinsics, in the trap handler it already owns.** No second
  writer of the trap dispositions
  ([BC §4b invariant 14](../design/arch/bounded-contexts.md#4b-intrinsics-cratescranelisp-intrinsics)).
- **No emitted stack check.** The ruling allows no cost on the path that does
  not fail.
- **Installed before the first language frame, in every process.** Today the
  handler is installed at the first platform force, and a linked executable
  has no Rust runtime start, which is why it dies silent on `SIGSEGV`
  (evidence delta §29.2).
- **Delta.** Linked: +0, riding the startup stub's existing first call.
  Compiler process: at most one Rust-path function, with the binary as its
  consumer. `design`(intrinsics) proposes it with `design`(int) and it
  returns to `arch` in Phase 3.
- **Allocation failure needs no mechanism, by reading.** The allocation
  funnels (`crates/cranelisp-intrinsics/src/alloc.rs`,
  `crates/cranelisp-intrinsics/src/vec_runtime.rs`) end in Rust's
  allocation-error path, which writes one line and aborts. `qa` measures it;
  the falsifier is in the row.

### 2.4 PR-1 — per-force poll-leaf state — approved

- **The seam `qa` asked for (evidence delta §28.2).** A force starts from the
  leaf's constructed state and writes only its own. The node's state closure
  is not written after construction.
- `PollFn`, the state layout and `ABI_VERSION` do not change. No platform
  author changes a leaf. Every baseline +0.
- This restores safety-register row R20, which the defect violates; it is not
  a new rule for platform authors, so it is not escalated.

### 2.5 Scheduled earlier rows

- **TR-1** (`#io` and `#closure` in a trace): approved 2026-11-26, deferred
  until this focus. Intrinsics +2; `CACHE_SCHEMA_VERSION` +1.
- **ADT layout edge** (ACT-1114): `crates/cranelisp-primitives/src/marshal.rs`
  reads `cranelisp_intrinsics::alloc::HeapAdt`. The same edge covers
  `crates/cranelisp-primitives/src/int.rs::option_int`, which RP-1 makes the
  shared builder of more `Option` results. +0.

### 2.6 In scope with no inter-crate change

Each returns to `arch` if its design finds otherwise.

| Item | Reading | Returns to `arch` if |
|---|---|---|
| ACT-1110 | Internal to `crates/cranelisp-intrinsics/src/trace.rs`; the collect entry already receives the value and descriptor | — |
| ACT-1113 | Trampoline transitions and strand recording are crate-private; `strand` has no reader outside the crate | a recording seam is published for tests |
| Defect 0977 | The lifetime of strands launched inside a `race` or `select` branch is the reactor's | cancellation must reach platform code through `HostCtx` |
| 1087, 1090, ACT-1093 | Binary-internal, as read in S125 | — |
| ACT-1116 items 2 and 3 | Comment and rustdoc repairs. For item 2 the current authority is [tracing](../design/arch/tracing.md) and BC §4b invariant 12 | — |
| T-1036 | Listed here in Phase 2 as comment repairs; corrected in Wave 5 (2026-12-02): the cache carries no written origin, so the fix crosses the types crate as row WO-1 | — |
| Match safety net | Backend-internal once N5 is settled | — |

## 3. Decision for the user: row B18 (ACT-1111) — decided 2026-11-29, widened (§10.1)

**Problem.** On 2026-11-22 you directed that the trace value entries be
typed, one entry per representation, and carried the work. Row B18 holds the
exact delta: `cranelisp_collect_trace(i64, i64)` and
`cranelisp_trace_format(i64, i64)` each become `_int`, `_float`, `_bool` and
`_described` entries. Neither the shape nor its bounded-contexts sentence is
approved. The sentence today says emitted-call signatures remain raw words;
B18 lets an entry state a word's meaning with the crate's handle and pointer
types, with no change to the emitted ABI.

**Resolution `arch` recommends: approve the row as drafted, both halves, and
build it in S126.** In S125 `arch` recommended carrying it. Three things have
changed. Intrinsics is the focus module, whose backlog is drained. TR-1 and
ACT-1110 open both entries this sprint. PN-1 already rewrites the catalog and
bumps the cache schema. Parts 2 to 4 of ACT-1111 (the rest of the trace
family, a catalog that states register classes, the remaining entries with
ACT-0959) stay carried.

**Tradeoffs.** Approving adds twelve export lines, a backend selection from a
value's static type, and a window between the intrinsics and backend
change-sets in which no trace form builds. `_float` and `_bool` take a word
now and would be retyped if part 3 is ever built: two lines each. Carrying it
again leaves the line you did not confirm in the baseline, and reopens the
same two entries a third time later.

## 4. Normative choices the design depends on

`arch` decides none of these. Each is `spec`'s to frame and yours to rule.
The right-hand column is what the architecture does with each answer.

| | Choice | What depends on it |
|---|---|---|
| N1 | **Is silent wraparound a failure?** **Ruled, 2026-11-29: no.** `add-i64`, `sub-i64` and `mul-i64` wrap as defined behaviour and keep their types | RP-1 is three rows: `div-i64`, `vec-get`, `vec-set`. Nothing in the primitive set stops a library integer of arbitrary precision over `(Vec Int)` |
| N2 | **The robust forms' names and result types.** Same names with new types, or new names; `Option` or `Result`; what `vec-set` returns on failure; whether `div-i64` and `checked-quot` both survive | Same names make the change a flag day: compiler and every consumer in one cascade (§7). New names, or `checked-quot` as the surviving division, allow an additive order with no mass-red window. `vec-set`'s result decides §5.1 |
| N3 | **Empty `select`** | Whether intrinsics keeps a raising path. A typed result changes `select`'s scheme and its backend lowering; a `select` that never completes changes nothing in any interface |
| N4 | **A nested trace** | The same. The 2026-11-22 ruling already makes a form inside an unrecorded form return an unrecorded trace; the same answer here needs no entry |
| N5 | **Whether §6.5.3's safety net stands.** `qa` records that no accepted program reaches it | If the row goes, the backend emits nothing. If it stays as a defect trap, the backend emits a trap instruction and no call. Either lets PN-1 land |
| N6 | **A stdlib's `Num` for `Int`.** `stdlib/num/num.cl` defines `/` as `div-i64` with result type `self` | Not a compiler interface. It decides whether `/` keeps its type, and so how far the migration reaches into examples and the exemplar |

Also for `spec`: the diagnostic's wording and exit (T-STACK's five cells are
retargeted to it), and what §3.2.6 and REPL §16 say a failed test's ending
is once no panic outcome exists.

## 5. Technical sequencing risks

1. **`vec-set` inside a failure type must stay linear.** Principle 27 keeps
   two optimisations because they hold a uniquely held vector's update loop
   linear. If `vec-set` returns `(Option (Vec a))`, the vector reaches the
   next iteration through a `match` on a fresh node. Whether ownership
   inference still sees it as unique there is not known. If it does not,
   every update copies and the loop is quadratic. **`design`(backend), with
   `qa`, measures an update loop in Phase 3 before the shape is built**; root
   `AGENTS.md` §Assurance requires a falsifiable ruling to be measured inside
   the design window. A failing measurement returns to the user with N2.
2. **A primitive's type is written in three places.** The declaration row
   (`crates/cranelisp-primitives/src/declarations.rs`), typecheck's fixture
   seed (`crates/cranelisp-typecheck/src/builtins.rs`) and the backend's
   name-keyed lowering. A disagreement reads a heap pointer as an integer.
   Each primitive changes in one cascade across the three, and the cascade
   closes on its end-to-end cells, not on a clean build.
3. **The backend maps `/` to `div-i64` by spelling**
   (the operator spelling map in `crates/cranelisp-backend/src/compiler/literals.rs`, now removed),
   as a fallback for an operator used as a value. If that path is reachable
   after RP-1, a value typed `(Fn [a a] a)` is bound to a function that
   returns a failure type. `design`(backend) shows the path unreachable or
   removes the row; it returns to `arch` if typecheck must publish more.
4. **Every `vec-get` allocates.** S124 removed flattened one-word values, so
   `Some x` is a heap node. That is a constant factor, which Principle 27
   accepts in the dev tier. It is stated so the cost is not a surprise in the
   exemplar's timings.
5. **Altstacks in a linked executable.** The handler runs on an alternate
   stack, which Rust gives its threads only when its own runtime starts. The
   linked startup must provide one for the main thread and for each worker.
   A thread without one dies silent, as today.
6. **One handler, two kinds of exhaustion.** In the compiler process the same
   handler will report the compiler's own recursion overflow (defect 1067's
   class). The line must not say the user's program overflowed when the
   compiler did. `qa` attributes 1067 this sprint; the two meet in
   `design`(intrinsics).
7. **Cache schema.** RP-1, PN-1, TR-1 and B18 each change emitted code or
   imported symbols. Each change-set bumps `CACHE_SCHEMA_VERSION` once; two
   rows share a bump only if they land together.
8. **Shared runtime-pair designs.** `design/runtime/` takes one writer per
   file per sprint. RP-1 (primitives) and SD-1, PR-1, PN-1 (intrinsics) both
   touch it; Phase 4 names the writer.

## 6. Scope adjustments

1. **Rule N1 before Phase 3 design.** Ruled 2026-11-29: wraparound is
   defined behaviour.
2. **Typecheck joins for two things only:** its fixture seed, and whatever
   §5.1's measurement shows ownership inference needs. Its 68 carried tests
   stay excluded.
3. **The migration reaches further than the scope lists.** Besides stdlib,
   examples, the exemplar and `user/`: the REPL demos (three use `div-i64`
   or `vec-set`), the crate unit tiers of backend and typecheck, and about
   70 test files for `vec-get` alone. By tracked file: `vec-get` 69 test
   files, `vec-set` 46, `div-i64` 35; stdlib 6, 1 and 5.
4. **`platforms/poll-pool` joins**, under `test`: it imports `runtime/panic`
   by link name, and its comments describe a recovery slot that S123 removed.
5. **ACT-0963 is resolved in source.** It asks that the public
   `IntrinsicEntry::is_runtime` field be narrowed. No `is_runtime` exists in
   `crates/` or `src/`, and the intrinsics baseline lists four fields without
   it. `arch` deleted it on 2026-11-29 (§10.4).
6. **ACT-0959 is on the focus module and is not listed.** It asks `arch` to
   assess a redesign of the public allocation API. `arch` recommends an
   explicit exclusion: it is a redesign with its own user-approved delta, and
   nothing in S126 depends on it. Parts 2 to 4 of ACT-1111 are excluded with
   it. Superseded 2026-11-29: parts 1 to 3 and most of part 4 are in row B18;
   ACT-0959 stays carried, narrowed (§10.1).
7. **Row TG-1 leaves the record** at the next checkpoint report.

## 7. Build order

The order depends on N2.

**If the robust forms keep their names (flag day):**

1. `spec` rewrites the inventory; `qa` re-allocates; `test` rewrites the
   panic-source cells red against the new types.
2. PR-1, TR-1, ACT-1110, B18 if approved, and SD-1. None depends on RP-1.
   Each is intrinsics first, then backend.
3. RP-1 as one cascade per primitive: the declaration row and ownership
   facts, the backend lowering, typecheck's seed. Division first; it has no
   ownership question. `vec-get`, then `vec-set` after §5.1's measurement.
4. Consumers in the same cascade, since the old spelling stops typing:
   stdlib, tests, crate unit tiers, examples, exemplar, `user/`, demos. The
   suite is red between 3 and 4. That is the approved cross-crate migration
   of `sprints/METHOD.md` §2.3 and it closes only on the full run.
5. N3, N4 and N5 built; then PN-1.

**If they take new names (additive):** the new rows are added while the old
ones stand; consumers move; the old rows and PN-1 are removed last. No step
leaves the suite mass-red. `arch` prefers this order when the names allow it.

## 8. Arch documents owed with the work

Current-state documents change when source does, not now.

- `design/arch/bounded-contexts.md`. Primitives: the robust surface.
  Intrinsics: invariant 13 with its in-scope bullet, invariant 14 (install
  time), invariant 2 when ACT-1114 lands, and the conventions table if B18 is
  approved.
- `design/arch/safety-invariants.md`: R13 is retired or restated; R20 on
  PR-1.
- `design/arch/test-discovery.md`, `design/arch/effect-concurrency.md` and
  `design/arch/tracing.md`: their panic wording, after `spec`'s rewrite.
- `design/arch/platform-interface.md`: the per-force rule.

Recorded now: the four rows and their sections in
`design/arch/interfaces.md`, and R20's pointer to PR-1.

## 9. Handoffs

- **The user, at the checkpoint:** §3 (B18); N1, and N2 if it can be ruled
  with it; the two exclusions in §6.
- **`spec`, first in Phase 3:** the S125-Q12 inventory, framing N1 to N6 for
  the user under its normative edit gate.
- **`design`(intrinsics):** SD-1's install item, back to `arch`; PR-1's
  mechanism; ACT-1110, ACT-1113, 0977; TR-1 and B18 with `design`(backend).
- **`design`(primitives):** RP-1's rows and ownership facts; ACT-1114
  including `option_int`.
- **`design`(backend):** §5.1's measurement with `qa`; §5.3; the single
  division realisation; the keyed constructor read.
- **`qa`:** the opening run; attribution of 1018 and 1067; the allocation
  failure measurement; the evidence plan after `spec`.
- **`arch`, again in Phase 3:** SD-1's item; any design that needs a change
  outside the rows.

## 10. Phase 3 (2026-11-29)

The user's checkpoint decisions are in `sprints/archive/sprint-126.md` §Architecture
review. This section answers the five items of the Phase 3 dispatch.

### 10.1 The typed intrinsics batch — approved by the user, 2026-11-29

**Approved: "approve b18 as drafted" (user, 2026-11-29), bounded-contexts
changes included.** The user asked whether one entry with an enum parameter
would serve and kept separate entries. The approved bounded-contexts text is
held in the row and is applied to `design/arch/bounded-contexts.md` with the
source change, not before.

Row B18 in `design/arch/interfaces.md` holds the whole batch, with every
signature. `sprint`'s inventory was checked against source: each entry below
was read in its file. In summary:

| Part | Change |
|---|---|
| Catalog (part 3) | `IntrinsicEntry` states each parameter's and the result's register class (`AbiClass`: word, float, truth value) in place of a count and a flag |
| Trace family (parts 1, 2) | One entry per representation for a parameter, a result and the form's value. The formatting entry, the wrapper's parameter array and the result passed through exit all go. The GOT bracket and the five field readers state pointers, lengths and handles |
| Vec | `vec_set_copy`, `vec_push_copy` and `vec_drop` each become a scalar entry and a counted entry that takes a non-null glue function. `vec_new` and `vec_push_grow` state handles |
| Part 4, most of it | String construction, the IO driver, the three IVar entries and the spark budget state their handles; the budget's result is a truth value |
| Borrows | No public function returns a `'static` borrow of a runtime value |

**Baseline.** Intrinsics: 12 lines removed, 29 added, 20 changed in place.
Every other baseline +0. `CACHE_SCHEMA_VERSION` +1. The platform ABI does not
change.

**One change from the row as you last saw it.** The first draft kept a
formatting entry that returned "a String or 0". That word cannot be typed.
In this draft the wrapper hands each value to the runtime once, through
`cranelisp_trace_param_*` and `cranelisp_trace_exit_*`, and the runtime
formats only when the thread records. The trace family goes from 11 entries
to 20, where the first draft went to 17.

**Part 4 and ACT-0959: `arch`'s decision.**

- **Most of part 4 joins.** Six entries need no vocabulary beyond what parts
  1 to 3 introduce, and leaving them would keep two conventions in one
  catalog.
- **The allocation and teardown entries stay carried, with ACT-0959.** An
  allocation that is not yet initialised, and one whose count has reached
  zero, are neither owned nor borrowed references. Typing them needs new
  vocabulary, which is ACT-0959's question; typing them as bare pointers now
  would restate them twice.
- **ACT-0959 stays carried, narrowed.** The batch settles two of its items:
  borrowed child projection and the Vec-of-String constructor.

**The `'static` borrows.** `sprint`'s lead named three functions; source
shows two that mint one and a third that enables it.

- `read_string_as_str(i64) -> &'static str` and
  `Borrowed::from_abi(i64) -> Borrowed<'static>` mint the borrow. Each now
  takes its lifetime from an anchor: the borrow that reached the string, and
  the variable that holds the raw word.
- `with_vec_strings` mints none. It takes a raw word and yields raw words,
  which its one consumer turns into strings through `read_string_as_str`. It
  now takes a borrow and yields borrows scoped to its callback.
- A new `Borrowed::field` replaces three copies of one narrowing helper, in
  primitives, the binary and intrinsics. `heap_string::string_read`, which
  hands out the same bytes with no lifetime, is removed.

**What the user reviews beyond the lines:** three bounded-contexts statements
change (the boundary sentence, invariant 11's record, the conventions table).
They are quoted in the row.

**Where it depends on N2.** Only at one seam: robust `vec-set` and `vec-get`
lower to the new Vec entries. The entries are the same for either outcome of
N2, so the batch does not wait on it. The Vec split lands before or with
RP-1's lowering.

### 10.2 N1

Ruled: wraparound is defined behaviour. RP-1 is three rows, stated in the
row, and the conditional text here is marked in place (§4, §6.1).

### 10.3 SD-1's install item — approved

One Rust-path function, `cranelisp_intrinsics::panic::install_trap_handlers()`.
The binary calls it first in `main`. The linked startup needs no new call.
Intrinsics baseline +1. The delta, the three questions and the alternatives
are in row SD-1.

### 10.4 ACT-0963 — disposed

Verified against its `refers_to` source,
`crates/cranelisp-intrinsics/src/catalog.rs`: `IntrinsicEntry` has four
fields and none is `is_runtime`, and the intrinsics baseline lists the same
four. The removal it asked for is in source. `arch` deleted the filing. Row
B18 replaces two of the four fields; that is a separate change.

### 10.5 `qa`'s seams

**Defect 1018 (evidence delta §2.3): nothing in this sprint's batch touches
the seam.** The seam is the platform crate's `CLHeap::dec_rc`, which frees
with the process allocator, and the host callbacks, which offer allocation
only. Row B18 leaves the allocation and teardown entries, `host_callbacks()`
and the platform crate unchanged. PR-1 copies leaf state on the host side.
PN-1 removes an import from one test platform.

- **Direction, for when it is taken: release through the host.** A third
  host callback, a platform ABI change. Redefining the ledger to exclude
  platform frees would keep items 3 to 5 of `qa`'s list: a stale live-set
  entry, no quarantine or scrub, and a free that is correct only while both
  sides share one allocator.
- It belongs in one later batch with ACT-0959 and the entries of row B18's
  item 6: all three are the allocation boundary. Until then the five cells
  stay failing and do not evidence a leak.

**The worker stack (evidence delta §3.3) does not change SD-1's design.**

- The handler reads the faulting thread's own bounds, so it works at any
  stack size and on any thread.
- **It changes what 1067's cells print.** A compile worker that overflows
  takes the same signal, so after SD-1 the compiler's own overflow is
  reported by SD-1's line. The line must name stack exhaustion without saying
  the user's program caused it. The two cells still fail.
- **No site in `src/` sets a worker's stack size;** the 2 MB is the Rust
  default. Raising it moves the threshold and removes no recursion. The one
  decision `qa` asks for is a nesting limit with a located diagnostic, which
  is `spec`'s open question and the user's ruling. 1067 stays carried to the
  typecheck focus.

**The poll leaf's per-force state (evidence delta §4):** decided in Phase 2
as row PR-1. The host owns per-force state.

### 10.6 Handoffs

- **Row B18 is approved.** Next: `design`(intrinsics) and `design`(backend) for the batch;
  `design`(primitives) and `design`(int) for their consumer sites.
- **`sprint`:** ACT-1111 stays open until the batch is built; its part 4
  remainder and ACT-0959 are one carried item. `design`(intrinsics) owns
  `design/intrinsics/intrinsics-table.md`, which still describes
  `is_runtime` as present.

