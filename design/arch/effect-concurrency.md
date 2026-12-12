# Effect concurrency — throughput is free, control is explicit

**Status: ratified architecture (S92); delivered S93–S98.** This document states the
*language-level* concurrency architecture for Cranelisp. The supersession of the
earlier hand-rolled-fiber framing is recorded once, in Appendix A. What is delivered,
and the limits of the delivered implementation, are stated in Appendix B.

**Sequencing.** The track ran after the agentic-REPL track and before the
`--release` efficiency tier. The concurrency → `--release` edge is a **dependency**:
non-atomic RC, escape→stack/region, reuse and RC-fusion are sound only against a
*settled* concurrency model, because that model determines which values cross
threads (atomic RC exists *because* of lenient/`Par` parallelism).

**Scope — which concurrency.** Cranelisp has two concurrency axes that share almost
no mechanism. This document is the **language-level** axis: how a *program* gets
concurrency over its effects. The **compiler-internal** axis (how the compiler
schedules its own typecheck/codegen work — scheduler, worker pool, `SharedState`) is
a different subject, inventoried in `design/int/concurrency-architecture.md`. (Its
highest-leverage item — the dependency-service single-writer race + the D0030
mutual-import deadlock — was resolved structurally by the S93 signature/body
pre-pass and the resolving FIXMEs 0425 item 1 + 0426 deleted; the residual
lower-value structure debt of 0425 items 2–4 — `SharedState` per-field ownership,
`cached_modules` dual-store, priority/nice worker unification — remains as
inventory in that doc, untracked by a FIXME.) Do not conflate them.

---

## 1. Thesis — throughput is free; control is explicit

The concurrency model has two complementary halves. They are peers, not
primary-plus-footnote: one is the steady-state engine, the other is what makes the
engine survive contact with reality.

- **Inferred half (throughput).** ALL concurrency that follows from dataflow
  independence + platform-declared resource metadata is extracted **automatically** —
  steady-state parallelism written by nobody, with results **provably identical to
  sequential execution** (observational equivalence, spec §12.4.3). The programmer
  writes ordinary direct-style pure code with **zero concurrency primitives**.

- **Control half (timing).** Everything that branches on completion *timing* —
  cancellation, deadlines, races, supervision — is a first-class **in-language control
  layer interpreted by the trampoline**. This half is irreducible. Dataflow can say
  *"B's value depends on A's value"*; it can **never** say *"B's existence depends on A
  finishing first."* No amount of dependency analysis encodes "cancel the loser" or
  "give up after 200ms."

The control layer is **the vocabulary for an uncooperative environment at the I/O
boundary**: work that takes too long, callers that vanish, effects that fail, load
that floods. The inferred half computes the right answer *assuming a cooperative
world*; control handles **reality refusing to follow the dataflow.** The more
real-time and stateful the workload, the more central control becomes — for a web
service it is production-hardening; for a data pipeline it is backpressure; for a game
it is the whole architecture.

Underneath both halves is one structural commitment: **all state-mutation funnels
through a single serializing interpreter** (§2). Concurrency is permitted only over the
state-free part, or across provably-disjoint pieces of state. State is exactly "a thing
whose observed value depends on *when* you look," so confining it to one interpreter is
what makes the inferred half's equivalence promise hold by construction.

## 2. The trampoline — the single serializing interpreter

`IO a` is morally `World → (a, World)`; `bind!` threads `World` sequentially. **The
trampoline (the scheduler-trampoline) is that single interpreter** — it folds effects
into one coherent world-state in a defined order. It is the middle layer between the
pure world (values, continuations) and the platform world (effect implementations),
and it is the *only* place that orchestrates the two. Both halves of §1 are properties
of how this one interpreter runs the effect tree:

- the inferred half = the trampoline dispatching independent effects concurrently and
  joining their results back into the fold;
- the control half = the trampoline interpreting in-language combinator nodes
  (`race`/`select`/…) that branch on *when* sub-computations complete.

This is the algebraic-effects / effect-handler shape: direct-style code; concurrency
as a property of how the interpreter runs the effects, not as primitives sprinkled
through user source.

## 3. The objective and its standard

**The objective, in one sentence:** *the programmer writes ordinary direct-style pure
code with zero concurrency primitives; the trampoline extracts the maximum SAFE
concurrency from dataflow + resource metadata, with the result provably identical to
sequential execution.*

Two distinct axes the trampoline fills:

- **Parallelism** — fill CPU cores with independent pure compute (the rayon spark
  path; lenient-eval over pure values).
- **Concurrency** — keep many blocking effects in flight, each consuming **no core
  while it waits** (the reactor; thousands of pending I/O futures).

**"Maximum concurrency" is a direction, not a spec.** The standard is **per-workload
acceptance benchmarks**, with a floor beneath all of them: **never *dramatically* slower
than sequential, modulo the shared memory substrate.** Two costs the floor bounds: the
inferred machinery must not cost more than it saves on workloads with no exploitable
parallelism, AND sparking must not drive shared-substrate contention (the global
allocator lock + atomic RC, Decision 13) past the point where the contention cost exceeds
the parallel-compute gain. The floor holds **unconditionally for compute-bound sparks**
(allocation-light, RC-light branches); it is **contention-bounded — not yet guaranteed —
for allocation-/RC-heavy sparks** until **Phase H** (the S99 ablation confirmed no
pre-Phase-H substrate cure restores it — §3.1). The earlier unqualified "never slower than
sequential" wording over-stated the guarantee; see §3.1 for the scope correction and the
measured settlement. **A third floor-violation axis — distinct from both the machinery
cost and the (a)/(b) substrate contention — was profiled at S103: scheduler spawn/park
overhead paid per ultra-fine spark, on workloads that emit millions of near-trivial
(sub-spawn-cost) sparks. It is NOT contention and NOT Phase-H-curable; it needs a distinct
spark-overhead cost gate. See §3.1 "S103 correction."**

- **Web is the reference / lead workload.** The model is a natural fit (independent
  requests, per-connection tokens, I/O-bound). The §10 server example is the worked
  case, and the web acceptance benchmark is the one the architecture is tuned against
  first.
- **Data processing** sets a different bar: granularity (work per stage vs scheduling
  overhead), inter-stage **backpressure**, and an in-place-reuse dependency on the
  Phase-H memory model (RC-fusion / Perceus reuse) for competitive throughput.
- **Games** are frame-deadline-bound: an excellent fit for the **intra-frame job
  graph** (independent systems within a frame, extracted automatically), but hostile to
  the stateful, deadline-bound hot loop — possibly out of scope. They are named here to
  set expectations, not as a target the floor must clear.

### 3.1 Floor scope — contention is the boundary, not compute (S94 /port finding)

**The finding.** /port measured the floor *violated* for allocation-/RC-heavy parallel
workloads (Sprint 94, Phase 6). The ladder, parallel-vs-serial wall-clock:

| Workload | Parallel | Serial | Floor |
|---|---|---|---|
| pure compute (examples/30) | 1.3s | 0.9s | holds |
| int-Vec copy divide-and-conquer | 3.1s | 2.85s | holds, thin |
| ADT-Vec copy D&C | 6.9s | 5.0s | violated |
| Sudoku (copy-per-guess 81-elem Vec of RC'd `Cell` ADTs) | ~20s | ~1.9s | **~10× violated** |

The penalty scales with **heap allocation + atomic-RC traffic**, not compute. The parallel
branches *are* genuinely data-independent (the inference is correct), but each spawned
branch hammers two shared, *serializing* resources — the **global allocator lock** and
**atomic-RC cache lines bouncing across workers** (Decision 13). The Sudoku case is worst
because copy-per-guess allocates a fresh 81-element Vec of RC-managed `Cell` ADTs per
branch: allocation-dominated, RC-dominated, compute-trivial. **Independent dataflow does
not imply independent memory traffic** — and the inference sees only the former.

**The verdict (BOTH — scope the claim AND specify the gate).** The "never slower than
sequential" floor was over-stated as a universal guarantee, and the spark-budget
create-gate meant to secure it (`design/backend/lenient-eval.md` §3.6.3) is incomplete:

- **Scope correction (honesty, now).** The floor is scoped in §3 above: unconditional for
  compute-bound sparks, contention-bounded for allocation-/RC-heavy sparks. The create-gate
  bounds spark **count** — so the *spark-machinery* overhead (IVar/thunk allocation) is
  `O(cap)`, the `fib` explosion it was built for. It does **not** bound the **per-branch
  user-level** allocation + atomic-RC traffic each of the (bounded) `cap` live branches
  generates concurrently. Count is the wrong signal for contention.

- **Gap correction (the path back, in-track, without Phase H).** The create-gate is the
  right *locus* but needs a **contention-aware signal**. The floor is restorable
  *conservatively*: an allocation-/RC-dominated branch should simply **not spark** — it
  takes the sequential arm, which is exactly "never slower than serial" for that branch.
  This is a refinement of the existing sparkability cost heuristic + create-gate, not a new
  subsystem.

**Where the gate lives + what it gates on.** Backend (`design/backend/lenient-eval.md` —
the sparkability cost heuristic §2.2 + the create-gate §3.6.2), with this section as its
arch-thesis scope authority. Two layers, cheap-first:

1. **Static (first).** Extend the cost heuristic from a *compute-cost* axis to also carry
   an **allocation/RC-density** axis: a branch dominated by constructors / Vec copies / RC
   traffic on captured shared structure is declined for sparking even when its compute cost
   clears the "expensive Apply" bar. "Expensive *and* allocation-light" sparks; "expensive
   *but* allocation-dominated" stays sequential.
2. **Dynamic (later, only if static is insufficient).** Gate the runtime create-gate on a
   shared-substrate contention signal (allocator / atomic-RC hotness) *in addition to*
   in-flight spark count — back off when the substrate is hot. Same family as the
   unified-budget / backpressure work (`lenient-eval.md` §3.6.4, FIXME 0442); it belongs
   *with* that, not ahead of it.

**Relationship to atomic RC (Decision 13) and Phase H — this REINFORCES the sequencing.**
Atomic RC exists *because* of parallelism (it is the cost of values crossing spark
threads); the /port finding is the empirical confirmation that atomic-RC contention is
*the* parallel bottleneck for stateful workloads. Phase H's memory work —
non-atomic-RC-where-thread-local, escape→stack/region, Perceus reuse + RC-fusion — attacks
this contention **at its source**: thread-local values drop the atomic, non-escaping values
leave the allocator entirely, and in-place reuse removes the copy-per-guess alloc/free
churn (the Sudoku pattern is exactly the in-place-reuse case §3's data-processing bar
already flags as Phase-H-dependent). But Phase H stays **after** the concurrency track, and
this finding **reinforces that edge rather than pulling memory work forward**:

- Non-atomic-where-thread-local is *defined by* which values cross threads — exactly what
  the concurrency model determines and has not yet settled (§Sequencing, top of doc).
  Pulling the RC opt forward would implement it against a moving target — a Principle-8
  interim-implementation defect. The dependency is real, not a priority preference.
- So the three layers compose cleanly: **(a)** scope the claim now (honesty); **(b)** the
  in-track contention-aware gate restores the floor *conservatively* by declining to spark
  contention-heavy branches (serial fallback = floor met); **(c)** Phase H later *widens*
  the profitably-parallel set by removing the contention at its source, so the gate's
  conservative declines become admits. The interim gate is shaped-to-be-subsumed
  (Principle 8): the same cost-heuristic + create-gate it refines is what Phase H's
  escape/thread-locality analysis later feeds a sharper signal into.

**Sequencing — who owns the fix.** The conservative **static contention heuristic** is a
**rayon-side CPU-spark increment** (§7 de-risking: the CPU-spark path is independent of the
I/O-runtime work), so it can land in the concurrency track without waiting on the reactor
slices — placed as a **create-gate refinement in the backpressure-family slice** (slice
3/4, alongside the §3.6.4 / FIXME-0442 budget work it shares a locus with), or pulled
earlier as a standalone perf increment if a user-facing workload forces it (the Sudoku
exemplar did until S129, when its search became sequential; performance backlog 0408). The **dynamic** substrate-contention signal rides with the
unified-budget / backpressure slice (FIXME 0442). The **structural cure** is **Phase H**
(after the track), unchanged in sequence. The backend-side correction to
`design/backend/lenient-eval.md` §2.6.2 / §3.6.3 (the floor claim those sections state is
scoped to *spark-machinery* overhead, not per-branch user contention) is filed as FIXME
`target: /backend` (0459).

**S99 settlement — the four-spike ablation resolved the pre-Phase-H hypothesis: the floor
is NOT restorable in-track for alloc/RC-heavy parallel workloads.** The Sprint-99 close-out
ran a falsification-first ablation (fixtures F1 machinery / F2 clean contention / F3 inverted
search / F4 real Sudoku; the [S99 measurement report](../../tests/plan/s99-measurement.md), on the **release** backend)
to decide whether the two contention terms (a) allocator-lock + (b) atomic-RC cache-line
bouncing could be cured before Phase H. The S94 framing above (contention splits (a)/(b); the
(b) in-track cure is capture-by-borrow across structured fork-join) was a *hypothesis*; the
ablation **measured** it and settled the question against an in-track cure. Four results are
now on record:

- **The R1 prior was inverted — measure contention on release, not debug.** R1 read the /port
  ladder's **debug** sys-dominance as a prior toward **(a) allocator-lock** as the larger term.
  On **release** the sys-dominance did **not survive**: contention is (b)-dominated — F2's
  N-worker contention delta is **99% user / 1% sys**, F4's **~70% user / ~30% sys**
  ([S99 measurement §4](../../tests/plan/s99-measurement.md#4-the-six-isolations), isolation 3). The user/sys *method* was right; the debug *numbers*
  misled the attribution. **Durable lesson: attribute contention on the release tier — a
  debug build's allocator-syscall (sys) overhead masks the atomic-RC (user) cache-line
  bouncing that dominates optimised code.**

- **No pre-Phase-H substrate lever restores the floor.** Three independent in-track cures were
  each built behind a toggle and re-benchmarked; each moves the dominant (b) term only
  single-digit percent on the clean F2 probe (`s99-measurement.md` §8–§10):
  - **capture-by-borrow (`CRANELISP_CAPTURE_BORROW`): ~0%.** The mechanism is correct (with it
    on, parallel `rc_inc` drops to *exactly* the serial count) but wrong-scoped: the incs it
    elides are the fork-join spark captures — **hundreds** (create-gate caps spark count far
    below leaf count; capture-arity ~1), not the millions. The dominant (b) traffic is the
    **in-leaf vec-COW leaf-refcount volume** (~81 atomic bumps per 81-cell grid COW-copy ×
    copies × leaves ≈ 170M), *inside* the computation, which no capture rule touches.
  - **saturation gate (`CRANELISP_SATURATION_GATE`): ~9%.** Caps concurrent sparks
    `4×threads → threads`, confining only *overflow* subtrees to one thread; the top ~`threads`
    branches still COW-copy + bump shared ancestor cells. Real, tight-spread, but marginal.
  - **mimalloc (`--features thread-caching-alloc`): user-neutral-to-worse** on the clean probe.
  After the best combined stack (mimalloc + saturation gate) F2 parallel is still **2.3× slower**
  than serial and F4 **6–15× slower** (`s99-measurement.md` §10.3). The removable term is the
  vec-COW leaf-refcount volume, curable only by **owned-copy mutate-in-place / last-use /
  Perceus reuse / non-atomic thread-local RC — all Phase-H memory-model work** (measured:
  `tests/plan/s99-measurement.md` §8–§10). The lever is last use and in-place reuse at
  count 1, which the S123 U′ cutover made the counting rule
  ([uniform counting](../backend/uniform-counting.md) §2), not a wider spark-capture borrow;
  that borrow is retired.

- **(a) and (b) are COUPLED — an allocator cure alone can be net-negative.** Removing the
  allocator kernel-lock (sys↓) lets threads run concurrently and bounce the shared-cell
  atomic-RC cache lines **more** (user↑): on fixed-work F2 mimalloc's user-side alloc-throughput
  win dominates (net user↓), but on the deep/varied-alloc F4 the freed concurrency feeds (b)
  and user **worsens** (`s99-measurement.md` §10.1). The two contention terms are not
  independent, so **the RC/memory work and any allocator work must be co-designed for Phase H,
  not independently optimised** — an (a)-only cure trades allocator-lock sys for extra (b)
  user-bouncing.

- **Phase-H sequencing is now empirically confirmed, not merely conjectured (Principle 8
  vindicated by measurement).** The S94 floor-scope ruling said Phase H is the structural cure
  and the sequencing edge is "reinforced, not pulled forward." S99 upgrades that: the in-track
  path back was **attempted and measured insufficient** — the (b) cure is *confirmed* Phase-H,
  not conjectured. Principle 8 refused to fund an interim contention cure against the unsettled
  Phase-H memory model, and the ablation proved the interim cures cannot clear the bar without
  the structural work. The three cures land as **correct, byte-identical-off, Phase-H-durable
  opt-in substrate** (the borrowed/owned classification and the saturation gate both survive
  Phase H and feed sharper signals into it); none flips default-on for a performance reason.
  The ablation report §8–§10 is the durable record of *why* three in-track cures were tried
  and set aside.

**S100 — the (b)-cure now has a designed home: `design/arch/ownership-inference.md` (the
memory-model spine).** Phase H opened at S100 with the design phase this section's settlement
demanded: **interprocedural ownership inference computed at typecheck, consumed by the backend,
no annotations** — one flow/lifetime analysis answering five queries (borrow, escape,
confinement, uniqueness, duplication strategy), each driving a distinct codegen mechanism on the
**shared** Cranelift lowering. The vec-COW leaf-refcount volume named above is attacked from
three directions there: borrow-through-projection makes the read path rc-free (spine §4.4),
uniqueness-driven in-place reuse serves the write path (spine §4.3, increment II — the §5.5.2.7
last-use extension, generalised), and Copy value-flattening plausibly removes the leaf refcounts
outright (spine §6.3). The (a)/(b) **coupling** finding is honoured as a carried constraint
(storage+RC co-designed, spine §0), and the contention-aware gate (`0459`) is composed-not-blocked:
its missing allocation/RC-density axis becomes derivable from the analysis outputs (spine §8.3),
so the gate's conservative declines convert to admits as the memory model lands — exactly layer
(c) above.

**S103 correction — on F4-hard (Sudoku) the DOMINANT floor-violation term is scheduler
overhead, not the (a)/(b) substrate contention this section attributes it to (FIXME 0534
profiling).** The S94/S99 model above holds for genuinely allocation-/RC-dense parallel work —
the (b) vec-COW leaf-refcount volume is real, and the release-tier attribution lesson (attribute
contention on release, not debug) stands unchanged. But it is **not the whole story**, and on the
real Sudoku exemplar it is **not even the dominant term**. An S103 profiling investigation
(user-mandated: "~110s CPU for work that completes in ~1s serially is ~100×; contention is
implausible at that magnitude — prove where the wall goes") measured F4-hard directly on the
release binary at a truly-idle 10 cores and PROVED a **distinct third axis**:

- **It is parking, not spinning or bouncing.** F4-hard N-worker runs ~110s wall at only **240%
  CPU** (≈7.6 of 10 cores idle at any instant — not a pegged spin-loop) with **6.3 M voluntary
  context switches**; `wchan` sampling finds nearly every worker in `futex_do_wait`. The syscall
  profile is **99.9% scheduler** (`sched_yield` 50.5% + `futex` 49.3%) and **0.1% allocator**
  (`brk`/`madvise`/`mmap` barely register). Atomic-RC bouncing would show as high-CPU stalled-BUSY
  cycles, not futex parking — both the allocator-lock and the atomic-RC hypotheses are refuted *at
  the syscall layer* for this workload.
- **The wall is LINEAR in spawn count.** A spawn-count sweep (all ownership-ON): `SPARK_BUDGET=0`
  → 1.18s (0 spawns), `=4` → 3.34s (65 K spawns), saturation-cap-10 → 72.8s (3.04 M spawns),
  default → 116s (9.45 M spawns). `wall ≈ serial + spawns × (fixed per-spark scheduling cost)`,
  ~13 µs/spark — the signature of **fixed per-task scheduling overhead × task count**, NOT of
  data-dependent cache contention. F4 admits **9.45 M ultra-fine "score-0" sparks** (per-cell
  accessor/projection pairs, e.g. `(let [c1 (cell-at g1 i) c2 (cell-at g2 i)] …)`) whose real body
  is ~20 ns, and the consumer forces each IVar almost immediately — so there is almost no
  exploitable parallelism, yet every spark still pays a full spawn→wake-a-worker→run-20ns→park
  round-trip (~13 µs) a serial inline call would skip. ~600× per-task overhead ratio.

**So the dominant term on this workload is RAYON SCHEDULER CHURN, a separate axis the (a)/(b)
contention model did not capture.** Two consequences correct this section's sequencing:

1. **The create-gate bounds CONCURRENT sparks (memory = `O(cap)`), not the TOTAL spawn RATE.**
   This section already noted (gap correction) that count is the wrong signal *for contention*; S103
   sharpens *why the count bound does not help here at all*: a bounded `cap` of live sparks still
   admits an unbounded steady-state **firehose** of spawns, each paying full scheduling cost. 9.45 M
   ~20 ns bodies each paying ~13 µs is the create-gate's blind spot — it caps how many are in flight,
   never how many are spawned per second.

2. **Phase-H memory-model work does NOT restore the F4 floor — an important sequencing correction.**
   This section's central claim is that the alloc/RC contention is Phase-H-curable (thread-local RC /
   escape→stack/region / Perceus reuse). That remains true *for the (b) contention term it measured*.
   But F4-hard is **not RC-bound** — thread-local RC and in-place reuse remove atomic bumps and
   copy-churn, neither of which is the ~110s here (the allocator is at 0.1% of syscall time; `rc_inc`
   is *identical* serial-vs-parallel). The floor-restoration for the **ultra-fine-spark class** needs
   a **spark-overhead cost axis** — decline sparks whose body cost-to-run is below their cost-to-spawn
   (the score-0 accessor/projection pairs), or hierarchically suppress fine sparks nested under a
   declined-coarse subtree. That axis is distinct from *both* the compute-cost axis (§2.2 of
   `lenient-eval.md`, which admits these because they are non-cheap-named `Apply`s) *and* the
   allocation/RC-density (contention) axis (0459; [the ownership-inference spark-gate section](ownership-inference.md#83-the-lenient-eval-spark-gate-0459--fed-not-blocked), which cannot see a trivial accessor as
   costly). **Phase H alone does not close the F4 parallel floor; the spark-overhead gate is a
   separate in-track deliverable available now, independent of the memory model.**

**Disposition.** This is additive, not a retraction: the (a)/(b) model and the S99 in-track-cure-
insufficiency verdict stand for the alloc/RC-dense workloads they measured; S103 adds the
scheduler-overhead axis they did not measure and re-attributes the dominant F4-hard term to it. The
cure is a **spark-overhead cost gate** (a per-spark cost/overhead lever, orthogonal to the density
contention lever), designed at `design/backend/lenient-eval.md` §2.7. FIXME **0534** carries the full
profiling evidence (CPU%, syscall profile, spawn-count sweep, spark-instance counts) and is
re-pointed `/backend → /design` (concurrency track, S104) — it is a contention-model design question,
not a bounded backend density-gate tune. `/qa`'s II-G3 acceptance gate is re-scoped in the same FIXME
(grade against the composed end-state, or hold as a tripwire at a realistic `≤ OFF` bar).

### 3.1.1 S104 re-ruling — the cure is a UTILIZATION model, and B4 is net-harmful (arch, S104 Phase 2)

The S103 correction above named the missing lever a "spark-overhead cost gate" — a
per-spark *body-size* heuristic (decline sparks whose cost-to-run is below cost-to-spawn).
S104's user-directed reframe **supersedes that framing with a sharper one**: the lever is
**core utilization**, not per-spark body size. The goal is to dispatch a *small* number
(~2/core) of distinct, probably-large work items that **separate** onto different cores and
then each run forward on an efficient **sequential** path — populate the cores, then get out
of the way. A body-size heuristic is a proxy for this; the utilization model targets it
directly. This subsection is the arch-thesis home for the reframe; `design/backend/lenient-eval.md`
(new utilization-model section, superseding §2.7's density-axis framing for this class) is
the mechanism design.

**Three admission axes, and how they relate (the architectural call).** The prior model had
two axes — the S94 §2.2 *compute-cost* axis and the S94/S99 §2.7/§3.1 *contention (alloc/RC
density)* axis. S104 adds two and re-ranks all of them for the recursive-parallel class:

- **Large-work axis (M-static) — the primary *selection*.** Structural, compile-time: spark
  only **non-tail recursion** (callee in a recursive SCC ∧ apply not in tail position). This
  selects the divide-and-conquer / recursive forks (F1 `fib`/`reduce-tree`, F4 coarse
  `solve-range`) and rejects flat non-recursive accessor pairs (F4's 104 `(cell-at g i)`
  fine sparks). It replaces the purely-*syntactic* "non-cheap `Apply`" filter (§2.2) for this
  class. Uses the **existing** Decision-21 `callees` call graph (already persisted on
  `ModuleEntry::Def.callees`, enriched by FIXME 0470) + the existing backend `in_tail_position`
  — **no new cross-crate interface, no `cranelisp-types` edit, no ABI change** (see §3.1.2).

- **Utilization axis (M-dynamic) — the primary *throttle*.** Dynamic, runtime: bail out of
  sparking when cores are already busy — inline (run serial) at a spark site when the count of
  in-flight spark bodies is ≳ `ncores`. This is what makes ~2/core **emergent**: the first
  forks populate the pool; every deeper fork sees a busy pool and inlines, running its subtree
  serially. **This axis is NOT new machinery — it is a re-parameterization + default-on of the
  existing `IN_FLIGHT_SPARKS` counter + saturation-gate mechanism** (`ivar.rs`; the create-gate
  at cap `= ncores` already inlines when in-flight ≥ ncores). See §3.1.3 (counter unification).

- **Contention axis (B4 / §2.7) — DEMOTED.** The static alloc/RC-density proxy is a
  *contention* signal built against the S94/S99 (a)/(b) model. 0534 proves that on the
  scheduler-churn class (F4) B4 is **net-harmful, not merely neutral**: it declines the coarse
  D&C sparks (they score dense 2/4) while the fine score-0 accessor sparks stay admitted, so the
  fine sparks **strand** on a serialized outer tree with no coarse structure to ride — 112s
  (B4 default-on) vs 24s (B4 off, admit-all) vs 0.9s (serial). B4's decline is *incoherent*
  when the declined subtree still sparks fine candidates. **Ruling: B4 is demoted from a
  default-on admission axis to off-by-default, pending re-validation against the utilization
  model.** Its default (`SPARK_DENSITY_MAX_DEFAULT = 1`, currently active whenever ownership
  analysis ran) is to be flipped to disabled (`0`) by `/design`+`/dev` this sprint; the
  contention-scoring *concept* is **not retired** — it remains valid for the genuinely
  alloc/RC-dense *compute-bound* spark class (the S99 F2 vec-COW workloads) and may return
  **Phase-H-composed** (scoring the surviving population the memory mechanisms define, per the
  §2.7 sequencing) — but it is not the S104 admission mechanism, and it must never fire in the
  incoherent "decline-coarse-while-admitting-nested-fine" state 0534 exposed.

**Hierarchical decline is the connective invariant — and it is primarily M-dynamic's job.**
Once a strand is dispatched it must run its sequential path with **no further sparking inside
the serialized subtree** (0534: declined-coarse + admitted-fine is strictly the worst outcome).
Note the interaction the sprint must not under-state: **M-static alone does NOT deliver this** —
a D&C recursion is non-tail-recursive at *every* level, so M-static would re-select spark sites
all the way down (the `fib`-explosion shape). The count collapse to ~2/core comes from
**M-dynamic** (busy pool → inline), and hierarchical decline is enforced by the same busy signal
(a strand's nested sites see a busy pool and inline). M-static's job is purely *quality* (spark
coarse, not fine); M-dynamic's is *quantity* (collapse the tree to ~2/core). **The two are
deeply complementary and neither alone clears F4** — measuring them independently (Stage 0's
config matrix) is correct for attribution, but the north-star F4 collapse should be expected as
an M-static × M-dynamic *interaction*, not a sum. If Stage 0's discrimination experiment wants
hierarchical decline made *structural* (not just emergent from the busy signal), the cheapest
form is a thread-local "am I already inside a spark body" flag that suppresses nested sparks —
a refinement of M-dynamic, not a fourth mechanism.

### 3.1.2 M-static needs no cross-crate interface (arch, S104 Phase 2)

M-static's inputs both already exist: the recursive-SCC membership is derivable at the codegen
site from `ModuleEntry::Def.callees` (Decision 21; a `cranelisp-types` field, present and
FIXME-0470-enriched to every statically-resolved user-fn reference — the same edges the
ownership fixpoint walks), and `in_tail_position` is already tracked in the backend (TCO + the
§2.5.3 apply-arg gating). SCC computation is backend-internal graph analysis over an existing
persisted field — **no new `cranelisp-types` type, no schema/baseline cascade.** Whether the
"in a recursive SCC" predicate is computed on-demand in backend or materialized as a per-callable
flag in typecheck is a `/design` interior choice, not a cross-crate one, **provided it stays off
the public edge.** Soundness-toward-decline: a callee whose `Def` is not yet loaded (incremental
dev session) is treated as non-recursive ⇒ not sparked ⇒ safe (the same conservative default the
launch-eligibility predicate uses, §4.1).

### 3.1.3 Counter unification — M-dynamic rides `IN_FLIGHT_SPARKS`, no third throttle (arch, S104 Phase 2)

There are already two CPU-side spark controls and a compile-time axis in this area; S104 must not
accrete a fourth runtime counter. The ledger:

1. **`IN_FLIGHT_SPARKS`** (`ivar.rs`) — the one CPU-side runtime counter: reserved-through-completion
   spark permits, `O(cap)` memory bound. The **saturation gate** is *not* a second counter — it is a
   policy that lowers this counter's *cap* from `4×ncores` to `ncores`.
2. **B4 / `SPARK_DENSITY_MAX`** — a *compile-time* static score, not a runtime counter (demoted, §3.1.1).

**Ruling: M-dynamic's "executing-sparks / busy-core" signal IS the `IN_FLIGHT_SPARKS` +
saturation-gate mechanism, re-parameterized (cap toward the ~2/core target) and flipped default-on.
It does not stand up a new counter.** The create-gate's `spark_budget_try_reserve` already returns
"inline vs spark" from a utilization-style cap; "inline when the pool is busy" is exactly a lower cap
on that same primitive. This is the **§5 FIXME-0442 ruling honoured** — that ruling already committed
the slice-1 CPU counter to *stay one plain counter + cap + single decision site, its signal (not its
shape) refined later*; M-dynamic is precisely that signal refinement, and a competing "executing-sparks"
static would violate it (Principle 8 shaped-to-be-subsumed; Principle 6 budget). If measurement shows the
reserved-vs-executing gap (queued-but-not-yet-stolen tasks inflating the count) genuinely matters, the fix
is to adjust *where the one counter is incremented*, not to add a second. The saturation gate having only
recovered ~9% at S99 is **not** evidence against this axis: it was measured with B4 *still declining the
coarse sparks*, so the pool never latched busy — with M-static feeding it long-lived coarse strands, the
same mechanism latches and works.

**Public-API disposition (baseline-diff discipline).** The sprint's "one new read-primitive C-ABI
symbol" for M-dynamic is **not pre-approved and is expected to be unnecessary** — the existing
`cranelisp_spark_budget_try_reserve(n: i64) -> i64` already delivers the inline-vs-spark decision from
the utilization cap. `/design` Stage 1 must **justify** any new symbol against this; the default arch
position is **no new symbol** (Principle 2 narrow interfaces). *If* Stage 1 proves a distinct non-consuming
read is genuinely needed (a per-site utilization read decoupled from the batch reservation), the minimal
approved shape is a single `cranelisp_spark_executing_count() -> i64` (or equivalent) `pub extern "C"`
export in `cranelisp-intrinsics`, carrying the **same** Stage-3 cascade the existing budget symbol did:
`cranelisp-intrinsics/public-api.txt` regen + `intrinsics_table()` entry + BC §4b invariant-11 narrative +
`/arch` approval, all in the implementing (Stage 3) change-set. No `cranelisp-types` edit either way.

### 3.1.4 Orthogonality + roadmap correction (arch, S104 Phase 2)

Setting aside **all** memory/ownership work (0528 uniqueness, 0526 projection elision, region arena,
`--release`) for S104 is **architecturally correct**: 0534 proves F4's floor is scheduler/utilization-bound,
not RC/allocator-bound — it reproduces identically at increment-I HEAD, `rc_inc` is identical serial-vs-ON,
and the allocator is at 0.1% of syscall time. Phase-H mechanisms (thread-local RC, escape→stack/region,
Perceus reuse) leave F4 **identical**; **Phase-H does NOT restore the F4 utilization floor.** The
utilization thesis and the memory-model spine (`design/arch/ownership-inference.md`) are genuinely orthogonal tracks.
This is a **roadmap course-correction** for `/sprint` to record in `sprints/ROADMAP.md`: the earlier
reading (the pre-S103 [floor scope](#31-floor-scope--contention-is-the-boundary-not-compute-s94-port-finding),
and the "F4-at-north-star = III-G2" [two-increment staging](ownership-inference.md#7-two-increment-staging-principle-8))
that Phase-H is the structural cure for the parallel floor is corrected — Phase-H cures the (b) alloc/RC
contention term it measured, but the F4 scheduler-churn floor is a *separate* axis cured by the utilization
gate, available now and independent of the memory model. No architecture roadmap carries the stale claim;
the correction lives here and in `sprints/ROADMAP.md`.

### 3.1.5 AS-BUILT outcome — the utilization model is validated, and it re-motivates the contention axis (arch, S104 Phase 5)

The utilization model ruled in §3.1.1–3.1.4 was implemented, measured, and validated this
sprint. This subsection records the as-built result, one Phase-2 correction the build forced,
and the precise S105 focus the boundary of the result re-motivates.

**Validated — the cure works, and it delivers real speedup.** The built model is: **M-static**
(`scc ∧ ¬tail` — spark only non-tail recursion in a recursive SCC) selects coarse work;
**M-dynamic** (~2/core in-flight cap on `IN_FLIGHT_SPARKS`) throttles the pool; and a
**worker-origin thread-local depth-D hierarchical decline** (default `D = floor(log2(nproc))`,
plus IVar-force backoff — yield the core rather than busy-spin when forcing an unfulfilled IVar)
bounds how deep a coarse tree sparks before every deeper site inlines. Results:

- **The 0534 over-sparking pathology is CURED.** F4-hard (real Sudoku, the north-star)
  55s → ~2.3s; the spawn count collapsed by **~6 orders of magnitude** (the 9.45 M ultra-fine
  firehose no longer fires — the score-0 accessor pairs are flat non-recursive and M-static
  never selects them, while the coarse D&C tree stops sparking past depth D).
- **Real speedup on compute-parallel work.** F6 (heavy balanced compute) 3.10s → 0.82s
  (**3.4×**); F5 (`fib`) 0.67s → 0.39s (**1.7×**). The model does what §3.1.1 set out to do:
  populate the cores with a small number of coarse, long-lived strands, then get out of the way.

**Phase-2 correction the build forced — structural hierarchical decline is MANDATORY, not
emergent/optional.** §3.1.1 framed hierarchical decline as *primarily M-dynamic's job* and
described a structural thread-local flag as an optional "cheapest form … a refinement of
M-dynamic" (the gate-G3 framing). The build refutes the optionality: **the concurrent cap
(M-dynamic) does NOT bound total spawn *count* — it bounds only concurrent in-flight sparks and
permits recycle, so a recursive workload sits at ~1.5 M spawns at *every* cap value.** A busy
pool inlines *momentarily*, but as each spark completes it frees a permit and the next nested
site sparks — the tree drains and refills indefinitely at the same steady-state rate. The count
collapse to ~2/core is therefore **not** an emergent property of the busy signal alone; it
requires the **structural** worker-origin depth bound (a strand that started on a worker declines
its own nested sparks past depth D). Record the correction: hierarchical decline is a
**first-class mandatory mechanism** of the built model, not an emergent side-effect of M-dynamic
and not the optional G3 refinement the pre-impl framing had. M-static selects quality, the
structural depth bound delivers quantity; **M-dynamic alone delivers neither the count collapse
nor hierarchical decline.**

**The boundary — and the S105 focus.** The depth allowance is **blind to memory traffic**: it
cannot distinguish **alloc-free compute fan-out** (F6 — parallelises and wins 3.4×) from
**alloc-heavy contended fan-out** (F4-hard, F3 — the branches contend on the allocator lock and
atomic-RC cache lines, so they stay *above* serial even when spread across cores). A single
scalar depth `D` is the wrong knob for both classes at once: the compute-parallel win wants to go
**deep** (more coarse strands = more core fill), while the alloc-heavy class wants to stay
**shallow** (fewer concurrent contenders on the shared substrate). The distinguishing signal is
exactly **allocation/RC density** — the contention axis this section (§3.1) and the memory-model
spine (`design/arch/ownership-inference.md`) already characterise. So the S104 boundary **re-motivates that
work, now precisely scoped**:

> **S105 focus = a *density-aware depth allowance*.** Make `D` a function of a strand's
> alloc/RC density rather than a global constant: **go deep for alloc-free strands** (fill the
> cores — the F6 win), **stay shallow for alloc-heavy strands** (limit concurrent contention —
> the F4-hard/F3 floor). This is the clean **synthesis of the two axes**: the S104 *utilization*
> axis (depth/core-fill) parameterised by the §3.1 *contention* (alloc/RC-density) axis. It is
> **NOT** the old B4 admission-*decline* form (demoted §3.1.1 as net-harmful — a binary
> spark/don't-spark verdict that stranded fine sparks on a serialised tree); it is a
> *depth-modulating* use of the same density signal, composing with — not replacing — M-static
> selection and the structural depth bound. The density input is the same analysis-derived
> allocation/RC-density signal the demoted B4 scored and the memory-model spine makes derivable
> (`design/arch/ownership-inference.md` §8.3); its correct role is discovered here to be *depth modulation*,
> not admission.

**Floor-scope ruling still holds — with the F4-at-D3 trade noted.** §3.1's floor-scope ruling is
unchanged: **alloc/RC-contended workloads above serial (F3, F4-hard) are the *contention* class,
not a utilization defect.** The utilization model was never expected to cure them — it cures the
scheduler-churn *over-sparking* (0534, now done) and wins the *compute-parallel* class (F6/F5).
The residual "above serial" for the contended class is cured by the **density signal
(S105, above) + Phase-H memory work** (thread-local RC / escape→stack/region / Perceus reuse
removing the contention at its source), exactly as §3.1/§3.1.4 scope it. Concretely: **F4-hard at
`D=3` is a mild floor regression versus `D=1`** — deeper sparking spreads more alloc-heavy
branches concurrently and they contend — **an accepted trade for the F6 compute-parallel win**
(user direction, 2026-07-07). The density-aware depth allowance is precisely what dissolves the
trade: it would let F6 keep `D≈log2(nproc)` while F4-hard's alloc-heavy strands self-select back
toward shallow depth.

**Latent backend ceiling (cross-reference, not duplicated here).** There is a build-level ceiling
on the depth mechanism: a create-gate **inline arm advances no depth**, so the effective bound
is `D ≤ ~log2(cap)` without a backend hook that propagates depth across the inline decision.
This is a backend-mechanism detail, not an arch-thesis commitment — it lives in the backend
design doc (`design/backend/lenient-eval.md`, being updated by `/design` in parallel this
sprint); recorded here only as the reason the built `D` cannot be raised arbitrarily. Cross-refer
there for the mechanism; do not duplicate.

### 3.1.6 S105 Phase-2 — the attribution/decomposition model for the post-inc-II residual (arch, S105 Phase 2)

S105 opens with a **preparatory measurement-fidelity phase** whose load-bearing deliverable is a
per-fixture **attribution vector** decomposing the F3/F4 residual (parallel ~2.3s vs serial
~0.88s, ~2.6×) into four candidate causes — {scheduler-spread, (a)-allocation, residual-atomic-RC,
unavailable-parallelism} — each with an oracle-bounded estimate of what its candidate lever would
recover. This subsection is the arch ruling on **how that decomposition must be constructed and
read**, because the naïve additive reading is *wrong by construction* (S99's (a)/(b) coupling) and
would mis-select the build lever.

**Ruling 1 — the decomposition is NON-ADDITIVE; the four terms do not sum to the residual.** S99
proved (a) allocator-lock and (b) atomic-RC are **coupled**: removing the allocator lock (a↓) lets
threads run concurrently and bounce shared RC cache lines *more* (b↑), so an (a)-only cure can be
net-negative (§3.1 S99 settlement). An attribution that estimates "(a) is worth X" and "(b) is worth
Y" independently and reports X+Y **double-counts the coupled region** and over-promises. The
mandatory instrument for the (a)/(b) pair is therefore the **full 2×2 factorial**, not two
independent toggles: measure {baseline, ¬a, ¬b, ¬a∧¬b} over {allocator-swap (mimalloc vs system)}
× {`NO_OWNERSHIP`/per-mechanism-off} and report the **interaction term explicitly**
(`I = baseline − ¬a − ¬b + ¬a∧¬b`). A large-magnitude `I` *is* the coupling; the attribution vector
must carry `I` as a **named joint term owned by neither (a) nor (b) alone**, never silently folded
into either. Reporting (a) and (b) as additive main-effects without `I` is the specific misread this
ruling forbids.

**Ruling 2 — the coupled (a)/(b) *interior split* is unidentifiable by construction, and that is
decision-irrelevant.** Within the coupled region there is no experiment that cleanly partitions "pure
allocator" from "pure RC-bouncing" wall — the interaction is a real physical term, not a measurement
artifact. **Do not attempt to split it.** The gate does not need the split: it needs "which *lever*
recovers the most," and **each candidate lever has its own direct oracle measured against the coupled
baseline**, so the net recovery is measured directly, never derived from an additive decomposition:

| Candidate lever | Direct oracle (net recovery vs coupled baseline) |
|---|---|
| (a)-via-**stack allocation** | the existing `STACK_ALLOC_ESCAPE_FACT_SOUND` immortal-sentinel toggle (`fn_compiler.rs`, §4 as-built) on the stack-witness fixture — measures the net wall the stack path removes *with (b) held at its coupled state*, which is the real win, not the (a)-isolated alloc-count delta |
| (b)-via-**confinement/uniqueness** (0526/0528) | `CRANELISP_NONATOMIC_RC` + capture-borrow probes; atomic-vs-nonatomic RC split + HITM/cross-core line-transfer HW counters |
| scheduler-spread | `SPARK_BUDGET=0` (serial) + the depth sweep `D`; identified by the 0534 spawn-count × wall linearity (`wall ≈ serial + spawns × ~const`) — a **park/syscall signature** (99.9% scheduler, `futex`/`sched_yield`), physically orthogonal to memory traffic and cleanly separable |
| unavailable-parallelism | core-count sweep 1..nproc speedup curve + critical-path/useful-yield proxy |

Because every lever is measured by its own toggle, the non-identifiable (a)/(b) interior split is
**decision-irrelevant** — the selection reads the direct net-recovery column, not a reconstructed
per-term additive breakdown.

**Ruling 3 — the oracle set is sufficient, but its members operate at DIFFERENT granularities and
must not be conflated.** `NO_OWNERSHIP` is the **coarse all-memory-model-off** switch (the §3.4
differential oracle: byte-identical to the pre-analysis point) — it disables borrow + stack +
non-atomic-RC + reuse *together*, so its on/off delta bounds the **combined** memory-model
contribution, NOT (b) alone. The **fine per-mechanism probes** (`STACK_ALLOC_ESCAPE_FACT_SOUND`,
`CRANELISP_NONATOMIC_RC`, capture-borrow, allocator-swap) are the per-term attributors. The
attribution phase must use the coarse switch to establish the ceiling ("how much of the residual is
memory-model-addressable *at all*") and the fine probes to apportion within it — treating
`NO_OWNERSHIP` as a (b) toggle would over-attribute (b) by the whole stack/borrow contribution. With
this granularity discipline the set {serial `SPARK_BUDGET=0`, allocator-swap, `NO_OWNERSHIP` +
fine probes, depth sweep, core-count sweep, atomic/non-atomic RC split, HW HITM counters} is
**sufficient and independent enough** to attribute the residual for lever selection. The doctrine
guards (§S105 scope: wall with all counters OFF; counts from a separate run; HW counters external;
no self-defeating idle-guard) carry from S104 unchanged.

**Ruling 4 — escape∧uniqueness stack allocation IS separable from the deferred allocator co-design
(item 3), with a sharp boundary and a governing parallel caveat.** The user's reframe — stack
allocation *sidesteps* the allocator ("don't allocate" ⊥ "co-design the allocator lock") — is
**sound for the statically-sized class and correctly routes around the region-arena blocker**, but
only for that class:

- **Separable (proceed independently of the allocator co-design):** statically-sized aggregates —
  including the as-built scalar-payload ADTs (§4.1, live), a broadening to **heap-typed fields**
  (needs only a backend-local frame-exit field-release path, §4.2 — a drop-obligation design, *not*
  an allocator seam), and **fixed-size Vec/ADT buffers the backend constructs inline** rather than
  via the `runtime/vec_new` extern. A static Cranelift `explicit_slot` genuinely never calls the
  allocator, so this class is orthogonal to the S99 (a)/(b) allocator-lock co-design. The §4.4
  region-arena DEFER is blocked specifically on **extern-reached** (`alloc_with_rc`-produced)
  allocations (§4.1 gate 4) — a blocker that **does not apply** to a backend-inline static-size
  slot. The Sudoku 81-cell working grid is fixed-size; if constructed inline it is in the separable
  class.
- **NOT separable (stays region-arena/allocator-coupled, deferred):** genuinely **dynamically-sized**
  aggregates (variable-length Vecs) and **extern-reached** allocations — Cranelift static slots
  cannot size them, and redirecting the extern needs the allocator seam §4.4 defers. This class
  remains Phase-H per the §4.4 DEFER verdict.
- **Governing parallel caveat — the 0525 spark-frame decline (FIXME 0525, `ownership-codegen.md`
  §4.3 gate 5).** For the *parallel* Sudoku copy-per-guess witness, the per-branch grid is
  constructed/copied **inside a spark thunk**, and gate 5 **declines stack-alloc for any construction
  the backend relocates into a spark thunk** (the thunk frame pops at the join → the slot would
  dangle). So escape∧uniqueness stack allocation directly serves the **serial / near-serial**
  working-grid path but **does not, in increment I, fire on the sparked parallel-search branches** —
  exactly the F4-hard residual. Increment I explicitly declined the thunk-internal stack win as
  marginal-and-always-sound-to-forgo (§4.3). **The build branch must confront this:** an (a)-via-stack
  lever recovers the residual only if the residual is (a)-allocation on paths gate 5 does *not*
  decline, or if the branch additionally funds a spark-frame-aware stack path (a scope increase beyond
  the increment-I decline). This is the load-bearing reason the preparatory phase's stack-witness
  oracle must measure the *parallel* fixture, not only the serial one — the (a)-isolated fixture over-
  states the parallel recovery precisely because gate 5 blocks it.

**Ruling 5 — the preparatory phase is Principle-8-clean and interface-clean (items 4/5).** The phase
is **measurement + gated instrumentation only, no interim mechanism**: the RC atomic/non-atomic split
extends the existing H2 `RC_STATS` grammar (intrinsics-internal), the alloc counters are
intrinsics-internal, and the stack-oracle toggle **already exists** as the
`STACK_ALLOC_ESCAPE_FACT_SOUND` / `CRANELISP_NO_OWNERSHIP` switch. **No `cranelisp-types` edit and no
new C-ABI symbol** for the preparatory phase — confirmed. The codegen-time stack-slot counter
(`STACK_SLOT_HITS`) lives in `cranelisp-intrinsics`: backend tallies it while emitting a stack
allocation and the runtime `CRANELISP_RC_STATS` print reads it, so no reverse dependency arises. For the **build branches**, each selected lever is a target memory-model mechanism (stack
allocation = the spine's Q2∧Q4; density-aware depth 0535 = the S104-utilization × §3.1-contention
synthesis, composing with M-static + the structural depth bound; 0526/0528 = increment-II precision;
accept-done = no build) — all **shaped-to-be-subsumed, none a throwaway interim** (Principle 8 clean).
The one build-branch interface impact — the `MutBorrowed` ABI mode, *if* the stack branch needs
callee-mutation-through-reference — is ruled conditionally in `design/arch/ownership-inference.md` §3.6.

## 4. The inferred half — how concurrency is extracted

The pure program emits effects ordered **only by data dependencies**. The trampoline
extracts concurrency from three compile-time facts — **unchanged from today's
extraction analysis**; the async substrate (§6) changes *execution*, not *extraction*:

1. **Dataflow independence** — two effects with no shared free variable may run
   concurrently (the auto-IO independence analysis, spec §10.12.1).
2. **Token disjointness** — effects on different resource tokens run concurrently;
   effects sharing a token serialize (the `ResourceSerial` mechanism, spec §10.12.4).
   An accept loop yields a stream of *distinct* connection tokens, so different
   requests are concurrent **by construction**, with no annotation in the handler.
3. **Pool capacity** — a resource (one token) sustains at most N concurrent ops; the
   (N+1)th effect parks until one frees. **A connection-pool bound is the token's
   capacity** — `query`/`execute`/`begin` over one pool share *one* token of capacity N
   (sum in-flight ≤ N), and there is no pool code in the platform. Capacity attaches to
   the **resource (token), not the effect** — distinct tokens have independent capacity
   (the per-effect special case); a shared token is a shared pool (the DB case). One
   mechanism (§8).

Two consequences make the classic server fall out with **no `spawn`**:

- **Launch-and-continue is inferable.** In `(do (handle-conn conn) (serve listener))`,
  `handle-conn` returns `IO Unit` — its *result is unused* and its tokens are disjoint
  from the continuation. An effect whose result is discarded and whose tokens do not
  conflict with what follows may be launched and **not joined**. The accept loop fans
  out automatically; the recursion is TCO'd (spec §12.5).
- **Backpressure is a scheduler policy, not a language feature.** "Saturate but do not
  oversaturate under load" depends on dynamic resource availability — exactly the state
  the pure world correctly refuses to hold. The trampoline *is* the scheduler and holds
  that state: it does not dispatch the next `accept` until a worker / token / budget
  slot is free, parameterized by the platform-declared concurrency descriptors (§5).
  The pure loop emits `accept` eagerly and unboundedly; the scheduler throttles
  execution.

**Core saturation with responses *and* DB calls.** Blocking effects (the DB call) run
on the reactor — many in flight, consuming no core while waiting — while pure rendering
fills the CPU cores via rayon sparks. The blocking-vs-CPU split is itself inferable
(effects are potentially-blocking; pure values are CPU). Balancing the two pools to
fill the cores is the scheduler's job (§7), given the metadata — and none of it touches
the pure source.

### 4.1 The inferred-launch eligibility predicate (the sound local check)

Launch-and-continue is **inferred** (§10.12.7 step 2 requires the tokens be disjoint
from the continuation; no annotation appears in source), so the eligibility test must
be **sound, conservative, and computable without following into a user fn**. This
subsection pins the exact predicate the local bind-chain analysis applies
(`src/bind_chain_analysis.rs`, the `LaunchContinue` arm). A step OR a discarded
**bind sub-tree** ahead of a continuation is launch-eligible iff ALL of:

- **(E1) Result-discarded.** The launched binder's name is unused in the continuation
  (`!free_vars(continuation).contains(binder)`). Sufficient on its own for the
  "no one awaits the result" half (§10.12.7 step 1): if the value is never referenced,
  the value the program computes is unchanged whether the effect runs detached or
  inline. **Local; sufficient.**

- **(E2) Value-locality (the disjointness *witness*).** Every effect in the launched
  sub-tree acts on a resource token carried by a value bound **within** the sub-tree —
  transitively from the launched step's own binder (the fresh `conn` produced by
  `accept`) — and the sub-tree shares **no free variable** with the continuation. This
  is the load-bearing move: token disjointness is a **runtime** fact (runtime tokens
  are dynamic, platform-supplied at the effect site, §5/§8.1 — the compile-time
  analysis sees only scheduling *classes*, never token *values*), so it cannot be
  proven by comparing token values. It is instead **derived from value provenance**: a
  resource reachable only from a freshly-bound, non-shared value yields a fresh,
  disjoint token by construction (the accept loop's "stream of distinct connection
  tokens", §4 fact 2 — a platform trust-boundary assertion, §5). This also discharges
  the **cross-iteration / sibling** hazard: each loop iteration binds a fresh `conn`, so
  two in-flight detached handlers ride distinct tokens and cannot alias. A
  module-global resource handle (a shared DB pool) is **not** locally-bound-per-launch
  and so fails (E2) — correctly, because successive detached handlers would share its
  token; the pool's legitimate concurrency comes from the capacity-N **inferred** pool
  (§8.1) inside a joined structure, never from detachment.

- **(E3) No shared-singleton-token effect — the token-0 *refusal*.** The sub-tree must
  touch **no `Commutative` (token-0, unrestricted) effect and no `Sequential` (the
  global token-1) effect** — only `ResourceSerial`/capacity-N effects on per-value-minted
  tokens. token-0 and token-1 are **shared singletons**, not per-value-minted, so (E2)'s
  value-provenance argument cannot witness their disjointness: two strands on token 0
  (e.g. a shared-`stdout` `print`) interleave **observably**, and the trampoline's
  per-token semaphore gives **exclusion but not source-order across the detach boundary**
  (§8.2) — so a wrongly-detached shared-token sub-tree *reorders* same-token effects
  relative to sequential. A `Commutative` tag asserts order-independence of the computed
  **value**, not of the observable **side-effect stream**; for an *inferred* (un-annotated)
  detachment we take no such latitude. **The disposition is REFUSE** (decline to detach
  is always sound, §10.12.7). An **opaque user-fn call** anywhere in the sub-tree's effect
  positions is an unknown footprint and is likewise refused — which is exactly why the
  sub-tree must be **inlined down to platform leaves** for the launch to fire, and exactly
  why the check stays **local** (no interprocedural token-provenance walk).

  **Timer-leaf refinement (S96 C-fanout, FIXME 0470).** A **resource-free `sleep`
  timer** is the one non-`ResourceSerial` leaf permitted as a sub-tree effect
  *member*. A timer carries **no resource token** and produces **no observable
  side-effect stream** (unlike a token-0 shared-`stdout` `print`), so detaching it
  *as a member of a larger launched sub-tree* reorders nothing observable — the E3
  hazard (reordering a shared-token stream across the detach boundary) does not
  apply. This is what lets the inlined connection handler legally carry a `(sleep d)`
  delay step (`read → sleep → send`) and still launch as one strand. The timer is
  admitted **only as a sub-tree member, never as the single-step launch root**: a
  lone detached `sleep` is pointless, and detaching a `sleep` the continuation's
  effect depends on would run the continuation *before* the delay — so the
  single-step arm keeps refusing it (the `Callee::Sleep` classification in `src/bind_chain_analysis.rs`).
  This refines E3 without widening it to opaque user fns: `sleep` is a known,
  resource-free primitive leaf, resolved through the import chain — not an
  interprocedural footprint walk.

**Conservative default.** Any step that fails E1–E3 lowers as an ordinary `Bind`
(serial) — never wrongly detached. (E1–E3 *tighten* the pre-S96 single-step arm, whose
`class != Sequential && result-discarded` test is necessary but **not** sufficient: it
omits E2/E3 and so could wrongly detach a discarded `Commutative` effect. Folding E2/E3
into the arm is a co-landing correctness improvement.)

**Par vs launch vs Bind — the three-way disposition.** result-discarded is the **first**
discriminator. A discarded + disjoint step/sub-tree (E1–E3) is a **detached launch** and
MUST be excluded from `Par` grouping: `Par` *joins* (the continuation awaits every
branch), so folding a discarded effect into a `Par` would needlessly serialize the
continuation behind work no one awaits — defeating the fan-out. A step whose result **is**
used downstream can never launch (you must await a value you use) and is a `Par` candidate
(≥2 independent non-`Sequential` steps that join) or a `Bind`. So the grouping decision is:
(1) discarded + disjoint ⇒ `LaunchContinue` (detached, never grouped); (2) result-used +
independent + non-`Sequential` ⇒ `Par` (joined); (3) else ⇒ `Bind`. For the inlined
server sub-tree this falls out trivially: the outer step's `io_expr` is a bind *sub-tree*,
which classifies `Sequential` (its head is `bind`, not a platform effect), so it never
enters Par competition and is decided entirely in the `Sequential` arm's extended
launch-eligibility check.

### 4.1.1 Scheduling state never rides on values — the `ctx` vtable handle model (ABI v9, S97, supersedes FIXME 0482)

> **Supersedes the descriptor-representation-overhead cut.** A prior S97 ruling
> (FIXME 0482 + the Phase-2 value-header descriptor model) treated `(token, capacity)`
> as trampoline-owned representation overhead carried on the *value* (a fixed-offset
> heap-header slot, a `desc_out` out-param on `PollFn`, a `ResourceDesc` type, a
> `ResourceRole`-on-the-value notion). **That model is RETIRED** (user-ratified
> 2026-06-30, after the Wave-2 DLL-mint blocker: an opaque zero-field `Connection`
> minted in the DLL as a 24-byte object had no room for a 16-byte header slot stamped
> at `value+24`, and reserving that slot at the DLL-mint→host-alloc boundary was an
> undesigned cross-crate interface). The replacement is **simpler and dissolves the
> blocker**: scheduling state never touches the value at all — there is **no header
> slot, no `desc_out`, no `ResourceDesc`, no `AsRawFd`-style trait**.

**Scheduling state never rides on user values. It flows through a trampoline-owned
`ctx` vtable that the platform's poll-fns call** — the existing host-owned-reactor waker
(§12, the A2 model) **generalized** from "register interest" to "register interest +
acquire/release a token permit + retire a token." The model:

- **Handles are tramp-opaque, NOT user-opaque.** A resource handle (`Connection`, …) is
  an **ordinary ADT** carrying genuine program data (the fd, a peer address, say). "Opaque"
  here means **opaque to the trampoline / runtime** — *not* opaque to the user program.
  The two readers are distinct:
  - **The trampoline never introspects the handle.** This is the architectural invariant
    that lets all scheduling live in the `ctx` vtable: there is no per-ADT "token is
    field N" knowledge anywhere in the host, no resource-handle layout marking, no
    reserved slot. The trampoline passes the handle straight back to the platform's
    poll-fn; only the **platform** reads `r` out of it (the platform built the handle, so
    it knows which field is `r`).
  - **The user CAN read the handle.** It is *their* connection — its fd and peer address
    are genuine program data, and the user reads them by ordinary destructuring /
    `match` exactly as for any ADT (`(match c [(Connection fd) fd])` typechecks and yields
    the real fd). There is **no special "no user destructuring path" mechanism**, and the
    field is **not** hidden behind opacity-marking. A resource handle is `std::net::TcpStream`
    with `as_raw_fd()` *available*, not a sealed newtype — the program owns its own resource
    and may inspect it. (The earlier "opaque ADT — the type does not export a user
    destructuring path" framing conflated the two readers and is wrong; the handle is
    tramp-opaque and user-readable.)
- **The `ctx` vtable** (the generalized `HostCtx`, §12) carries, alongside the existing
  `register_readable`/`register_writable`/`register_timer` + the C-ABI waker:
  - `acquire(token, capacity, waker) -> Acquired | Parked` — ask for a permit on
    `token`'s capacity-`N` pool. `Acquired` ⇒ a permit is held; `Parked` ⇒ no permit
    free, the `waker` has been enqueued on the token's permit-wait queue and will fire
    when one releases.
  - `retire(token)` — the resource's scheduling identity is gone (its `close` ran);
    drop the token's permit pool and wake any permit-waiters to observe the gone
    resource.
  - (the three `register_*` + waker — unchanged, the A2 reactor primitives.)
- **Release is trampoline-owned, NOT a vtable call.** The platform never releases. The
  host releases a held permit automatically when the poll completes (`Ready`) **or** is
  cancelled (the future drops) — and **cancel never re-enters the poll-fn**. The
  platform expresses *intent* (`acquire`); the host owns *lifecycle* (release). This is
  why `release` is absent from the vtable: the platform could not soundly release on a
  cancel it never sees.
- **The token is a derived scheduling projection of the handle, recomputed not
  remembered.** The platform computes it in the poll-fn from the handle it holds
  (default per-resource: `token == r`; **split per-direction** — `read`/`write` project
  distinct tokens off one full-duplex handle so they do not serialize against each
  other; `token == 0` ⇒ commutative / no acquire). Because the platform recomputes the
  token each poll, **there is no separate scoreboard** mapping handle→token: the host's
  only scheduling state is the semaphore-per-token permit map (§8.1) and the reactor's
  interest table — both inherent, neither a value-side or handle-side store.

**Handle fabrication is a platform-IO concern, never a host-soundness one (ruling).**
Because the handle is user-readable (above), the obvious next question is whether the user
may *construct* one — `(Connection 999)` with an arbitrary or unowned fd — and hand it to
`read-conn`. **Ruling: this is out of scope as a language/host soundness or capability
concern; the trust boundary is the platform's syscall (the OS), and a bad/unowned fd
errors safely.** Rationale:

- **No host UB is reachable.** The trampoline never introspects the handle, so a
  fabricated handle cannot corrupt any host scheduling state by being *read* — the host
  touches no field of it. The only host scheduling state is the permit map + reactor
  interest table, and both are populated solely as a *consequence* of an `acquire` /
  `register_*` call the **platform's** poll-fn makes after projecting a token. A
  fabricated handle therefore reaches the host only through a normal `acquire(token, …)` /
  syscall path — the same path a genuine handle takes.
- **The OS is the capability checkpoint.** fds are OS capabilities; a fabricated fd is
  just an integer. The platform's `syscall(fd, NONBLOCK)` on a bad/unowned fd returns
  `EBADF` (or operates on whatever fd is actually open at that number) — the platform
  surfaces that as the effect's ordinary error outcome. There is no UB and no hang.
- **There is no intra-program privilege boundary to violate.** A single Cranelisp program
  is not a sandbox; code that already holds the program's fds (and could call a raw-fd
  leaf or FFI directly) gains *nothing* from fabricating a handle that it could not
  already do. Restricting the **constructor** would be security theatre — and would
  directly contradict the just-established user-readability of the handle. So the answer
  is **not** "restrict the constructor" (option b); it is "the syscall is the check"
  (option c), backed by "a bad fd errors safely" (option a).
- **Worst case is a scheduling nuisance, never memory unsafety.** If a fabricated token
  collides with a live resource's token, the two merely share that token's permit pool
  (exactly as full-duplex per-direction tokens and the singleton stdin token already share
  pools by design) — at most spurious backpressure or over-admission on that one pool, a
  liveness/throughput annoyance, never corruption.

**Surviving invariant (pinned):** *the handle carries no scheduling state and the host
never introspects it; all safety of fd use is enforced at the platform↔OS syscall boundary,
not by restricting handle construction or reading.* Consequently a fabricated handle can
produce a recoverable platform IO error but never host-level UB or scheduling-state
corruption.

**Uniform poll-fn skeleton.** Every poll-shape leaf has the same shape:

```
poll(state, ctx, waker):
    token = project_token(state.handle)          # platform computes from its handle
    if token != 0:
        if ctx.acquire(token, capacity, waker) == Parked:
            return Pending                        # backpressure: never start an op without a permit
    r = state.syscall(NONBLOCK)                   # the platform's `what`
    if would_block(r):
        ctx.register_<interest>(state.fd, waker)  # the host's `when`
        return Pending
    set_result(state, value_from(r))
    return Ready
```

- A **commutative** leaf (token 0) omits `acquire` entirely (no permit; the token
  never appears).
- A **one-shot** leaf (`sleep`) is the degenerate case: no handle, no token, no
  acquire — just `register_timer(deadline, waker) → Pending → Ready`.
- `acquire` returning **`Parked`** returns `Pending` **before** the syscall — an op is
  never started without a permit (this is the backpressure / pool-bound, §8). `acquire`
  is **idempotent per in-flight effect**: a re-poll (woken because the fd became ready,
  or a permit freed) calls `acquire` again, and the host — keying held permits by the
  effect's identity (the waker's data pointer) — returns `Acquired` without consuming a
  second permit. So the skeleton needs no "have I already acquired?" flag on `state`;
  the host's per-effect permit accounting makes acquire safe to re-call.

**The four leaf roles** (a static, per-effect *manifest* fact — see the layering split
below; the trampoline does **not** branch on role at runtime):

| Role | Examples | Shape |
|---|---|---|
| **Produce** | `open` / `accept` / `connect` | Acquires/registers on the **establishment** resource (the listener fd for `accept`, a fresh socket fd for `connect`); at `Ready` mints the handle ADT carrying the new `r` and returns it. During establishment there is no program handle yet, so the platform drives `acquire`/`register` on the fresh `r` it minted — the handle materializes only at `Ready`. |
| **Consume** | `read` / `write` | `state.handle` **is** the platform's own handle (it reads `r` from it); projects the (per-direction) token, acquires, does the I/O syscall. |
| **Retire** | `close` | `close(r)` syscall + `ctx.retire(r)`. Ends the resource's scheduling identity. |
| **None** | a commutative GET, `sleep` | No token (or token 0); no acquire. |

**A full open / read / write / close trace** (generic; web is the worked instance,
`r == fd`):

```
program                 trampoline (host)                 platform poll-fn
───────                 ─────────────────                 ────────────────
(open …)        ──►  drive Produce leaf  ──►  acquire(establish_tok, waker)? Acquired
                                              connect(NONBLOCK) → WouldBlock
                ◄──  Pending                ◄  register_writable(fd, waker); Pending
   … reactor wakes on writable …
                ──►  re-poll Produce      ──►  acquire(…)=Acquired (idempotent); connect done
                ◄──  Ready(Conn{r=fd})     ◄  mint Conn carrying r=fd; set_result; Ready
                     RELEASE establish permit (tramp-owned, on Ready)
(read conn)     ──►  drive Consume leaf   ──►  tok=read_tok(r);  acquire(tok,1,waker)=Acquired
                                              recv(fd,NONBLOCK) → WouldBlock
                ◄──  Pending                ◄  register_readable(fd, waker); Pending
   … reactor wakes on readable …
                ──►  re-poll Consume      ──►  acquire(tok,…)=Acquired (idempotent); recv ok
                ◄──  Ready(Request)        ◄  set_result; Ready
                     RELEASE read permit (on Ready)
(write conn r)  ──►  drive Consume leaf   ──►  tok=write_tok(r); acquire(tok,1,waker)=Acquired
                                              send(fd,NONBLOCK) ok
                ◄──  Ready(Int)            ◄  set_result; Ready
                     RELEASE write permit (on Ready)
(close conn)    ──►  drive Retire leaf    ──►  tok=read_tok(r); acquire(tok,1,waker)=Acquired
                                              close(fd); ctx.retire(read_tok); ctx.retire(write_tok)
                ◄──  Ready(Unit)           ◄  set_result; Ready
                     RELEASE close permit (on Ready)
```

If the `(read conn)` future is **cancelled** while Pending (its cancellation
context is cancelled — §9), the host drops it: it deregisters the fd-waiter from the interest table
and releases the read permit it holds — **without ever re-entering the poll-fn**.
Because the held permit and the registration are both host-tracked (keyed by the
effect's identity), cancel cleanup needs nothing from the handle and nothing from the
leaf.

**The layering split — manifest vs `ctx`.** The **manifest** carries *compile-time
facts*: is-poll-shape? (the `blocking` flag), the leaf's **role** (Produce/Consume/
Retire/None), its **capacity default**, its **serialization class** (Sequential/
Commutative/ResourceSerial) — exactly what inference E1–E3 and codegen need. The **`ctx`
vtable** carries **ALL runtime scheduling** — acquire/register/retire + waker. This is
unix/rust-stdlib-aligned: a handle is an fd; `accept` returns `(stream, addr)`; `Drop`/
`close` retires. The split is clean because no runtime scheduling datum ever needs to
live on a value: the platform recomputes it from the handle, and the host tracks permits
and registrations by effect identity.

**This strengthens E2 (§4.1) without changing it.** E2's value-locality witness — "a
resource reachable only from a freshly-bound, non-shared value yields a fresh, disjoint
token by construction" — holds because the **platform** mints `r` fresh at the Produce
leaf's `Ready` edge and projects the token from it. The disjointness proof is unchanged;
its grounding is that the conn's `r` is born fresh at `accept`. **FIXME 0478** (the
single-step launch arm admits a discarded `ResourceSerial` step without the E2
value-locality check the sub-tree arm runs) is a **compile-time inference soundness**
fix that is sound under **any** representation — it co-lands with the /int work but is
**not gated** on this model.

**Singleton resources carry a manifest-static token** (resolves FIXME 0471
structurally). A resource not minted per value (stdin) has no handle to project from; it
declares a **manifest-static** serial token — `read-line`: `{token != 0, capacity 1,
role Consume}` — and its poll-fn calls `acquire(STDIN_TOKEN, 1, waker)` on that constant.
Single-in-flight stdin is then enforced by construction (the second concurrent
`read-line` parks), with no value, no header, no special case.

**Cross-resource co-serialization is still expressible (point e — confirmed).** Two
*different* resources can be deliberately co-serialized by having both leaves' poll-fns
project the **same** token — the permit then serializes access across them. This is the
*exclusion* form of the 0482-deferred "explicit token" knob, and it remains expressible
with no ABI change (the platform controls the projection). Its *ordered* form
(source-order across two different-provenance resources) is **not** expressible via a
shared token alone — see §8.2 — and, consistent with 0482's deferral, belongs to a
separate advanced API (an explicit ordering combinator, or a threaded handle that
creates a real data dependency the inference respects) if ever wanted.

**Discrete vtable functions, not a bundled `schedule(intent)` (confirmed).** `acquire` /
`register_*` / `retire` stay **discrete** fn-pointer entries rather than one
`schedule(intent: Intent)` data object. The operations have genuinely different return
types (`acquire` → `Acquired | Parked`; the rest → unit) and different argument shapes
(fd vs deadline vs token+capacity); bundling them behind one struct-carrying call buys
nothing and adds a struct ABI (Principle 2 narrow interfaces, Principle 6 budget). The
three `register_*` are themselves the generalized `register(source, interest, waker)`
specialized by source-kind (readable-fd / writable-fd / timer) — kept discrete for the
same reason (a unified `register` would need a tagged source union for one i32-vs-u64
argument difference).

## 5. The concurrency descriptor

The platform declares, per effect, a **concurrency descriptor** — a finite, declarative
generalization of today's scheduling classes (`Sequential` / `Commutative` /
`ResourceSerial`):

| Field | Meaning | Owner | Async substrate mapping | Slice |
|---|---|---|---|---|
| **token** | what the effect conflicts on = the resource identity (0 = unrestricted) | platform (dynamic) | which `Semaphore` | 3 |
| **capacity** | the resource's safe-concurrency *ceiling* — "this token correctly sustains ≤ N concurrent ops"; exceeding it is a correctness violation | platform (trust) | number of permits on the token's `Semaphore` | 3 |
| **degree** | the *program's* chosen in-flight throttle (memory / fairness / politeness), always ≤ capacity = the backpressure threshold | program (policy) | the **existing §8.1 token-permit map**, effective permits `= min(capacity, degree)` + one **global** admission `Semaphore` (reactor-thread) | **4 (S96)** |
| **blocking?** | does it block, or yield on `WouldBlock`? — selects the worker pool (inferable) | platform | CPU pool (rayon) vs reactor routing | 6 |

**capacity vs degree — two concepts the prior `cardinality`/`global-budget` framing
conflated, split by owner (user-ratified S95).** *capacity* is a **platform** attribute
of the **resource**: the ceiling the resource correctly sustains; the platform asserts
it (the trust boundary). *degree* is a **program** attribute: the application's chosen
throttle, for policy reasons, always ≤ capacity. **Effective limit = `min(capacity,
degree)`.** S95 slice 3 handles **capacity only**; *degree* is slice 4 (backpressure /
the former "global budget").

**FIXME 0442 resolution — TWO substrate-bound mechanisms, ONE shared *concept*, NOT one
unified abstraction (/arch, S96 Phase 2; the FIXME's trigger — slice-4 design — is now
MET).** The CPU spark budget and the I/O backpressure budget bound "in-flight work of a
kind," but they share **no runtime code path** and must not be fused:

- **Over-budget action diverges irreducibly.** A CPU spark over budget **folds inline**
  on the caller (a synchronous run-to-completion fallback the backend create-gate emits);
  an I/O effect over budget **admission-parks** (an async suspension until a permit
  frees). There is no common body — a "polymorphic over-budget strategy" would be a name
  over two disjoint operations (Principle 6).
- **The two substrates forbid a shared data structure.** The CPU counter lives on the
  **multi-threaded rayon** side, so it is *necessarily* a cross-thread `AtomicIsize`
  (slice-1 `ivar_spark`); the I/O admission lives on the **single reactor thread**, so it
  is *deliberately lock-free* (the `reactor.md` §2.8 `RefCell<HashMap<token, TokenSlot>>`
  reactor-thread permit map — a ruling that exists precisely to avoid atomics). Unifying them would regress one
  substrate: atomics forced onto the lock-free reactor pool, or unsoundness on rayon.
- **Neither is orphaned (Principle 8 honoured).** The slice-1 CPU counter stays exactly
  as built — a plain counter + cap + single decision site — and its *signal* (not its
  shape) is refined later by the contention-aware gate (FIXME 0459, S97 / Phase H), which
  is a **Parallelism-axis** owner, not slice 4's. The slice-4 I/O *degree* is **not new
  admission machinery**: it is a parameter on the **existing §8.1 token-permit map**
  (effective permits `= min(capacity, degree)`), plus one **global** reactor-thread
  admission `Semaphore` that bounds total in-flight detached strands (the
  launch-and-continue fan-out memory bound, §4/§10) — and that global gate reuses the same
  `AcquirePermit`/`TokenSlot` permit-counter the per-token pool already runs. What the two
  sides genuinely share is the **permit-counter shape**, realized once per substrate, not
  a forced common type. Slice-4 /design elaborates the `min`-threading + the global gate
  against this ruling; no `cranelisp-types` edge touch (degree/budget ride the already-
  reserved, `concurrency`-gated `ConcurrencyDescriptor.global_budget` + a reactor-
  construction knob — both off the frozen public-api edge).

**Capacity is per-RESOURCE (per-token), not per-effect — sharing is the central case,
not an edge.** The DB connection pool is canonical: `query`/`execute`/`begin` are
*distinct* effects that all draw from **one** pool of N connections (sum in-flight ≤ N).
Per-effect capacity cannot express it (it would yield N+N+N). So capacity attaches to
the **token** (the resource identity); effects *reference* the token. **Distinct token ⇒
independent capacity** (the per-effect special case); **shared token ⇒ shared pool** (the
DB case) — one mechanism, no special-casing. (This is why a per-symbol carrier such as a
`got_slot`-derived token is not merely inelegant but *incorrect*: per-symbol forecloses
sharing and so violates the pool bound. It is retired — §8.)

**Capacity rides WITH the token, platform-supplied dynamically at the effect site** —
not declared statically per-effect-kind. A connection pool's size is a *config* value
(`(connect-pool url :size 16)`), known only at runtime when the pool opens — exactly when
the per-connection token is minted. So capacity travels with the token, on the node
(§8). The descriptor's *static* `token`/`capacity` fields are **defaults + documentation
+ the v6 `from_scheduling_class` bridge** only; the **live** values are platform-supplied
at the effect site.

This is the platform's entire concurrency contract: declarative, finite, evolutionary
from the auto-IO machinery — not a new subsystem. It is also a **trust boundary**,
continuous with the existing one: the compiler does not verify that a `Commutative`
effect truly has no shared state, nor that an asserted *capacity* is the resource's true
ceiling, exactly as it does not verify a `ResourceSerial` token is correct. The platform
author asserts safety; the language takes it on faith (the platform's `unsafe`).

## 6. Execution substrate — async/await over a host-owned async runtime

The load-bearing enabler is a property the language already has: **IO is reified as
data.** An `IO a` is a continuation tree — a value, not a suspended native frame.
Cranelisp code is therefore ALWAYS synchronous pure compute *between* effects: the
native stack **unwinds to the trampoline at every effect**, the continuation is a heap
value, and `call_continuation` resumes it. There is never a cranelisp native stack
frame suspended across an I/O wait.

This is what lets the substrate be plain async/await with **no hand-rolled fibers, no
stackful coroutines, no JIT stack-switching**:

> Because the continuation is a value, the trampoline can simply BE an `async fn` that
> interprets the IO tree. All awaiting lives in Rust.

The combinators and the inferred dispatch map directly onto host-runtime primitives:

| Concept | Host-runtime primitive |
|---|---|
| `timeout d io` | runtime timeout |
| `race` / `select` | `select!` |
| `Par` (inferred fork-join) | `join!` |
| cancellation | drop the future |
| launch-and-continue | spawn the handler future, don't await; `JoinSet` for supervision |
| token-capacity pool | `Semaphore(capacity)` keyed by token |
| backpressure | bounded channel / `Semaphore` |
| blocking/CPU split | reactor (I/O effects) + rayon (CPU sparks) |
| supervisor | `JoinSet`; a runtime fault on a strand ends the process (§10) |

So the work is not "build a fiber runtime"; it is **use the async runtime, provide the
inference (§4), and map the descriptors (§5) onto runtime primitives.**

**Runtime naming and gating.** The host runtime is a hand-written single-threaded
executor over a `mio` reactor (not tokio; Appendix B substrate). It is not
feature-gated: there is one ABI and one async trampoline in every mode, and
`mio`/`futures`/`rayon` are unconditionally linked (`platform-interface.md` §6.8.0 +
§6.8.0a). **The reactor is the runtime.**

**What a program without concurrent effects pays.** Each top-level drive constructs
its reactor eagerly: one `mio::Poll` (`epoll_create`) and one bridge waker (an
eventfd). A pure-blocking tree (`Pure`/`Bind`/blocking `Effect`) returns `Ready` on
the executor's first poll, so the drive returns before the reactor is ever turned: it
blocks in no `mio::poll` and spawns no thread. The two construction syscalls are the
whole runtime cost. This is the eager-cheap form, admitted as permanently valid by
`platform-interface.md` §6.8.0a: a performance position, not a correctness interim. The
no-turn property follows from the drive loop's order (the completion return precedes
the first turn); no executing check measures it. Its falsifier is a pure-blocking tree
whose first poll returns `Pending`. Binary size is a link-time cost that construction
timing does not change.

**Lazy construction is a potential refinement, not an obligation.** Deferring the
`Poll` and waker to the first `Pending` would save those two syscalls per drive.
*Trigger:* a measured per-drive construction cost that matters to a delivered
workload. *Precondition:* every source of `Pending` must force construction before it
parks, as specified in `platform-interface.md` §6.8.0a. This includes the capacity
park, whose permit-release wake also travels through the bridge waker
(`design/arch/effect-concurrency.md` §8).
A lazy form that leaves that path unforced can lose a wake. The refinement's interior belongs to `design` for intrinsics
(`design/intrinsics/reactor.md` §1, §5).

**Level-2 (the state-machine transform) is DEFERRED — trigger named, not defaulted (S98,
FIXME 0486 closed).** The reified-IO-as-data choice above makes lifetime-across-suspension a
*runtime* discipline rather than a compile-time guarantee (a deferred effect's baked args are
held alive by the runtime `EffectPoll`, BC §4b invariant 15 — not by a backend-generated frame).
The alternative — have `/backend` co-generate a per-program Rust-async-style **state machine** that
holds each suspended effect's args across its suspend points by construction, moving the
lifetime half of the trampoline into codegen — was weighed and **deferred**. Its recurrence
trigger: *a second deferred-effect lifetime bug that the reified-data model cannot localize to
the runtime.* The S98 bug #2 (the launched-`send-conn` heap corruption) was **NOT** such a
recurrence: its actual cause was a plain `/backend` codegen traversal gap
(`find_var_type_in_expr` failing to reach the `conn` argument, starving the existing
consuming-inc — FIXME 0494, fixed `5ca6ef2`, hardened `0497`), fixed within the current model by
the runtime keep-alive (`75f286d`, net-zero-inc `StateClosure` at the `EffectPoll`/`reg` seam) +
the traversal repair — **not** a failure of the reified-data lifetime model. So the evidence
*reinforces* keeping reified-IO-as-data; Level-2 is not indicated. The executor half (the reactor
owning OS handles + DLL calls) is a runtime library under **any** split, so even if Level-2 were
taken, only the interpreter/lifetime half would move — not the whole trampoline.

## 7. The two-pool model — rayon for CPU, async runtime for I/O

The two pools are the correct realization of §5's blocking/CPU split, **not accidental
complexity. They are not unifiable:**

- **rayon** = work-stealing fork-join for CPU-bound, run-to-completion sparks
  (lenient-eval; the Pillar-B apply-arg sparking).
- **the async runtime** = executor + reactor for many concurrent, mostly-waiting I/O
  futures.

Why they cannot merge:

- Putting CPU sparks on the async executor **starves the reactor** — a non-yielding CPU
  future occupies a worker thread. `spawn_blocking` is a park-on-syscall pool, wrong
  for fine-grained fork-join.
- rayon-alone has **no reactor** — nowhere for thousands of pending I/O waits to live
  without burning threads.
- thread-per-core runtimes (glommio/monoio) *do* unify, but impose a **sharded** model
  at odds with "infer + work-steal freely."

**Contention is low in the typical case.** The two pools compete for cores only under
*simultaneous* CPU+IO saturation. In the typical I/O-bound server the reactor threads
mostly park in epoll (consuming no core) while rayon computes, so real contention is
rare; balancing the two is a scheduler **policy** (§4's inherent two-pool problem), not
a structural flaw. Keep cross-pool handoffs **coarse** (at the effect→render boundary);
fine-grained CPU recursion stays inside rayon.

**De-risking — the CPU-spark path is independent of the I/O-runtime work.** Today rayon
does BOTH pure sparks and I/O `Par` (the limitation: blocking I/O ties up CPU threads).
The async split **moves I/O onto the reactor and leaves the pure-spark path on rayon
UNCHANGED.** So CPU-spark widening (pure-value sparks, apply-arg sparking — FIXME 0424)
is a rayon-side increment that can land independently of the I/O-runtime work.

**Verdict on `par-map`/`par-reduce` — no PRIMITIVE, but they ARE stdlib functions
(FIXME 0424(ii) / 0445, S93 /arch; user-ratified S93 Phase-3 review).** Two halves:

- **No explicit parallel-map/-reduce *primitive* / no new language surface.** A dedicated
  `par-map` *compiler primitive* or new syntax cuts directly against the ratified thesis
  (§1, §3): the programmer writes **zero concurrency primitives**, and parallelism is
  extracted from dataflow. Declined — and stays declined.

- **`par-map` / `par-reduce` / `par-map-reduce` ARE legitimate stdlib functions.** They are
  ordinary `.cl` library definitions that `/stdlib` writes and owns — **not** compiler
  primitives, adding **no language surface or syntax**. What makes them parallel is the
  **inferred apply-arg sparking substrate**, NOT any magic: a stdlib `par-map` is an
  ordinary `map`/`fmap` whose per-element applications spark because their apply-arguments
  are independent and individually expensive. 0424(i)'s generalization — spark independent
  apply-arguments fully — is the substrate these functions build on; once it lands, a plain
  `(map f xs)` over an expensive `f` already auto-parallelizes, and `par-map` is the
  intention-revealing, divide-and-conquer-shaped stdlib name for that behaviour (the D&C
  lifting recovers parallelism today even before the full generalization, by lifting each
  half into an independent `let`). They are **not magic primitives** — a reader can open
  the `.cl` source and see ordinary recursion + `let` independence.

The on-track inferred path is **0424(i)'s generalization** — 0424(i) (the divide-and-conquer
apply-arg shape) shipped S92, and its full-independence generalization is a rayon-side
increment. **0424 is now CLOSED (S94).** The substrate generalization that kept it open
shipped: apply-arg sparking (S92) + the dependent-binding spark (limit #2, S94 — a general
backend capability pinned by `tests/concurrency_spark.rs`) + the spark-budget create-gate;
`/stdlib` layered `par-map` / `par-reduce` / `par-map-reduce` as ordinary `.cl` functions
(`stdlib/collections/parallel.cl`, combine-in-body so they rely on §2.1 apply-arg
independence). The FIXME file was deleted; this paragraph is the historical record of the
arc.
The *(ii)-as-primitive* sub-question is **closed (declined)**. **0445 (the stdlib
divide-and-conquer interim-or-reserve question) is resolved the STDLIB-PROVIDES way:**
`/stdlib` provides `par-map`/`par-reduce`/`par-map-reduce` as ordinary `.cl` definitions
over the sparking substrate (superseding the earlier "names merely reserved / `/stdlib`
holds" disposition). `/stdlib` owns the implementation and its sprint placement.

## 8. The resource-token model under async — preserved and generalized

The extraction facts of §4 stand verbatim. Under the async substrate they map cleanly,
and **no concurrency is lost** — the available parallelism widens:

| Compile-time fact | Async execution |
|---|---|
| token-disjoint effects (independent) | separate concurrent futures — scales from ~hundreds of rayon threads to **thousands of pending futures** |
| same-token, capacity 1 (`ResourceSerial`) | `Semaphore(1)` / a sequential `await` chain |
| same-token, capacity N (new) | `Semaphore(N)` keyed by the token — the bounded pool you could not express before |
| degree (program throttle) | bounded channel / `Semaphore` — **slice 4** |
| blocking? | CPU-vs-reactor pool routing (the one **new** decision the descriptor drives) |

The bespoke "group-by-token, groups-parallel, within-group-serial" dispatcher
(`dispatch_par_branches_with_trace`) **dissolves into** "every effect acquires its
token's permit." That is a net mechanism simplification.

### 8.1 The slice-3 carrier — `(token, capacity)` dynamic on the node (the ratified seam)

> **v9 relocation (§4.1.1).** The carrier described below — `(token, capacity)` baked
> onto the IO node and read by the trampoline, which acquires the token's permit
> *around* the poll — is the v8 shape. Under the v9 ctx-vtable model the **leaf**
> computes the token (from its handle) and calls `ctx.acquire(token, capacity, waker)`
> itself; nothing is baked onto the node, and the trampoline does not acquire-around-poll
> or read any token off the node. The **permit mechanism below is unchanged** — a host
> `Semaphore(capacity)` keyed by token, `token == 0` ⇒ no acquire, the (capacity+1)th
> parks — only *who calls acquire* (the leaf, not the trampoline) and *where the token
> comes from* (the platform's projection, not a node field) move. Release stays
> trampoline-owned (on `Ready`/cancel). Read this section for the permit semantics; read
> §4.1.1 for the call-site relocation.

Capacity reaches the runtime the *same way the token already does* — **dynamically, on
the IO node, platform-supplied at the effect site** — not via a static `DefKind` field
or a synthesized per-symbol token. The mechanism is a one-field generalization of the
*existing* `ResourceSerial` carrier:

- **Today** the blocking constructor `CLIO::effect_on_resource(token, f)` bakes a dynamic
  `resource_token` onto the `IO_TAG_EFFECT` node (payload offset 16); the trampoline
  reads it (`read_resource_token`) and serializes same-token branches (`SerialGroup` =
  capacity 1).
- **Slice 3** generalizes this to carry a `(token, capacity)` **pair**: an additive
  sibling constructor `effect_on_resource_with_capacity(token, capacity, f)` appends
  `capacity` as a new node field (payload offset 32; the node widens 32 → 40 bytes,
  **append-only — no existing offset moves**, so the fn-name handle stays at offset 24).
  `effect_on_resource(token, f)` stays as `…_with_capacity(token, 1, f)` — today's
  serial-within-token. Symmetrically, an `IO_TAG_EFFECT_POLL` node reserves the same
  `(token, capacity)` slots (env or node — interior choice, §8.2), so both effect kinds
  feed one pool.
- **The trampoline keeps a `Semaphore(capacity)` keyed by token** (a host-owned
  `HashMap<token, Semaphore>`). An effect acquires its token's permit before dispatch and
  releases on completion; effects sharing a token share the semaphore; the (capacity+1)th
  **parks**. `token == 0` ⇒ no acquire (unrestricted). The slice-3 mechanism reduces to:
  *read `(token, capacity)` off the node; run a `Semaphore(capacity)` per token.*

**Consequences (the retirements this ratifies):** **no `DefKind.cardinality`/`capacity`
field, no loader lift of a static capacity, no `got_slot`-derived token, no two
token-notions.** The static descriptor `capacity`/`token` become documentation + the v6
default bridge (Sequential ⇒ token 1 / capacity 1; Commutative ⇒ token 0 / unbounded;
ResourceSerial ⇒ per-instance token / capacity 1); live values are platform-supplied.
This **removes the one `cranelisp-types` (`DefKind`) edge touch** the prior gate-(b)
verdict anticipated.

**Reconciliation rule (pinned): same token, different capacity ⇒ first-writer-wins
(the value that created the token's semaphore), and a dev-facing strand event records the
disagreement.** Rationale: capacity is a property of the *resource*, so all effects on
one token *should* assert the same N (the DB case reads N from one pool handle — they
agree by construction); a disagreement is a platform bug. An `assert`/abort is too harsh
for a trust-boundary violation that does not corrupt memory (it only mis-sizes a pool);
silently taking the max would *raise* the bound past a capacity the platform declared
unsafe. First-writer-wins is the conservative, deterministic choice (it never exceeds a
declared ceiling), and the recorded event surfaces the bug to the observability sink
([strand identity](effect-concurrency.md#11-observability-instrumenting-concurrency-written-by-nobody)) rather than hiding it. (Later, the slice-4 *degree* throttle composes by
`min(capacity, degree)` regardless.)

### 8.2 Within-token source ordering — its home moves to the inference (v9 ctx-vtable consequence)

**One invariant to carry deliberately: within-token source ordering.** A bare semaphore
gives *exclusion* but not *order*, and order is observable for same-resource effects
(e.g. log appends to one file must land in source order).

**Under the v9 ctx-vtable model the trampoline no longer sees tokens** — the platform
computes the token in its poll-fn and the host never introspects the handle (§4.1.1). So
the v8 mechanism (trampoline reads the token off the node and groups same-token effects
into an ordered `SerialGroup` sequential async block) **dissolves with the rest of the
group-by-token dispatcher** (§8): the trampoline cannot group by a token it cannot see.
This relocates where the ordering guarantee lives — and it is sound, because the
guarantee was already the inference's:

- **Capacity-1 same-resource ordering is guaranteed by the inference, not the
  trampoline.** Two effects on the **same explicit handle** share that handle as a free
  variable, so E2 value-locality refuses to make them disjoint (§4.1) — they lower to a
  serial `Bind` in source order. The permit then provides *exclusion* (a same-token
  re-entrant `acquire` parks until release); *order* comes from the bind chain. So
  capacity-1 within-token source order holds **by the inference sequencing same-handle
  effects**, exactly the cases where order is promised.
- **Capacity-N pools are an unordered bag of N slots** — the inference parallelizes
  data-independent effects (Par), the permit bounds them at N, order is **not** promised
  (unchanged from §8.2's v8 statement; the DB pool case).
- **Shared singletons (Sequential token-1, stdout) are sequenced by the inference**
  (Sequential is never Par'd; E3 refuses detaching them), so their order holds without
  trampoline grouping. Their `acquire(token-1, 1)` never contends (only one in flight)
  and is a harmless redundant safety net.

**The one thing genuinely lost is the trampoline's order-restoring safety net for
*different-provenance* effects that alias to the same token** (two handles the platform
deliberately projects onto one shared token for *ordered* co-serialization). The permit
gives them exclusion but not source-order (the inference parallelizes them — distinct
handles — and the trampoline can no longer re-sequence them). This is the *ordered* half
of the cross-resource co-serialization knob, which 0482 already deferred (§4.1.1, point
e): the *exclusion* form survives via shared-token projection; the *ordered* form, if
ever wanted, is a separate advanced API — and arguably belongs there, since an ordering
constraint is more honestly expressed as a data dependency than a hidden shared token.

The worked example: concurrent HTTP GETs draw **distinct** connection tokens → run
concurrently; serial file block reads share **one** file token of capacity 1 → serialize
in source order; a DB pool's `query`/`execute` share **one** pool token of capacity N →
run up to N concurrently, the (N+1)th parks. All behaviors are preserved/extended exactly;
only the mechanism underneath simplifies.

## 9. The control half — the combinators

The control layer is a small set of **ordinary typed functions that construct
trampoline-interpreted IO-ADT nodes** — the same mechanism class as the existing `Par`
node. They are emphatically:

- **NOT special forms.** An `IO a` is already a lazy description, so no special
  evaluation rule is needed. `bind!`/`do` remain macros that desugar to the `Bind`
  constructor; the combinators sit at the same layer as the IO constructors.
- **NOT platform effects.** They are not GOT-dispatched to a DLL. The entire control
  vocabulary lives in the runtime; **platforms never see it** — this is what keeps the
  thin-platform thesis intact even for the explicit surface.

**Minimize the irreducible primitive set.** The trampoline needs to interpret only
**`race`/`select` + structured cancellation**. Everything else is derived:

- `timeout d io = race io (sleep d)` — derivable in stdlib.
- `cancel` is **not** a standalone user combinator — it is the *consequence* of a
  cancellation context being cancelled (below). The runtime act is dropping the future.

Indicative signatures:

```
race    : IO a -> IO a -> IO a
timeout : Int -> IO a -> IO (Option a)
select  : Vec (IO a) -> IO a
```

These map directly onto the host runtime (§6): `race`/`select` → `select!`, `timeout` →
runtime timeout, cancellation → drop.

**Cancellation ownership.** `spec/10-io.md` §10.12.9 owns the rule; the architecture
commits to these consequences of it:

- **The context is fixed at execution and established only by the combinators.** The
  top-level effect runs in the root context; each `race`/`select` branch and each
  `timeout`-wrapped effect runs in a nested one. Where an `IO` value was constructed,
  function call and return, and `bind!`/`do` sequencing establish and cancel nothing.
- **Ownership is scheduling-independent.** Cancelling a context reaches every in-flight
  effect executing within it — inline, on a worker, or as a detached strand launched
  within it (§10.12.7 item 5) — and every nested context. The detached/inline choice of
  §4 changes timing and fault containment, never the owning context.
- **Ordinary completion cancels nothing and drains.** A winning branch, or a `timeout`
  that returns `Some`, leaves the strands it launched running in the enclosing
  context. When the top-level effect completes normally the drive returns only after
  every outstanding strand has finished (§10.12.7 item 6). No drain deadline exists.
- **Faults are a separate concern.** A runtime fault on a detached strand ends the
  process (§10). The supervisor does not decide when a strand is cancelled, and a
  cancellation is not a fault (`spec/10-io.md` §10.12.9).
- **No cancellation primitive is needed.** Every pattern in `spec/10-io.md` §10.12.10 is a `race` or
  `timeout` composition, so the rule adds no `cancel` function, handle, task group,
  global-cancel node or shutdown-specific runtime trigger.

This layer is **separable but committed.** Separable is an architectural property, not a
delivery one: the combinator layer is purely additive — the inferred half does not
depend on it, and it can land without disturbing the inferred half (it depends only on
launch-and-continue being present). That separability is a correctness claim and stands.
But separable ≠ optional: the combinator layer is **in scope for this track and a
committed deliverable.** The timing-control behaviors it provides — per-request timeout,
cancel-on-disconnect, graceful shutdown — are not luxuries deferred until some SLO
workload demands them; they are what makes a server survive an *uncooperative,
open-internet environment* at all. This layer is exactly how the §1 control vocabulary
("the vocabulary for an uncooperative environment at the I/O boundary") is spoken. The
explicit control half is a **committed peer** of the inferred half — that is the whole
"throughput is free; control is explicit" thesis (§1).

**Who owns each half of the two open reference patterns.** `spec/10-io.md` §10.12.10
requires cancel-on-disconnect and graceful shutdown; both are undelivered (Appendix B
limits). The seam divides the same way for both:

- **Detecting the event is a platform effect.** A disconnect watch or a shutdown signal
  reaches the program as an ordinary poll-shape effect (§10.12.10; §12.1). It adds no
  host callback, no binary-side trigger and no reactor construction knob: a signal is
  not a construction-time fact, and a `--link`ed program contains no binary to own a
  trigger (Principle 11).
- **Cancelling is the runtime's.** Platforms never see cancellation. Intrinsics owns the
  act: drop the strand, release through the race-loser path, emit `StrandCancelled`.
- **Cancel-on-disconnect lacks its platform leaf.** `race` already cancels the losing
  handler; no platform supplies the disconnect-watch effect.
- **Graceful shutdown is the `race` of the server's work against the platform's
  shutdown-signal effect** (§10.12.10). It lacks that platform leaf. Cancelling the
  raced work reaches the handlers launched within it; a strand launched outside that
  `race` is not reached by it and drains on normal completion.

Both platform leaves are pending and unscheduled; nothing here promises them.

**Each context owns the strands launched in it.** Every executed `select` branch runs
in a child cancellation context, and `race` and `timeout` reach the same branch path.
A launch spawns into the context it executes in, and a losing branch's context, when
dropped, cancels every strand launched within it and every context nested in those.
The realization is intrinsics' interior
([reactor §2.19](../intrinsics/reactor.md#219-cancellation-contexts-cancel-on-disconnect-and-graceful-shutdown))
and changed no public API, ABI, schema or language rule. Its guards are
`tests/concurrency_cancellation.rs::s124_0977_race`, `s124_0977_select` and
`s124_0977_timeout`, with their controls. Drain on normal completion is the drive
loop's; `qa` has allocated no evidence for it, and `spec/10-io.md` §10.12.7 item 6
stays uncovered.

## 10. Supervisor semantics — a detached strand has no fault policy

Launch-and-continue creates an un-joined effect with no join point to report to. A
detached strand uses the same error model as any other execution: a handler represents
expected operation failure through values, and the language has no detached-strand
failure outcome (`spec/12-runtime.md` §12.7.9). The supervisor owns the launched strands
of a drive and has no fault policy.

- **A runtime fault on a strand ends the process.** The fault kinds are runtime-owned,
  not language-level: a platform dispatch fault, or a Rust panic escaping a strand body,
  which is a runtime defect. Each ends the process from the strand's thread through the
  one terminator, and the supervisor's `catch_unwind` arm terminates rather than
  recovers ([bounded contexts](bounded-contexts.md) §4b invariant 13).
- **No per-request containment.** A server that must survive one bad request uses
  operations that report failure in their result, such as `div-i64`, which returns
  `Option`. A platform's result type carries its own failure policy
  (`spec/12-runtime.md` §12.7.6); a dispatch fault is not contained. Containment would
  need unwind tables for JIT frames and would reopen the S123 termination ruling.
- **Cancellation is not a fault.** A strand's cancellation is decided by its cancellation
  context (§9), not by the supervisor (`spec/10-io.md` §10.12.9).
- **One report.** Concurrent faults across `Par` branches, workers and strands produce one
  report; which fault it names is unspecified ([bounded contexts](bounded-contexts.md)
  §4b invariant 13).

## 11. Observability — instrumenting concurrency written by nobody

Observability is a **ratified, first-class commitment of this track**, not an optional
add-on. For *this* model it is load-bearing in a way it is not for an explicit-concurrency
system, for two independent reasons:

1. **The concurrency is invisible in the source.** The thesis is *concurrency written by
   nobody* (§1) — there is no `spawn`, no explicit task graph, nothing in the user's code
   to inspect. The parallelism, suspensions, token-parks, and cancellations never appear
   in the source. **You cannot debug what you did not write** unless the runtime surfaces
   it — an implicit-concurrency system without instrumentation is strictly *harder* to
   debug than an explicit one. The trampoline (§2) is the single point all
   effects/sparks/suspends/resumes/token-acquires/cancels flow through — the only place
   this is observable — so it must emit a structured event stream **by design**.
   Retrofitting cannot recover events that were never recorded.
2. **You cannot measure against the performance standard without it.** Core saturation,
   pool starvation, and backpressure stalls (§3, §7) are runtime-scheduler phenomena
   invisible in source; measuring them against the §3 per-workload acceptance benchmarks
   *is* observability.

**What it is — build on what exists, do not invent from scratch.** A **structured,
strand-correlated event stream emitted from the trampoline**, extending the existing
observability machinery rather than starting fresh:

- `trace` (spec §4.12) — the execution-trace keyword-node;
- `io_trace` / `IoObserver` — the IO ring-buffer + callback registration API, hosted in
  `cranelisp-intrinsics`;
- the S90 **log↔trace `turn` correlation** — the two-sink log/trace pair joined by a
  correlation id.

The single **indispensable primitive is strand identity**: a correlation id (the `turn`
id is the precedent) threaded through every suspension, spawn, and cancellation, so a
debugging user can reconstruct *"this request fanned out into these effects; this one was
cancelled by a race."* Strand-id
plumbing threads through the continuation/spawn machinery and is **expensive to
retrofit** — so it is **groundwork**: it lands *with* the async substrate, not after.

**Events the stream carries** (accrue per capability as the track lands them):

- effect **dispatched** (effect, token, blocking?/CPU, pool);
- effect **suspended** (parked on fd/reactor) and **resumed** (woken);
- spark **created** / **forced**;
- token **acquired** / **released** (pool contention);
- backpressure **admission park**;
- launch-and-continue **strand spawned** (with strand id);
- **cancellation** (race loser / timeout fired → what was cancelled).

**Scope guard — do not gold-plate.** Build the *plumbing* (trampoline event hooks +
strand id) early, because that is the expensive-to-retrofit part. Keep the *sinks*
minimal and dev-facing (REPL-visible, like `trace`). The delivered sink emits nothing
until a consumer starts recording, so an unobserved program pays one lock check per
event in every mode. No OpenTelemetry, no exporters in-track. Richer tooling (a
dev-facing strand inspector) is a later, optional consolidation, not in scope here.

## 12. Platform ABI — binary decoupling preserved via C-ABI-async (the A2 model)

The DLL/rlib boundary is preserved, upgraded from a blocking C-ABI to a **poll-based
async C-ABI (ABI v4)**. This is the second headline of the architecture. Frame it
correctly:

**Why the binary boundary exists.** The DLL/rlib exists for **deployment decoupling** —
a cranelisp user consumes a prebuilt third-party platform binary **without a Rust
toolchain and without rebuilding it.** It is **not** for language independence
(platforms are intended to be Rust). A cranelisp user needs no Rust.

**The deployment model is unchanged.** A platform ships as a directory on the platform
search path containing the binary (cdylib for REPL/`--run`, rlib for `--link`) +
bundled `.cl` modules (types, effect signatures, docstrings) + the existing exports.
The loader still: find dir → dlopen/link → read manifest → build SymbolTable → load
`.cl` types. Bundling cranelisp modules with the platform is preserved. (See §13 below: the
three-exports / GOT / manifest / schema+layout-hash model of `platform-interface.md`
carries forward.)

**The boundary stays C-ABI.** C-ABI is the only contract stable across separate
compilation — Rust has no stable ABI. Async does **not** force a Rust-ABI boundary,
because async at the bottom IS a C-ABI-able poll protocol (cf. the `async-ffi`
pattern). We upgrade the *shape* of the C-ABI from a blocking `extern "C" fn` to a
**poll-based async** one.

**A2 model (chosen): host owns the reactor; platforms are C-ABI async *leaves*.**

- The platform does the non-blocking syscall — it owns the *what* (its domain, its
  protocol).
- On `WouldBlock` it registers interest via a **host-provided C-ABI callback**: a
  `HostCtx` vtable carrying `register_readable` / `register_writable` / `register_timer`
  + a **C-ABI waker** (the C-ABI projection of `std::task::Context`). The host's single
  reactor (epoll / io_uring / kqueue) owns the *when* and re-polls.
- The platform carries **NO runtime, NO tokio** — just libc + the host callbacks.
- **Cancellation** = the host stops polling and tears down the effect's state closure through its glue. A platform has no teardown hook of its own (decision 4 below). This resolves
  the "cancel a blocking effect" problem cleanly: **we never truly block**, so nothing
  is ever stuck inside a syscall.

The platform author writes "try the syscall; if it'd block, tell the host to wake me" —
**thinner than today's blocking platform, and never learns an async concept.**
Platforms own the *what*; the host owns the *when*.

**This is an evolution of the existing ABI, not a new mechanism.** Call it **ABI v4**:

- the poll-fn lives in the **GOT** (same indirect dispatch as today);
- the manifest additionally declares each effect's concurrency descriptor (§5) and its
  poll-shape;
- sync / non-blocking effects just return `Ready` immediately — **blocking-style and
  poll-style coexist**;
- schema + layout-hash unchanged;
- the **versioned C-ABI contract IS the decoupling**: any v4 host loads any v4 platform.

**The one genuinely new designed artifact: the host-reactor C-ABI** — the `HostCtx`
vtable + the C-ABI waker. It is small, stable, and Unix-reactor-shaped. **This is the
load-bearing design surface this whole direction introduces** — everything else is
mapping existing facts onto an async substrate; this is the part that must be designed
from scratch.

**Optional fallback tier (B):** a blocking C-ABI + host `spawn_blocking`. It preserves
decoupling but gives **no real cancellation** and is thread-per-call. Acceptable only
for low-concurrency platforms; not the primary path.

### 12.1 The boundary is complete: poll-in / wake-out only — no closure-callback-into-cranelisp (S98 ruling)

**Exactly two functions cross the platform-effect boundary, and a cranelisp closure is
not one of them.** The shipped v9 ctx-vtable model (§4.1.1 — the A2 reactor, generalized)
has precisely:

- **poll-in** — the host calls the platform's `PollFn` (GOT-dispatched over a host-built
  state-closure), which returns `Ready(result)` or `Pending`. This is the *what*: the
  platform tries its non-blocking syscall.
- **wake-out** — the platform signals the host waker (the C-ABI projection of
  `std::task::Context`) through the `ctx` vtable (`register_readable`/`register_writable`/
  `register_timer` + `acquire`/`retire`). This is the *when*: the platform tells the host
  reactor to re-poll it later.

**Ruling (user, 2026-07-01): poll-in / wake-out is the COMPLETE platform-effect boundary.
There is NO closure-callback-into-cranelisp capability, by design.** A cranelisp closure
never crosses the boundary; a *continuation* is the trampoline's own suspended state
(§2, §4), held host-side — never a handle the platform holds and calls back. The platform
never re-enters cranelisp: it returns `Ready`/`Pending` and signals a waker, and the
trampoline (host-side) resumes the continuation. Three grounds:

1. **Thin, stateless platforms.** Poll-in/wake-out keeps every platform a C-ABI leaf that
   owns only its domain protocol and holds no cranelisp state. Admitting a host-mediated
   closure-call would push concurrency / state / RC / fault-propagation complexity into
   *every* platform — the Roc "cranelisp is a DSL on a platform written in a real language"
   platform-owned-loop degeneration this architecture rejects (§2, Appendix A). The reactor
   already rejects "Model B" (a platform owning its event loop and calling pure handlers)
   as a *concurrency mechanism*; this ruling closes the residual by rejecting it as a
   *capability*.

2. **The only residual — an un-invertible synchronous C dispatcher — is handled one layer
   lower.** A native library that *forces* nested synchronous re-entry within a single
   blocking call (a `qsort` comparator, an un-invertible GUI `run()` loop, a signal handler)
   is served by writing the callback **in the platform's own language (Rust)** and exposing
   only a poll-shaped effect to cranelisp. The re-entrant callback is a platform-interior
   concern; it never becomes a cranelisp-closure-across-the-C-ABI contract.

3. **The remaining sliver is economically void.** "A C library demanding a
   *cranelisp-authored* synchronous callback" forfeits the C library's speed the moment the
   comparator is cranelisp — which is the reason to reach for the C library at all. No real
   workload both needs the native library's performance and requires its inner callback to
   be cranelisp.

**Consequence.** The `HostCallbacks` table stays the host heap's surface
(`platform-interface.md` §6.6); it is **not** widened with `invoke_closure` / `rc_inc` /
`rc_dec`. Its free and release entries take a block whose count the platform has
already taken to zero, and count nothing for the platform. No `CLClosure` / `CLFn` wrapper type is introduced. The "escape hatch, build on
demand" disposition once parked against this gap is **retired**: the reactor (for
concurrency) plus Rust-side platform-interior callback wrapping (for synchronous
C-reentrancy) cover every real case. (This ruling retires the former FIXME 0407.)

## 13. The platform-interface cascade and the poll-shape Effect-node seam

§12 changes the *effect-call shape* without disturbing the three-exports deployment
model (GOT + manifest + schema and layout hash). The cascade is delivered and its
authoritative statement is `platform-interface.md` §6.8.0–§6.8.0b:

- one platform ABI; `ConcurrencyDescriptor`, `Poll`, `PollFn`, `HostCtx`, `Waker` and
  `WakerVTable` are core, ungated types, and one manifest carries every effect;
- the descriptor's `blocking` flag is the per-effect blocking-versus-poll discriminator;
- scheduling state flows through the trampoline-owned `ctx` vtable (§4.1.1), never
  through user values;
- no cargo feature selects the runtime: the reactor is always linked and is
  constructed eagerly per top-level drive (§6); a program of blocking effects never turns it.

The numeric `ABI_VERSION` and its per-version layout changes are recorded in
`crates/cranelisp-platform/src/lib.rs` rustdoc.

**S94 R1 — the backend↔intrinsics poll-shape Effect-node seam, RATIFIED.** The S93
contracts cover the platform↔host seam (the ABI-v7 `ConcurrentPlatformFn` / `HostCtx`
/ `Waker` types) but left the *runtime representation of a poll-shape Effect node*
undefined. S94 ratifies it (the canonical /dev contract lives in Appendix B §"the
ratified backend↔intrinsics poll-shape Effect-node seam"; the ABI-field consequence
is recorded in `platform-interface.md` §6.8). The four decisions:

1. **Node representation — the closure-env model (chosen over a poll-descriptor).** A
   poll-shape effect is a new `IO_TAG_EFFECT_POLL` node whose field-0 points at a
   **host-built state-closure** reusing the existing heap-closure layout
   (`[header | code_ptr | drop_glue_ptr | env…]`): `code_ptr` = the GOT-loaded
   poll-fn, `drop_glue_ptr` = the state teardown, `env` = the marshaled args + a
   result slot + leaf scratch. Chosen because it inherits RC + drop for free (the
   trampoline's existing `consume_io_tree` drop walk releases the closure and runs
   its `drop_glue_ptr`), adds **no new platform-DLL type** for state/poll/drop (the
   closure layout is an in-process contract, not a DLL-ABI one), and honours
   Principles 7 (reuse) + 20 (a callable-with-state IS a closure). A
   `#[repr(C)] PollDescriptor` was rejected: it is a new DLL-crossing struct with
   hand-rolled RC/drop and more ABI churn.
2. **State construction / arg-marshaling — backend-built, host-internal (NO
   `make_state` export).** The backend's poll-construction arm loads the poll-fn from
   the GOT and **builds the state-closure directly**, marshaling the effect's i64
   args as closure captures — the established closure-construction codegen, pointed at
   a GOT-loaded `code_ptr`. This is structurally enabled because the poll-fn is a
   *named GOT export* (not an anonymous thunk like the blocking path's DLL-built
   node), so the host has everything it needs (poll-fn address + arg values) to
   construct the node itself. The poll-fn does first-poll setup (open fd, etc.) from
   the captured args. Consequence (R1 decision rule): state construction adds **no
   platform-DLL field** — nothing to reserve.
3. **Result extraction — generic offset read (NO per-effect `ResultReader`
   fn-pointer, NO platform-DLL field).** The poll-fn writes its single i64 result
   (scalar or heap base pointer) into a reserved result slot in the state-closure
   env; the generalized `EffectPoll` reads it generically once `Poll::Ready`. The
   result location is host-known (a baked node field or a fixed env offset — the
   carrier is /design backend+int's interior choice; the env layout is a v7
   host↔platform convention governed by `ABI_VERSION`). The S93 fixture's
   `ResultReader` fn-pointer collapses to this offset read.
4. **Cancellation teardown is the host's; a platform has no hook.** The drop
   that runs is the host-side closure `drop_glue_ptr`, which releases the
   captured arguments. A leaf keeps its state in the inline env, which that
   glue covers. The `drop_state` field once reserved on `PlatformFn` for
   leaf-private heap was removed at ABI 13 (row DS-1, user ruling 2026-12-11):
   no host ever called it, so a leaf that declared it leaked. A leaf that
   needs private heap needs a new row and an ABI step. Decisions (1) to (4)
   are host-internal and add no ABI field.

## 14. Build sequencing (the implied roadmap, lightly)

The dependency order the architecture implies:

1. **descriptor (design)** — §5, the declarative contract.
2. **token-capacity pool** — `Semaphore(capacity)` keyed by token (§8); capacity is
   per-resource, platform-supplied dynamically on the node (§8.1).
3. **backpressure** — the program *degree* throttle; bounded channel / `Semaphore` (§5).
4. **launch-and-continue + supervisor** — **co-landed**, gated on backpressure so
   fan-out is bounded (§4, §10).
5. **blocking/CPU two-pool routing** — the `blocking?` descriptor drives reactor-vs-rayon
   (§7).
6. **the cancellation/choice combinator layer** — §9. A **committed slice**, separable
   and additive (it depends only on launch-and-continue being present, not on the slices
   between), but delivered, not a deferred tail. Its position in the dependency order is
   late only because it has the fewest predecessors, not because it is optional ([cancellation policy](effect-concurrency.md#9-the-control-half-the-combinators)).

**Observability is groundwork, not a sequencing step.** The observability *framework*
(§11 — trampoline event hooks + strand id) was delivered **with the async-substrate
slice**, because the strand-id plumbing
is expensive to retrofit and must thread through the continuation/spawn machinery from the
start. Each subsequent slice above then **emits its new event types** into the existing
stream (token acquire/release with the pool slice, strand spawn and completion with
slice #4, cancellation with the combinator slice). It is not its own dependency-order entry — it is
the substrate the entries instrument.

This is the **dependency order** the architecture implies. Appendix B states what is
delivered; the closed S93–S98 sprint records hold the delivery sequence.

Independent of all of the above: **pure-value spark widening** (apply-arg sparking) is a
rayon-side increment (§7 de-risking), guarded by `tests/concurrency_spark.rs`.

## 15. Where the architecture manifests

- **`bounded-contexts.md` §3 (backend)** — poll, launch and select node construction;
  GOT-indirect dispatch is unchanged.
- **`bounded-contexts.md` §4b (intrinsics)** — the single async trampoline, the reactor,
  the token pool, the admission budget, the supervisor and the strand event stream
  ([strand identity](effect-concurrency.md#11-observability-instrumenting-concurrency-written-by-nobody)). They live in the runtime crate so that a linked program, which contains no
  compiler binary, runs the same runtime. Interior: `design/intrinsics/reactor.md`.
- **`bounded-contexts.md` §5 (platform)** — the concurrency descriptor; the A2
  C-ABI-async-leaf model and the host-reactor callback contract (this document's
  sections 5 and 12): platforms own
  the *what*, the host owns the *when*.
- **`bounded-contexts.md` §6 (int)** — no language-level concurrency policy; the binary
  reaches the runtime only through the program and IO drivers.
- **Specification** — `spec/10-io.md` §10.12 owns the user-visible semantics of
  inferred concurrency, capacity, admission degree, launch, the combinators and
  cancellation; `spec/12-runtime.md` §12.7.2 owns the runtime-error surface.
- **Platform boundary** — [the platform contract](platform-interface.md) records
  the boundary cascade.

**Candidate principle, not adopted.** *"Confine mutable-state concurrency to the
interpreter; platforms are thin stateless effect vocabularies."* The S94 floor
finding (§3.1) supports it: atomic-RC and allocator contention is the parallel
bottleneck for stateful workloads. Its boundary depends on the contention-aware gate
and on which values cross threads, both suspended scope in the
[performance backlog](backlog/performance.md). It is recorded here, not under
`principles/`, because it does not bind.

The [concurrency-scheduler sequence diagram](sequences/concurrency-scheduler.mmd)
draws the trampoline, a platform leaf, the reactor and the observability sink.

## 16. Code sketch — the pure side of a web/DB API

Indicative cranelisp; the point is the **dataflow shape and where concurrency emerges**,
not exact record sugar. The programmer writes **zero concurrency primitives**. Every
comment marked `⟂` notes a place the trampoline extracts concurrency on its own.

```clojure
;; ── Thin platforms (declared, not shown) ───────────────────────────────────
;; web : listen, accept, read-request, respond
;;   accept  — ResourceSerial on the listener token; yields a FRESH conn token
;;   respond — ResourceSerial on the *connection* token
;; sql : query, execute
;;   both    — ResourceSerial on a connection-pool token of capacity N
;;             (pool size IS the token count; the platform has no pool code)
;; Neither platform knows anything about concurrency. The descriptors above
;; (§5) are all the metadata the scheduler needs.

(deftype Method [GET POST PUT DELETE])
(deftype Req  [Req Method String String])   ; (Req method path body)
(deftype Resp [Resp Int String])            ; (Resp status body)

;; ── Per-request handler: data in, effects-described out ─────────────────────
(defn handle [req]
  (match req
    (Req GET  path _)    (handle-get path)
    (Req POST _    body) (handle-post body)
    _                    (pure (Resp 405 "method not allowed"))))

(defn handle-get [path]
  (let [id (path-param path "id")]
    ;; ⟂ `user` and `orders` are data-independent and draw two DIFFERENT pool
    ;;   tokens (capacity N ≥ 2) → the two queries run concurrently.
    ;;   No annotation; the scheduler reads it off the dataflow + tokens.
    (bind! [user   (query "SELECT * FROM users  WHERE id = ?" id)
            orders (query "SELECT * FROM orders WHERE user-id = ?" id)]
      ;; ⟂ pure CPU render → eligible for lenient sparks, fills cores.
      (pure (render-user-page user orders)))))

(defn handle-post [body]
  (match (parse-user body)                     ; pure validation → Result
    (Err msg) (pure (Resp 400 msg))
    (Ok  u)   (bind! [_ (execute "INSERT INTO users (name) VALUES (?)"
                                 (user-name u))]
                (pure (Resp 201 "created")))))

;; ── Accept loop: TCO self-recursion; the trampoline fans out ────────────────
(defn handle-conn [conn]
  (bind! [req  (read-request conn)
          resp (handle req)]
    (respond conn resp)))                       ; ResourceSerial on conn token

(defn serve [listener]
  (bind! [conn (accept listener)]               ; one accept at a time (serial)
    ;; ⟂ (handle-conn conn) returns IO Unit, result unused, tokens disjoint from
    ;;   the next accept → LAUNCH-AND-CONTINUE. The loop keeps accepting; the
    ;;   scheduler throttles in-flight handlers by free-token / free-worker /
    ;;   budget availability (backpressure). No `spawn`.
    (do (handle-conn conn)
        (serve listener))))                     ; tail call → next accept

(defn main []
  (bind! [listener (listen 8080)]
    (serve listener)))
```

What the programmer expressed: a straight-line request/response and an accept loop. What
the runtime does for free, from dataflow + the platforms' concurrency descriptors: runs
the two queries concurrently, sparks the pure render across cores, overlaps many requests
as concurrent futures, bounds the DB pool at N, and applies backpressure on accept under
load. The robustness path (a per-request timeout, cancel-on-disconnect) is the *only*
thing that requires the explicit `timeout`/`race` combinator layer ([cancellation policy](effect-concurrency.md#9-the-control-half-the-combinators)) — and even that
is an in-language IO node the trampoline interprets, never a platform capability.

---

## Appendix A — Supersession note (terse)

This target **supersedes the hand-rolled-fiber framing** of the earlier
effect-concurrency write-up. That framing cast the trampoline as a bespoke fiber/task
runtime suspending stackful pure continuations, and treated the explicit control layer
as a small deferred remainder of an otherwise-inferred whole. Two corrections:

1. **Substrate.** Because IO is reified as data, no stackful machinery is needed — the
   trampoline is an `async fn` over a host-owned async runtime and all awaiting lives in
   Rust (§6). "Build a fiber runtime" becomes "use the async runtime + map descriptors
   onto its primitives."
2. **Framing.** Throughput (inferred) and control (explicit) are **complementary peers**
   (§1), not primary-plus-footnote. The control layer is irreducible and grows in
   importance with workload statefulness.

The thin-platforms thesis, the dataflow-extraction facts (§4), the resource-token model
(§8), the concurrency descriptor (§5), and the rejection of the Roc/"Model B"
platform-owned-loop degeneration all carry forward unchanged.

## Appendix B — Implementation status

### Delivered

Every slice of §14 is delivered. Interiors are owned by the documents named; this
list states only what exists.

| Capability | Where it lives |
|---|---|
| Single async trampoline over a reactor constructed eagerly per top-level drive; a tree of blocking effects drains without turning it (§6) | `cranelisp-intrinsics` `io.rs`, `reactor.rs`; `design/intrinsics/reactor.md` |
| Concurrency descriptor and poll ABI as core, ungated types in one manifest | `cranelisp-types` `scheduling.rs`; `cranelisp-platform` `lib.rs`; `platform-interface.md` §6.8.0–§6.8.0b |
| Poll-shape effect nodes (the seam below), launch and select nodes | backend `compiler/control_flow/`; `design/backend/io-trampoline.md` |
| Token-capacity pool, capacity carried on the node (§8.1) | `reactor.rs` `TokenPool` |
| Two-pool routing: blocking branches on rayon, poll-shape branches on the reactor (§7) | `io.rs` `Par` arm |
| Backpressure: the program `degree` throttle, which also sizes the global admission budget for detached strands (§5) | `reactor.rs` (`CRANELISP_DEGREE`) |
| Launch-and-continue with the supervisor (§10) | `reactor.rs`; `spec/10-io.md` §10.12.7 |
| The `race`/`select`/`timeout` combinators and cancellation of a branch's inline and worker effects and of the strands launched within it ([cancellation policy](effect-concurrency.md#9-the-control-half-the-combinators)) | `spec/10-io.md` §10.12.7–§10.12.9; `reactor.rs` `ContextOwner`; `tests/concurrency_v9_select.rs`, `tests/concurrency_cancellation.rs` |
| Strand identity and the strand event stream ([strand identity](effect-concurrency.md#11-observability-instrumenting-concurrency-written-by-nobody)) | `cranelisp-intrinsics` `strand.rs` |
| Process-ending runtime faults — a fault on a worker, `Par` branch or detached strand ends the process from that thread through the one terminator (§10) | `cranelisp-intrinsics` `panic.rs`; [bounded contexts](bounded-contexts.md) §4b invariant 13 |
| Scheduling state on the trampoline-owned `ctx` vtable, never on values (§4.1.1) | `platform-interface.md` §6.8.0b |
| Platform-effect boundary closed at poll-in / wake-out ([platform-effect boundary](effect-concurrency.md#121-the-boundary-is-complete-poll-in-wake-out-only-no-closure-callback-into-cranelisp-s98-ruling)) | `bounded-contexts.md` §5 invariant 3 |

### Limits of the delivered implementation

- **Two §10.12.10 reference patterns are undelivered** (§9 states the seam).
  Cancel-on-disconnect has its runtime half and no platform disconnect-watch effect.
  Graceful shutdown is a `race` against a shutdown-signal effect that no platform
  supplies; `CancelReason::Shutdown` has no producer. Per-request timeout is delivered
  for the wrapped effect itself.
- **No developer-facing strand inspector.** The strand sink is an in-memory buffer
  read by intrinsics unit tests. A `/strand` REPL surface is unscheduled.
- **`ConcurrencyDescriptor.global_budget` is reserved and unread.** The admission
  budget is sized by `degree`; no runtime path reads the per-effect field.
- **Computation between a strand's effects holds the reactor thread.** The executor
  is single-threaded and the Effect leaf is its only await point ("One await
  boundary" below), so a strand's code between two effects runs to its next effect
  before any other strand or continuation proceeds. Effects that wait overlap;
  computation does not. `spec/10-io.md` §10.12.7 item 1 bounds its "MUST NOT block"
  to waiting accordingly, so this is the delivered design and not a defect (user
  ruling, 2026-12-12).
  - *Consequence for servers.* While one handler computes, the server accepts no
    connection, advances no other request and answers nothing; every request's
    latency includes the computation of whichever handler holds the thread. Fan-out
    (§10) gives overlap of waiting requests only. Cancellation is delivered at an
    effect, so a `timeout` or `race` does not interrupt a computing handler before
    its next effect. A handler with long computation is a whole-server stall.
  - *Evidence.* `qa`'s control in `tests/plan/s129-evidence-delta.md` §15.2: a
    detached strand that waits does not delay the continuation, and one that
    computes delays it by the length of the computation, on the main thread. The
    exemplar server shows the same behind a long solve.
  - *What lifting it would change.* Running that computation off the reactor thread
    alters two ratified structures. The trampoline gains a second suspension
    boundary, at continuation calls, where §6 has straight-line code between
    awaits. The two-pool model (§7) changes its split: rayon carries
    run-to-completion sparks and blocking branches today, and strand continuations would need either a
    place on it or a further pool, with handoffs finer than §7's effect→render
    boundary. No such change is proposed or scheduled.
- **The contention floor stands.** §3.1 measures atomic-RC and allocator contention
  as the parallel bottleneck for stateful workloads. The cures are suspended scope in
  the [performance backlog](backlog/performance.md).

### Reactor substrate and placement

**Substrate — `mio` (reactor) + `futures` (executor), not tokio.** §6's
"tokio-or-equivalent" resolves to the *or-equivalent*:

1. The host-reactor C-ABI is **mio-shaped**. `HostCtx` is "register a raw fd and this
   waker projection", which is `mio::Registry::register` plus a waker. tokio hides its
   reactor behind `AsyncFd` and its own task waker.
2. `mio` and `futures` are two small single-purpose crates; tokio is a large runtime.
3. The C-ABI insulates platforms from the executor choice, so a later swap is local to
   the runtime crate and invisible to platforms.
4. The suspension mechanism is genuine Rust `async`/`.await`. A hand-written executor
   loop that calls `Future::poll` is not a fiber; a stackful coroutine with manual
   stack switching is, and none exists.

**Placement — the reactor lives in `cranelisp-intrinsics`, not `src/`.**

1. The C-ABI entries that drive the trampoline (`cranelisp_run_io`,
   `cranelisp_run_program`) live in intrinsics, and intrinsics cannot depend on the
   binary.
2. A `--link`ed program does not contain `src/` at run time, so a reactor hosted in
   the binary could never drive a linked program's effects.

**One await boundary.** The trampoline already unwinds to itself at every effect (the
continuation stack is explicit and heap-valued; IO is reified as data). The Effect
leaf is the await point; `Bind`, `Pure` and `call_continuation` stay synchronous
straight-line code between awaits, and CPU sparks stay on rayon.

### The ratified backend↔intrinsics poll-shape Effect-node seam (S94, R1 — the /dev contract)

The runtime representation of a poll-shape effect, shared by backend (which constructs
it) and intrinsics (which drives it). Rationale for each decision: §13 "S94 R1".

1. **Node = closure-env.** An `IO_TAG_EFFECT_POLL` node (`= 4`, homed with the other
   `IO_TAG_*` constants in `cranelisp-platform/src/lib.rs`); field 0 points at a
   **host-built state-closure** in the existing closure layout `[header(16) |
   code_ptr@16 = poll-fn | drop_glue_ptr@24 = state teardown | env@32 = result slot +
   i64 args + scratch]`. The blocking `IO_TAG_EFFECT` node is untouched: it is
   constructed only for blocking effects, and the poll node only for poll-shape
   (`blocking == 0`) effects. The backend arm is keyed on the effect's declared shape,
   not on a cargo feature.
2. **State = backend-built, host-internal.** The backend's poll-construction arm loads
   the poll-fn from `__cranelisp_got_platform_<name>` (GOT-indirect dispatch preserved;
   the load happens once at construction, baked as `code_ptr`) and builds the
   state-closure, marshaling the effect's i64 args as captures with the existing
   closure-construction codegen. There is no `make_state` platform export and no eager
   call into platform code at the effect site. The trampoline supplies
   `HostCtx`/`Waker` at poll time.
3. **Result = generic offset read.** The poll-fn writes its i64 result into the
   result slot of the state it is given; `EffectPoll` reads it at a host-known
   location on `Poll::Ready`. That state is the force's own copy of the closure's
   env, so a force starts from the constructed state and the node's closure is
   never written ([bounded contexts](bounded-contexts.md) §4b invariant 15).
4. **A platform has no teardown hook.** The drop that runs is the closure's
   `drop_glue_ptr`, run by `consume_io_tree`; the reserved `drop_state` field
   was removed at ABI 13 (row DS-1).

**The poll discriminator.** The backend keys decision (1) on
`DefKind::PlatformEffect.poll_shape: bool` (`#[serde(default)]` = `false` = blocking).
The loader sets `poll_shape = (descriptor.blocking == 0)` from the manifest entry's
`ConcurrencyDescriptor`. The full descriptor is not stored on `DefKind`; `poll_shape`
is the dispatch axis beside the `scheduling_class` conflict-domain axis. The channel is
specified in `platform-interface.md` §6.8.0.

**Trampoline.** Both node kinds flow through `run_io_trampoline_inner_async`; the
Effect arm `.await`s an `EffectPoll` for `IO_TAG_EFFECT_POLL` and forces synchronously
(no await) for `IO_TAG_EFFECT`. **What /qa can assert:** (a) a program of blocking
effects constructs no `IO_TAG_EFFECT_POLL` node and its observable output is that of
the blocking path; (b) a `declare_platform!`-emitted in-tree poll leaf, driven through
`cranelisp_run_io`, suspends and resumes on the reactor (strand
`Dispatched→Suspended→Resumed`), and two such leaves in a `Par` overlap in ≈max, not
sum, on one reactor thread; (c) the leaf's i64 result is read back correctly through
the generic offset read; (d) a `--link`ed IO program runs correctly. The reactor is
linked into it and constructed only when a poll-shape effect runs.
