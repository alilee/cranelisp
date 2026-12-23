# S126 evidence delta

> **Owner:** `qa`. **Readers:** `test`, for §6, §7, the returns of §9.3 and
> condition 23 of §11, condition 25 of §13, condition 26 of §15.4,
> condition 28 of §16.6 and the dispositions of §19.4 and §19.5;
> `sprint`, for the verdicts of §5, §6, §9, §14, §15 and §16, the carry table of §28, the residuals of
> §7.5, §14.3 and §16.8 and the handoffs of §8, §9.6, §15.8 and §16.9; `dev`, for the
> provisional cells of §9.4 and §15.3, the Mach-O completion criteria of
> §14.2, condition 27 of §16.5, the intake of §16.3, condition 29 of §17.3
> and the returns of §18.1; `design`(int) and `dev`(intrinsics), for the
> intake of §19.6; `dev`(`src/`) and `test`, for conditions 30 and 31 of
> §22; `test`, `design`(int) and `dev`(`src/`), for R-META-SPAN of §25.4
> and its revised evidence in §26;
> `arch`, for the boundary questions of §2.3 and §3.3;
> the user, through `sprint`, for the latency figures of §30.1.
> **Authority:** the [S126 sprint plan](../../sprints/archive/sprint-126.md) scope and its
> Phase 3 gate decisions; the specification as rewritten in the working tree
> ([§12.7](../../spec/12-runtime.md#127-error-model),
> [§4.12](../../spec/04-expressions.md#412-trace-expression)); the designs
> cited per condition; the [S125 closing set](s125-evidence-delta.md#315-closed).
> **Checkpoint:** `main` at `cfb2eae1`. The working tree adds uncommitted
> specification and design edits; nothing under `src/`, `crates/`, `stdlib/`,
> `platforms/` or `tests/` differs from the checkpoint.

Every observation below was made by `qa` with the debug binary built
from the checkpoint, on aarch64 Linux, in scratch directories outside the
repository. §1 to §4 were read on 2026-11-28, and §5 to §7 on 2026-12-01.
Two parts were written without a run and say so: the fixtures of conditions
13 to 15 (§7.3) and the acceptance of the reproductions (§6.3). §9 reads
`test`'s uncommitted working tree, not the checkpoint.
§11 reads `dev`'s uncommitted backend step and was written without a run.
§13 reads source, designs and test sources and was written without a run.
§14 reads `test`'s and `dev`'s uncommitted working tree.
§15 reads the uncommitted Wave 1 tree in one full run.
§16 reads the uncommitted Wave 2 tree in one full run, and a binary built
from the checkpoint's sources in a scratch directory.
§17 and §18 read the uncommitted Wave 2 tree with the load-route repairs.
§18 reads `dev`'s recorded full run and red logs, and did not repeat them.
§19 reads the uncommitted Wave 3 tree after `test`'s migration, in one full
run and probes with the binary alone.
§25 reads the uncommitted Wave 5 tree in one full run and probes with the
binary alone.
§26 reads `design/int/int.md` §7.6.5 and the test sources, with no suite
run, and probes the binary built from the working tree before the fix.
Its last addendum reads `dev`'s full run of the tree with the fix
and probes that binary.
§30 reads the working tree's debug binary, a release build of it, and
binaries built from `77103eb0` and `cfb2eae1`, in one focused run and probes.
§34 reads the tree at `c610a841` with `test`'s uncommitted cells and stamps,
in one full run and probes with that run's binary.

| § | Content |
|---|---|
| 1 | The opening suite reading and the failing set, by name |
| 2 | Attribution of 1018: `cranelisp-platform`; the blocks are freed |
| 3 | Attribution of 1067: `cranelisp-typecheck`, with two further sites |
| 4 | T-POLL-REUSE: the provisional attribution stands |
| 5 | The risk-1 measurement: pass |
| 6 | Defect intake: `substring` and the operator map, both confirmed; the reproductions accepted; the `neq-i64` lead closed |
| 7 | The evidence delta for `test`; in §7.8, the risk-2 measurement: no consumer's cost is material |
| 8 | Handoffs |
| 9 | Acceptance of the Wave 0 evidence: all 22 conditions accepted; §9.7 reads the repairs |
| 10 | Adequacy of the stack-probe change-set (row SP-1): adequate; one clause added to C-PROBE |
| 11 | Defect intake from `review` of the backend trace step: condition 23, C-REENTER, allocated; the accessor declaration stays module evidence |
| 12 | C-REENTER's reds accepted and its mechanism confirmed; twelve sandbox failures attributed to the environment; condition 24, C-TRACE-REDEF, allocated; row TR-3 read |
| 13 | Row TR-3 on a cache hit: condition 25, C-TRACE-RESTORE, allocated; the existing cached cells reach the path and do not prove the load. Intake: one intermittent failure of an intrinsics `io` module test, provisional |
| 14 | Condition 25 accepted, with its detection reading. The Mach-O loader path: module evidence on this host, for `dev`(backend); execution on macOS is a residual for the user |
| 15 | The Wave 1 close: 273 failing, each traced; conditions 7, 13, 14, 16, 23, 24 and 25 final; condition 26, C-TRACE-MARK, allocated; the `wrappers` entry count is not pinned; bands restored for §4.12.5, §4.12.6 and §12.9.1 |
| 16 | The Wave 2 close: 255 failing, each traced; **not adequate until condition 27, C-DRAIN-GEN, lands**; conditions 6 and 8 final; a call through an unset slot on a restarted REPL, attributed to the checkpoint and not to the wave; condition 28 allocated; bands restored for §12.7.5, §10.12.8's empty `select`, §10.8.1, §10.12.7 item 5 and REPL §16.2 |
| 17 | The Wave 2 close, second pass: the restart fault closed by measurement; condition 27 accepted; condition 29, C-LOAD-CLAIM, allocated; one refusal of a conforming reference taken in |
| 18 | The Wave 2 close, third pass: condition 29 rows 5 to 7 and rows G1 to G4 accepted; row 8 provisional on its fixture; the refusal of §17.2 closed; nine residuals for the user |
| 19 | Wave 3, `test`'s delivery: conditions 26 and 28 final; 103 failing, none an untraced regression; returned cells disposed; two observers admit compiler refusals; the per-`Some` allocation is the declared design; C-REENTER's balance cell is intermittently red under parallel evaluation; the `fixed=` list confirmed at 24 lines |
| 20 | Acceptance of `test`'s §19 returns: accepted, with one return; a REPL refusal was invisible to both observers |
| 21 | The Wave 3 close: adequate; condition 23 final; the band pass done; residuals for the Phase 5 checkpoint |
| 22 | Row DQ-2: condition 30, C-NO-LOAD-IN-FLIGHT, and condition 31, C-RUNNER-DRIVER, allocated; what makes R24 property 4 final |
| 23 | Row DQ-2: adequate; conditions 30 and 31 accepted; R24 property 4 final |
| 24 | The Wave 4 close (row PN-1): adequate; 78 failing, each traced; the termination re-proof accepted; condition 32, C-BACKSTOP-END, allocated; no other end-to-end fault-kind cell is owed; bands for §7.5 and §7.6; the CLIF recapture output is not retained |
| 25 | The Wave 5 close: adequate; 77 failing, each traced; condition 32 final; TM-1 and WO-1 accepted, T-1036 closed; R-META-SPAN, a stale restored location after a REPL rewrite, confirmed and allocated; the other two leads closed; the document gate is in scope and `qa`'s 276 findings are repaired; the §5.5 band. §25.12: the band pass for the operator rulings |
| 26 | R-META-SPAN under int §7.6.5's regeneration key: the cell's revised clauses, the two cells the rule flips and the one it changes silently, `dev`'s module tests with an importer leg added, and no cost measurement. §26.7: condition 33. §26.8: the fix is adequate; four reds changed by design; the S124 and 1090 guards re-homed |
| 27 | The Phase 5 residuals under the user's decision of 2026-12-03: conditions 34 to 42 for `test` and `dev`; P5-15 reads green, so group 2 has no red; P5-5 needs a ruling; P5-7 cannot be constructed; P5-13 is a conformance cell, not a self-test. Intake: a macro clause calling another module's function faults the compiler on a cache hit. P5-1 and P5-2 move to the risk register. §27.9: P5-5 reproduced under the ruling; conditions 43 and 44. §27.10: every member of a multi-function compile records the whole compile, condition 45, needing `arch`; qualified `/disasm` refuses, condition 46 |
| 28 | Severity grades and the carry table: 14 defects on 75 cells, none in the focus module; §28.6 the Phase 5 checkpoint run, the doctest intake and the band |
| 29 | Intake: a name qualified with its own module reaches that module's imports; a `cranelisp-types` resolver defect, grade C, not in the focus module; condition 47, C-QUAL-OWN-HOME |
| 30 | Phase 6b: turn latency in three cases, with no target; the hard puzzle's slowdown is the accepted `Option` cost; ACT-1114 narrowed to a retargeted census; the `Int`/`Float` lead is T-NARROW, one cell owed; intake: a file-defined constrained function displays without its constraint, grade C; the arity lead is module evidence; `trace-call-string` recorded; the band |
| 31 | Phase 6b acceptance: adequate with three items before the checkpoint; 79 failing, one an instrument flaw; two further own-module qualifier defects, A and B; the five leads |
| 32 | Phase 6b re-acceptance after the canonical-qualifier ruling: 78 failing, exactly the known guards; defects A and B fixed; the two open edges disposed; adequate |
| 33 | Phase 6b final re-acceptance after the import-only ruling: 78 failing, the same names; the import-only reds green; the `seed_specific_import` fixture defect, grade D; two probe observations routed |
| 34 | Phase 7 close: the definition/export restriction of §8.6.4 is unimplemented, grade C, `src/` provisional, carried on two reds; condition 48; the §8.6.4 band restored as partial; the 54 `fixed=` stamps verified; the closing carry is 16 defects on 80 cells |

## 1. The opening suite reading (2026-11-28)

**Verdict: the opening set is the S125 closing set. No regression.**

### 1.1 The run

- `cargo nextest run --no-run`, then `cargo nextest run --no-fail-fast`,
  once, with no other agent running tests.
- **8,447 run, 8,358 passed, 89 failed, 1 skipped, 365 s.** The S125 close
  read 8,447 run and 89 failed.
- The build was incremental (27 s): Cargo rebuilt what the checkpoint
  changed. It was not a build from an empty build directory.
- **Build warnings: none from a workspace crate.** One Cargo notice names a
  dependency, `nix v0.28.0`, for future incompatibility.
- **Duration is 91 s over the 274 s of the S125 close.** Seven cells ran
  over 60 s; `stdlib_conformance::stdlib_all_public_modules_compile_and_run`
  took 173 s. `qa` ran text searches during the run, so the figure is not a
  clean timing. The run stayed inside the eight-minute expectation.

### 1.2 Comparison with the S125 closing set

S125 recorded its set as a table of defects and cell counts, not as names.
The comparison is therefore by the identifier in each failing name or its
`// defect:` line, the method S125 used. Every count matches:

| Module | Failing | Defects (cells) | Against S125 §31 |
|---|---|---|---|
| typecheck | 68 | 1076 (15), 1075 (9), 1071 (7), 1074 (6), 1103 (6), T-0985 (6), 1080 (4), 1082 (4), 1097 (3), 1104 (3), T-NARROW (3), 1073 (2) | Same |
| intrinsics | 10 | 0977 (3), T-STACK (5), T-POLL-REUSE (2) | Same |
| Not attributed at the S125 close | 7 | 1018 (5), 1067 (2); attributed in §2 and §3 | Same |
| `src/` | 2 | 1087, 1090 | Same |
| backend | 1 | T-1036 | Same |
| Maintenance | 1 | The document gate | Same |
| **Total** | **89** | | |

- **No cell fails outside these defects,** and no defect of the S125 set
  has a cell that now passes.
- **Each focus-band red fails on its clause.** T-STACK's five fail both the
  non-signal-exit clause and the one-line-report clause. T-POLL-REUSE's two
  and 0977's three fail a stdout comparison. None fails on setup.

### 1.3 The failing set, by name

Recorded so that the next comparison is by name.

- **`citation_drift`:** `project_documents_conform_to_the_checked_in_declaration`.
- **`concurrency_cancellation`** (0977): `s124_0977_{race,select,timeout}`.
- **`constrained_file_cluster_narrowing`** (T-NARROW):
  `s125_t_narrow_file_int_use_preserves_float_{repl,run}`.
- **`exemplar_ownership_residue_s116`** (1018):
  `sudoku_warm_serial_solve_retains_nothing`.
- **`regression`** (1067): `s124_1067_{subject,uncalled}`.
- **`repl_negative`** (1080):
  `s124_1080_{float,int}_annotation_{repl,run}`.
- **`spec_03_types`** (1097):
  `s124_trait_scalar_neg_unimported_{higher_kinded_argument,parameter,return}`.
- **`spec_05_definitions`:**
  `constrained_clause_nonoverlapping_arity_dispatches_two_instantiations`
  (T-NARROW); `s124_1073_{imported,local}_subject_repl`;
  `s124_1074_subject_{forward,reverse}_{link,repl,run}`.
- **`spec_07_traits`:** `s124_1071_back_edge_{link,repl,run}`,
  `s124_1071_{dispatch,subject}_{repl,run}`;
  `s124_1076_subject_{a,b,c,d,e}_{link,repl,run}`;
  `s124_trait_spelling_{display,eq,num_constrained,num_direct,num_value,ord}_uses_impl_or_refuses`
  (1103); `s124_vec_functor_maps_builtin_vec`,
  `s124_vec_impl_{concrete,polymorphic}_applied_target_dispatches` (1104);
  `s125_0985_{float,user_float}_{link,repl,value}`.
- **`spec_08_modules`:**
  `s124_1075_polymorphic_{call,value}_{link,repl,run}`;
  `s124_declared_child_alias_graph_repl_orders_agree`,
  `s124_missing_member_alias_neg_{link,repl,run}` (1082).
- **`spec_09_macros`** (T-1036): `s125_1036_cached_written_location`.
- **`spec_10_io`:**
  `run_mode_reused_poll_leaf_in_flight_capacity_one_serialises`,
  `run_mode_reused_poll_leaf_suspends_on_each_sequential_force`
  (T-POLL-REUSE); `s124_1065_prelude_bind_{link,repl,run}` (1075);
  `s124_print_balance_{concat,literal}_{link,run}` (1018).
- **`spec_12_runtime`** (T-STACK):
  `s125_stack_exhaustion_{after_platform_print,link,macro_clause,run}_reports_runtime_panic`,
  `s125_stack_exhaustion_repl_reports_runtime_panic_without_resuming`.
- **`trace`:** `s124_1087_subject_run_first_launch`,
  `s124_1090_mixed_restore_subject`.

### 1.4 The document gate

`python3 .agents/tools/check_documents.py --root . --config standing-documents.toml`
exits 1 with 512 findings.

- **507 are `ignored-path`,** the class S125 carried (514 then).
- **Five are new and close without a repair to the gate:** `sprints/archive/sprint-126.md`
  and `standing-documents.toml` cite this document and
  [`sprints/s126-architecture-review.md`](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/sprints/s126-architecture-review.md) before either existed. `arch`'s
  packet is now in the tree, and this document resolves the other three.
- **Seven stale-exception notices** name the declaration's exceptions for an
  absent active sprint plan. They are notices, not findings; the plan
  exists while a sprint is active.

## 2. Attribution of 1018: `cranelisp-platform`

**The five cells are attributed to `cranelisp-platform`, and the defect is
not the one recorded.** The block is freed. The count the cells read does
not see the free.

### 2.1 Observed

Subject: a `main` of `(print (str-concat "a" "b"))` over `test-capture`,
no prelude, lenient evaluation off. Control:
`(bind (primitives/pure "abc") (fn [s] (print s)))`.

| Observation | Subject | Control |
|---|---|---|
| `CRANELISP_RC_STATS` | `allocs=4 deallocs=3` | `allocs=5 deallocs=5` |
| `CRANELISP_RC_TRACE`, the argument string | `alloc` only; the host emits no `dec` and no `free` for it | `alloc`, then the host's `free` |
| An allocation shim that logs every C-library `free` with its calling module | The string's block (26 bytes) is freed once, from `libcranelisp_test_capture.so` | Every traced block is freed from `cranelisp` |
| `CRANELISP_ALLOC_PARITY=1` | Aborts: `IMBALANCE — LEAK`, one "surviving live allocation" of 26 bytes | Exit 0 |

- **Linked executable:** `allocs=4 deallocs=3`, and the shim shows the one
  26-byte allocation freed before exit. The platform is linked statically
  there, so the shim cannot name the calling module.
- **Exemplar guard:** the warm `smoke.cl` solve reads `allocs=14867
  deallocs=14865`. The trace names two blocks with no host `free`, and the
  shim shows neither live at exit. `smoke.cl` prints two concatenated
  strings.

### 2.2 Mechanism

- A platform function takes over the caller's reference
  (`CLHeap::into_owned_consuming`). When the `Effect` node is freed, the
  captured `CLOwned` drops and `CLHeap::dec_rc` runs inside the platform
  crate.
- At a count of one, `dec_rc` calls `std::alloc::dealloc` itself
  (`crates/cranelisp-platform/src/lib.rs`, `CLHeap::dec_rc`). It does not
  call the host's `dealloc`, which is where the free is counted, removed
  from the debug live set and passed to the quarantine and scrub modes.
- The subject and the control differ in who holds the last reference. In
  the control the caller keeps one, so the host frees and counts.
- *Refuted if* a build whose `dec_rc` releases through the host's
  `dealloc` still reads `allocs` above `deallocs` on the subject.

### 2.3 What is and is not defective

- **Spec §12.3.1 item 1 holds on this path.** The value is freed when it
  is no longer reachable. The S124 reading, "never released", is withdrawn
  and the band is corrected.
- **The cells' condition is stricter than its authority.** They assert the
  host counter's equality. `qa` allocated that as a proxy for release, and
  the proxy does not hold when the platform crate frees.
- **A defect remains, at the boundary.** Frees made by the platform crate
  bypass the host allocator's accounting:
  1. `CRANELISP_ALLOC_PARITY` aborts a conforming program and lists a freed
     address as live.
  2. `RC_STATS`, `/mem` and every absolute balance cell under-count.
  3. The debug live set keeps a freed address, so the liveness checks that
     read it judge a reused address by a stale entry.
  4. A platform free skips quarantine and scrub.
  5. The free is correct only while the platform and the host share one
     allocator.
- **Where it entered:** the platform design.
  [Platform DLLs §2](../../design/platform/platform-dlls.md) gives the
  boundary two host callbacks, both for allocation, on the ground that
  "platform code never explicitly frees a cranelisp heap value". The
  crate's `dec_rc` frees. The same document names a parity run as the
  falsifier of a wrong capture; that run cannot tell a correct consuming
  capture from a leak.
- **Why coverage missed it:** every balance cell treated the host counter
  as the heap's ledger. No cell compared it with an allocator-level
  observation, and the capture-RC contrast tests in the platform crate
  measure reference counts, not frees.

**For `arch`:** whether the platform crate releases through the host (a
third callback, an ABI change under the public-API gate) or the ledger is
redefined to exclude platform frees. `qa` does not choose. The five cells
stay failing until then; they are no longer evidence of a leak.

**Scope reading for `sprint`:** `cranelisp-platform` is not the focus
module. The instrument it blinds, the allocator's ledger, is in
`cranelisp-intrinsics`, which is. *Clean house* applies if `arch` routes
the repair through the host callbacks.

## 3. Attribution of 1067: `cranelisp-typecheck`

**Both cells are attributed to `cranelisp-typecheck`:** inference recurses
once per nested application on the compile worker's 2 MB stack.

### 3.1 Observed

The core file of each abort was read, and the overflowed worker's frame
chain symbolised against the debug binary.

| Program | Outcome | The overflowed stack |
|---|---|---|
| `s124_1067_subject`: depth 64 | Abort | `TypeCheckEnv::infer_expr` and `infer_apply`, 57 and 56 frames; beneath them `process_cluster` on `priority-worker-0` |
| `s124_1067_uncalled`: depth 100 in an uncalled function | Abort | The same pair, 57 and 56 frames |
| Depth 64 with a type error, or an unbound name, innermost | Abort; no diagnostic | Not read |
| Depth 64 and depth 400, each followed by an unclosed `(` | `parse error … unclosed '('`, exit 1 | None: the reader completes |
| Depth 64, `RUST_MIN_STACK` at 2.4 MB, then 2.6 MB | Abort, then exit 64 | — |
| Control: depth 48 | Exit 48 | — |

- **The seam is observed, not inferred:** about 37 KB of stack per nested
  application in the debug build, and the stack is full at the 57th.
- **No later stage binds at depth 64.** With 2.6 MB the program compiles
  and runs, so every stage after inference fits in 2.6 MB at that depth.
  **Limit:** whether they fit in 2 MB was not separated; a correction of
  inference alone is not shown to turn the depth-64 cell green.
- *Refuted if* a build whose inference does not recurse per nested
  application on the worker's stack still aborts `s124_1067_subject` in
  `infer_expr`.

### 3.2 Two further sites, and a lower threshold

| Program | Outcome | The overflowed stack |
|---|---|---|
| Depth 200 | Abort | `cranelisp::expander::expand_scoped`, 178 frames: the binary's expander, in `src/` |
| A quoted form, depth 100 | Abort | `cranelisp_frontend::ast_builder::build_expr`, 175 frames |
| A quoted form, depth 14 and 16 | Abort | At depth 16: `infer_expr` and `infer_apply`, 57 and 56 frames. Depth 14 was not read |
| A quoted form, depth 12 | Exit 5 | — |

- **A quoted form aborts the debug compiler at depth 14.** Quotation
  expands each level into about four applications, so the inference
  threshold is reached at a depth a macro author writes by hand.
- **The class has three sites in three modules:** inference (about 57
  applications), the binary's expander and the frontend's builder (each
  about 175 forms). The two committed cells stop at the first.
- The release build's thresholds were not measured.

### 3.3 Scope reading

- **Typecheck is excluded from S126,** so 1067 is carried on its two cells
  to the typecheck focus. Neither attribution of this section lands in the
  focus module.
- **For `arch`:** three modules recurse on one thread whose stack size is
  set where the binary spawns its workers. A per-site correction is three
  changes; the stack's size, or a ruled nesting limit, is one decision.
- **For `spec`, open since S124:** whether the language limits the nesting
  depth of a source expression. The cells assert that depth 64 compiles;
  a ruled limit changes them to its located diagnostic.
- **The `// defect:` lines** carry
  `locus=crates/cranelisp-typecheck/src/infer.rs::infer_expr`, set by `test`
  in Wave 0. `infer_expr` and `infer_apply` are both in `infer.rs`.

## 4. T-POLL-REUSE: the provisional attribution stands

- **Both subjects fail as accepted** ([S125 §28.5](s125-evidence-delta.md#285-acceptance-of-t-poll-reuse)):
  a stdout mismatch at exit 0.
- **The recorded mechanism is still in source.** `await_poll_node` passes
  the state closure's environment to the poll function, one closure per
  node, and `platforms/poll-pool` keeps its phase in that environment's
  result slot, zero meaning unstarted. Nothing zeroes it per force.
- **It was not re-probed and stays provisional.** The refutation of
  S125 §28.2 is unchanged: a build that gives each force a zeroed slot and
  still prints `LLm`.
- **The S125-Q12 ruling does not move it.** The ruling assigns graceful
  *failure* to the platform designer. A reused leaf that skips its work is
  not a failure of the platform; it is the reuse rule of spec §10.8.1 met
  by a state convention that predates it. The seam remains `arch`'s: who
  owns per-force state, the host that builds the closure or the leaf's
  author.

## 5. The risk-1 measurement: robust `vec-set` keeps an update loop linear

**Verdict: pass. The ruling binds; [backend design §7.2](../../design/backend/backend.md#72-the-robust-vec-forms)
is built as designed.** Measured 2026-12-01 as
[backend design §7.3](../../design/backend/backend.md#73-a-uniquely-held-vectors-update-loop-stays-linear--the-measurement)
specifies, on the checkpoint's debug binary, `--run`, aarch64 Linux.

### 5.1 Programs and commands

Each program is `build` (a `vec-push` loop to length `n`), then `fill`, then
`main` returning the vector's length through `primitives/pure`. Names are
qualified `primitives/…`; nothing is imported.

| Program | `fill`'s recursive step |
|---|---|
| M0 | `(fill (vec-set v i i) (add-i64 i 1) n)` |
| M1 | `(match (Some (vec-set v i i)) [(Some w) (fill w (add-i64 i 1) n)  None (build [] 0 0)])` |
| M2 | M1 with the failure arm `None v` |

- Counters: `CRANELISP_RC_STATS=1 target/debug/cranelisp --run mK_N.cl`.
- Wall time: the same command without the variable, one run each.
- **Two departures from the design's text.** The design writes each arm in
  its own brackets, which the reader refuses (`match requires scrutinee and
  arms`); the programs use one bracket of pattern and body pairs. `main`
  returns the length as the exit status, modulo 256, because a program with
  no platform cannot print. Every run exited with `n mod 256`.

### 5.2 Counters

| Program | `n` | `reuse_hit` | `reuse_miss` | `allocs` | `deallocs` |
|---|---|---|---|---|---|
| M0 | 10,000 | 20,000 | 0 | 2 | 2 |
| M1 | 10,000 | 20,000 | **0** | 10,002 | 10,002 |
| M2 | 10,000 | 10,000 | **10,000** | 20,002 | 20,002 |
| M0 | 100,000 | 200,000 | 0 | 2 | 2 |
| M1 | 100,000 | 200,000 | 0 | 100,002 | 100,002 |
| M2 | 100,000 | 100,000 | 100,000 | 200,002 | 200,002 |
| M1 | 1,000,000 | 2,000,000 | 0 | 1,000,002 | 1,000,002 |

- **Threshold met:** M0 and M1 report `reuse_miss=0`; M2 reports `n`.
- **The emulation is not elided.** M1 allocates one node per update
  (`allocs = n + 2`), so the vector does pass through a success node and a
  match, as the built form's will.
- **The other reading is refuted.** A field binder held at count 2 at the
  next update would give M1 `n` misses.
- **The instrument detects.** M2 differs from M1 in the failure arm only and
  reads `n` misses.

### 5.3 Wall time, statistics off

| Program | 1,000 | 10,000 | 100,000 | 1,000,000 | 4,000,000 |
|---|---|---|---|---|---|
| M0 | 27 ms | 22 ms | 21 ms | 21 ms | 29 ms |
| M1 | 28 ms | 27 ms | 98 ms | 832 ms | 3,209 ms |
| M2 | 31 ms | 670 ms | 61,212 ms | — | — |

- **The design's check passes:** M1 at 100,000 takes 3.6 times its time at
  10,000, under the bound of 30.
- **That ratio alone is weak,** because start-up is about 25 ms of both
  figures. The larger sizes carry the reading: 8.5 times from 100,000 to
  1,000,000 and 3.9 times from 1,000,000 to 4,000,000, which is linear at
  about 0.8 µs per update.
- **M2 is quadratic,** 91 times from 10,000 to 100,000, so wall time also
  detects a copying loop.
- **Cost of the robust form:** one node allocated and freed per update. M0's
  loop is below the resolution of these runs.

### 5.4 Limits

- The subject is today's `vec-set` wrapped in `Some`, not the built lowering.
  Condition C-VSET-LINEAR (§7.3) repeats M1 and M2 on the built form.
- The out-of-range arm does not exist in source and was not exercised.
- One platform, one debug build, single runs. The release tier was not
  measured.

## 6. Defect intake (2026-12-01)

Both leads are confirmed defects. Each mechanism was observed with a sibling
that differs only in the claimed cause.

### 6.1 `substring` aborts the process on a byte index inside a character

**Attributed to `cranelisp-primitives`,
`string.rs::str_substring`.** Focus module; scheduled for repair in S126.

| Program (`main` returns the result's `str-len`) | `--run` |
|---|---|
| Subject: `(substring "é" 0 1)` | `SIGABRT` (134) |
| Subject: `(substring "é" 1 2)` | `SIGABRT` |
| Subject: `(substring "aé" 0 2)` | `SIGABRT` |
| Control, same string, boundary index: `(substring "é" 0 2)` | exit 2 |
| Control, clamped end: `(substring "é" 0 99)` | exit 2 |
| Control, one-byte characters: `(substring "ab" 0 1)` | exit 1 |

- **Every mode:** the first subject also aborts the linked executable and the
  REPL (exit 134; no later prompt).
- **The seam is observed.** stderr names it: `panicked at
  crates/cranelisp-primitives/src/string.rs:155:21: end byte index 1 is not a
  char boundary`, then `failed to initiate panic … aborting`. The body clamps
  byte indices and slices a `str`; the Rust panic cannot unwind through the
  extern boundary.
- **Authority:** [spec §12.7](../../spec/12-runtime.md#127-error-model). A
  primitive's failure must not crash the process. What `substring` returns
  here follows [S126-Q8](../../spec/appendix-d-open-questions.md#s126-q8-what-are-substrings-index-unit-and-utf-8-boundary-results)
  (§7.8); the abort is wrong under every reading of it.
- *Refuted if* a build whose body never slices at a non-boundary index still
  aborts a subject.
- **It is the only such site.** A search of the crate's bodies finds one
  range slice of a `str`. `char-at` uses a checked `get`.
- **Why coverage missed it:** both cited cells of the appendix A.3 row use
  one-byte characters. No string-primitive cell crosses a multi-byte
  character with an index.
- **Class:** `host-abort-in-primitive`, added to the vocabulary in the
  [tests memory](../AGENTS.md#defect-repro-notation--defect) for this defect.
  `missing-runtime-check` is defined against the removed panic sources.

**Reproduction requested from `test` (R-SUBSTR), independent of S126-Q8:**

- Subject, in Run, Link and REPL:
  `(let [r (primitives/substring "é" 0 1)] (primitives/pure 7))`. Today it
  aborts in `--run` (measured). In the REPL, the bare call followed by a
  sentinel expression.
- Clauses: the process does not end on a signal; stderr holds no `panicked
  at`; the program's own result (7, or the sentinel) is delivered.
- Control: the same program with `0 2`, which exits 7 today.
- No clause on `r`'s value or type. That clause is held (§7.8).
- `// spec:` §12.7; `// defect:` with the class above,
  `locus=crates/cranelisp-primitives/src/string.rs::str_substring`,
  `found=S126`, `owner=/dev`.

### 6.2 A global named as an operator is replaced by a primitive in value position

**Attributed to `cranelisp-backend`'s operator spelling map in
`compiler/literals.rs`.** Row PN-1 deleted the map and R-OPMAP is green
(§24.3).

Each program imports `Int` (and `String`) from `primitives`, takes no prelude
and defines the named function to return 42.

| Program | `--run` |
|---|---|
| Subject: `(defn + [:Int a :Int b] 42)`, `(let [f +] (f 10 2))` | exit **12** |
| Subject: the same with `/` | exit **5** |
| Subject: the same with `<` | exit **0** |
| Subject: `+` passed to `(defn app [f] (f 10 2))` | exit **12** |
| Subject: `(defn + [:String a :String b] 42)`, `(let [f +] (f "ab" "cd"))` | exit **224** |
| Control, called directly: `(+ 10 2)` | exit 42 |
| Control, another spelling: `plus` in place of `+`, as a value | exit 42 |

- **Every mode:** the first subject exits 12 from the linked executable, and
  the REPL shows `42` for the direct call and `12` for the value.
- **The mechanism is read at its seam.** The value-position arm tests the
  spelling against ten operators before the keyed function path and wraps
  the `Int` primitive. The results are that primitive's: 10+2, 10/2, 10<2.
- **The `String` subject adds two heap pointers.** A function with a heap
  result would return their sum as a pointer.
- **Authority:** [spec §7.5](../../spec/07-traits.md#75-operators-as-trait-methods)
  (operator symbols have no special status) and
  [§7.6](../../spec/07-traits.md#76-operators-as-first-class-values).
- *Refuted if* a build without the map still yields 12.
- **Class:** `spelling-keyed-decision`.
- **Why coverage missed it:** every operator-as-value cell takes the operator
  from a trait, which resolves before the map. No cell defines a plain
  function with an operator spelling. The variant axis is spelling by
  position (called, bound, passed).

**Reproduction requested from `test` (R-OPMAP):**

- Subject in Run, Link and REPL: the first row, expecting 42.
- One Run cell over all ten spellings, each bound as a value and expecting
  its own function's result.
- One Run cell for the `String` row, expecting 42.
- Controls: the direct call and the `plus` spelling.
- `// spec:` §7.5; a `// defect:` line of class `spelling-keyed-decision`,
  with the deleted map's function as its locus token, `found=S126` and
  `owner=/dev`.
- `spec_07_traits::operator_as_first_class_value` is the fence for the
  deletion: a trait operator as a value must still dispatch.

### 6.3 The reproductions are accepted (2026-12-01)

**Verdict: both are adequate.** Read from `tests/substring_no_abort.rs`,
the `s126_operator_global_*` cells of `tests/spec_07_traits.rs` and `test`'s
log of one run (13 run, 8 failed, 5 passed). `qa` did not run the cells; it
ran the `neq-i64` programs below.

| Reproduction | Cells | Red on its clause |
|---|---|---|
| R-SUBSTR | Run, Link and REPL subjects; three boundary controls green | Each subject: `SIGABRT`, and stderr holds `panicked at crates/cranelisp-primitives/src/string.rs:155:21` |
| R-OPMAP | Run, Link and REPL value subjects; the ten spellings; the `String` row; direct-call and `plus` controls green in three modes | Exit 12 (Run, Link), `:primitives/Int 12` (REPL); the `String` row exits 80, a sum of two addresses |

- No cell fails on setup, and each carries its `// spec:` and `// defect:`
  lines as requested.
- **The `!=` spelling is part of R-OPMAP, not a separate defect.** It fails
  at compile time: `operator-as-value: no GOT slot for primitive 'neq-i64'`.
  The diagnostic's own prefix names the map's path, and the map's entry for
  `!=` is `neq-i64` in source. The decision is the same one, keyed on the
  spelling; its face here is a refusal of a conforming program in place of a
  wrong value. The ten-spellings cell already holds it as a failure against
  42, so the cell needs no change, and the map's deletion clears it.
- **The `neq-i64` lead is closed: there is no second defect.** Measured on
  `--run` without a prelude, except the last row:

  | Program | Outcome |
  |---|---|
  | Subject: `(let [f primitives/neq-i64] (f 10 2))` | Refused: `module 'primitives' has no member 'neq-i64'` |
  | Sibling, called directly: `(primitives/neq-i64 10 2)` | The same refusal |
  | Sibling, another primitive as a value: `eq-i64`, `lt-i64` and `add-i64` bound by `let`; `eq-i64` passed to a function | Exit 0, 0, 12 and 0: each correct |
  | The trait operator under the `test-standard` prelude: `(let [f !=] (f 10 2))`, `!=` passed to a function, `(!= 10 2)` | True in each |

  - `neq-i64` is not a member of `primitives`. Its row has a wrapper and no
    table entry or slot, by design (the harvest-only rows of the
    [primitives memory](../../crates/cranelisp-primitives/AGENTS.md)), and
    appendix A.3 lists no such function. Refusing the name is conforming.
  - The refusal does not depend on position, and a primitive that is a
    member is taken as a value correctly. Both siblings refute "a primitive
    taken as a value by its own name is refused".
  - The `no GOT slot` refusal above is therefore the map's alone: its `!=`
    entry names a row that has no slot. The attribution of §6.2 stands, and
    the map's deletion clears it.
- **R-SUBSTR needs no re-spelling under S126-Q9.** Its cells call
  `substring` with `0 1` and `0 2`. Under `(substring x from n)` both still
  compile and mean the first one and two scalars, and the cells assert only
  that the process completes. `test` restates the controls' comment, which
  calls index 2 a byte boundary: it is a length that runs past the end.
  Values are C-SUBSTR's (§7.3, 19).

## 7. The evidence delta for `test`

Authority: the specification as rewritten in the working tree, the
[Phase 3 gate decisions](../../sprints/archive/sprint-126.md), and the designs cited per
condition. Nothing in this section is in source except where a row says so.

### 7.1 Decisions that shape the migration

- **No fixture turns a failure into a value.** A caller that maps `None` to a
  plausible default hides the failures the ruling exposes. A migrated test
  matches the result and gives the failure arm an exit value or text that no
  success produces. This is the first thing `qa` reads at acceptance.
- **The fixture preludes' `Num` loses `/`.**
  `tests/fixtures/preludes/test-standard.cl` and `tests/fixtures/prelude.cl`
  define `Num Int`'s `/` as `div-i64`, whose result is now `(Option Int)`. A
  total `/` would need a default. Three test files use the operator; they
  call `div-i64` or `div-f64` and match.
- **A traced division is a frame.** `div-i64` is reached through its slot, so
  a trace records `primitives/div-i64` per division
  ([backend design §7.1](../../design/backend/backend.md#71-division-one-realisation-through-its-slot)).
  One trace cell divides today, and it is retired (§7.2). A migrated trace
  fixture that gains a division gains a frame.
- **Balance cells are marginal pairs** ([tests memory](../AGENTS.md#allocator-balance-is-measured-marginally-never-absolutely)).

### 7.2 The walk: what happens to the cells the rewrite touched

`test` walks the `// spec:` backlinks of every row marked
`[Uncovered S126 — was …]` and applies one rule per cell. The census is by
assertion, from a text search and so approximate: 76 cells in 16 files name
the removed category's text or helpers (`spec_12_runtime` 42, `spec_10_io` 6,
`panic_streams` 5, `spec_06_pattern_matching` 5).

| The cell asserts | Disposition |
|---|---|
| A panic report, its format, its exit status, one-report-among-two, or "no caller resumes" (§12.7.2, §12.7.4, §12.7.5, §12.7.8 as they were) | **Retired.** The category is gone. The `callee_*_panic_*` family pinned the propagation protocol of closed ACT-1040; C-VGET and C-VSET-NONE now cover its heap-consumer fixtures as values |
| A zero divisor, `Int.MIN / -1`, or an out-of-range index | **Rewritten** to the robust result (C-DIV, C-VGET, C-VSET-NONE) |
| An in-range or wrapping control | **Kept** as a value cell, migrated to match the result |
| `checked-quot` | Retired; C-DIV-GONE replaces the pair |
| Concurrent-panic policy: `apply_arg_*panic*`, `dependent_spark_*panic*`, `lenient_binding_panic_*`, `auto_io_par_branch_panic_*` | **Retired.** Their non-panicking twins stay. No replacement: a failure value in a sparked argument is an ordinary result, already covered by the twins' parity |
| Detached-strand panic: `detached_faulting_effect_exits_the_process`, `web_handler_fault_ends_server_process` | Retired. `launch_and_continue_runs_concurrently_launcher_does_not_await` stays |
| `panic_streams` (5) | The three ordering cells are retired with the report they order. The no-panic control and the checker's self-test go with them |
| Empty `select` raising or exiting (4 in `concurrency_v9_select`) | Rewritten to C-SELECT-EMPTY |
| Nested trace raising (`trace_nested_dynamic_…`, `trace_nested_lexical_…`); `trace_panic_unwind_does_not_stick_guard` | The first two are rewritten to C-NEST. The third is retired |
| `runtime_error_during_expansion_clean_report` | Rewritten to C-MACRO-DIV |
| Test-runner panic cells (`panicking_test_…`, `two_panicking_tests_…`, `mistyped_test_warns_once_beside_panicking_test`, `discover_tests_direct_run_stops_at_panicking_test`) | Rewritten to C-CHILD and C-DISCOVER |
| T-STACK's five and their control | Retargeted to C-STACK |
| The *absence* of `runtime panic` or `match failed` as a wrong-outcome detector (for example `imported_bare_nullary_ctor_match_compiles_to_tag_not_closure`) | **Kept; the absence clause is replaced.** After PN-1 the text cannot occur, so the clause is vacuous. The cell asserts its value and a normal exit, which a trap fails |
| `pattern_non_exhaustive_match_on_adt_neg` | Kept as the compile-time refusal of spec §6.5.1; any runtime `match failed` clause is removed |
| The dispatch-fault cells of `platform_errors` | Reclassified; §7.4 |
| Library trace coverage (`s124_1039_lib_neg_caller_frames_*`, `s124_1086_*`) | **Kept unchanged; restated.** §7.3, C-LIB-COV |

`test` returns the walk as a table of cell, rule applied and replacement, so
`qa` can read each retirement against this list.

### 7.3 Conditions, ranked by harm

All are acceptance evidence unless a row says otherwise. Language-semantics
cells run in Run, Link and REPL. Each is red until its change lands, except
where "green today" is stated.

**1. C-VSET-NONE — a failed `vec-set` discharges what it was given.**
[§12.7.2.1](../../spec/12-runtime.md#12721-panic-sources), §12.3.3.

- Harm: a wild write past the buffer, a leak, or a double release.
- Wrong implementations: writing before testing the index; `None` that leaks
  the vector or the new element; `None` that releases a shared vector's
  buffer while another holder reads it; an index equal to the length
  accepted; a negative index read as unsigned on one arm only.
- Fixture: a `(Vec String)` and a `String` element built at run time;
  indices −1, the length and the length plus one, at least one computed at
  run time; the vector held once, and held twice with the other holder read
  after the `None`.
- Seam: the exit value from the `None` arm, the other holder's element
  value, and a marginal pair against the in-range twin.

**2. C-VGET — `vec-get` returns a node that owns its element.**
§12.7.2.1; [primitives design §5](../../design/primitives/primitives.md#5-test-strategy).

- Harm: use after free, or a release of a word that is not a pointer.
- Wrong implementations: a `Some` holding an uncounted element; the vector
  released before the element is duplicated; `None` that leaks the vector;
  the length accepted as an index; a nullary-tag element released as a
  pointer.
- Fixture: element types `Int`, `String`, `(Vec Int)` and `(Option Int)`
  holding `None`; the element used after the vector's last use; indices −1,
  0, the last and the length.
- Variants: a direct call, the primitive bound as a value, and a partial
  application, because the three reach one core through different wrappers.
- Seam: the exit value and a marginal pair per counted element type.

**3. C-DIV — `div-i64` is one operation with an `Option` result.**
§12.7.2.1, [§12.7.3](../../spec/12-runtime.md#1273-arithmetic-policy),
appendix A.3.

- Harm: a bare quotient read as a node pointer; a hardware trap on one
  target.
- Wrong implementations: an inline division left on one call shape;
  `Int.MIN / -1` trapping, or wrapping to `Some`; a wrong `Some` tag, which
  reads every success as `None`; rounding toward negative infinity.
- Fixture: (7, 2) → `Some 3`; (−7, 2) → `Some -3`; (5, 0) → `None`;
  (`Int.MIN`, −1) → `None`; (`Int.MIN`, 1) → `Some Int.MIN`;
  (`Int.MIN`+1, −1) → `Some Int.MAX`. Operands computed at run time.
- Variants: a direct call, a value, a partial application.
- Seam: a matched `Some` and `None` in each mode, and the REPL's display of
  the result with its type.

**4. C-VSET-LINEAR — the measured loop, on the built form.**
§5; backend design §7.3.

- Wrong implementation: a success node that holds the vector at count 2
  when the arm runs.
- Fixture: §5.1's M1 with the robust `vec-set` in place of the `Some`
  wrapper, `n` = 10,000. Twin: M2's failure arm.
- Seam: `reuse_miss` is 0 for M1 and at least `n` for M2. No wall-time
  clause.

**5. C-VSET-SOME — a successful `vec-set` is a pure update.** §12.3.3.

- Rewrites `vec_set_cow_preserves_original`: with two holders the original
  is unchanged and the result differs at the index; with one holder the
  result is correct. Marginal pair.

**6. C-STACK — stack exhaustion names its cause.**
[§12.7.5](../../spec/12-runtime.md#1275-error-message-format);
[process lifecycle §1.9](../../design/intrinsics/process-lifecycle.md#19-stack-exhaustion-row-sd-1).

- T-STACK's five subjects: Run, Link, REPL, a macro clause, and after a
  platform print. The shallow control stands.
- Clauses: stderr holds the line `error: stack exhausted` exactly once (the
  design's text; the specification requires only that the cause is named);
  the process ends on a signal or a non-zero status; stderr holds no
  `runtime panic`.
- Wrong implementations: the Rust runtime's two-line `has overflowed its
  stack` forwarded as the report (today, in the compiler process); a silent
  signal death (today, the linked executable); the line written twice by two
  threads.
- Removed clauses, for want of authority: an ending that is not a signal; no
  later REPL prompt; the earlier print's presence, which the handler may
  lose.
- Class: acceptance of a SHOULD in the five modes the design commits to.

**7. C-NEST — a trace form entered inside an active trace is unrecorded.**
[§4.12.5, §4.12.6](../../spec/04-expressions.md#4125-nested-trace).

- Wrong implementations: the process ends (today: `nested trace is not
  supported`); the inner root is `::skipped::` with an empty result (source,
  ACT-1110); the inner form records its own tree; the inner form's restore
  ends the outer recording; the inner body runs twice or not at all.
- Fixtures: lexical, `(trace (name (trace (id 7))))`; through a call, a
  function that binds `(trace (id a))`, reads its `name`, `result` and
  `children`, then calls `id` again.
- Clauses: the inner root is `::untraced::` with no parameters and no
  children; its result is the body's value in display form, with a `String`
  body as one fixture; the outer root is `::trace::`; the outer tree holds
  each call of `id` exactly once, including the one inside the inner form
  and the one after it.
- Seam: the `Trace` value's fields, and a marginal pair for the `String`
  body against the same program without the inner form.

**8. C-SELECT-EMPTY — an empty `select` never completes and is cancellable.**
[§10.12.8](../../spec/10-io.md#10128-structured-control-combinators--race--select--timeout).

- Wrong implementations: a raise (today); completing with a null or zero
  value; a loser that is not cancelled, so the process waits for ever.
- Fixture: `(select [(select []) (bind (sleep 200) …pure 7…)])` at result
  types `Int` and `String`. The program completes with the other branch's
  value and exits.
- A top-level empty `select` has no cell: it never ends, and its diagnostic
  is carried by ACT-1118.

**9. C-CHILD — a test child that ends abnormally fails one test and no more.**
[REPL §16.2](../../repl/spec/16-test-discovery.md).

- Fixture: three tests of which the second exhausts the stack; then two
  such tests among four.
- Clauses, for `/run-tests`, `/run-all-tests` and `--test`: the interrupted
  test reads `FAILED: test process was killed by signal N`, with `N` a
  number; every other test has exactly one result line; the summary counts
  match; the REPL evaluates a later expression; the output holds no
  `PANIC:`.
- Wrong implementations: a completed test run again in the fresh child; the
  remaining tests dropped; the parent ending with the child.
- Not allocated end to end: the non-zero-status reason (a residual, §7.5)
  and relay order. Both are module rows of `src/`'s runner, which exist for
  classification.

**10. C-DIV-TRACE — a traced division is recorded.**
[§4.12.3](../../spec/04-expressions.md#4123-what-is-traced).

- A traced function that divides has a `primitives/div-i64` child with both
  arguments and the result in display form. Wrong implementation: an inline
  path that survives under a trace.

**11. C-LIB-COV — a library form follows the ordinary coverage rule.**
§4.12.3. **Green today.**

- The nine cited cells stand without edit. Each passes a function of a
  module the library does not import, so under the new rule its frames are
  outside the form's coverage, as they were under the removed rule. `test`
  restates their comments.
- One twin is added: the caller passes the library's own function. `qa`
  measured it on the checkpoint: the frame is recorded (two frames against
  one). It rejects an implementation of the removed rule.

**12. Small rows.**

| Condition | Authority | Cell |
|---|---|---|
| C-DIV-GONE | §12.7.3 | `checked-quot` is unbound in every mode |
| C-MACRO-DIV | §9.9.4 | A macro clause that divides by zero expands by its `None` arm; no compile error names a runtime error |
| C-DISCOVER | REPL §16.5 | A direct run over `discover-tests` in which one test returns `(Some reason)` from a failed division invokes every later callable |
| C-NO-RAISE | §12.7.7 | `panic`, `error`, `throw` and `raise` are unbound without a prelude. Green today; the row has had no witness since S18 |

**13. C-FOREIGN — a trace form entered on another thread is unrecorded.**
§4.12.5, §4.12.6;
[trace runtime §7.2](../../design/intrinsics/trace-runtime.md#72-begin-decides-once).
Ranked with condition 7.

- Harm: two threads write one trace stack, or the process ends.
- Wrong implementations: the second form takes its own recording; its calls
  appear in the active tree; its root is `::skipped::` with an empty result
  (source); the process ends.
- Fixture properties:
  1. Two trace forms, A and B, whose bodies run on different threads at the
     same time. `test` chooses the construct, for example sibling lenient
     bindings or two branches of an IO combinator, with at least two workers.
  2. A's body runs far longer than the delay before B starts; the margin is
     at least ten times.
  3. A's body and B's body call different functions, so a frame names its
     form.
  4. B's body yields a `String`.
- Clauses: exactly one root is `::trace::` and the other is `::untraced::`
  with no parameters and no children; the unrecorded root's result is its
  body's value in display form; the recorded tree holds every call of its own
  body and no call of the other's; both forms' values are correct.
- **The cell cannot pass without the overlap.** A body runs to completion on
  its thread, so an unrecorded root shows that the other form was active on
  another thread. If the forms do not overlap, both roots read `::trace::`
  and the cell fails.

**14. C-Q18 — a form inside an unrecorded form stays unrecorded after the
active trace ends.** §4.12.5, second paragraph (S124-Q18). Ranked with
condition 7.

- Wrong implementation: the inner form finds the role free and records, so
  an unrecorded root encloses a recorded tree.
- Fixture: C-FOREIGN's two threads. B's body does work that outlasts A, then
  evaluates an inner form C as its last act. After B returns, the same
  thread evaluates a third form D.
- Clauses: A is `::trace::`; B and C are `::untraced::`; D is `::trace::`
  and holds its body's calls, which is the control of trace runtime §5's
  row.
- **Witness clause, from the roots' `nanos`:** B's elapsed time less C's
  exceeds A's. B began while A held the role, so C then began after A ended.
  Without this clause a slow A would let the cell pass with A still active,
  which condition 7 already covers.

**15. C-ALLOC — a failed allocation names its cause.** §12.7.5;
[process lifecycle §1.10](../../design/intrinsics/process-lifecycle.md#110-allocation-failure).
Ranked after condition 6. Acceptance of a SHOULD, in the modes the design
commits to. **Expected green; not observed.**

- Wrong implementations: a null result written through, so the process dies
  on `SIGSEGV` with no line; a line with no cause.
- Fixture properties:
  1. The harness bounds the child's address space (`RLIMIT_AS`, set between
     fork and exec) on the process that runs the program: the compiler
     process under `--run`, the linked executable alone under Link. The
     builder has no such method; `test` adds one.
  2. Subject: a `String` doubled by `str-concat` forty times, so its last
     requests exceed any limit the suite would set.
  3. Control: the same program with twenty doublings under the same limit
     exits with its own status. It shows that the limit does not stop
     start-up, compilation or thread creation.
  4. The limit exceeds the control's need by at most 256 MB, which bounds
     what the subject touches. `test` reports the limit per mode.
  5. Linux only. Where the limit is not enforced the cell is not built.
- Clauses: stderr holds exactly one line that names the failed allocation
  (the design's text is `memory allocation of N bytes failed`; the
  specification requires only the cause); the process ends on a signal or a
  non-zero status; the signal is not `SIGKILL`, which would be the operating
  system's kill and outside §12.7.5.
- Modes: Run and Link. The REPL shares the compiler process and its
  allocation-error path with Run.
- **Limits.** One funnel of the design's two is reached; no primitive
  requests a vector buffer by size, and a `vec-push` subject would need the
  whole buffer written. The limit is a constant that moves with the build: a
  failing control is a maintenance red.
- **A red is not a specification violation.** The user's ruling accepts a
  fault after a null allocation. A red falsifies the design's assertion and
  goes to `design`(intrinsics), which narrows the claim or routes a repair.

**16. C-PROBE — a frame of two or more probe intervals runs, and its
exhaustion ends on a signal.** [Backend design §7.9](../../design/backend/backend.md#79-stack-probes);
[interfaces row SP-1](../../design/arch/interfaces.md#stack-probes-in-emitted-code-row-sp-1);
safety register row R23. **Safety fence** on R23. Ranked with condition 6.
**Green today, measured; expected green after the probes land.**

- Harm: a frame larger than a guard region moves the stack pointer past the
  guard and writes into another mapping.
- **What the cell rejects:**
  1. A probe strategy the target cannot compile or resolve. `outline` panics
     the compiler on aarch64 at the first frame of 4 KiB or more, and on
     x86-64 calls a symbol that neither the JIT nor the linked executable
     has.
  2. A probe sequence that leaves the stack pointer displaced or overwrites
     a live value, so a function with a large frame returns a wrong value or
     faults at a shallow depth.
  3. One mode failing where the others pass.
  4. Exhaustion that delivers a value or does not end.
- **What the cell cannot reject: probes that are off.** Today's build has
  none and passes every clause. The main thread's guard gap is far larger
  than the frame, so an unprobed frame faults there too. R23's detection
  proof is `dev`'s planted module row (§7.4). An end-to-end discriminator
  needs a frame whose untouched span exceeds a one-page guard, on a spawned
  thread; whether it then faults depends on what is mapped below that
  thread's stack, so no deterministic cell exists and none is allocated.
- **Fixture** (no prelude; names qualified `primitives/…`):
  `(defn big [n] (if (eq-i64 n 0) 0 (let [v [(add-i64 n 0) … (add-i64 n 1199)]] (add-i64 (vec-len v) (big (sub-i64 n 1))))))`.
  The recursion is not a tail call. The vector literal has 1,200 elements
  in one fixture and 2,500 in the other, so that one frame takes the
  unrolled probe and the other the probe loop on both targets (the unroll
  limits are 12 KiB on aarch64 and 16 KiB on x86-64).
- **Frames, read from disassembly on aarch64.** After six register-pair
  saves the prologue is `mov x16, #…` and `sub sp, sp, x16`. The REPL's
  `/disasm big` reads the figures below, and `objdump -d` of the linked
  executable's `big` reads the same for the smaller. The x86-64 frames were
  not read.

  | Elements | Spill area | Frame with saves | `(big 3)` |
  |---|---|---|---|
  | 1,200 | `0x2540`, 9,536 bytes | 9,632 bytes | 3,600 |
  | 2,500 | `0x4de0`, 19,936 bytes | 20,032 bytes | 7,500 |

  On an 8 MiB main stack the smaller fixture completes at depth 200 and
  exhausts at 1,000, where a one-element twin completes at 1,000.
- **Clauses, for each fixture in Run, Link and the REPL:**
  1. *Control.* `(big 3)` delivers its value: an exit status of 7 after
     `main` subtracts a constant, and the `:primitives/Int` line in the
     REPL.
  2. *Subject.* `(big 1000000)` ends the process on a signal, inside the
     harness timeout, with no value delivered. `SIGSEGV`, `SIGBUS` and
     `SIGABRT` each satisfy it.
  3. *Fixture validity, a maintenance check, in the REPL cell.* `/disasm big`
     shows a frame allocation of at least 8,192 bytes for the smaller
     fixture and at least 16,385 for the larger, on the host's architecture.
     A smaller reading fails the cell as a fixture defect, not a product
     defect: the design holds that a frame under 4 KiB tests nothing. The
     clause reads the frame's size, not the probe sequence.
- **No clause on which signal, on stderr, or on a later REPL prompt.** In
  the compiler process Rust's handler turns the fault into `SIGABRT` today,
  and row SD-1's handler will let the fault's own signal end the process.
  The line is condition 6's.

| Today, probes off, both fixtures | Control | Subject |
|---|---|---|
| `--run` | exit 7 | `SIGABRT`; Rust's two-line overflow report |
| Linked executable | exit 7 | `SIGSEGV`; stderr empty |
| REPL | `:primitives/Int 3600`, `7500` | `SIGABRT`; the same report (read for the smaller only) |

- **A red goes to `dev`(backend),** except clause 3, which returns to `qa`
  for the fixture.

**17. C-STR-LEN — `str-len` counts Unicode scalar values.**
[§3.1](../../spec/03-types.md#31-primitive-types); appendix A.3;
[primitives design §2.6](../../design/primitives/primitives.md#26-string-text),
invariant 16. Conditions 17 to 20 are ranked with condition 3: the harm is a
wrong value from a conforming program, and R-SUBSTR already holds the abort.
Their fixture strings are the table of §7.8.

- Wrong implementations: a count of bytes (source: M is 10); of UTF-16 units
  (M is 5, S is 3); of grapheme clusters (K, Z and F are 1); a count that
  misreads a four-byte encoding.
- Clauses: `str-len` of each of the seven strings is its scalar count.
  `(str-len (str-concat a b))` is the sum of the two lengths for the pairs
  (`e`, U+0301) and (M, M), each concatenated at run time.
- Red today on every string but E and A.

**18. C-CHAR-AT — `char-at` indexes scalar values and returns one whole
scalar.** §3.1; appendix A.3; primitives design §2.6.

- Wrong implementations: a byte index (source: `(char-at M 2)` is `""` and
  `(char-at M 3)` is `日`); a UTF-16 index (`(char-at S 1)` is not `a`); a
  whole cluster (`(char-at K 0)` has length 2); a fragment of an encoding;
  index arithmetic that overflows and panics in the host for an extreme
  index (class `host-abort-in-primitive`; the design's bound is written
  `4(i+1)`).
- Clauses:
  - On M, indices −1, 0, 1, 2, 3 and 4 give `""`, `a`, `é`, `日`, `😀` and
    `""`.
  - `(char-at S 1)` is `a`. `(char-at K 0)` is `e` and `(char-at K 1)` is
    U+0301 alone.
  - Every in-range result has `str-len` 1.
  - Indices `Int.MIN` and `Int.MAX` on M give `""`, and the program
    completes. Green today.

**19. C-SUBSTR — `(substring x from n)` returns the scalars at positions
`[from, from + n)` that the string has.** S126-Q9, as the
[Phase 3 gate decisions](../../sprints/archive/sprint-126.md) record it; §3.1;
primitives design §2.6 for the shared index step.

- Wrong implementations: the third argument read as an end (`3 1` on M
  gives `""`); a byte reading (source); `from` clamped to zero before the
  count is applied (`-2 3` gives three scalars); `from + n` computed, which
  overflows for a large `n` and panics in the host or wraps to an empty
  result; a cluster unit (`(substring K 0 1)` is all of K).
- Clauses, on M unless stated:

  | `from` `n` | Result |
  |---|---|
  | `1 2` | `é日` |
  | `3 1`; `3 5` | `😀` |
  | `0 4`; `0 99`; `-1 Int.MAX` | M |
  | `-2 3` | `a` |
  | `1 Int.MAX` | `é日😀` |
  | `2 0`; `2 -1`; `4 1`; `9 1`; `-5 5` | `""` |
  | `Int.MAX Int.MAX`; `Int.MIN Int.MAX`; `Int.MIN Int.MIN`; `0 Int.MIN` | `""`, and the program completes |
  | `(substring K 0 1)` | `e` |
  | `(substring Z 1 1)` | U+200D alone; `str-len` 1 |
  | `("é" 0 1)`; `("é" 1 2)`; `("aé" 0 2)` | `é`; `""`; `aé` |

- **Reds on today's source, derived from the body and not run.** Today's
  body reads the arguments as a byte start and end. `3 1`, `-2 3` and
  `Int.MIN Int.MAX` are red on a value (`""`, `aé` and M). `1 2`, `0 4`,
  `3 5`, `2 0`, `2 -1`, `4 1`, `9 1` and `-5 5` name a byte inside an
  encoding and end in R-SUBSTR's abort. `0 99`, `-1 Int.MAX`, `1 Int.MAX`
  and the other extreme rows are green. `test` reports which rows are which,
  and `qa` accepts an abort red as R-SUBSTR's.

**20. C-STR-AGREE — the three primitives agree on every string.** Primitives
design §2.6 (one shared index step) and invariant 16.

- Wrong implementations: `char-at` and `substring` on different index
  steps; a shared step that is off by one at the last scalar; a step that
  misreads one encoding width.
- Clauses, for each of the seven strings `s` with `n` its `str-len`, by a
  loop in the language whose exit value names the first failing string and
  index:
  1. for every `i` below `n`, `(char-at s i)` is non-empty and equals
     `(substring s i 1)`;
  2. the results of `char-at` at 0 to `n − 1`, concatenated in order, equal
     `s`, and so does `(substring s 0 n)`;
  3. for every `i` from 0 to `n`, `(substring s 0 i)` concatenated with
     `(substring s i n)` equals `s`;
  4. `(char-at s n)` and `(substring s n 1)` are `""`.
- The loop tests `char-at` before it calls `substring`, so that today's red
  is clause 1 on M at index 2 and not R-SUBSTR's abort.

**21. C-SPLIT — `split` keeps every piece of a non-empty separator and
yields the scalars of an empty one.** S126-Q10, as the Phase 3 gate
decisions record it; §3.1's "MUST NOT split a scalar value".

- Wrong implementations: empty pieces dropped at the ends or between
  adjacent separators; an empty separator that yields empty end pieces
  (source: `(split M "")` has six pieces); one that cuts between bytes or
  yields whole clusters.
- Clauses, non-empty separator:
  - `(split ",a,,b," ",")` is the five pieces `""`, `a`, `""`, `b`, `""`.
  - `(split "aé日é😀" "é")` is `a`, `日`, `😀`.
  - *Property.* `(join sep (split s sep))` equals `s` for every pair of a
    set that holds: a separator at the start, at the end and twice
    adjacent; `s` equal to `sep`; `s` empty; a separator absent; a
    separator of two scalars; a multi-byte separator; and (`aaa`, `aa`).
  - No clause on the piece count of `(split "" sep)`: `[""]` and `[]` both
    rejoin to `""`.
- Clauses, empty separator, for each of the seven strings `s`:
  - `(vec-len (split s ""))` equals `(str-len s)`, so `(split "" "")` is
    empty, M has four pieces, K two and Z three;
  - piece `i` equals `(char-at s i)`;
  - `(join "" (split s ""))` equals `s`.
- **This is the matching primitives' fixture for §3.1.** A valid non-empty
  needle cannot match inside a scalar, so the empty separator is the one
  case where a matching primitive chooses its own cut points.
- The non-empty rows are expected green today and were not run. The
  empty-separator rows are red on the piece count.

**22. C-REPLACE — `(replace x old new)` equals
`(join new (split x old))`.** S126-Q11, as the Phase 3 gate decisions record
it.

- Wrong implementations: an empty `old` that inserts at both ends (source:
  `(replace "é" "" "-")` is `-é-`); one that inserts between bytes; a
  `replace` and a `split` that are wrong in the same way, which the property
  alone passes and the literal rows fail.
- Clauses:
  - *Property.* Both sides are equal, computed in the language, for every
    triple of a set that holds C-SPLIT's pairs with a `new` that is empty,
    one scalar, and a text containing `old`; and each of the seven strings
    with an empty `old`.
  - *Literal rows, empty `old`.* `(replace "aé" "" "-")` is `a-é`;
    `(replace "" "" "-")` and `(replace "日" "" "-")` are unchanged;
    `(replace K "" "-")` is `e`, `-`, U+0301; `(replace M "" "")` is M.
  - *Literal row, non-empty `old`.* `(replace "aaa" "aa" "b")` is `ba`.
- The empty-`old` rows are red on a value today. The others are expected
  green and were not run.

**Modes and display, for conditions 17 to 22.** Each condition runs its M
rows in Run, Link and the REPL, and its remaining rows in Run. The REPL
cells read `:primitives/Int 4` for `(str-len M)`, `:primitives/String "😀"`
for `(char-at M 3)`, `:primitives/String "é日"` for `(substring M 1 2)` and
`:(primitives/Vec primitives/String) ["a" "é" "日" "😀"]` for `(split M "")`.
The call shapes of conditions 2 and 3 are not repeated: these rulings
change host bodies and no wrapper.

**Authority for conditions 19, 21 and 22.** The rulings are in the sprint
plan. On 2026-12-01 appendix A.3 still gave `substring` an end index and the
open-questions appendix still read S126-Q9 to Q11 as open. `test` writes the
cells to the rulings and names the A.3 rows in `// spec:`; `qa` restores no
band until `spec` has scribed them.

### 7.4 Reclassified and module evidence

**§12.7.6 states no observable.** Platform failure is the platform
designer's. Its band is restored as a statement with no cell.

- The dispatch-fault cells of `platform_errors` become a **safety fence** on
  [process lifecycle §1.8](../../design/intrinsics/process-lifecycle.md#18-the-trap-guard-one-disposition-armed-per-thread):
  one platform call's return must not disarm another thread.
  `overlapping_platform_trap_reports_fault_without_signal_death` and its
  control carry it.
- Their shared helper's `error: runtime panic: ` clause is replaced, when
  PN-1 lands, by the design's report: one stderr line holding the platform
  function's name and the cause, status 1, no signal.
- The per-mode cells stay as the fence's mode coverage.

**Module rows are `dev`'s, as the designs list them.** `qa` read each list
against its risks and adds nothing:

| Surface | Rows |
|---|---|
| intrinsics | [trace runtime §5](../../design/intrinsics/trace-runtime.md#5-evidence); [process lifecycle §1.7 and §1.9](../../design/intrinsics/process-lifecycle.md#17-evidence-seams) |
| primitives | [primitives design §5](../../design/primitives/primitives.md#5-test-strategy) |
| backend | [backend design §7.8](../../design/backend/backend.md#78-build-order-cache-and-evidence) and [§7.9](../../design/backend/backend.md#79-stack-probes), which holds R23's detection proof; [trace codegen §5.7](../../design/backend/trace-codegen.md#57-evidence); [compile-to-module §18.6](../../design/backend/compile-to-module.md#186-cache-and-evidence) |

- **Carried at the module tier only:** the match fallthrough trap (no
  accepted program reaches it); the terminator's one-line framing. The
  foreign-owner and S124-Q18 rows of trace runtime §5 stay, and conditions 13
  and 14 add their end-to-end cells.
- The designs' planted detection proofs are part of the rows that introduce
  an instrument (the inline census, the exhaustion classification).

### 7.5 Held and residual

| Item | State |
|---|---|
| The values of `str-len`, `char-at` and `substring` | **Allocated:** C-STR-LEN, C-CHAR-AT, C-SUBSTR and C-STR-AGREE (§7.3, 17 to 20). R-SUBSTR asserts no value and keeps its spelling (§6.3) |
| `split` on an empty separator; `replace` with an empty `from`; §3.1's "MUST NOT split" on a matching primitive | **Allocated:** C-SPLIT and C-REPLACE (§7.3, 21 and 22). A reversed `substring` range cannot be written under S126-Q9 |
| The piece count of `(split "" sep)` for a non-empty separator | **Not asserted.** The identity admits `[""]` and `[]`; `spec` states which when it scribes S126-Q10 |
| A frame of a page or more | **Allocated:** C-PROBE (§7.3, 16), a fence. That probes are present is `dev`'s module row; no end-to-end cell can show it (condition 16) |
| The line for a frame larger than the exhaustion window | **Residual, by design.** An aarch64 frame above 12 KiB probes below an unmoved stack pointer, so its fault can lie outside row SD-1's window and the process ends on its signal without the line ([backend design §7.9](../../design/backend/backend.md#79-stack-probes)). C-STACK's fixtures have small frames, and C-PROBE asserts no line |
| Allocation failure names its cause (§12.7.5) | **Allocated:** C-ALLOC (§7.3, 15). Target module: both allocation funnels are in `cranelisp-intrinsics` |
| S124-Q18 and cross-thread entry, end to end | **Allocated:** C-FOREIGN and C-Q18 (§7.3, 13 and 14). Target module: the form bracket is in `cranelisp-intrinsics` |
| The deadlock diagnostic | Carried by ACT-1118 |
| The exit-status child ending, end to end | **Residual; not the target module.** The classification and its reason text are `src/`'s runner, evidenced by its module rows. No test function can produce the ending: a test is `(Fn [] (Option String))` and executes no IO, so it reaches neither a platform dispatch fault nor any other status-ending fault of process lifecycle §1.1. The terminator's own status and report, which are the target's, are measured by the `platform_errors` fence (§7.4) |

The user ruled on 2026-12-01 that a coverage gap on the target module is
closed. Conditions 13 to 15 close the two that are; the third is off the
target and stays a residual for the reason given. If `test` finds a fixture
of conditions 13 to 15 unconstructable, it returns the property that failed
and `qa` records the residual with that reason.

### 7.6 Bands

No band is restored by this delta. `qa` restores each after `test`'s walk
and the cells' first green.

- **Expected to return to their earlier state,** if the walk confirms that
  the cited cells do not assert the removed policy: §3.2.6, §4.8.1, §9.12,
  §12.4.1, §12.7.2.2 and REPL §5.1 with their cited cells; §4.11 and the
  §4.12 heading as partial rollups.
- **Return with new cells:** §12.3.3, §12.7.2.1, §12.7.3, appendix A.3's
  three robust-result rows, §3.1's `String` row and statement and A.3's
  `str-len`, `char-at`, `substring`, `split` and `replace` rows (conditions
  17 to 22; those of 19, 21 and 22 once `spec` has scribed S126-Q9 to Q11),
  §4.12.2 item 1, §4.12.3, §4.12.5, §4.12.6, §4.12.9, §9.9.4,
  §10.12.8's empty-`select` row, §12.7.5, REPL §16.2 and §16.5.
- **Return as statements with no cell:** §12.7.2, §12.7.4 with its two
  subsections, §12.7.6, §12.7.8, §12.7.9, §10.12.7 item 3, §6.5.3.
- **Stay uncovered, as before the rewrite:** §10.12.7 item 6, §10.12.9
  item 3, §10.12.10, §12.4.4 and REPL §10.3 row R8.

### 7.7 Completion criteria for `test`

1. R-SUBSTR and R-OPMAP are committed, failing and un-ignored, each with its
   controls passing, and each red on its clause. Accepted as written (§6.3);
   the commit remains.
2. The walk table of §7.2 is returned.
3. Conditions 1 to 22 exist as cells with `// spec:` lines; C-PROBE's names
   backend design §7.9. Each new red
   fails on a clause assertion, not on a type error from an unbuilt
   signature. Where today's source cannot compile the fixture, `test` says
   so per cell and `qa` accepts the red when the signature lands.
4. No migrated fixture maps a failure to a default (§7.1).
5. The fixture preludes carry no `/` in `Num`.
6. A returned clause map: condition, clause, cell, and the wrong
   implementation each cell rejects.
7. For conditions 13 to 15, the construct chosen, the margins, and C-ALLOC's
   limit per mode and first observation. The address-space method is in the
   builder with its rustdoc.
8. For C-PROBE: a control and a subject per fixture and mode, green on
   today's source and green again on the probed build, with no `// defect:`
   line. `test` returns the frame sizes read by clause 3 on each
   architecture it ran, how the clause reads them, and each subject's
   signal per mode. A frame under its bound on any architecture returns to
   `qa` before the cell is accepted.
9. For conditions 17 to 22: the fixture strings of §7.8 appear in test
   source as the listed scalar sequences. Every new cell spells `substring`
   as `from` and `n`. Each cell's red is recorded as a value clause or as
   R-SUBSTR's abort, and each row stated as expected green is reported as
   run. The properties of C-SPLIT and C-REPLACE are computed in the
   language over the listed set, and their literal rows are separate
   assertions.
10. **The `substring` call sites under `tests/`.** The old and new
    signatures have one type, so an unmigrated call compiles and returns
    different text. `test` returns a list of every call whose second
    argument is not a literal zero, and re-spells each in the change-set
    that lands the body. A call from zero is unchanged. R-SUBSTR's cells
    are not re-spelled (§6.3).

### 7.8 `String` is Unicode (S126-Q8): fixtures and the risk-2 measurement

**Ruled, 2026-12-01:** `String` is Unicode text, and every string primitive
counts and indexes in Unicode scalar values and splits none
([§3.1](../../spec/03-types.md#31-primitive-types), appendix A.3,
[S126-Q8](../../spec/appendix-d-open-questions.md#s126-q8-what-are-substrings-index-unit-and-utf-8-boundary-results)).
[Primitives design §2.6](../../design/primitives/primitives.md#26-string-text)
states the three bodies. Conditions 17 to 20 (§7.3) are the cells.

#### Fixture strings

| Name | Text | Scalars | UTF-8 bytes | UTF-16 units | Clusters |
|---|---|---|---|---|---|
| E | the empty string | 0 | 0 | 0 | 0 |
| A | `abc` | 3 | 3 | 3 | 3 |
| M | `aé日😀`: U+0061, U+00E9, U+65E5, U+1F600 | 4 | 10 | 5 | 4 |
| S | `😀a`: U+1F600, U+0061 | 2 | 5 | 3 | 2 |
| K | `e` then U+0301 | 2 | 3 | 2 | 1 |
| Z | U+1F469, U+200D, U+1F4BB | 3 | 11 | 5 | 1 |
| F | U+1F1E6, U+1F1FA | 2 | 8 | 4 | 1 |

- M has one scalar of each encoded width, so each column is a different
  number and a count in any other unit is visible.
- K, Z and F separate scalar values from grapheme clusters. Each sequence is
  stable across Unicode versions.
- `é` in M is the single scalar U+00E9. K is the decomposed spelling; the
  two are unequal under `str-eq`, which no cell asserts.
- **Read today, in the REPL:** the byte counts above are today's `str-len`;
  `(char-at M 2)` is `""` and `(char-at M 3)` is `日`; `(substring M 1 3)` is
  `é`; a `\u0301` escape in a literal yields the scalar; non-ASCII results
  display unescaped.

**Existing cells.** 44 test files name one of the three primitives. Their
fixtures are ASCII, on which bytes and scalars agree, so the walk expects
them to stand as controls. `test` walks the backlinks of the cleared §3.1
and A.3 bands.

#### Risk 2: an index loop becomes quadratic. Measured; no consumer's cost is material

**Verdict: Wave 3 need not reshape a loop.** The cost class changes as the
design states, and no consumer in the tree runs an index loop over text long
enough to show it. Measured 2026-12-01 on the checkpoint, aarch64 Linux.

**The loops today, debug binary.** Each program builds an ASCII string of
`n` characters by doubling, with no prelude. `--run --no-cache`, wall time in
milliseconds, statistics off, the best of three runs. Start-up is about 12 ms
of every figure.

| Loop | 1,000 | 10,000 | 100,000 | 1,000,000 |
|---|---|---|---|---|
| Build the string and take its length | 12 | 11 | 11 | 12 |
| L1: `char-at` at each index | 15 | 35 | 228 | 2,226 |
| L2: `(str-len s)` tested on each step | 13 | 14 | 30 | 191 |
| L3: the library's `reverse-str-loop` | 16 | 39 | 532 | 23,165 |
| L4: the library's `index-of-loop`, a one-character needle that is absent | 15 | 28 | 151 | 1,368 |
| L5: `(vec-len (split s ""))` | 13 | 23 | 129 | 1,613 |

- Every loop is linear today except L3 beyond 100,000, whose accumulating
  `str-concat` already costs 43 times more for 10 times the length.

**The host work the designed bodies add.** A stand-alone Rust program runs
the walk each loop would add, on the same strings: the forward walk to index
`i` for each `i` (L1, L3 and L4), and a full count on each of `n` steps
(L2). Optimisation level 0 is the profile of the debug binary's primitives
crate. Milliseconds, one run.

| Added walk | Written as | Level | 1,000 | 10,000 | 100,000 |
|---|---|---|---|---|---|
| To index `i`, for each `i` | `char_indices().nth(i)` | 0 | 5.3 | 533 | 56,428 |
| | a byte loop counting scalar starts | 0 | 2.5 | 249 | 25,182 |
| | either | 3 | 0.2 | 18 to 25 | 2,087 to 2,748 |
| A full count, `n` times | `chars().count()` | 0 | 0.04 | 3.3 | 322 |
| | a byte loop | 0 | 2.2 | 226 | 22,806 |
| | either | 3 | 0.03 to 0.13 | 3.2 to 13 | 327 to 1,275 |

- **The class is quadratic, as designed:** each column is 100 times the one
  before.
- **L1, L3 and L4 on the debug binary:** unchanged to the eye at 1,000
  characters; 35 ms becomes 0.3 to 0.6 s at 10,000; 0.2 s becomes 25 to 57 s
  at 100,000. An optimised host is 12 to 20 times faster.
- **L2 depends on how the count is written.** The core library's count is
  compiled optimised whatever the crate's level, and costs 0.3 s at 100,000.
  A hand-written byte loop in the debug build costs 70 times that.
- **L5 does not change:** matching bodies are untouched.

**The exemplar's warm solve.** `smoke.cl`, run as
`exemplar_ownership_residue_s116` runs it: a cold run, then warm runs.

| Build | Warm wall time | Allocations |
|---|---|---|
| Today | 856 to 900 ms (eight runs) | 14,867 |
| Emulated scalar walk | 883 to 942 ms (five runs) | 16,321 |

- **The emulation:** scratch copies of `grid.cl`, `solver.cl` and
  `stdlib/text/string.cl` call wrappers of the three primitives. Each wrapper first
  takes `to-lower` of the prefix the designed body would walk, a pass that
  decodes every scalar and allocates, and so costs more than the walk. The
  output is identical.
- **The solve makes 727 calls of the three primitives:** the emulation adds
  1,454 allocations, two a call. No text is longer than 81 characters.
- **Bound:** 727 walks of at most 81 scalars at the measured 10.7 ns a step
  is 0.63 ms, under 0.1% of the solve. The emulated runs overlap today's.

**Consumers, by reading of source.**

| Consumer | Loop | Text length | Reading |
|---|---|---|---|
| `exemplar/grid.cl`, `solver.cl`, `user.cl`, `form.cl` | `char-at` over a puzzle; `replace-at` per form field | 81 | Not material: measured above for `smoke.cl`, which runs `grid.cl` and `solver.cl`; the other two by reading |
| `tests/fixtures/s99/f4_sudoku.cl` | The exemplar's loop | 81 | Not material; not run |
| `stdlib/text/string.cl` `index-of` | `substring` at each index: quadratic after the change | Its callers pass a 10-character digit table (`char-to-digit`) and test names (`testing/runner`) | Not material at those lengths |
| `stdlib/text/string.cl` `reverse-str` | `char-at` at each index: quadratic after the change | Called only by its own test | No consumer |
| `examples/` | Teach the index loop over short strings | Short | Not material; the pattern is `training`'s |

**What remains.** `index-of` and `reverse-str` are public library functions
whose cost in the length changes from linear to quadratic. No requirement
states a cost, so this is not a defect, and no in-tree caller meets it. A
caller with 10,000 characters waits about half a second on the debug binary
and one with 100,000 waits most of a minute. Whether the library reshapes
them is `dev`(stdlib)'s. The user accepted the exposure for now
(2026-12-01). `split` on the empty separator yields the scalars alone
(S126-Q10), which gives a library function one pass over a string.

**Limits.**

- The host figures come from a stand-alone program, not from the bodies,
  which are not in source. The strings are ASCII; multi-byte text walks up
  to four bytes a scalar.
- One platform, one debug build. The release binary in the build directory
  predates the checkpoint and was not measured.
- The call count is derived from the emulation's allocations, not counted at
  the primitives.
- **After the bodies land,** `qa` repeats L1 and L2 at 10,000 and the warm
  solve as a diagnostic observer. It gates nothing.

## 8. Handoffs

| To | Item |
|---|---|
| `sprint` | (1) Risk 1 passes (§5); `vec-set` is unblocked. (2) Two confirmed defects (§6); their reproductions are accepted (§6.3) and uncommitted. (3) One residual remains, off the target, with its reason (§7.5). (4) Risk 2 is measured (§7.8): no consumer's cost is material and Wave 3 need not reshape a loop. The user accepted quadratic `index-of` and `reverse-str` for now. (5) The `neq-i64` lead is closed with no second defect (§6.3). (6) Conditions 16 to 22 are allocated (§7.3); C-PROBE is green on today's source and cannot show that probes are on. (7) Conditions 19, 21 and 22 rest on the S126-Q9 to Q11 rulings, which `spec` has not yet scribed; their bands wait on that. (8) Every `substring` call site migrates silently, in `stdlib/`, `exemplar/` and `examples/` as under `tests/` (§7.7, 10): the two signatures share a type. (9) 1018 and 1067 stay carried (§2, §3) |
| `test` | §7, with conditions 13 to 22, the address-space method and criteria 8 to 10 of §7.7. Open from Phase 2: `locus` on the two 1067 cells (§3.3); the stale `fixed=` line on `exemplar_ownership_residue_s116::sudoku_warm_serial_solve_retains_nothing`; the four `s124_print_balance_*` lines, which wait on `arch` |
| `design`(backend) | The programs of backend design §7.3 are not valid as written: each arm is bracketed separately and the reader refuses it (this delta's §5.1) |
| `design`(primitives) | This delta's §6.1: the abort is confirmed in three modes. §7.8: the cost of `str-len` on the debug binary differs 70 times between the core library's count and a hand-written byte loop. Condition 18: an index of `Int.MAX` must not overflow the shared step's arithmetic. §2.6 predates S126-Q9 to Q11: it gives `substring` an end, and empty end pieces to `split` and `replace` |
| `dev`(stdlib) | §7.8, risk 2: `index-of` and `reverse-str` become quadratic; no caller in the tree is affected |
| `dev`(exemplar), `training` | §7.8, risk 2: no change is needed for cost |
| `design`(backend), `dev`(backend) | Condition 16: the two fixtures run the unrolled probe and the probe loop in every mode, and neither can show that probes are on. R23's proof stays the module rows of backend design §7.9 |
| `spec` | Scribe S126-Q9 to Q11 into appendix A.3 and close them in the open-questions appendix; state the piece count of `(split "" sep)` for a non-empty separator (§7.5). [§7.5](../../spec/07-traits.md#75-operators-as-trait-methods)'s example table gives `/` as `Num`'s `self -> self -> self`. With `div-i64` returning `Option`, no `Num Int` can supply that without choosing a default. Whether the example stands is the user's |
| `dev`(stdlib), `training`, `docs` | The same question reaches every library `/`; §7.1's rule on defaults is `qa`'s for the suite only |
| `arch` | Open from Phase 2: §2.3, §3.3, §4 |
| `design`(platform) | Open from Phase 2: [Platform DLLs §4](../../design/platform/platform-dlls.md)'s falsifier cannot discriminate (§2.3) |

**Band corrected by this delta:** spec §12.3.1's heading (§2).

**Not done in §1 to §8:** no band restored, no action filed, no test or
source edited, and no test run. Conditions 13 to 15 were written without
running a program.

## 9. Acceptance of the Wave 0 evidence (2026-12-01)

**Verdict: `dev` builds against all 22 conditions.** The first reading
returned conditions 2, 13 and 14, the C-DISCOVER row and three deleted cells
(§9.3); `test` repaired them and §9.7 accepts the repairs, with one margin
correction owed on conditions 13 and 14 before their first green is read.

Read from `test`'s uncommitted working tree, its handoff report and the log
of its last full run (SHA-256 `c27bf77d…`). `qa` classified every new red
from the log's own failure text, re-ran the 127 `s126_` cells of seven
binaries (27 passed, 100 failed, the same names as the log), and ran the
probes named below in scratch directories. Nothing under `tests/` was edited.

### 9.1 The suite reading

- **8,642 run, 8,355 passed, 287 failed, 1 skipped, 258 s.** No timeout and
  no parse error.
- **The 89 opening failures of §1.3 all still fail,** compared by name.
- **198 new failures, each traced:** 8 are R-SUBSTR and R-OPMAP; 12 are
  migrated value controls (11 blocked on a bare-result signature,
  `primitive_substring_basic` red on a value); 178 are cells of conditions 1
  to 22.
- **68 cells were removed and 195 net added.** 65 removals follow §7.2. Three
  do not (§9.3, R4).
- **Why the 178 fail:**

  | Reason, from the log | Cells |
  |---|---|
  | Blocked: a type error from a bare-result signature (§7.7, 3) | 60 |
  | The removed raise ends the process: empty `select` 6, nested trace 13, an out-of-range `vec-get` 9 | 28 |
  | R-SUBSTR's abort (§7.3, 19) | 29 |
  | A value clause | 58 |
  | The fixture's own failure: `s126_trace_foreign_*` (R2) | 3 |

- **`test`'s per-cell table is not a reliable reading.** It gives the nine
  balance cells of `robust_primitive_results` an out-of-range raise; each is
  blocked on a type error. It gives `s126_trace_foreign_*` a missing division
  child and its summary a nested-trace rejection; they exit 94 (R2). The
  classification above replaces it.

### 9.2 Per condition

| Condition | Verdict | Reading |
|---|---|---|
| 1 C-VSET-NONE | Accepted, provisional | Ten cells blocked. The `Some` arm fails for every index, and the shared holder is read after the `None` |
| 2 C-VGET | **Returned (R1)** | 31 cells blocked. The nine nullary cells compile under both signatures and are red on the raise at index −1 |
| 3 C-DIV | Accepted, provisional | Nine cells blocked. The display cell is red on a clause: `:primitives/Int 3` |
| 4 C-VSET-LINEAR | Accepted, provisional | Blocked. The counter's text is `reuse_miss=N`, read on the checkpoint |
| 5 C-VSET-SOME | Accepted, provisional | Five cells and `vec_set_cow_preserves_original` blocked |
| 6 C-STACK | Accepted | Five red on the one-line clause (the linked executable: `SIGSEGV`, no line); the control is green. The removed clauses are gone |
| 7 C-NEST | Accepted, provisional | Ten cells red because the process ends, which is the first wrong implementation. No field clause has run |
| 8 C-SELECT-EMPTY | Accepted | Six red on `select over empty collection`. A five-second timeout rejects an uncancelled loser |
| 9 C-CHILD | Accepted | Seven green. The signal reason is required with its number, so the cells are not vacuous |
| 10 C-DIV-TRACE | Accepted | Three red on the missing child (exit 92). The argument and result clauses have not run |
| 11 C-LIB-COV | Accepted | The nine cells stand and the three twins are green at two frames |
| 12 C-DIV-GONE | Accepted | Three red: the name is still bound |
| 12 C-MACRO-DIV | Accepted, provisional | Blocked. With `checked-quot` in place of `div-i64` the fixture expands to 7 |
| 12 C-DISCOVER | **Returned (R3)** | |
| 12 C-NO-RAISE | Accepted | Three green |
| 13 C-FOREIGN | **Returned (R2)** | |
| 14 C-Q18 | **Returned (R2)** | |
| 15 C-ALLOC | Accepted | Green in Run and Link under a total limit of 256 MiB; the subject ends on `SIGABRT` with one line |
| 16 C-PROBE | Accepted as a fence | Six green, probes off. Frames 9,632 and 20,032 bytes on aarch64 |
| 17 C-STR-LEN | Accepted | E, A and the additivity cell green; five strings red on a count |
| 18 C-CHAR-AT | Accepted | Red on M at 2 and 3, on S and on the one-scalar clause; the boundary and extreme rows green |
| 19 C-SUBSTR | Accepted | The 17 M rows and five others match §7.3's table. Each red is a value or R-SUBSTR's abort, as derived |
| 20 C-STR-AGREE | Accepted | E green. M exits 22, which is clause 1 and not the abort. A exits 41 on the end-index reading |
| 21 C-SPLIT | Accepted | The non-empty property and literals green; the empty-separator count and sequence red. R5 is its citation |
| 22 C-REPLACE | Accepted | The property and the non-empty row green; four empty-`old` literals red |

- **§7.1 holds.** Every migrated match gives its failure arm −91, −92, 91 or
  another value no success produces. The fixture preludes and the watch
  prelude carry no `/`.
- **The absence clauses are replaced, not dropped:** each cell keeps its
  value and status, and `pattern_non_exhaustive_match_on_adt_neg` now
  requires exit 1 and the exhaustiveness text.

### 9.3 Returned to `test`

**R1. C-VGET: an out-of-range row can pass on a `Some`.** The `Some` arm of
`lookup` compares the element with `expected`, which is 0 on the rows at −1
and at the length. An implementation that accepts the length and reads a
zeroed spare slot yields `Some 0` for `Int`, and a zero word that reads as
`None` for the nullary fixture, and both exit 7. On those rows the `Some` arm
must fail whatever it holds.

**R2. C-FOREIGN and C-Q18: the two forms do not overlap.** Fixture property 1
of condition 13 fails.

| `qa`'s probe, the cell's own definitions | A's root | B's root | A, B elapsed |
|---|---|---|---|
| REPL, five runs | `::trace::` | `::trace::`, result `"B"` | 25 ms, 6 µs |
| `--run`, three runs | `::trace::` | `::trace::` | — |

- The sibling bindings `(let [a (form-a) b (form-b)] …)` evaluate one after
  the other on today's build. The cells' exit 94 is the fixture failing, as
  condition 13 says it must, and not a clause.
- C-Q18's red is C inside a recorded B on one thread, which is condition 7.
- `s126_trace_overlap_work_margin_control` measures two durations (93 times)
  and shows no overlap.
- `test` chooses a construct that sparks or forks on today's build and
  reports the witness of overlap on the checkpoint: B's root is not
  `::trace::` (source gives `::skipped::`). The cell's failure value
  separates "B recorded", a fixture failure, from every other outcome.
- If no construct overlaps, `test` returns the property that failed and `qa`
  records the residual (§7.5).

**R3. C-DISCOVER runs in the REPL only.** `discover-tests` is refused under
`--run` and `--link` (REPL §16.6), so the cell's first two legs can never
pass. With emulated robust results the program is refused under `--run` and
shows `:primitives/Int 7` in the REPL.

**R4. Three cells were deleted outside §7.2's rules.** They assert
eligibility, scope and argument typing, none of them the removed category,
and their citations in appendix A and REPL §16.1 are still live:

- `spec_12_runtime::discover_tests_excludes_mistyped_test_neg`
- `spec_12_runtime::discover_tests_scope_is_current_module_named_modules_only_not_through_imports`
- `spec_12_runtime::discover_tests_neg_no_argument_and_string_forms_are_type_errors`

`test` restores them. The scope cell's helper matches the robust `vec-get`.

**R5. Seven `// spec:` lines fail the link check.** The
`s126_split_piece_sequence_*` lines name appendix A before §3.1, and
`spec_link_check.py` reads `§3.1` against the appendix. The other 4,244
citations resolve.

**Not blocking; `test` takes them with the returns.**

- The five T-STACK names still say `reports_runtime_panic` and
  `without_resuming`, which the cells no longer assert. `test` reports the
  old and new names so the §1.3 comparison survives.
- `e` with U+0301 and the U+200D sequence are written raw on five lines of
  `unicode_string_scalars.rs`. An escape, or the `STRINGS` entry, survives an
  editor that normalises.
- `concurrency_v9_select.rs` line 14 cites `POLL_FAULT`, which is deleted.
  `AA_PANIC_DEFS` names a fixture that no longer panics.

### 9.4 Provisional, and what makes each final

A blocked cell proves nothing until it runs. `qa` reads its first run on the
change that unblocks it; a cell that then fails on its fixture, not on a
clause, returns to `test`.

| Cells | Final when |
|---|---|
| Conditions 1, 3 (matched cells), 4, 5, C-MACRO-DIV and the eleven blocked controls | The robust signature of each primitive lands (Wave 3) |
| C-NEST's field, count and balance clauses | The form bracket records `::untraced::` (Wave 1) |
| C-DIV-TRACE's argument and result clauses | `div-i64` is reached through its slot (Wave 3) |
| C-PROBE | The six cells are green again on the probed build. The x86-64 frame reading has never run |
| C-ALLOC | Stands. The Run-mode subject fails at a 16 MiB request, so the control's headroom under the limit is 8 to 24 MiB on a 14-core host; a red control is a maintenance red (§7.3, 15) |
| C-VGET, C-DISCOVER, C-FOREIGN, C-Q18 | After `test`'s correction and `qa`'s reading of it |

### 9.5 Build warnings and dead helpers

**The workspace builds with no warning.** `cargo nextest run --no-run` on the
working tree prints one notice, the `nix v0.28.0` future-incompatibility
note.

- `EMPTY_SELECT_*`, `POLL_FAULT`, `FAULT_ROUTE` and
  `par_branch_panic_program` are no longer in the tree.
- `AA_PANIC_DEFS` and `spark_argument_program` are live:
  `apply_arg_non_panicking_twins_spawn` calls them.
- The editor's warnings predate `test`'s last edits. No dead helper returns.

### 9.6 Handoffs from the acceptance

| To | Item |
|---|---|
| `sprint` | (1) Invoke `test` for R1 to R5, then `qa` for those cells alone. (2) Wave 1's stack probes depend on none of them. Conditions 13 and 14 gate the Wave 1 trace bracket's end-to-end evidence; R1 and R3 gate Wave 3. (3) The Wave 0 tests, with R-SUBSTR and R-OPMAP, are uncommitted (§7.7, 1). (4) About 50 other test files call `vec-get`, `vec-set` or `div-i64`; they migrate in each primitive's Wave 3 cascade |
| `qa` | Three live citations name two cells that this delta's §7.2 retired: the grammar chapter's line 587, appendix A's `discover-tests` row, and the availability section of the REPL test-discovery chapter. `spec_coverage_reconcile.py` reports them, with R4's four, as its seven broken names. `qa` repairs them with the bands. `missing-runtime-check` on the T-STACK lines is defined against the removed panic sources; the class is restated when the cells go green |

### 9.7 The returns, re-read

**Verdict: R1 to R5 are accepted.** `qa` re-ran the 65 affected cells (5
passed, 60 failed, each for the reason below) and repeated the six
overlap-dependent cells and their control six more times.

| Return | Verdict | Reading |
|---|---|---|
| R1 C-VGET | Accepted, provisional | The `Some` arm exits 83 at −1 and at the length, whatever it holds. Blocked cells as before; the nullary cells red on the raise |
| R2 C-FOREIGN | Accepted, provisional | Mutually recursive entry functions spark both forms. Exit 94 in every mode: B is neither recorded nor `::untraced::`, which is the clause. 98 means B recorded, a fixture failure |
| R2 C-Q18 | Accepted, provisional | Exit 98 in six of seven readings per mode; see below |
| R3 C-DISCOVER | Accepted, provisional | REPL only; blocked on the signature |
| R4 | Accepted | Two cells pass; the scope cell is blocked on `vec-get` |
| R5 | Accepted | `spec_link_check.py` reports no mis-cited line. The seven cells are red on a value (91) |
| Cleanup | Accepted | T-STACK cells end `_reports_stack_exhausted` (five red, control green); escapes, the comment and the fixture name are corrected |

- **`s126_trace_overlap_control` carries the overlap.** It passes in every
  mode for both constructs, and the REPL shows `::trace::` beside
  `::skipped::`.
- **What C-Q18's values mean, which `test`'s report misstates:**

  | Build | Overlap | No overlap |
  |---|---|---|
  | Today | 98: source lets C record, and B's root reads `::trace::` | The nested-trace raise, exit 1 (`qa`: `CRANELISP_NO_LENIENT=1`) |
  | With the form bracket | 7, or 94 if C records | 98 |

  A 98 on the built form is a fixture failure only if the overlap control
  fails in the same run. With the control green it is the condition's wrong
  implementation and goes to `dev`(intrinsics).
- **One C-Q18 reading in seven lost the overlap:** the linked cell ended on
  the nested-trace raise while 65 cells ran beside it. B's delay before entry
  is 0.3 ms and A runs 25 ms, so a late worker lets B enter first.
  **Owed by `test` before the Wave 1 trace evidence is read:** B's delay of
  at least 20 ms and A at least ten times that, in both constructs and the
  margin control. It does not block the stack-probe change-set.

**For `sprint`:** Wave 0 is accepted. Invoke `dev`(backend) for the stack
probes; `test` widens the two margins before `dev`(intrinsics) lands the
form bracket.

**The margins are widened and accepted.** B's delay is 52 to 57 ms and A
runs 1.1 s (`test`, eight readings a cell). `qa`'s reading: C-FOREIGN 94 and
C-Q18 98 in every mode, and both controls green. The overlap control now
takes 29 s.

## 10. Adequacy of the stack-probe change-set (2026-12-01)

**Verdict: adequate. R23's evidence stands as `arch` graded it, C-PROBE is
final on aarch64, and the census is not allocated. One clause is added to
C-PROBE for `test`.**

Read from the uncommitted working tree: `cache/object.rs`, `cache/mod.rs`
(schema 38) and `cache/object/stack_probe_tests.rs` in `cranelisp-backend`.

### 10.1 Observed by `qa`

- **Full suite, once: 8,652 run, 8,364 passed, 288 failed, 1 skipped,
  259 s.** No workspace warning.
- **Against the Wave 0 set, by name:** the five T-STACK cells under their
  new names, and `discover_tests_scope_is_current_module_named_modules_only_not_through_imports`,
  restored by R4 and blocked on `vec-get`. Nothing else differs, so the
  change-set causes no red.
- **The backend's probe, schema and serialisation rows:** 49 passed.
- **C-PROBE:** six green on the probed build, frames 9,632 and 20,032 bytes.
  `frame_bytes` now reads the `mov x16` that precedes `sub sp, sp, x16`, and
  its reader cell passes. The fix is accepted.

### 10.2 R23's evidence

| Leg | Row | Adequate because |
|---|---|---|
| Positive | The three flags; an 8 KiB frame unrolled; a 64 KiB frame looped; each in both `is_pic` modes | Reads the probe sequence from machine code compiled through `build_isa` |
| Detection | `probe_rows_detect_planted_unprobed_isa` | The same classifier reads no probe with the flag planted off |
| Negative | A 2 KiB frame is byte-identical to the unprobed build | The probe costs nothing under a page |

- `dev` recorded the rows red before the setting. `qa` did not repeat it.
- **Limits, as `arch` records them:** the host target only; one Cranelift
  function, not a compiled program; no cell runs a probed frame into a
  one-page guard.

### 10.3 C-PROBE gains a witness clause

**Clause 4, in the REPL cells, for `test`:** `/disasm big` shows a probe
store to the stack before the frame allocation (`str wzr, [sp` on aarch64).

- It rejects what the module rows cannot: production emission that does not
  carry the probe, by any cause.
- **Read by `qa` on the probed build:** the 2,500-element fixture shows
  `str wzr, [sp, x16]` in a loop before `mov x16, #0x4de0`. `qa` did not
  read the 1,200-element fixture. Wave 0's disassembly held one `mov x16`,
  so the clause is red with the probes off.
- With it, C-PROBE is acceptance evidence in the REPL as well as a fence;
  §7.3's "cannot reject probes that are off" now holds for Run and Link
  only.
- The x86-64 arm is written from Cranelift's sequence and marked unrun.

### 10.4 The construction census is not allocated

- **The wrong outcome it would catch:** a second ISA construction that omits
  the probe flags.
- **Position after existing controls:** one builder call exists in the
  workspace (`qa` searched `crates/` and `src/`); every JIT and object
  caller takes `build_isa`; clause 4 measures the JIT's emission. `arch`
  holds the falsifier on row SP-1.
- **What remains:** a new object-emitting path built beside `build_isa`. It
  needs a deliberate second builder in a crate that depends on Cranelift,
  and `review` reads such a change.
- A repository-observing gate for that remainder costs a standing check in
  a category the tests memory keeps small. **Not allocated; the property
  stays asserted with its falsifier.**

### 10.5 Handoffs

| To | Item |
|---|---|
| `test` | Clause 4 of §10.3, with its first reading per fixture |
| `sprint` | The probe change-set is adequate; next is the Wave 1 typed boundary, `dev`(intrinsics) first |
| `arch` | R23's row may cite clause 4 once `test` lands it; property (3) stays asserted by `qa`'s decision |

## 11. Defect intake: a trace site re-entered while it records (2026-12-01)

**Verdict: accepted as a defect against
[§4.12.5](../../spec/04-expressions.md#4125-nested-trace), with a
provisional mechanism. Condition 23 is allocated to `test`, red before the
repair. `review`'s second finding takes no end-to-end cell.**

Source: `review`'s static reading of the uncommitted backend step. `qa` read
the same source and ran nothing; `dev`(`src/`) held the one test run.

### 11.1 The finding against the specification

- **Required:** a trace form entered while a trace is active evaluates its
  body normally and returns an unrecorded trace; the active trace continues
  recording (§4.12.5, §4.12.6). The clause does not except the form that is
  already recording, so re-entering one site is inside it.
- **Read in source:** `compile_trace` in
  `crates/cranelisp-backend/src/compiler/trace_codegen.rs` gives each GOT
  group of a site one `trace originals` buffer. Every entry of the site
  loads the live GOT slots into that buffer before the swap call, whether or
  not the entry records. Each wrapper calls through its buffer word.
- **Hypothesis:** an entry made while the same site records loads wrapper
  addresses, because the outer entry's swap is installed. The next call
  through a wrapper of that site then calls the wrapper again, without end.
- **Not a stricter plan:** the specification names "reached through a
  function call", and recursion through a function that holds a trace form
  is such a call.

### 11.2 Attribution

- **Entered in `design`(backend):**
  [trace codegen §5.1](../../design/backend/trace-codegen.md#51-the-forms-sequence)
  states one sequence for every entry, "load originals" before the swap,
  with no branch on recording state. The source follows it. Before S126-Q4 a
  second entry ended the process, so the shared buffer could not be read
  after an inner load.
- **Coverage:** condition 7's two fixtures each use two sites. The inner
  site's buffer is one no installed wrapper reads, so C-NEST cannot
  discriminate. The gap is in `qa`'s allocation; condition 23 closes it.
- **Provisional until the twin is read.** The subject and the distinct-site
  twin of §11.3 differ only in whether the inner entries share the outer
  entry's site.
- **Refuted by:** the twin ending abnormally as the subject does, or the
  subject ending normally with its clauses met. Either returns to `qa`
  before `dev` builds on the mechanism.

### 11.3 Condition 23: C-REENTER

**23. C-REENTER — a trace site entered again while it records leaves the
recording intact.** §4.12.5, §4.12.6. Acceptance evidence. It ranks with
condition 7: the harm is a process that ends, or does not end, in a program
the specification accepts.

- Wrong implementations:
  1. the wrapper calls itself (the source read in §11.1);
  2. the inner entry's exit restores or clears what the outer entry
     installed, so later calls of the outer body go unrecorded or call
     through an empty word;
  3. a site that was re-entered records nothing on its next entry;
  4. the inner entry records its own tree, or a call is recorded twice;
  5. a guard held per thread, which admits the same overwrite from another
     thread;
  6. a per-entry buffer that is not released.
- Fixture properties, same thread:
  - one function holds one trace form, and the form's body calls that
    function;
  - a covered call is made while an inner entry is still open, and another
    after an inner entry has returned. The first reaches implementation 1;
    the second separates implementation 2;
  - each level reads the inner `Trace` it was given, so the outer result is
    reached only if every inner root was unrecorded with the body's value.
- Reference fixture, with condition 7's readers; `test` may reduce it while
  the properties hold:

  ```clojure
  (defn f [n]
   (trace (if (eq-i64 n 0) (id 42)
    (let [t (f (sub-i64 n 1))] (if (unrecorded t "42") (id 42) 91)))))
  ```

- Cells, in Run, Link and the REPL unless stated:

  | Cell | Program | Before the repair |
  |---|---|---|
  | Subject | `(f 2)` | Red |
  | Depth control | `(f 0)`: the site is entered once | Green |
  | Distinct-site twin | `f2`, `f1` and `f0`, each with its own form and the subject's body at its depth; `(f2)` | Green |
  | Reuse | `(f 2)` twice in one program, each result read | Red |
  | Balance, Run | A marginal pair: the subject against the twin | Red on the subject's exit value |
  | Another thread, Run | Condition 13's construction with one site: both strands call one function holding the form, B enters while A records, and A makes a covered call after B's entry | Red |

- Clauses for the subject, the twin and each result of the reuse cell:
  1. the process ends normally with the fixture's value;
  2. the outer root is `::trace::` with no parameters and result `42`;
  3. the outer tree holds exactly two frames of `f` (the twin: one of `f1`
     and one of `f0`) and exactly three of `id`;
  4. every inner root is `::untraced::` with no parameters, no children and
     result `42`, which the fixture's own test carries into clause 2.
- Clauses for the other-thread cell: condition 13's, and A's tree holds its
  later covered call exactly once. It runs in Run only: the emitted sequence
  is one function for every mode, and the three-mode cells carry the modes.
  It separates implementation 5, which every same-thread cell passes.
- **The ending is a clause.** The static reading predicts unbounded
  recursion and not which ending follows: the stack-exhaustion line, a
  signal, or no ending. Each subject cell bounds its child at ten seconds
  and reads the ending before any field. Its failure message names the
  ending observed (exit status, signal or the bound reached) and carries the
  child's stderr. A cell that fails with the harness's bare timeout does not
  meet this condition.
- Seam: the `Trace` value's fields through the exit value, as condition 7.
- What it cannot show: that the originals are read from the live GOT on each
  recording entry. A repair that loads them once passes every cell here and
  calls a superseded body after a REPL redefinition, if the function
  holding the form is not recompiled with its callee. That property is
  `design`(backend)'s to place; `qa` allocates no cell until the design
  states whether the case is reachable.

### 11.4 Completion criteria for `test`

1. The cells of §11.3 exist in `tests/trace_unrecorded_forms.rs`, un-ignored,
   with `// spec:` lines naming §4.12.5 and C-REENTER, and `// defect:`
   notation on the red ones.
2. Before the repair, on one build: the subject, reuse and other-thread
   cells are red on clause 1, and the depth control and the twin are green.
   `test` returns each red's observed ending per mode.
3. If the twin and the subject both end with a nested-trace refusal, the
   form bracket has not landed on that build and the control discriminates
   nothing. `test` reports that and reads again when it has.
4. A twin that is red, or a subject that is green, returns to `qa` with the
   output and is not adjusted to fit (§11.2).
5. The margins of the other-thread cell are returned as for condition 13
   (§7.7, 7). If its fixture is unconstructable, `test` returns the property
   that failed.
6. A clause map: clause, cell, and the wrong implementation each rejects.

`qa` accepts the reds before `dev`(backend) implements the repair, and reads
the same cells green after it. The recorded red and green are the proof; no
planted fault is added.

### 11.5 The accessor declaration takes no end-to-end cell

- **The finding:** `lower_host_promised` in
  `crates/cranelisp-backend/src/compiler/apply.rs` lowers a Trace accessor
  taken as a function value through `compile_extern_call`, which declares
  the catalog entry again with every parameter and the result as a word.
  [Trace codegen §5.4](../../design/backend/trace-codegen.md#54-declarations)
  takes every trace entry from the one catalog declaration.
- **No observable separates the two declarations.** The five accessor rows
  are `Owned` to `Owned` or to an integer, each one word. The emitted call is
  the same under either declaration, so a cell that takes `name` or `result`
  as a value is green before and after the repair.
- **The wrong outcome that remains** is a later catalog row whose signature
  is not all words. Cranelift then refuses the second declaration when the
  unit is compiled; no wrong value is produced.
- **Allocated to `dev`(backend) as module evidence:** the accessor value
  path declares through the catalog, so that a second signature is not
  constructible. Where a row is wanted, it compiles one unit that applies an
  accessor and takes it as a value, and reads one declaration.
- **This changes if** `review` or `design`(backend) names a present
  accessor whose catalog signature differs from all words. That is then a
  compile refusal a user can reach, and `qa` allocates the cell.

### 11.6 Handoffs

| To | Item |
|---|---|
| `test` | Condition 23 and §11.4 |
| `design`(backend) | §11.2: §5.1's sequence admits the overwrite. Implementations 2, 3, 5 and 6 of §11.3 are the repairs the cells reject. State whether a function holding a trace form is recompiled when a callee is redefined in the REPL (§11.3, last bullet) |
| `dev`(backend) | §11.5. The repair of §11.1 waits on `qa`'s acceptance of the reds |
| `sprint` | One defect accepted with a provisional mechanism. Order: `test` writes condition 23, `qa` accepts the reds, `dev`(backend) repairs to the design. No action is filed: the failing cells are the record. The §4.12.5 band returns with conditions 7 and 23 together |

## 12. Acceptance of C-REENTER, and what follows from it (2026-12-01)

**Verdict: the reds and controls of condition 23 are accepted, and the
mechanism of §11.1 is confirmed. `dev`(backend) repairs against them once
row TR-3 is decided.**

Read from `test`'s uncommitted working tree. `qa` ran the fifteen C-REENTER
cells, the six C-PROBE cells and the twelve failures of §12.2 in one
foreground run: 34 run, 26 passed, 8 failed.

### 12.1 Condition 23

| Cell | Reading | Ending |
|---|---|---|
| Subject, Run and REPL | Red on clause 1 | `SIGABRT`; `has overflowed its stack` |
| Subject, Link | Red on clause 1 | `SIGSEGV`; stderr empty |
| Reuse, three modes | Red on clause 1 | As the subject |
| Depth control, three modes | Green | Exit 7 |
| Distinct-site twin, three modes | Green | Exit 7 |
| Another thread, Run | Red on clause 1 | `SIGABRT` 0.2 s after launch, on a thread other than `main` |
| Balance, Run | Red on the subject's ending; no balance verdict until the repair | `SIGABRT` |
| Margin control; the ten-second bound | Green | The bound's failure message carries the child's stderr |

- **The attribution is no longer provisional.** The subject and the twin
  differ only in whether the inner entries share the outer entry's site.
  The subject overflows the stack and the twin meets every clause, in every
  mode.
- **The other-thread cell fails on B's thread, at B's entry,** not at A's
  later call: B's entry loads the installed wrappers and B's own covered
  call recurses. It is the same mechanism. What the cell was allocated
  for, a guard held per thread, is separated only on the repaired build.
- **Each red names its ending** and none reaches the bound.
- **The defect class is not `shared-state-write-race`.** No second actor is
  needed and the outcome does not vary. The class is
  `activation-state-overwrite`, added to the
  [vocabulary](../AGENTS.md#defect-repro-notation--defect). `test` restates
  the eight lines, in the field order the tests memory gives.
- **C-PROBE clause 4 is accepted:** six cells green.

### 12.2 Twelve failures of `test`'s sandboxed run are the environment's

All twelve pass in this harness, in one run with the cells above:

- nine socket cells of `concurrency_fanout_web`, `exemplar_web`,
  `exemplar_web_poll`, `launch_grid_corrupt` and `launch_vec_send_corrupt`;
- three `reactor::tests` rows of `cranelisp-intrinsics`.

`test`'s sandbox refuses a local bind (`EPERM`). None is a regression, and
none enters the failing set. A full run from that sandbox reads twelve
above the true set until it is given socket access; `qa`'s gate readings
are taken in this harness.

### 12.3 Condition 24: C-TRACE-REDEF

**24. C-TRACE-REDEF — a trace site records the current body of a redefined
callee.** [§4.12.3](../../spec/04-expressions.md#4123-what-is-traced);
[trace codegen §5.7](../../design/backend/trace-codegen.md#57-evidence),
load-once discriminator. **Safety fence. Green today, measured.** REPL only:
redefinition has no other mode.

- Harm: after a redefinition, a traced call runs the superseded body and
  the trace reports its value. Nothing fails.
- Wrong implementation: a repair of condition 23 that fills a site's
  originals once. It passes every cell of condition 23.
- Fixture: `g` adds 1; `f` holds `(trace (g x))`; `(f 10)` is read; `g` is
  redefined at the same type to add 100; `(f 10)` is read again; `(g 10)`
  is called directly.
- Clauses: the first root's result is `11`; the second's is `110`, with one
  frame of `g` whose result is `110`; the direct call shows 110.
- `qa` read `"11"`, `"110"` and `110` on the Wave 1 build.
- It stands under either repair. Its cost is one REPL cell.

### 12.4 Row TR-3, for the user's decision

- **The end-to-end cells do not change.** Conditions 7, 13, 14, 23 and 24
  read the `Trace` value and the process ending, which row TR-3 leaves as
  they are.
- **What differs is the residual.** The guard repair inside row TR-2 leaves
  one that its design states: an unrecorded form's late store on one thread
  can land in a buffer that a later recording at that site is using. It
  needs two entries a few instructions apart, so no deterministic cell
  holds it, and condition 23's other-thread cell enters B long after A.
  - Under the guard repair it is an asserted property with a named
    falsifier, and a residual the user approves.
  - Under row TR-3 emitted code writes neither buffer, so it cannot be
    constructed.
- **Module evidence under row TR-3,** for `design`(intrinsics) to list: the
  swap fills `originals` for a recording form only; a form that does not
  record writes nothing; an empty slot stays empty. `qa` adds no row.

### 12.5 Handoffs

| To | Item |
|---|---|
| `test` | The class on the eight C-REENTER lines (§12.1); condition 24 |
| `dev`(backend) | Condition 23's reds are the target. The balance cell gives its verdict on the repaired build |
| `sprint` | (1) C-REENTER accepted. (2) The twelve are the sandbox's. (3) Condition 24 allocated. (4) Row TR-3 changes no cell; declining it leaves a cross-thread residual for the user to approve. Next: the user's decision on row TR-3, then `design` and `dev` for the repair; `test` takes its two items in parallel with neither |
| `design`(backend) | §5.7's discriminator is allocated as condition 24 |

## 13. Row TR-3 on a cache hit, and one intermittent module failure (2026-12-01)

**Verdict: the existing cached trace cells run a traced call from a restored
form, so the loader change has a consumer. Their proof of the restore is too
weak to rest on, and no cell holds two restored objects. Condition 25 adds
one clause to the existing cached cells and one new cell. §13.5 records the
`io` failure as intake with a provisional attribution.**

`qa` read source, designs and test sources and ran nothing.

### 13.1 What the existing cached cells show

- **They reach the path.** `s124_trace_root_call_cached`,
  `s124_trace_root_child_control_cached` and the four
  `s124_trace_owning_*_cached` cells of `tests/trace.rs` put the trace form
  in a dependency module, `subject`, launch twice and read the second
  launch. `--run` always compiles the entry module, so a form in the entry
  module would never be restored; these fixtures avoid that.
- **They discriminate the fault, by prediction.** With row TR-3's emitted
  sequence and a loader that relocates text only, the restored `wrappers`
  words are zero and the swap installs them. The call cell then calls
  through an empty word, and the child-control cell reads a recorded frame,
  so a swap that skipped a zero wrapper fails it too. No build has shown
  either red.
- **Their restore proof stops at the manifest.** Each asserts the line
  `module-trace: cache hit (.meta valid) for subject`.
  `src/process_form/cache_restore.rs::cache_validity_check` prints it
  before the macro-clause gate and the object gate, and its comment says
  the line alone does not mean the module was restored. A launch that
  prints it and then compiles `subject` passes every clause without
  entering `Linker::load_object`.
- **Each holds one restored object with one form.** A loader that resolves
  a data relocation against another object's local symbols, or relocates
  only part of what it loads, is not separated.
- **`s124_1090_mixed_restore_subject` and its control do not count.** Their
  trace form is the REPL turn, which is compiled; only its callees are
  restored.

### 13.2 Condition 25: C-TRACE-RESTORE

**25. C-TRACE-RESTORE — a trace form restored from the cache records.**
[§4.12.2](../../spec/04-expressions.md#4122-semantics),
[§4.12.3](../../spec/04-expressions.md#4123-what-is-traced);
[row TR-3, the three load paths](../../design/arch/interfaces.md#the-swap-owns-the-sites-buffers-row-tr-3);
[trace codegen §5.1.1](../../design/backend/trace-codegen.md#511-the-cache-hit-loader-relocates-data).
**Safety fence** on the cache-hit load path. It ranks with condition 23: the
harm is a process that ends on a signal in a program that ran correctly on
its first launch.

- Wrong implementations:
  1. the loader relocates text only (source before the change);
  2. a data relocation resolves through a table shared across objects, so
     one module's `wrappers` entry holds another module's wrapper;
  3. the loader relocates the first entry, or the first data section, and
     leaves the rest zero;
  4. data relocations are applied before the object's text symbols are
     registered, and resolve to nothing or to an earlier object;
  5. the swap skips a zero wrapper, so the launch ends normally and records
     nothing;
  6. the restore silently misses and the module is compiled, so the cell
     passes without the loader.
- **Clause added to the existing cells.** The cached arm of `s124_root_mode`
  also reads `CRANELISP_GOT_TRACE=1` on the restored launch and requires a
  `LinkerWrite` line with `module=subject`.
  `Linker::load_object` emits that event for each named text symbol it
  loads, so the line is observed inside the load. One edit serves the
  three root cells. It rejects implementation 6.
- **New cell: two restored objects.** Fixture properties:
  - three dependency modules, `a`, `b` and `p`, and an entry module that
    imports `a` and `b`;
  - `a` and `b` have the same shape: two functions of their own and one
    function holding one trace form whose body calls both of them and one
    function of `p`. The shapes match so that any per-object local name
    the emitter derives from shape or order is the same in both objects;
  - the second own function of each module is called under the trace, so
    an entry after the first is read;
  - the entry module scores each tree separately, with condition 7's
    readers and the `count-named` reader of `tests/trace.rs`.
- Cells, Run only:

  | Cell | Launch | Reads |
  |---|---|---|
  | Restored subject | The second launch in one directory | Clauses 1 to 4 |
  | Cold twin | The same program in a fresh directory, first launch | Clauses 1, 3 and the negative of 2 |

- Clauses:
  1. the process ends normally with the fixture's value. The ending is
     read before any field, and a failure names it and carries stderr;
  2. the restored launch shows a `LinkerWrite` line for `a` and one for
     `b`. The cold twin shows none for either. The pair proves that the
     line separates a load from a compile;
  3. each form's root carries its body's value, and its tree holds exactly
     one frame of each of its own module's two functions, one of `p`'s
     function and none of the other module's;
  4. the restored value equals the cold twin's.
- Clause 3 rejects implementations 2, 3 and 5. Clause 1 rejects 1 and 4.
  Clause 2 rejects 6.
- Seam: the `Trace` value's fields through the exit value, and the GOT
  trace on stderr.
- **Why Run only.** `--link` gives cached objects to the system linker and
  never enters this loader; conditions 7 and 23 carry Link. A REPL start
  restores a dependency through the same `load_cached_object`, and no
  second loader exists for a REPL cell to separate.
- What it cannot show:
  - the Mach-O relocation arm. This host loads ELF, so only
    `R_AARCH64_ABS64` executes here. Module row 11 has the same limit;
  - that the loader refuses a data relocation of a kind it does not
    implement. The emitter produces only the two absolute kinds, so no
    program reaches the refusal. It is module evidence, and
    [trace codegen §5.7](../../design/backend/trace-codegen.md#57-evidence)
    lists no row for it;
  - that nothing writes `wrappers` after the load. Row TR-3 grades that
    structurally, and module row 9 reads it.
- **Module row 12 stays.** It loads one object in-process and fails at the
  loader's own seam. Condition 25 adds the binary's restore path and the
  second object, which a module row cannot hold.

### 13.3 Completion criteria

For `test`:

1. The clause of §13.2 is in the cached arm of `s124_root_mode`, and the
   new cell and its twin are in `tests/trace.rs`, un-ignored, with
   `// spec:` lines naming §4.12.3 and C-TRACE-RESTORE. They carry no
   `// defect:` line: no defect has been observed.
2. On the build `test` writes against, where emitted code still fills the
   buffers, every cell is green. `test` returns the `LinkerWrite` lines
   observed, and confirms the cold twin has none for `a` or `b`.
3. If `LinkerWrite` does not appear for a restored dependency, or appears
   on the cold twin, `test` returns the output and does not weaken clause
   2 to the manifest line.
4. If the fixture's two objects cannot be given one shape, `test` returns
   the property that failed.
5. A clause map: clause, cell, and the wrong implementation each rejects.

For `dev`(backend), in the change-set that carries the loader change:

6. The cells land in that change-set. A loader change without them has no
   executing consumer.
7. The build that removes the loader's data-relocation step for the
   detection proof of module rows 11 and 12 also runs the three root
   cached cells and the new cell, once. Red on clause 1 is the detection
   reading for the call, child-control and two-object cells. The literal
   cell makes no covered call and stays green (§14.1). `test` took this
   reading; `dev` does not repeat it.
8. On the finished build the same cells are green, with the cold twin.

No further planted fault is allocated. Implementations 2 to 4 are separated
by the fixture on any build that has them.

### 13.4 Handoffs

| To | Item |
|---|---|
| `test` | Condition 25 and §13.3, items 1 to 5 |
| `dev`(backend) | §13.3, items 6 to 8 |
| `design`(backend) | §5.7 has no module row for the refusal of an unimplemented data relocation kind (§13.2). Row 12's "or `qa`'s warm cell if one already exercises it" is answered: row 12 stays |
| `arch` | Condition 25 is the cell the load-path disposition asks for |
| `sprint` | Order: `test` writes condition 25 on the present build, then `dev`(backend) lands the emitted sequence, the loader change and the cells together and returns item 7's reading |

### 13.5 Intake: `two_pool_join_blocking_branch_does_not_starve_reactor`

**Recorded as intake. The attribution is provisional, and one reading that
already exists decides it.**

- **Reported by `dev`(intrinsics):** the module test in
  `crates/cranelisp-intrinsics/src/io/tests.rs` failed once in three
  full-crate runs. `qa` did not run it.
- **What the test asserts:** a `Par` of a 50 ms blocking branch and a 50 ms
  poll branch completes in under 75 ms of wall time, and both results are
  right. The measured interval includes the reactor's start and the first
  use of the blocking pool.
- **Not attributed to the wave's change.** The working tree changes
  `io.rs` in the typed run entry and the bind-field read only. Neither is
  on the `Par` path.
- **Two mechanisms fit, and they have different owners of the fault.**
  - *The instrument.* The join overlapped as designed and took longer than
    75 ms because the host was loaded. The bound leaves 25 ms for thread
    start and scheduling, as an absolute figure. The test is then wrong as
    written; the product is not.
  - *The product.* The poll branch's timer did not start until the
    blocking branch returned, on some interleaving. By the test's own
    construction that takes 100 ms or more.
- **The discriminator is the measured time in the failure message.** Under
  100 ms refutes starvation as the test defines it and leaves the
  instrument. At 100 ms or more neither is refuted, and a control is
  needed: the same test alone on an idle host, repeated, against the same
  test under the full-crate load.
- **It is not closed as an intermittent test.** The
  [failing-test discipline](../AGENTS.md#failing-test-discipline-migrated-from-the-retired-ledger)
  admits two outcomes: a real ordering fault, or a test to correct.
- **Owner on either reading:** `dev`(intrinsics), which owns the module
  and its tests. Intrinsics is this sprint's focus module, so the item is
  resolved in the sprint.
  - If the instrument: the corrected test observes the overlap by a
    property that host latency of this size cannot move. Widening the
    bound alone cannot do it, because the wrong outcome is only twice the
    right one.
  - If the product: a reproduction that holds the interleaving, then the
    repair.
- **No action is filed.** The reading is a question `dev`(intrinsics) can
  answer now. If the message was not kept, `qa` takes the control above in
  a dispatch that may run tests. An action is filed only if the sprint
  closes with the mechanism undecided, since a test that passes most runs
  cannot carry the defect.

| To | Item |
|---|---|
| `dev`(intrinsics) | Return the failed run's message with its measured time, and the load on the host during that run |
| `sprint` | One intake on the focus module, provisional. It does not block the TR-3 change-set, which leaves the `Par` path alone |

## 14. Condition 25 accepted; evidence for the Mach-O loader path (2026-12-01)

**Verdict: condition 25 is accepted with its detection reading. The two
Mach-O findings of `review` are confirmed at their premises on this host,
and their evidence is module evidence that runs here. Execution on macOS
itself is a residual for the user.**

`qa` ran the five cells of §14.1 and the two cells of §14.4 in one
foreground run: 7 run, 7 passed. `qa` planted nothing; the planted reading
is `test`'s.

### 14.1 Condition 25

| Clause | Cells | Rejects | Reading |
|---|---|---|---|
| 1, the ending | Three root cached cells; two-object cell and its twin | 1, 4 | Green. Planted: `SIGSEGV` at the ending assertion in the call, child-control and two-object cells |
| 2, `LinkerWrite` | The same | 6 | Seen for `subject`, `a` and `b` on the restored launches; none for `a` or `b` on the cold launch |
| 3, each tree | Two-object cell and its twin | 2, 3, 5 | Exit 73. The modules' values differ (41 and 69), so a crossed entry also fails the root's result |
| 4, restored equals cold | Two-object cell | | 73 and 73 |

- **Each planted red failed on clause 1,** with the manifest line printed
  and no `LinkerWrite` reached. None failed in setup.
- **The literal cell's green under the plant is the expected reading, not
  a gap.** A zero `wrappers` word harms only a call made through a swapped
  slot inside the extent. `(trace 42)` makes none. The cell is the plant's
  control: the text load, the swap and the restore still work with data
  unrelocated. §13.3 item 7 named three cells where §13.1 predicted two;
  item 7 is corrected.
- **Item 7 is discharged.** `sprint` verified that the plant was reverted.
  The build under test already carries the loader change, so the cells are
  green against the change they guard.
- Fixture properties of §13.2 hold: one shape for `a` and `b`, the second
  function called under the trace, `p` shared, trees scored separately.

### 14.2 The Mach-O path: module evidence on this host

- **Both premises are observed.** `qa` built one object twice, in a scratch
  crate, with `cranelift-object` 0.116.1 and read it with `object` 0.36.7:
  ELF from the host ISA, Mach-O from `isa::lookup_by_name("aarch64-apple-darwin")`.

  | Reading | ELF | Mach-O |
  |---|---|---|
  | Size of every symbol, the GOT atom included | Its extent | 0 |
  | Order of a section's relocations | Ascending offset | Descending offset |
  | Local names | `.Lfn0`, `.Ldata0` | `_.Lfn0`, `_.Ldata0` |

- **The loader is selected by the object's format, not the host.** Symbol
  names, text relocations and data relocations each branch on the parsed
  object. This host is aarch64, so a Mach-O arm64 object can be loaded and
  its code called here. `qa` did not run that load: `Linker::load_object`
  is crate-private. The red of criterion 1 is its measurement.
- **Risk.** On macOS the loader applies the GOT atom's relocation and does
  not zero the atom. Nothing reads the atom on a cache hit, so no program
  fails today; the harm is the loss of the fence that makes an accidental
  read trap. The larger harm is in the evidence: rows 10 and 11 of
  [trace codegen §5.7](../../design/backend/trace-codegen.md#57-evidence)
  do not hold on the format the release ships on, and nothing here says so.
- **Wrong implementations the evidence must reject:**
  1. the extent is taken from `sym.size()` (source today);
  2. the extent runs to the end of the section, so data after the atom is
     zeroed or left unrelocated;
  3. the extent is found from a neighbouring symbol and is wrong for the
     first or last symbol of a section;
  4. the repair branches on the host and not on the object's format, so it
     is never executed here;
  5. a reader of relocations depends on the order the writer emits them.

Completion criteria for `dev`(backend), as module evidence:

1. **Row 11 runs once per object format.**
   `load_object_relocates_data_and_leaves_the_got_atom_zero` builds its
   object for ELF and for Mach-O and makes the same assertions on each.
   The Mach-O leg is observed red on the present loader, on the atom's
   bytes, before the repair. `dev` returns that failure message.
2. **The fixture brackets the atom.** In the atom's section, one writable
   datum with non-zero initial bytes precedes the atom and one follows it.
   After the load both hold their bytes and the atom's whole extent is
   zero. This rejects implementations 2 and 3.
3. **The read-only table holds at least two entries,** each against a
   different local function, and each is read after the load and called.
   This rejects implementation 5 in the loader and a first-entry-only
   relocation on either format.
4. **Row 10 runs once per object format.**
   `wrappers_are_relocated_read_only_data` finds exactly one `wrappers`
   buffer on each, matches entries to relocations by offset and not by
   iteration order, and takes no extent from `sym.size()`. Its Mach-O leg
   is observed red before the repair.
5. **No leg is selected by the host.** No `cfg(target_os)` and no
   early return on the format: both legs execute on Linux and on macOS.
6. If a Mach-O object cannot be loaded or compiled for on this host, `dev`
   returns the error to `qa` and does not drop the leg.

- No end-to-end cell is allocated. The binary on this host writes and loads
  ELF only, so no program reaches the Mach-O arm.
- No planted fault is allocated beyond the two reds above.
- What these rows cannot show: that macOS maps and executes the loaded
  pages, that the macOS system linker accepts the object, and that the
  Apple object writer on a macOS host matches the one read here.

### 14.3 Residual, for the user's approval

**Execution on macOS is not observed in S126.** Every reading in this
document was taken on aarch64 Linux.

- Not evidenced: condition 25's cells, the cached trace cells and the
  backend module tier, run on a macOS host.
- What §14.2 leaves of it: faults of the host, not of the loader's
  parsing or relocation logic.
- Falsifier: on macOS, `cargo nextest run -p cranelisp-backend` and
  `cargo nextest run --test trace`. A red in either that is green here
  refutes the claim that §14.2's rows stand in for the host.
- `qa` recommends that Phase H's release provenance takes that run as a
  gate, since macOS is a shipped host. The scheduling is `sprint`'s and
  the user's.

### 14.4 The two `launch_*_corrupt` cells

`launch_grid_corrupt::launched_strand_grid_get_assoc_does_not_corrupt_heap_neg`
and
`launch_vec_send_corrupt::launched_strand_two_live_vecs_send_does_not_corrupt_heap_neg`
are the only cells of their files and are two of §12.2's nine socket cells.
Each binds `127.0.0.1:0` in its harness. They are absent from the opening
failing set (§1.3) and passed in this run. A change from red to green
between a sandboxed run and this harness is the environment's, not the
wave's.

### 14.5 Handoffs

| To | Item |
|---|---|
| `dev`(backend) | §14.2, criteria 1 to 6, with the repair of both findings in one change-set |
| `design`(backend) | Rows 10 and 11 of §5.7 run per object format; the atom's extent no longer comes from the symbol's size |
| `review` | One finding-scoped re-read of the repair. Its finding 1 calls the loader test's zero check vacuous on Mach-O; by source it would fail there, since the atom takes the relocation. Either reading is unobserved on macOS and criterion 1 settles it |
| `sprint` | (1) Condition 25 accepted; item 7 discharged. (2) Mach-O evidence allocated to `dev`. (3) The residual of §14.3 goes to the user. (4) The two cells are the sandbox's |

## 15. The Wave 1 close (2026-12-01)

**Verdict: Wave 1 is adequate. The full run has no red outside the opening
set, the cells allocated to later waves and one checkpoint item. Conditions
7, 13, 14, 16, 23, 24 and 25 are final. Nothing is returned. One cell is
allocated to `test` (condition 26) and does not hold the wave.**

Read from the uncommitted Wave 1 working tree. `qa` built with
`cargo nextest run --no-run`, ran `cargo nextest run --no-fail-fast` once
with no other agent running tests, and ran one three-mode probe in a scratch
directory after the run ended.

### 15.1 The run

- **8,694 run, 8,421 passed, 273 failed, 1 skipped, 255 s.** No timeout; no
  test binary ended on a signal.
- **Build warnings: none from a workspace crate.** The `nix v0.28.0` notice
  stands.
- The total and the failing names equal `dev`(backend)'s reading of the same
  tree (8,692 run and 273 failed before the two per-format rows were added).

### 15.2 The failing set, reconciled by name

| Group | Cells | Traces to |
|---|---|---|
| The opening set of §1.3 | 89 | Every name of §1.3 fails; the five T-STACK cells under the names of §9.7. None passes |
| `robust_primitive_results` | 73 | Conditions 1 to 5 and 12 (C-DIV-GONE, C-MACRO-DIV, C-DISCOVER): row RP-1 |
| `unicode_string_scalars` | 80 | Conditions 17 to 22: S126-Q8 to Q11 |
| `substring_no_abort` | 3 | R-SUBSTR |
| `spec_07_traits::s126_operator_global_*` | 5 | R-OPMAP: row PN-1 |
| `concurrency_v9_select::s126_empty_select_*` | 6 | Condition 8: S126-Q3 |
| `trace_unrecorded_forms::s126_trace_division_*` | 3 | Condition 10, C-DIV-TRACE: `div-i64` through its slot |
| Migrated controls | 12 | `ra_annotation_qualifier_0682` 1, `spec_11_stdlib::arithmetic_div_int`, `spec_12_runtime` 6, `spec_appendix_a_builtins` 4. Each is blocked on a bare-result signature, or red on a value (`primitive_substring_basic`) |
| `discover_tests_scope_is_current_module_named_modules_only_not_through_imports` | 1 | R4's restored cell, blocked on `vec-get` |
| `public_api_relocations` | 1 | The baselines are regenerated at the Phase 5 checkpoint (root `AGENTS.md`); rows B18, TR-1 to TR-3 and SL-1 are in source |
| **Total** | **273** | |

- **Against the set of §10.1 (288):** the sixteen cells of conditions 7, 13
  and 14 now pass, and `public_api_relocations` fails. Nothing else differs.
  Condition 23's eight cells went red and green inside the wave.
- **Each sampled red fails for its recorded reason.** `qa` read the failure
  text of the twelve migrated controls, the scope cell and one cell each of
  conditions 2, 8, 10 and 12: a type mismatch against `Option`, an unbound
  `div-i64` through the test prelude, `select over empty collection`, or a
  value. None fails in setup and none ends on a signal.

### 15.3 Adequacy, per condition

| Condition | State | Reading in this run |
|---|---|---|
| 7 C-NEST | **Final** | Ten cells green: the field, count and balance clauses have now run and hold in every mode |
| 13 C-FOREIGN | **Final** | Three green, with `s126_trace_overlap_control` and the margin control green in the same run |
| 14 C-Q18 | **Final** | Three green; the overlap control green in the same run, so the 7 is the clause and not a lost overlap (§9.7) |
| 16 C-PROBE | **Final on aarch64** | Six green with the reader cell. The x86-64 arm is unrun, as §10.3 records |
| 23 C-REENTER | **Final** | Fifteen green: subject, reuse, depth, twin, balance (7 against 7), other thread, and the bound's own cell. Recorded red in §12.1 |
| 24 C-TRACE-REDEF | **Final** | Green under row TR-3, as before it |
| 25 C-TRACE-RESTORE | **Final on ELF** | The three root cached cells, the two-object cell and its cold twin green. Mach-O: module rows per format (§14.2), reviewed; macOS execution is §14.3's residual |
| 9 C-CHILD, 11 C-LIB-COV, 15 C-ALLOC | Stand | Green |
| 6 C-STACK, 8 C-SELECT-EMPTY | Accepted reds | Wave 2 |
| 10 C-DIV-TRACE | Provisional | Red on the missing child; the argument and result clauses run when `div-i64` is slot-only |
| 1 to 5, 12 (C-DIV-GONE, C-MACRO-DIV, C-DISCOVER), 17 to 22 | Provisional, as §9.4 | Row RP-1 and the string bodies |
| 12 C-NO-RAISE | Green | Final when row PN-1 lands |
| 26 C-TRACE-MARK | Allocated in §15.4 | No cell yet; `qa`'s probe is its first reading |

- **Module evidence consumed:** the per-crate tiers ran inside the full run
  and are green, with `review`'s readings of each step (the dispatch log).
  `qa` did not repeat `dev`'s red-before readings or planted faults.
- **Not blocking, for `test` with its next change to the file:**
  `s126_trace_overlap_control` still accepts `::skipped::` as B's root name
  (`tests/trace_unrecorded_forms.rs`, the control's fixture and its REPL
  alternative). The build no longer produces that name. The subject cells
  read `::untraced::` strictly, so no condition is weakened.
- **For `test` at the commit that carries the repair:** the eight C-REENTER
  `// defect:` lines take `fixed=` and past-tense comments.

### 15.4 Condition 26: C-TRACE-MARK

**26. C-TRACE-MARK — a trace shows a function value as `#closure` and a
nested `IO` value as `#io`.**
[§12.9.1](../../spec/12-runtime.md#1291-format-by-type); row TR-1;
[trace codegen §5.5](../../design/backend/trace-codegen.md). Acceptance
evidence. **Green today, by `qa`'s probe in the REPL.** It ranks below every
condition above: the harm is a wrong display string.

- Why a cell when both seams have module rows: `descriptor_fn` and
  `descriptor_io` (intrinsics) render a hand-built descriptor, and
  `an_io_value_bakes_the_io_marker` (backend) bakes one `IO` type at the top
  of a descriptor. No row runs a traced call whose argument holds either
  value.
- Wrong implementations the module rows pass:
  1. an `IO` value inside a constructor field is baked as an ADT, so the
     trace shows the node;
  2. a function-typed parameter or result reaches the formatter through a
     non-concrete descriptor and shows something else;
  3. the marker holds in the JIT and not in a linked or restored object;
  4. formatting reads or consumes the value, and the traced call's own
     result changes.
- Fixture properties: one traced call takes a named function as an
  argument; one takes a constructor holding an `IO` value that is never
  forced; one returns a closure. Each traced call's own value is read too.
- Clauses, in Run, Link and the REPL: the first parameter string is
  `#closure`; the constructor's is `(Box.Wrap #io)`; the result string is
  `#closure`; each call's value is the fixture's.
- Seam: the `Trace` value's fields through the exit value, as condition 7.
- `qa` read `"#closure|(Box.Wrap #io)|#closure"` in the REPL on the Wave 1
  build; Run and Link ended normally and their values were not read.
- **Limit:** no red is recorded. The band's earlier text states the wrong
  display by source, and nobody observed it. `dev`(intrinsics) recorded the
  renderer rows red before its step. No planted fault is allocated.
- Completion for `test`: three cells in `tests/trace.rs`, un-ignored, with
  `// spec:` naming §12.9.1 and C-TRACE-MARK and no `// defect:` line; a
  cell that is red returns to `qa` with its output.

### 15.5 The `wrappers` entry count is not pinned

**Decision for `dev`(backend): `wrappers_are_relocated_read_only_data` keeps
no literal entry count.**

- **The three entries, read from source and not measured:** discovery takes
  every slotted callable of function type in a covered module
  (`discover_traced_fns_from_tables`). `trace_unit_tables` installs `ident`,
  the `MkNamed` constructor and the row's own `probe` in `user`. `dev`
  confirms or refutes this with one reading of the three relocation targets.
- **A literal 3 rejects no wrong emitter.** It states the shared fixture's
  population, changes whenever that fixture gains a callable, and belongs to
  discovery's rows (trace codegen §1), not to this row.
- **What the row leaves open** is a table with more words than relocations.
  The linked trace cells and condition 25 reject it: an unrelocated word is
  installed for a covered slot and the call through it ends the process.
- If `dev` wants the count at this seam, it is derived from the fixture's
  table (the slotted function callables of `user`), never written as a
  number.

### 15.6 Bands

Edited in place by `qa`:

| Row | Now |
|---|---|
| §4.12.5 | `Tested+Neg`, conditions 7, 13, 14 and 23 |
| §4.12.6 | `Tested+Neg`, conditions 7 and 13 |
| §4.12 heading | Still uncovered: §4.12.2, §4.12.3 and §4.12.9 await re-judgment |
| §12.9.1 | `Tested`: the REPL marker cells (green since S125) and the three module rows for trace output; names condition 26 |
| §2.3.6; §12.7.2; REPL §16.2 outcome paragraph, §16.5, §16.6; appendix A `discover-tests` | Deleted test names removed. §16.6 and appendix A keep live cells; §16.5 names C-DISCOVER's red cell; §12.7.2 and §16.2 stay uncovered |

- `spec_coverage_reconcile.py`: no broken name (three before); 59 cleared
  rows await the pass of §7.6 (63 before). `spec_link_check.py`: none
  mis-cited.
- The document checker reports no finding in `spec/`, `repl/` or
  `tests/plan/`. Repository-wide it reads 516, of which 511 are
  `ignored-path`.
- **ACT-1110 is resolved in source and evidence:** `trace.rs` names the
  root `::untraced::`, and conditions 7 and 13 read the name and the
  result. `qa` deleted the action on 2026-12-01.

### 15.7 The `io` intake of §13.5

`two_pool_join_blocking_branch_does_not_starve_reactor` passed in this run,
in 0.059 s. One pass decides nothing. The intake stays open and provisional:
`dev`(intrinsics) owes the failed run's message with its measured time.

### 15.8 Handoffs

| To | Item |
|---|---|
| `test` | Condition 26 (§15.4); the two notes of §15.3 |
| `dev`(backend) | §15.5 |
| `dev`(intrinsics) | §13.5's reading, still owed |
| `design`(int) | `design/int/observability.md` line 252 cites the cell `panic_exit_flushes_pre_panic_trace_events_to_file` in a `panic_streams` test file that was removed with the panic cells, so the paragraph's *measured* grade has no executing check |
| `sprint` | (1) Wave 1 is adequate; its tests and source are uncommitted. (2) The checker's other four findings are in `sprints/actions/ACT-1111-…` and [`sprints/s125-architecture-review.md`](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/sprints/s125-architecture-review.md). (3) ACT-1110 is deleted; `design/intrinsics/trace-runtime.md` line 15 still links it, for `design`(intrinsics). (4) Next: Wave 2, `dev`(intrinsics); `test` takes condition 26 beside it |

## 16. The Wave 2 close (2026-12-01)

**Verdict: Wave 2 is not adequate yet. One item holds it: the drain of the
owed trace recompile installs code without binding it to the generation it
compiled from, and no evidence rejects that (§16.5). Everything else the
wave built is adequate. The full run has no red outside the opening set,
later-wave cells and the checkpoint item.**

Read from the uncommitted Wave 2 working tree. `qa` built with
`cargo nextest run --no-run`, ran `cargo nextest run --no-fail-fast` once
with no other agent running tests, and then ran the binary alone in scratch
directories (§16.3, §16.4).

### 16.1 The run

- **8,729 run, 8,474 passed, 255 failed, 1 skipped, 250 s.** No timeout; no
  test binary ended on a signal.
- **Build warnings: none from a workspace crate.** The `nix v0.28.0` notice
  stands.

### 16.2 The failing set, reconciled by name

- **Against the Wave 1 close (273, §15.2): no name is new, and 18 pass.**

  | Now green | Cells | Change |
  |---|---|---|
  | `spec_12_runtime::s125_stack_exhaustion_*_reports_stack_exhausted` | 5 | Row SD-1, handler and install |
  | `concurrency_v9_select::s126_empty_select_*` | 6 | S126-Q3 |
  | `concurrency_cancellation::s124_0977_{race,select,timeout}` | 3 | Defect 0977 |
  | `spec_10_io::run_mode_reused_poll_leaf_{suspends_on_each_sequential_force,in_flight_capacity_one_serialises}` | 2 | Row PR-1 |
  | `trace::s124_1087_subject_run_first_launch`, `trace::s124_1090_mixed_restore_subject` | 2 | Defects 1087 and 1090 |

- **Against `dev`(`src/`)'s last run (256):** the same names less
  `spec_08_modules::s124_parent_switch_definition_with_two_super_children_survives_restart`,
  which passed here. §16.3 attributes it.
- **The 255 by group.** The opening set of §1.3 less the 15 opening cells
  above (74); `robust_primitive_results` 73; `unicode_string_scalars` 80;
  `substring_no_abort` 3; `s126_operator_global_*` 5;
  `s126_trace_division_*` 3; the twelve migrated controls; the
  `discover_tests` scope cell; `public_api_relocations`. Each traces as
  §15.2 records: rows RP-1 and PN-1, S126-Q8 to Q11, and the checkpoint.

### 16.3 Intake: a call through an unset slot on a restarted REPL

**A real defect, present at the checkpoint. It is not Wave 2's, nor
Wave 1's. Attributed to `src/`; the code-level mechanism is a hypothesis.**

- **Reported by `dev`(`src/`):**
  `s124_parent_switch_definition_with_two_super_children_survives_restart`
  ended once on `SIGSEGV` in a full run, on the restarted launch, after
  printing `:primitives/Int 41`.
- **The instrument.** The cell's two sessions, run with the binary alone:
  a cold session, then one restart, in a fresh directory each time (a
  *pair*). 28 workers on 14 cores run 300 pairs each, 8,400 restarts.
  The script is `seg/stress.sh` in `qa`'s scratch directory, mode `pair`.

  | Binary | Restart correct | `SIGSEGV` after `41` | Exit 0, `(p.b/bf)` refused |
  |---|---|---|---|
  | Checkpoint `cfb2eae1`, built from `git archive` | 8,260 | **129** | 11 |
  | Wave 2 working tree | 8,235 | **159** | 6 |
  | Checkpoint, one worker, 400 pairs | 400 | 0 | 0 |
  | Wave 2 tree, second and later restarts of one directory, 28 workers | 9,464 | 0 | 0 |

  The last row is 28 workers by 39 and by 299 later restarts. The 56
  first restarts of those two runs gave one fault and one refusal.
- **The wave is refuted as the cause.** The checkpoint faults at the same
  order under the same load (1.5% against 1.9%).
- **The fault, read from 129 checkpoint cores and 15 of the wave's.** The
  main thread is in the expression's compiled code, called from
  `cranelisp_run_program` under `execute_compiled_expr`. Its return address
  is 32 bytes into that code, and the program counter is the callee word it
  loaded: zero in 109 of the 129 and in 12 of the 15, and otherwise an
  address in data (a C-library data page, the heap).
- **The other face.** The refusal reads `Error: module error at 0..0:
  in-memory codegen incomplete for 'p.b'`, and the session continues. A
  conforming expression is refused.
- **The sibling that differs in the claimed cause.** On the first restart
  `p.b` is compiled, not restored: `CRANELISP_MODULE_TRACE` shows cache
  hits for `p.a` and `p` only, and the cold session logs `manifest entry
  for p.a deferred: p unsettled`. On the second restart `p.b` is restored
  too. The restored sibling never deviates (0 in 9,464); the compiled one
  does.
- **Mechanism: placed by `design`(int), and `qa`'s first reading refuted.**
  Two loads of one module left a table whose slots nobody filled; the
  non-zero words are the freed slab of a replaced table. Either child can be
  the one that misses on the first restart, and the miss is safe.
  [Binary design §7.1, *One claim per load*](../../design/int/int.md#71-cache-hit-flow-inside-register_module)
  carries it; §17.1 closes the measurement.
- **Authority:** [REPL §15.4](../../repl/spec/15-session-persistence.md) and
  spec §8.3.8, which the cell cites: a restarted session evaluates what the
  first did.
- **Class:** `null-got-slot` for the fault, by its face; the mechanism's
  class is set when the mechanism is placed.
- **Why coverage missed it:** the cell is the coverage, and it deviates
  about once in 60 restarts under a 28-way load and not at all alone. A
  full run executes it once.
- **Evidence owed, to `dev`(`src/`) after `design`(int) places the
  mechanism:** a module row that holds the interleaving with a hook and is
  red before the repair. No end-to-end cell can hold it; the cell above
  stays as corroboration.
- **Closure is by the same measurement:** 8,400 pairs at 28 workers on the
  corrected build, against 129 and 159 here. `qa` takes that run.
- **No `test` handoff.** A reproduction from outside the process does not
  fail on demand, so it cannot carry the defect. If the sprint closes with
  the repair unscheduled, `sprint` files an action, since no failing test
  holds this.

### 16.4 Adequacy, per condition

| Condition | State | Reading in this run |
|---|---|---|
| 6 C-STACK | **Final on aarch64 Linux** | Five subjects and the shallow control green. Recorded red at the opening (§1.3) and at the Wave 1 close |
| 8 C-SELECT-EMPTY | **Final** | Six green, `Int` and `String`, three modes. Recorded red at the Wave 1 close on `select over empty collection` |
| 0977 | **Closed** | Three subjects green with the winner, launched and inline controls. `review` and `design` read the context-join deviation; no cell depends on which context the winner's work joins |
| T-POLL-REUSE | **Closed; §4's attribution is confirmed** | Both subjects green with the capacity-two control and the two fresh-leaf controls. Row PR-1 gives each force its constructed state, and the cells flipped on it |
| 15 C-ALLOC, 16 C-PROBE, 9 C-CHILD | Stand | 2, 8 and 6 green. C-CHILD's interrupted test now ends under row SD-1's handler and still reads `killed by signal N` |
| 1090 | **Closed** | The module pair of [binary design §6.1](../../design/int/s125-binary-clean.md#61-read-publication-before-the-tables-1090) is the discriminating evidence; the run-dependent cell is corroboration, green here |
| 1087 | **Open on condition 27** | The first-launch cell and its four siblings green. §16.5 and §16.6 |
| §13.5, the `io` intake | **Closed: the instrument** | §16.7 |
| 10, 1 to 5, 12, 17 to 22, 26 | As §15.3 | Waves 3 and 4; condition 26 has no cell yet |

- **Module evidence consumed:** `dev`'s red-before rows and planted faults
  for SD-1, PR-1, 0977, ACT-1113, 1090 and the drain's failure semantics,
  with `review`'s readings. `qa` repeated none.
- **For `test` at the commit that carries the repairs:** the `// defect:`
  lines of T-STACK (5), 0977 (3), T-POLL-REUSE (2) and
  `s124_1087_subject_run_first_launch` take `fixed=` and past-tense
  comments. `s124_1090_mixed_restore_subject` has none to change unless
  `test` finds one.

### 16.5 Condition 27: C-DRAIN-GEN

**27. C-DRAIN-GEN — a drain installs code only for the generation it
compiled from.**
[Binary design §6.2](../../design/int/s125-binary-clean.md#62-1087-the-owed-trace-recompile),
item 3, *Generation binding*. **Safety fence** on the slot-and-owner
agreement of [session transaction](../../design/int/session-transaction.md).
Module evidence, for `dev`(`src/`), red first. It ranks with condition 23:
the harm is a redefinition silently replaced by older code.

- **Found by `review`** in `src/trace_recompile.rs::recompile`: codegen runs
  from the live bodies and writes each target's live slot before the write
  guard is taken. A publication between the two is overwritten.
- **Wrong implementations the row must reject:**
  1. the source today: compile and slot write before the guard;
  2. the token is checked under the guard, but codegen has already run and
     written the slot;
  3. the token is the slot index without the word, so a redefinition in
     place passes the check;
  4. on a mismatch the drain clears the module's owed entry, so a flagged
     republication is never recompiled;
  5. on a mismatch the drain restores the words it read first, which
     reinstates the displaced code.
- **Fixture properties:**
  1. One owed module with one owed target. The hook the design names runs
     between the drain's token read and its guard, on the draining thread.
  2. The hook republishes the same target **in place**: the slot index is
     unchanged and only the word differs. This is what rejects 3.
  3. The republished body differs from the first in its value, so stale
     code is a wrong result and not only a different address.
  4. Two legs differ in one thing: the republication's batch is unflagged
     in one and flagged in the other.
- **Clauses, read after the drain returns:**
  1. the slot holds the republication's word;
  2. the attached owner is the republication's, and the retention pool
     gained no owner from the drain;
  3. where the harness can call through the slot, the call returns the
     republished body's value;
  4. unflagged leg: the module is not owed. Flagged leg: it is owed, and a
     second drain with an idle hook installs code and clears it;
  5. the drain returned without an error.
- **Negative leg:** with an idle hook the drain installs, as
  `a_published_prelude_blind_batch_is_owed_until_drained` already shows.
  That row stands as the control and must run the hooked path.
- **Red first.** `dev` returns the failing clause of the unflagged leg on
  the source as it stands. `qa` expects clause 1 or 2.
- **No end-to-end cell.** The drain runs on the evaluating thread, and
  nothing outside the process can place a publication of the same target
  between its read and its guard.
- **What the row cannot show:** that a shipped path publishes during a
  drain at all, and that the guard held across codegen cannot deadlock. The
  second is the design's asserted claim; its falsifier, a hang at a drain
  point, is what the five `s124_1087_*` cells and condition 28 would show
  as a timeout.
- `review` re-reads the repair once, finding-scoped.

### 16.6 The 1087 gaps `dev` named

`qa` ran the cell's fixture by hand on both binaries, three runs per leg.
The score is 41 when the `p/f` frame is recorded and 40 when it is not.

| Leg | Checkpoint | Wave 2 tree |
|---|---|---|
| `--run`, first launch | 40, 40, 40 | 41, 41, 41 |
| `--no-cache --run` | 40, 40, 40 | 41, 41, 41 |
| REPL start, `(main)` | 40, 40, 40 | 41, 41, 41 |
| REPL start with `--no-cache` | 40, 40, 40 | 41, 41, 41 |

| Gap | Decision |
|---|---|
| REPL start | **Allocated: condition 28** |
| `--no-cache` | **Not allocated.** It reaches the drain at the same point as `--run`, and no wrong implementation passes the first-launch cell and fails this leg. Observed above |
| A stdlib recompile count of zero | **Not allocated.** `stdlib/` holds no `trace` form (a search of the tree), and `owed_targets` owes only bodies that hold one, which `only_trace_bearing_targets_of_a_prelude_blind_batch_are_owed` pins. Falsifier: a stdlib module that gains a `trace` form |
| `/clif` shows the replaced code | **Accepted as the design's residual,** subject to §16.8. REPL §3 promises the IR of a definition and no cell reads `/clif` as trace evidence |
| The test runner's drain point | **A residual, §16.8.** No cell runs a `trace` form in a test of a module compiled before its prelude published |

**28. C-1087-REPL — a REPL start records the frames a restored launch
records.** [§4.12.3](../../spec/04-expressions.md#4123-what-is-traced);
binary design §6.2 item 4. Acceptance evidence, for `test`. Expected green;
red on the checkpoint by the table above.

- Wrong implementation: the drain is absent from the evaluation path, or
  runs after the expression's code.
- Fixture: `s124_prelude_child_fixture(false)` through
  `s124_trace_invoke(…, "repl")`, which the file already has.
- Clause: the score is 41, on a first launch.
- Control: the prelude-function fixture in the REPL scores 41.
- Completion: one subject and one control in `tests/trace.rs`, with
  `// spec:` naming §4.12.3 and the 1087 `// defect:` line with `fixed=`.

### 16.7 The `io` intake of §13.5 is closed

**Attributed to the instrument.** `dev`(intrinsics) returned 80 readings of
the old test between 50 and 68 ms. Every reading is under 100 ms, which
§13.5 set as the refutation of starvation. The test now asserts an ordering:
the poll branch is polled inside the blocking branch's active interval.
`dev` planted both serial orders and each failed; `review` re-read it and
closed its finding. It passed here in 0.009 s. No action is filed.

### 16.8 Residuals, for the user's approval

1. **macOS is not observed (extends §14.3).** Row SD-1's handler reads
   Darwin `ucontext_t` fields that this host never compiles. `review`
   compared the layouts with Apple's headers by reading. Not evidenced:
   C-STACK's five cells, C-ALLOC and C-PROBE on a macOS host, and that the
   Darwin arm builds. Falsifier, on macOS: `cargo build`, then
   `cargo nextest run --test spec_12_runtime --test process_resource_failures`.
   `qa` recommends it joins §14.3's run as one Phase H gate.
2. **`/clif` after a recompile shows the first compile** (binary design
   §6.2). Harm: a reader of `/clif` at a REPL start sees a trace site's
   earlier code. It executes nothing.
3. **The test runner's drain point has no end-to-end cell.** Harm: a `trace`
   form inside a test omits frames on a first launch if that drain is lost.
   The drain itself is evidenced at the two other points.
4. **A macro clause is not a drain point** (binary design §6.2). No shipped
   module has a `trace` form in a clause body.
5. **C-STACK and C-PROBE are read on aarch64 Linux only;** x86-64 is unrun
   (§10.3).

### 16.9 Bands and handoffs

Edited in place by `qa`:

| Row | Now |
|---|---|
| §12.7.5 | Partial: stack exhaustion and failed allocation `Tested+Neg` (conditions 6 and 15); the deadlock paragraph is not built (ACT-1118) |
| §10.12.8, *Empty `select`* | `Tested+Neg`, condition 8; the `select` table row is partial and points to it |
| §10.8.1; §10.12.4.1 item 4 | The reused poll leaf is `Tested`; the two "RED" notes are removed |
| §10.12.7 item 5 | `Tested+Neg`, the three 0977 cells and their controls |
| REPL §16.2 | Heading and outcome paragraph `Tested+Neg` with condition 9's six cells; the child-ending row `Tested`, its non-zero-status reason at module tier (§7.5) |

- `spec_coverage_reconcile.py`: no broken name; 54 cleared rows await the
  pass of §7.6 (59 before). `spec_link_check.py`: none mis-cited.
- The document checker reports no finding in `spec/`, `repl/` or
  `tests/plan/`. Repository-wide it reads 515, of which 511 are
  `ignored-path`. The other four are `sprint`'s: three stale source symbols
  in `sprints/actions/ACT-1111-…` and [`sprints/s125-architecture-review.md`](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/sprints/s125-architecture-review.md),
  and `sprints/ROADMAP.md` line 59, which links the deleted ACT-1113.

For `arch`: the three `run_mode_reused_poll_leaf_*` cells (two subjects and
the capacity-two control) and the five `s125_stack_exhaustion_*` cells are
green, with the shallow control. The five are named
`…_reports_stack_exhausted`. 0977 is green, so the gap note of
`effect-concurrency.md` §9 can go.

| To | Item |
|---|---|
| `dev`(`src/`) | Condition 27, red first, with the generation binding; then the module row of §16.3 once `design`(int) places it |
| `design`(int) | §16.3: place the mechanism, and read why `p.b` is compiled on the first restart |
| `test` | Condition 28; the `fixed=` lines of §16.4; condition 26 still owed |
| `review` | One finding-scoped re-read of the generation binding |
| `sprint` | (1) Wave 2 is not adequate until condition 27 is red, then green. (2) §16.3 is a memory-safety defect at the checkpoint in `src/`, outside the wave's changes; schedule or file. (3) Five residuals for the user. (4) `design`(int)'s request for an armed exit-path cell (`observability.md` §7.1) was not read in this close |

## 17. The Wave 2 close, second pass (2026-12-02)

**Verdict: Wave 2 is not adequate yet. Condition 27 is accepted and the
restart fault is closed by measurement. Two items hold the wave: `review`'s
three findings on the load-claim repair, which have no evidence until rows 5
to 8 of condition 29 are red and then green (§17.3), and one refusal of a
conforming expression in 42,000 restarts, which is not placed (§17.2).**

Read from the uncommitted working tree that carries the generation binding
and the load claim. The binary under stress is a copy of
the debug `cranelisp` build taken with no source newer than it.

### 17.1 The restart fault of §16.3 is closed

The instrument and load of §16.3, unchanged: pairs at 28 workers on 14
cores, 300 pairs a worker.

| Build | Restarts | `SIGSEGV` | `in-memory codegen incomplete` | Other refusal |
|---|---|---|---|---|
| Checkpoint `cfb2eae1` (§16.3) | 8,400 | 129 | 11 | 0 |
| Wave 2 before the claim (§16.3) | 8,400 | 159 | 6 | 0 |
| Claim build, first round | 8,400 | **0** | **0** | 1 |
| Claim build, four more rounds | 33,600 | 0 | 0 | 0 |
| Claim build, `CRANELISP_MODULE_TRACE=1`, six rounds | 50,400 | 0 | 0 | 0 |
| Claim build, module and scheduler trace, two rounds | 16,800 | 0 | 0 | 0 |

- **Closed.** Both faces the claim was designed against are absent in
  109,200 restarts, against 1.5% and 0.13% at the checkpoint. The fault's
  class stays `null-got-slot`; its record is binary design §7.1.
- **Every first session was correct** in all 109,200 pairs.
- **No cached load failed on an unresolved `__cranelisp_got_*` symbol, and
  no import reported `not found in module`.** Any such refusal would have
  changed a turn's value and been counted. The fixture has one restored and
  one compiled sibling under a parent, and no thread is held in a claimant
  section, so this count has little power against findings 1 and 2 of
  §17.3. It corroborates; rows 5 to 8 measure.

### 17.2 Intake: `module 'p.b' has no member 'bf'`, once

**A conforming expression refused once in 42,000 untraced restarts. Not
placed, and not attributed to the claim repair. Attributed to `src/`,
provisionally.**

- **Observed:** pair 256 of worker 16, first round. The restart printed
  `:primitives/Int 41`, then `Error: module error at 1..7: module 'p.b' has
  no member 'bf'`, then `:primitives/Int 16`, and exited 0 with an empty
  standard error. The cold session of the same pair was correct.
- **Not seen before:** neither §16.3 run printed this text. That does not
  show the repair introduced it. At this rate the two earlier runs, 16,800
  restarts with 1.9% ending early, would be expected to show it less than
  once.
- **The trace observation was not obtained.** 67,200 traced restarts did not
  deviate, and the failing pair was untraced. Its cache holds valid entries
  for `p`, `p.a`, `p.b` and `user`, written at the restart's own shutdown, so
  it does not say which child was restored.
- **Mechanism, a hypothesis read from source.** `process_form.rs` raises
  this error when typecheck reports the member absent and
  `fq_module_is_loaded` then answers that the module is ready for
  declaration. The two are separate reads. A fresh `p.b` whose table exists
  without definitions at the first read and whose generation publishes
  before the second gives this refusal.
  - *Refuted if* the module trace of a failing restart shows `p.b` published
    before the turn's typecheck began. A restored `p.b` does not refute it:
    a restore can install and publish inside the window too
    ([binary design §6.3.2](../../design/int/int.md#632-the-gap-verdict-reads-readiness-before-the-tables)).
  - No sibling case was built: the window cannot be held from outside the
    process.
- **Not `review`'s finding 2 as written.** That finding's face is
  `'g' not found in module 'b'` from an import; this is a qualified
  reference, and it passes through a readiness test already. Whether the
  *satisfied means published* rule closes it is `design`(int)'s to read.
- **Authority:** as §16.3. **Class:** `wrong-reject` by its face; the
  mechanism's class is set when it is placed.
- **Evidence owed, after `design`(int) places it:** a hooked module row in
  `src/`, red first, on the pattern of condition 29. No end-to-end cell can
  hold it.
- **Closure is by the same measurement:** five untraced rounds, 42,000
  restarts, with no refusal of any text. One round is not enough to see a
  rate of this order.
- **Placed and repaired:** §18.2.

### 17.3 Condition 29: C-LOAD-CLAIM

**29. C-LOAD-CLAIM — one claimant loads a module, a restore links only
against tables that exist, *satisfied* means published, and a published
restore always ends.**
[Binary design §7.1](../../design/int/int.md#71-cache-hit-flow-inside-register_module),
*One claim per load* and its three review-finding rules. **Safety fence** on
the restart fault of §16.3 and on restoration parity. Module evidence, for
`dev`(`src/`), red first. It ranks with condition 27: the harms are a call
through an unset slot, a valid program refused, and a session that never
returns.

`qa` allocates the eight rows the design states and adds no row. The design
carries each row's hooks, interleaving and red-as-built clause; this
condition states what each must reject.

| Rows | Risk | Wrong implementation rejected | State |
|---|---|---|---|
| Rows 1 to 4 | Two loads of one module; a table visible before registration | The source at the checkpoint; registration after a vacant-only install; a loser that registers fresh; a claim taken after the install | Built. `dev` reports each red first; green in §17.5's run. Consumed, subject to `review`'s reading |
| Row 5 | Finding 1: `M.o` is relocated before a claimed dependency's table exists, and a valid restore fails on an unresolved symbol | A walk that accepts *in flight* | Owed |
| Row 6 | Finding 1, failure leg: the walk proceeds past a claimant that failed | A wait that returns on a failed claim as if it had a table | Owed |
| Row 7 | Finding 2: an importer takes an unpublished table as satisfied and reports a false `not found in module` | A readiness test at some callers of `try_cache_hit_load` and not in its answer | Owed |
| Row 8 | Finding 3: a panic in the walk leaves the module published and awaiting its walk for ever | An end that stays a separate call after publication | Owed |

- **Fixture properties `qa` requires beyond the design's text:**
  1. Row 5 reads the slot words after the execution wait, not only the
     hook's record. A table that exists with unfilled slots is §16.3's fault.
  2. Row 7's negative legs run in the same test binary as its subject. A
     build that answers *in flight* for every existing table passes the
     subject and hangs or fails the legs.
  3. Row 8 asserts the waiter's side: a thread waiting on `a` before the
     panic returns with the failure. Reading `Failed` alone passes a build
     that fails the module and never wakes.
  4. Rows 5, 6 and 8 release every held thread on every path, as the design
     says. A row that can hang is returned.
- **Red first.** `dev` returns each row's failing clause on the source as it
  stands. Expected: row 5 on the *load released* record, row 6 on `Ok`,
  row 7 on *satisfied*, row 8 on `a` not `Failed`.
- **Two shapes no row separates** (a walk that waits for publication; an
  unwind guard beside the restore's own end) stay with `review`, as the
  design says. `review` re-reads the correction once, finding-scoped.
- **No end-to-end cell, and no `test` handoff.** Each window lies inside one
  thread's claimant or walk section. `design`(int) and `qa` agree that a
  process test cannot hold it open.
- **What the rows cannot show:** that the three windows are reached by a
  shipped session at any rate. The pair stress is the only reading of that,
  and its fixture reaches them weakly (§17.1).
- **The fresh-dependency falsifier, run by hand.** After a cold `--run`,
  `c`'s object and metadata were deleted and `main`, which imports `a`,
  which imports `c`, was run again: 350 `--run` starts exited 41 and 350
  REPL starts printed `Int 41`, with an empty standard error, as
  `--no-cache` does. With `c` absent `a` misses on its slot-layout key, so
  the run does not put a restored `a` beside a fresh `c`. The
  table-existence half of that residual stays unobserved; rows 5 and 6 are
  its evidence.

### 17.4 Condition 27 is accepted

Read from `src/worker/tests.rs` and `src/trace_recompile.rs`.

| §16.5 | Row |
|---|---|
| Fixture 1, 2, 3 | `drain_across_an_in_place_republication`: one module, one target, the hook between the generation read and the guard; the slot index is asserted unchanged; the bodies return 1 and 2 |
| Fixture 4 | `a_drain_across_an_unflagged_republication_installs_nothing`, `a_drain_across_a_flagged_republication_leaves_it_owed` |
| Clauses 1, 2, 3, 5 | `assert_the_republication_stands`: the slot's word, the owner, the retention pool's length, a call through the slot returning 2, and `Ok` |
| Clause 4 | Unflagged: not owed. Flagged: owed, and a second drain installs, retains the republication's owner, returns 2 and clears |
| Negative leg | `a_published_prelude_blind_batch_is_owed_until_drained` asserts its hook ran |

- **Each wrong implementation of §16.5 has a failing clause:** 1, 2 and 5 on
  the slot's word; 3 on the in-place fixture; 4 on the flagged leg.
- **Red first: recorded by `dev`,** on clause 2 of the unflagged leg, with
  the wrong implementations planted and caught, and `review`'s re-read
  resolved. `qa` did not observe the red and repeated none of it. `sprint`'s
  dispatch log says four planted implementations and its brief says five;
  `sprint` reconciles the count.
- **Green here:** the three rows pass in §17.5's run.
- **1087 closes with it** at module tier. Condition 28 is still owed by
  `test`.
- **What it cannot show** stands as §16.5 states.

### 17.5 The run

- **Load:** 4.8 at the start and 12.3 at the end (one-minute average, 14
  cores). Another project's `cargo test` ran throughout. No other agent ran
  cranelisp tests.
- **8,735 run, 8,480 passed, 255 failed, 1 skipped, 257 s.** No timeout; no
  test binary ended on a signal; two tests slow.
- **The 255 names are the 255 of §16.2,** compared as sorted lists. Six
  module rows are new and green: condition 27's two and the claim's four.
- **The 15 cells that timed out in `dev`'s loaded run all passed:** 13 in
  `spec_11_stdlib`, `spec_09_macros::s125_1100_selective_derive_stdlib_conformance`
  and `user_samples::samples_cli_reference`. **Attributed to the instrument:**
  each loads the stdlib prelude against a 30 s bound, on a host that took
  766 s for the suite. They are not carried and no action is filed.
- **Build warnings: none from a workspace crate.** The `nix v0.28.0` notice
  stands.

### 17.6 Adequacy, residuals and handoffs

| Item | State |
|---|---|
| Condition 27; 1087 at module tier | **Accepted** |
| §16.3, the restart fault | **Closed by measurement** |
| Condition 29, rows 1 to 4 | Consumed, subject to `review` |
| Condition 29, rows 5 to 8 | **Owed. Holds the wave** |
| §17.2, the `has no member` refusal | **Open, unplaced** |
| The rest of §16.4 | Stands |

**Residuals for the user's approval.** The five of §16.8 stand unchanged.
Added:

6. **The load-claim windows have no end-to-end evidence** (§17.3). Rows 1
   to 8 hold them at module tier and the pair stress corroborates. Harm if
   the rows pass a wrong build: a restart refuses or faults at a rate too
   low for one suite run to show.
7. **Closure of a restart defect by stress is statistical.** §17.1 bounds
   the two old faces below about one in 36,000 restarts at 95% confidence
   on this host. It is not run by the suite, so a regression is seen only if
   `qa` reruns it. `qa` recommends the rerun at each wave close that touches
   a load route.
8. **§17.2, if it is carried:** a conforming qualified reference refused
   about once in 42,000 loaded restarts, with the session continuing.

| To | Item |
|---|---|
| `design`(int) | §17.2: place the refusal, and say whether *satisfied means published* closes it |
| `dev`(`src/`) | Condition 29 rows 5 to 8, red first, with the three rules; then §17.2's row once placed |
| `review` | One finding-scoped re-read of the three corrections |
| `test` | Unchanged from §16.9: condition 28, the `fixed=` lines, condition 26 |
| `qa` | After the corrections: one round of the pair stress for the two old faces, five untraced rounds for §17.2, and the full run |
| `sprint` | (1) Wave 2 is not adequate until rows 5 to 8 are red, then green. (2) §17.2 is scheduled or filed. (3) Eight residuals for the user. (4) The planted-implementation count of §17.4. (5) `design`(int)'s armed exit-path cell (`observability.md` §7.1) is still unread by `qa` |

## 18. The Wave 2 close, third pass (2026-12-02)

**Verdict: Wave 2 is adequate and final. Every production repair has
evidence that was red before it and is green now; row 8 fails within its
bound where it once could hang; the stress shows no fault and no output
deviation of any text; and the full run's failing set is the reference set
by name. Two `dev` evidence returns are carried (§18.1), as residuals 9 and
10 (§18.4).**

Read from the uncommitted working tree after `dev`'s row 8 guard. The binary
was rebuilt from it; no source is newer than that binary, which is also the
copy under stress.

### 18.1 Condition 29, rows 5 to 8, and rows G1 to G4

`dev` took each red against a copy of the files with the repair reverted.
`qa` read the logs and did not repeat the reds. `qa` ran the thirteen rows
of `cache_restore::tests` and `gap_verdict` three times on the final build:
all pass each time.

| Row | Test | Red, as recorded | Verdict |
|---|---|---|---|
| 5 | `a_restore_walk_waits_for_a_claimed_dependency_table` | *Load released* recorded `b`'s table absent | **Accepted** |
| 6 | `a_failed_claimant_fails_the_restore_walk` | The restore of `a` returned `Satisfied` | **Accepted** |
| 7 | `an_unpublished_table_answers_in_flight` | The answer was `Satisfied` | **Accepted** |
| 8 | `a_walk_that_unwinds_fails_its_restore` | `a` failed with the load-abandoned text, not the restore-abandoned text | **Accepted** |
| G1 | `g1_a_module_published_since_the_observation_is_retried` | `module 'd' has no member 'f'` where 1 is required | **Accepted** |
| G2 | `g2_a_genuinely_absent_member_is_refused` | One gap decided where the second leg requires two | **Accepted** |
| G3 | `g3_a_pool_referrer_is_requeued` | The referrer `r` failed | **Accepted** |
| G4 | `g4_type_reports_a_module_published_during_its_check_as_not_loaded` | `has no member` where *not loaded* is required | **Accepted** |

- **The reverted-copy reds are adequate.** Each fails on a clause
  assertion. The rows and the repair share files that hold other
  uncommitted work, so no earlier source exists to run them against.
  - Row 5 has two recorded reds. The first failed on a precondition,
    because the reverted copy had also lost the hook's record. The second
    kept the hook and failed on the clause. `qa` accepts the second.
  - Row 8's red text comes from the fixture: as built, the unwind released
    `a`'s load, the waiter claimed it and dropped the claim. That is the
    wrong outcome the row exists to reject, so the red stands.
  - Row 7 as built: the import already blocked on `b`. The row is red on
    the restore's answer alone. The false `not found in module` face of
    `review`'s finding 2 was not reproduced through `handle_import`.
- **§17.3's fixture properties:** 1, 2 and 3 are met. Property 4 is met by
  row 8 and not by rows 5 and 6.
  - **Row 8 is bounded.** Every wait is bounded by `ROW_8_BOUND` (60 s):
    the parked count (`await_claim_waits_parked`, `cfg(test)`) and the
    waiter's answer, read before any state. The state reads never wait. A
    `ReleasedWaiter` guard shuts the scheduler down and joins the waiter on
    every exit, failing ones included. `dev` planted the two hanging
    regressions; they failed in 0.019 s and 60.04 s. `review` resolved its
    finding. `qa` read the row and did not repeat the plants.
  - **The bound orders nothing.** The parked count orders the waiter; the
    bound only turns a hang into a failure.
  - **Rows 5 and 6 can still hang.** If thread X panics while Y is parked,
    the scope joins Y while the enclosing frame still holds the signal's
    sender. A failed precondition on X reaches this path. Not repaired;
    carried as residual 10.
- **Trait-home readiness has no row.** `prepare_cached_trait_homes` now
  asks `dependency_table_is_ready`. Restoring its earlier table-exists test
  passes every row above.
- **`review`'s re-reads:** the four production repairs are resolved, and
  so is row 8's guard.

**Returns to `dev`(`src/`), carried; neither holds the wave:**

1. Rows 5 and 6 release Y when X unwinds (residual 10).
2. One row for trait-home readiness, red against the table-exists test: a
   cached writer whose foreign trait home has a table and has not
   published misses (residual 9).

### 18.2 The refusal of §17.2 is closed

- **Placed by `design`(int):** typecheck reads the module's table before
  readiness is read, so a module that publishes between the two reads is
  judged ready and lacking the member
  ([binary design §6.3.2](../../design/int/int.md#632-the-gap-verdict-reads-readiness-before-the-tables)).
- **The mechanism produces the face.** Row G1 holds that window by hook and
  the unrepaired source printed the intake's text. Row G2's first leg is
  the sibling: the same reference to a module published before the attempt
  is refused once and not retried.
- **The failing process was never observed at this seam.** The attribution
  rests on the reading and on G1. *Refuted if* a restart on the repaired
  build prints the text.
- **Class:** `shared-state-write-race`, by its mechanism; the face is
  `wrong-reject`. No end-to-end cell holds it, and no action is filed: rows
  G1 to G4 are the record.

### 18.3 Stress

The instrument and load of §16.3, untraced: pairs at 28 workers on 14
cores, 300 pairs a worker. Each session's standard output is also searched
for `error` and `warning` in any case, and its standard error must be empty,
so a refusal of any text counts.

| Build | Rounds | Restarts | `SIGSEGV` | `in-memory codegen incomplete` | Other deviation |
|---|---|---|---|---|---|
| Claim build (§17.1) | 5 | 42,000 | 0 | 0 | 1 (§17.2) |
| Gap build, before row 8's guard | 6 | 50,400 | 0 | 0 | 0 |
| **Final build** | 6 | 50,400 | **0** | **0** | **0** |

- **Host load** for the final build: 1-minute average 3.2 at the start,
  rising to 47; each round took about 41 s. No other agent ran cranelisp
  tests.
- Every first and second session of the final build printed 41, 42 and 16
  and exited 0, with no error or warning text, an empty standard error and
  no core file.
- **The two old faces stay closed:** none in 210,000 restarts since the
  claim. That bounds each below about one in 70,000 at 95% confidence on
  this host.
- **The count alone does not close §17.2.** The two repaired builds show
  no refusal in 100,800 restarts. At the one observed rate, one in 42,000,
  an unrepaired build would do so about one time in eleven. §17.2 closes on
  rows G1 to G4; the stress corroborates.

### 18.4 The run, adequacy and residuals

- **`qa`'s run on the final build:** 8,743 run, 8,488 passed, 255 failed,
  1 skipped, 247 s; two tests slow; no timeout and no test binary ended on
  a signal. Load 5.0 at the start and 10.3 at the end (1-minute average).
- **The 255 names are §17.5's,** compared as sorted lists with the record
  of `dev`'s gap-build run. The eight tests new since §17.5 are rows 5 to 8
  and G1 to G4, all green.
- **Build warnings: none from a workspace crate.** The `nix v0.28.0` notice
  stands.

| Item | State |
|---|---|
| Condition 29, rows 1 to 8 | **Accepted** |
| Rows G1 to G4; §17.2 | **Accepted; closed** |
| §16.3, the restart fault | Closed by measurement, re-read here |
| Condition 27; the rest of §16.4 | Stands |

**Residuals for the user's approval.** The five of §16.8 stand unchanged.

6. **The load-route windows have no end-to-end evidence** (§17.3, §18.2).
   Rows 1 to 8 and G1 to G4 hold them at module tier. Harm if the rows
   pass a wrong build: a restart refuses or faults at a rate too low for
   one suite run to show.
7. **Closure of the restart defects by stress is statistical** (§18.3).
   The suite does not run it. `qa` reruns it at each wave close that
   touches a load route.
8. **§17.2's attribution was not observed in a failing process** (§18.2).
   A second route to the same text would appear about once in 42,000
   loaded restarts, as a refused turn in a session that continues.
9. **Trait-home readiness is unevidenced** (§18.1, return 2). Harm: a
   later change restores the table-exists test in
   `prepare_cached_trait_homes` and no row fails; a cached writer is then
   restored against an unpublished trait home.
10. **Rows 5 and 6 can hang on a regression** (§18.1, return 1). Harm: a
    change that makes the restoring thread fail while the claimant is parked
    hangs the suite run instead of failing one row. The run does not pass,
    so the regression is not hidden; it costs a diagnosis.

| To | Item |
|---|---|
| `dev`(`src/`) | The two carried returns of §18.1, when `sprint` schedules them |
| `test` | Unchanged from §16.9; not re-read in this pass |
| `sprint` | (1) Wave 2 is adequate and final. (2) Ten residuals for the user; 9 and 10 are cheap `dev` returns and may be scheduled instead of carried. (3) `design`(int)'s armed exit-path cell (`observability.md` §7.1) is still unread by `qa` |

## 19. Wave 3: `test`'s delivery (2026-12-02)

**Verdict: `test`'s delivery is adequate, with returns. Conditions 26 and 28
are final. None of the 103 failing names is an untraced regression. Two
existing observers pass on compiler refusals and are returned to `test`
(§19.4). C-REENTER's balance cell fails about one run in sixteen; the
variance needs parallel evaluation and does not need re-entrance (§19.6).
The per-`Some` allocation is the declared design and needs no user decision
(§19.7). The wave is not adequate until §19.4's harness repair lands and the
cells it turns red are migrated or retired.**

Read from the uncommitted tree after `test`'s migration and its D7 fixture
correction. `qa` built with `cargo nextest run --no-run`, ran
`cargo nextest run --no-fail-fast` once with no other agent running tests,
and then ran probes with the binary alone in scratch directories. The binary
is the one `test` recorded (SHA-256 prefix `17bd01c9`).

### 19.1 The run

- **8,771 run, 8,668 passed, 103 failed, 1 skipped, 281 s.** No timeout; no
  test binary ended on a signal; two tests slow. Load 1.1 at the start and
  8.3 at the end (1-minute average).
- **Build warnings: none from a workspace crate.** The `nix v0.28.0` notice
  stands.
- **The 103 names are `test`'s closure set less the two D7 cells,** compared
  as sorted lists. Nothing fails here that passed there.

### 19.2 The failing set, reconciled by name

| Group | Cells | Traces to |
|---|---|---|
| The opening set of §1.3, less the cells now green | 77 | 1018 (6, the exemplar residue among them), 1067 (2), 1071 (7), 1073 (2), 1074 (6), 1075 (9), 1076 (15), 1080 (4), 1082 (4), 1097 (3), 1103 (6), 1104 (3), T-0985 (6), T-NARROW (3), T-1036 (1), the document gate (1) |
| `s126_operator_global_*` | 5 | R-OPMAP; row PN-1 in Wave 4 |
| `public_api_relocations` | 1 | The Phase 5 checkpoint |
| `examples` (3), `user_samples` (2) | 5 | The pending consumer row of Wave 3 for `training` and `docs`: `checked-quot`, Int `/`, and `vec-get` read as a bare element |
| Returned premises | 15 | `projection_elision_guard` 11, `s117_ownership_witnesses` 1, 0917 under Link 1, `clif_golden_lane` (entry 10) 1, `ownership_reuse` 1; §19.3 |
| **Total** | **103** | |

- **Green since the opening:** T-STACK (5), 0977 (3), T-POLL-REUSE (2), 1087
  and 1090 (2), as §16.2 records. Every Wave 3 cell allocated in §7 is green:
  `robust_primitive_results`, `unicode_string_scalars`, `substring_no_abort`,
  `s126_trace_division_*`, the twelve migrated controls and the
  `discover_tests` scope cell.
- **Each opening red still fails on its recorded face.** `qa` read the
  failure text of all 77 for a migration cause (an `Option` mismatch,
  `checked-quot`, `div-i64`, `vec-get`, `vec-set`, `Fractional`,
  `substring`). None has one. Samples: the 1103 cells exit 8 and 5 where 2 is
  required; 1071 ends on `SIGSEGV`; 1076 refuses `no impl of trait user/T`;
  T-0985 refuses `Float is not a type constructor`; 1018's print cells
  allocate 2 and free 1.
- **The exemplar residue is 1018's and unchanged:** 38,971 allocated, 38,969
  released, 2 retained, as at S124 (row O-1018 of the
  [S124 evidence](s124-evidence-delta.md)). The allocation total moved; the
  residue did not (§19.7).

### 19.3 Conditions 26 and 28

| Condition | State | Reading |
|---|---|---|
| 26 C-TRACE-MARK | **Final** | Three cells in `tests/trace.rs`, green in Run, Link and the REPL, with `// spec:` §12.9.1 and no `// defect:` line. Wrong implementations of §15.4: 1 and 2 fail the field clauses; 3 fails the Link cell, which asserts the executable ran, and the Run cell's second pass, which asserts `cache hit (.meta valid) for p`; 4 fails the 41, 23 and 12 clauses. The wrong-marker controls score 94, 95 and 96, each reached after the value clauses, so a setup failure cannot pass them |
| 28 C-1087-REPL | **Final** | Subject and control green. Red on the checkpoint binary: 40 against the control's 41, the clause's own reading. The subject's `// defect:` line takes `fixed=` at the commit (§19.8) |

### 19.4 Two observers pass on a compiler refusal

**Returned to `test`. Maintenance check on every cell built on these
observers; their false greens block the claims those cells carry.**

- **The marginal harness.** A child refused by the compiler still prints its
  `[RC_STATS]` line, with zero allocations, and exits 1. A pair of refused
  children subtracts to zero and `assert_balanced` passes. Nothing in
  `tests/helpers/marginal.rs` checks that a child ran.
- **Observed in a census.** `qa` ran the 27 binaries that use the harness
  with their output shown (804 tests; the 8 failures are known). Two cells
  pass on two refused children:
  - `nullary_arm_beside_boxed_arm_0917::nullary_arm_beside_boxed_arm_frees_its_loop_under_run`:
    both children `allocs=0`, `exit=Some(1)`. The program is refused with
    `type mismatch: primitives/Vec vs primitives/Option`, observed by `qa`
    with the binary alone. Its Link twin is red only because a link refusal
    is caught.
  - `vec_set_owning_old_element::vec_set_as_a_value_releases_the_old_elements_contents_run`:
    both children `allocs=0`, `exit=Some(1)`. `(vec-len (ap vec-set …))` no
    longer type-checks, and the cell's expected value is 1, the refusal's
    status.
- **The census cannot see a refused child that allocates before it stops.**
  The other controls that exit 1 allocate and free a balanced count, which
  a refusal at typecheck does not, so they read as programs that return 1.
  The harness repair decides it.
- **`regression::assert_no_signal_crash`** (37 call sites) accepts any
  status but a signal. `test` returned it as the legacy no-crash basket. It
  is the same fault: the fixture families `GRID_WRAPPER_MOD`,
  `SOLVE_RECURSIVE_MOD` and the older exemplar copies may now be refused and
  pass.

**Completion for `test`:**

1. The marginal harness rejects a child that the compiler refused: a
   compiler diagnostic on stderr, or no run of the program. Use the observer
   that the safety lane already shares, which
   `s126_computed_one_rejects_compile_error` proves. Detection proof in
   `marginal_harness_capability.rs`: a pair of ill-typed children fails
   naming the refusal; the existing balanced pair still passes.
2. `assert_no_signal_crash` takes the same rejection.
3. Each cell that then turns red is migrated with a value clause and no
   failure mapped to a default (§7.1), or retired with the condition that
   now covers it named. Return the list.
4. A census of the other `CRANELISP_RC_STATS` readers outside the harness
   (30 files), with the same question: can a refused program pass? The
   `projection_elision_guard` imbalance helper is one; it is safe today only
   because its sibling clause reads an exit value.

### 19.5 The returned cells and premises

| Item | Disposition | Owner | Reason |
|---|---|---|---|
| `projection_elision_guard`: `elide_direct_vecget_into_borrowed_param_headline` and the five `decline_*` cells | **Retire** | `test` | Each names an elision decision at a `vec-get` projection. `vec-get` now returns a fresh node, and uniform counting has no borrowed binder, so the decision has no subject. C-VGET's balance and value cells hold the element's ownership |
| `projection_elision_guard`: `escaping_projection_returned_survives_sustained`, `escaping_projection_stored_into_vec_survives_sustained`, `sprint61_read_projection_cow_release_under_malloc_perturb`, `sprint61_read_projection_cow_release_root_then_use`, `fn_as_value_projectionof_wrapper_returns_element` | **Re-allocate** | `test` | The lifetime risks remain: an element taken from a `Some` node and returned, stored, held across a copy-on-write update of its vector, or returned through a function used as a value can be released early or leak per crossing. Migrate each through a `match` on the result, with a failure arm whose value no success produces. Keep the moves-off agreement and the iteration-independent imbalance. Name each cell for its lifetime property, not for elision. Where a C-VGET cell already holds a property, retire that cell and name the C-VGET cell |
| `s117_ownership_witnesses::r2_may_alias_vec_set_has_both_production_clif_cow_branches` | **Retire** | `test` | It pins CLIF text, value numbers and signature indices. The property is behavioural: `s126_vset_linear_reuse_and_copy_control` reads the in-place arm (`reuse_miss` 0) and the copy arm (at least `n`); `s126_vset_some_pure_*` and `s126_vset_shared_none_balance` read the shared copy with the original unchanged and balanced; `dev`'s backend rows of backend design §7.8 hold both arms at module tier. The golden-CLIF lane covers emission drift |
| 0917: `nullary_arm_beside_boxed_arm_frees_its_loop_under_run` and `…_under_link`; golden-CLIF entry 10 | **Re-allocate** | `test` | The risk stands: a match whose arms mix a nullary and a boxed constructor strands its loop. Migrate both cells and entry 10 together. Fixture properties: (1) subject and control still differ only in `step`'s never-taken arms, nullary in the subject and boxed in the control, including any failure arm the migration adds to `step`; (2) no shared function gains a match that mixes a nullary and a boxed result, or a 0917 regression there cancels in the marginal; (3) both children complete with the loop's value, which §19.4's harness repair enforces. Recapture entry 10 scoped, with the attribution "RP-1 Option access" |
| `ownership_reuse::l_c3_sustained_epoch_allocs_independent_of_mutation_count` | **Retire** | `test` | Its claim was "no copy per mutation", read through the allocation count. Under row RP-1 each successful update allocates one node by design (backend design §7.2), so the count now grows by one per update with no copy: K=4 gives 8 and K=64 gives 68. `s126_vset_linear_reuse_and_copy_control` reads the claim directly, as `reuse_miss` 0, and its copying twin proves detection |
| F1's allocation-free leaf, and the F2 − F1 subtraction | **Retire the premise; no measurement allocated** | `test` for the fixture's header; `design`(backend) for any design text that cites the subtraction as current | Each leaf's `vec-get` now allocates a node, and no element read is free of allocation, so the premise cannot be rebuilt. No current condition or gate reads the subtraction; the S99 cells assert values and serial-parallel agreement. *Falsifier:* a design decision that cites F1–F3 timings without a measurement on the current build |
| The legacy no-crash basket | **Re-allocate** | `test` | §19.4, item 2 |
| `ring4i.demo`'s retired division panic | **Accepted as retired** | — | The ruling removed the category (§7.2) |
| C-REENTER's control-side reading | **Intake, §19.6** | `design`(int), `dev`(intrinsics) | Not C-REENTER's mechanism |

### 19.6 Intake: C-REENTER's balance cell fails under parallel evaluation

**A real defect in an instrument or in the product, with the mechanism
unplaced. It is not condition 23's mechanism. Condition 23's balance clause
is provisional until this closes; its other clauses stay final.**

- **Observed.** `s126_trace_reenter_balance_run`, 300 times under
  `--stress-count`: **19 failed.** Allocations never vary (control 177,
  subject 152). Deallocations do: the control is short by 1 in 4 runs and by
  2 in 3; the subject is short by 1 in 11 and by 3 in 1. Both outcomes occur,
  so `test`'s earlier reading (control 1, subject 0) is one face of this
  intake.
- **The control that discriminates.** The control program, which does not
  re-enter, run alone 200 times with `CRANELISP_RC_STATS=1 --run --no-cache`:
  - default (parallel evaluation): 6 runs free 176 of 177;
  - `CRANELISP_NO_LENIENT=1`: all 200 free 93 of 93.

  The variance needs parallel evaluation, and it does not need re-entrance.
- **Two readings remain, and this probe does not separate them:**
  1. a release made on a worker thread after the exit report reads the
     counters (an instrument fault: the counts are right and read early);
  2. a release lost under some orderings (a leak: `rc-miscount` with a
     `shared-state-write-race` mechanism).

  *Refuted* as reading 1 if a short count stays short when the report is
  taken after every worker has joined; *refuted* as reading 2 if it does
  not.
- **Why it matters beyond one cell.** The marginal harness assumes the
  ambient residual is the same in every run (`tests/AGENTS.md`). That holds
  for this fixture only without parallel evaluation. Every marginal cell
  whose program sparks inherits the same chance of a false red.
- **Authority:** for reading 1, the [marginal rule](../AGENTS.md#allocator-balance-is-measured-marginally-never-absolutely);
  for reading 2, the specification's rule that unreachable heap ownership is
  released (§12.3.1 of the runtime chapter).
- **Owners:** `design`(int) places it, with `dev`(intrinsics) if the release
  happens in the spark runtime. Evidence once placed: a module row that holds
  the ordering and is red first. Closure: the same 300-run stress with no
  failure.
- **Not a `test` handoff yet.** The cell is the reproduction. It must not be
  ignored, retried or relaxed while the intake is open.

### 19.7 The per-`Some` allocation is the declared design

**Attribution: neither a defect nor a question for the user.** Measured with
the binary alone, `--run --no-cache`, `CRANELISP_RC_STATS=1`. Each program
loops `n` times over one call and matches the result:

| Call | `n` = 1,000 | `n` = 10,000 |
|---|---|---|
| `(vec-get v 1)`, in range | 1,002 allocated | 10,002 |
| `(vec-get v 7)`, out of range | 2 | 2 |
| `(div-i64 n 3)` | 1,002 | 10,002 |
| `(div-i64 n 0)` | 2 | 2 |
| A user function returning `(Some n)` | — | 10,001 |

- Every run balances. **One node per `Some`, none per `None`**, and a
  user-written `Some` costs the same. The cost is the representation of
  `Option`, not something the primitives add.
- **The seam, observed:** a function that returns `(vec-get v 1)` compiles
  to one 16-byte allocation call (`call fn0(v14) ; v14 = 16`) on the
  in-range arm and none on the other.
- **Declared:** [backend design §7.2](../../design/backend/backend.md#72-the-robust-vec-forms),
  *Cost*; the S126 architecture review, §5 risk 4 ("S124 removed flattened
  one-word values, so `Some x` is a heap node ... stated so the cost is not a
  surprise in the exemplar's timings"); `div-i64`'s extern body builds its
  `Option Int`. `get`, `assoc` and `quot` return what `vec-get` and
  `div-i64` return.
- **No growth-rate change, so no decision is owed.**
  [Principle 27](../../design/arch/principles/27-dev-tier-optimises-only-against-blow-up.md),
  ratified by the user, keeps a dev-tier optimisation only against a change
  of growth rate. The exemplar's 14,867 → 38,971 allocations and about 10%
  wall time is a constant factor. A `quot`-based `row-of` adds one node per
  call, and its 350,331 is a count of calls. The update loop stays linear on
  the built form (`s126_vset_linear_reuse_and_copy_control`).
- **Not measured by `qa`:** the exemplar's figures, which are `dev`'s. The
  attribution rests on the per-call rate above, and it is refuted if the
  exemplar's added allocations exceed its count of successful
  `get`/`assoc`/`vec-get`/`quot` calls.
- **For `arch`, the release tier (no action now):**
  - *Problem:* every `Some` of a scalar payload costs an allocation and a
    release, which a release build may care about.
  - *Options:* (a) keep the boxed representation; (b) a flattened scalar
    `Option` in the release tier, which reverses S124's removal of flattened
    values for one shape; (c) fuse a call with its immediate `match`, so the
    node is never built.
  - *Tradeoffs:* (a) costs nothing to build; (b) reintroduces two
    representations of one type, which S124 removed for safety; (c) is local
    but only reaches immediate matches.
  - It belongs with the [release proposal](../../design/arch/release-llvm-backend.md)
    if `arch` judges it worth recording.

### 19.8 The `fixed=` list

**Confirmed, with one correction: all eight C-REENTER lines, not three
cells. 24 lines in all.** Today none carries `fixed=` (a search of the
files).

| Defect | Cells | File |
|---|---|---|
| C-REENTER (`activation-state-overwrite`) | 8 | `tests/trace_unrecorded_forms.rs`; the balance cell's line too, since §19.6 is not this defect |
| T-STACK (`missing-runtime-check`) | 5 | `tests/spec_12_runtime.rs`, the `s125_stack_exhaustion_*_reports_stack_exhausted` cells |
| 0977 (`cancellation-scope-escape`) | 3 | `tests/concurrency_cancellation.rs` |
| T-POLL-REUSE (`consuming-force`) | 2 | `tests/spec_10_io.rs`, `run_mode_reused_poll_leaf_{suspends_on_each_sequential_force,in_flight_capacity_one_serialises}` |
| 1087 (`enumeration-miss`) | 2 | `tests/trace.rs`, `s124_1087_subject_run_first_launch` and `s126_1087_subject_repl_first_launch` |
| 1090 (`shared-state-write-race`) | 1 | `tests/trace.rs`, `s124_1090_mixed_restore_subject` |
| R-SUBSTR (`host-abort-in-primitive`) | 3 | `tests/substring_no_abort.rs` |

- `fixed=S126/<sha>` names the commit that carries each repair. Defects
  repaired in different waves take different SHAs if `sprint` commits per
  wave.
- **Not on the list:** R-OPMAP (Wave 4); the S124 1087 lines already
  stamped; `trace.rs`'s two unstamped `shared-state-write-race` lines for
  spark-admitted callees, which predate S126 and are outside this list;
  test-input migration, which repairs nothing.

### 19.9 Adequacy and handoffs

| Item | State |
|---|---|
| Conditions 26 and 28 | **Final** |
| Conditions 1 to 5, 10, 12, 17 to 22 | Green in this run; final with §19.4's repair, unless it turns one of their cells red |
| Condition 23, C-REENTER | Final except the balance clause, provisional on §19.6 |
| §19.4, the observers | **Owed. Holds the wave** |
| §19.5 | Disposed; `test` carries it out with §19.4 |

| To | Item |
|---|---|
| `test` | §19.4, items 1 to 4; §19.5's retirements and migrations; the stamps of §19.8 at the commit |
| `design`(int), `dev`(intrinsics) | §19.6: place the variance; module row red first |
| `design`(backend) | §19.5: design text that cites the F2 − F1 subtraction as current |
| `arch` | §19.7's release-tier note, at its discretion |
| `training`, `docs` | The five `examples` and `user_samples` reds of §19.2, in the pending consumer row |
| `sprint` | (1) Wave 3 is not adequate until §19.4 lands and its reds are dispositioned. (2) §19.6 is scheduled or filed; the balance cell stays un-ignored. (3) The per-`Some` cost needs no user decision. (4) `review`'s untested trait-method slot collision, routed to `qa` at this close, was not read in this pass |

## 20. Acceptance of `test`'s §19 returns (2026-12-02)

**Verdict: accepted, with one return. Every retirement, rename and migration
stands. The helper repair is proven for `--run` and `--link` children; both
observers are still blind to a refusal in a REPL-driven child (§20.2), which
holds the close of §19.4.**

Read from the uncommitted tree after `test`'s §19 delivery; binary SHA-256
prefix `17bd01c9`, the one `test` recorded. `qa` ran
`cargo nextest run --no-fail-fast` once, alone: **8,758 run, 8,670 passed,
88 failed, 1 skipped, 283 s.** The 88 names equal `test`'s 88 as sorted
lists; each is in §19.2's 103 less §19.5's 15. No workspace build warning;
the `nix v0.28.0` notice stands. The suite count is 8,771 − 15 retired + 2
detection proofs.

### 20.1 The helper detection proofs

| Proof | Leg | Reading |
|---|---|---|
| `marginal_harness_capability::marginal_harness_rejects_a_pair_of_compiler_refusals` | Positive | Red before the repair: two refused children printed `allocs=0`, exit 1, and balanced. Green after, failing on the refusal's diagnostic |
| The same cell's valid control | Negative | A trivial valid pair still balances |
| `regression::no_signal_crash_rejects_compiler_refusal` | Positive and negative | Red before; green after. The planted refusal exits 1 and is rejected; a valid program computing 1, the same status, is accepted |
| `safety_oracle_lane::s126_computed_one_rejects_compile_error` | Shared observer | Green |

- **The negative leg holds for marginal cells too:** the migrated
  `vec_set_owning_old_element::…_run` computes 1 in both children and passes
  through the repaired harness.
- **The observer reads `error:` on stderr.** That also rejects a child that
  ends on a runtime panic (`error: runtime panic:`). A panicked child cannot
  establish balance, so the rejection is correct; only the message's word
  "refusal" misnames it (§20.3).
- Before/after logs: `/tmp/s126-helper-before.log`,
  `/tmp/s126-helper-after.log`.

### 20.2 Return: a REPL refusal is invisible to both observers

**Returned to `test`. Maintenance check; blocks the claims of the cells
below, not product acceptance.**

- **Observed.** A REPL turn the compiler refuses prints
  `Error: type error …` on **stdout**, writes nothing to stderr and exits 0.
  `assert_no_compiler_refusal` reads stderr only.
- **Exposed cells.** Thirteen `regression::d45_*` REPL cells call
  `assert_no_signal_crash` with no passed-count or value clause, among them
  `d45_baseline_trivial_run_tests_no_crash`,
  `d45_cross_module_import_but_no_use_no_crash`,
  `d45_real_exemplar_html_run_tests_no_crash` and
  `d45_solution_cell_single_call_no_rc_underflow`. Seven `Child::repl`
  marginal children carry no value clause of their own, in
  `residual_type_param_result_leak_0913.rs` (two), `trace.rs`,
  `repl_redefinition.rs` and others.
- **Not a false green today.** `qa` replayed all thirteen `d45` inputs and
  the 0913 and traced-`fib` REPL children with the binary alone: every turn
  ran, with no `Error:` response. The risk is the one §19.4 met: a future
  language change refuses the input and the cell stays green.
- **Completion for `test`:** in REPL drive, both observers reject an
  `Error:` response on stdout, unless the cell names an expected diagnostic;
  or each exposed cell gains a value or passed-count clause. Detection proof:
  a refused REPL child fails, naming the refusal; a valid REPL control
  passes.

### 20.3 Advisory, to `test`

- **The armed seam-check verdict is now unreachable.** A seam stop ends the
  child with `SIGABRT`; the new completion assertion in
  `helpers/marginal.rs::run_child` fires first, so the branch that names
  `STALE RC DEC`, `SEAM VIOLATION` or `USE-AFTER-FREE` never runs. The cell
  still fails and prints stderr; only attribution is lost. Test for the seam
  stop before the completion assertion.
- The refusal message should say "error diagnostic", since it also fires on
  runtime panics.

### 20.4 Dispositions

| Class | Cells | Disposition | Reading |
|---|---|---|---|
| Legacy no-crash, migrated | 10 `d45_*` | **Accepted** | Each requires an exact `N passed in`; a refused module cannot report it. Failure text carries no digit, so a missing element cannot satisfy a digit-content check |
| Legacy no-crash, migrated | 4 `d6_*` synthetic | **Accepted, with a limit** | Int COW expects 68 (the last write to index 0, 324, mod 256). The ADT, Grid and solver cells expect 0, 0 and 1; failure arms are negative. *Limit:* every write to index `k` stores `Solved (k mod 9)`, so the ADT and Grid cells cannot tell which update landed. They reject a crash, a refusal, a failure arm and a missing update (`Candidates` gives −94). Value correctness of `vec-set` is C-VSET's |
| Legacy no-crash, migrated | 11 `s60_*` cache cells | **Accepted** | Exact value on the cold and the restored run, plus the `cache hit (.meta valid) for grid` or `entry metadata preloaded` trace on the second |
| Legacy no-crash, retired | 6 `d6_exemplar_*` | **Accepted** | Each was already refused before the repair, so no working evidence is lost. `exemplar::s124_exemplar_tests_runner_{lenient,serial}` assert 46 of 46 exemplar checks, including a solve. *Residual, not required:* no cell solves the all-dots puzzle. D6 was a stack overflow; stack exhaustion now reports through T-STACK |
| 0917 | Run, Link, golden entry 10 | **Accepted** | Fixture properties (1)–(3) of §19.5 hold: the arms differ only in `step`'s failure value; `item-at` and `set-item` return primitives unmatched; both children return 1100 mod 256. Entry 10 recaptured alone, attributed RP-1 |
| U-11 function value | `vec_set_owning_old_element::…_run` | **Accepted** | `None` gives −91; both children compute 1 and balance |
| RC-reader census | 4 cells, 30 files | **Accepted** | The 0720 cells assert the final update before balance in both ownership modes; `elided_proof_fresh_heap_…` asserts 99,000 |
| Retirements of §19.5 | 6 elision, `r2_may_alias_…`, `l_c3_…` | **Accepted** | As §19.5. The named replacements exist and are green: `s126_vget_string_some_balance`, `s126_vget_{string,int}_direct_*`, `s126_vset_linear_reuse_and_copy_control`, `s126_vset_some_pure_*`, `s126_vset_shared_none_balance` |
| Retirement outside §19.5's list | `elide_headline_balance_iteration_independent` | **Accepted** | The balance twin of the retired headline; the same reason applies |
| Renames | 7 `projection_elision_guard` cells | **Accepted** | Named for the lifetime property. Each asserts its value (5,000, 2,500 or 6) or iteration-independent balance with the refusal check |

### 20.5 Traceability

- **No spec-side edit was owed.** No `[Tested …]` annotation in `spec/` or
  `repl/` names a retired or renamed cell. Outside dated records, the only
  mentions are §19.5's table and comments in `tests/regression.rs`.
- `spec_coverage_reconcile.py`: no dead citation and no missing name.
  `spec_link_check.py`: 4,282 citations, none mis-cited.
- **Owed by `qa`:** the band pass of §7.6. The reconciler lists 54 cleared
  rows; the Wave 3 cells they wait on are green.

### 20.6 The trait-method slot collision

**No condition allocated.** `review` left the trait-method caller of
`emit_wrapper_call` untested. That caller passes the method's storage key
with the impl's module, so the one `in_unit` predicate decides it as it does
the tested callers. The key's symbol is `Trait.method$module/Type`, which no
`defn` can spell. *Falsifier:* a user definition whose symbol equals a
mangled method symbol, or a trait-method call path that passes no storage
key.

### 20.7 Review and handoffs

**Independent `review` of `test`'s §19 change-set is recommended.** The
helpers are shared observers under more than 60 test binaries, and a false
green there voids every cell built on them. This pass read the helpers, the
proofs and the dispositions above, not every migrated fixture. Scope:
`tests/helpers/{e2e,marginal}.rs`, the two detection proofs, the 38
migrated cells, the retirements and golden entry 10.

| To | Item |
|---|---|
| `test` | §20.2 (required); §20.3 (advisory); the `fixed=` stamps of §19.8 at the commit |
| `review` | §20.7's scope, after §20.2 lands |
| `qa` | The band pass of §7.6 |
| `design`(int), `dev`(intrinsics) | §19.6, unchanged; the balance cell passed in this run and stays un-ignored |
| `design`(backend) | §19.5: design text that cites F2 − F1 as current |
| `training`, `docs` | The five `examples` and `user_samples` reds |
| `sprint` | Wave 3 holds on §20.2, `review`, §19.6, the consumer row and the §7.6 band pass |

## 21. The Wave 3 close (2026-12-02)

**Verdict: Wave 3 is adequate. Condition 23 is final, balance clause
included: row DQ-1 closes §19.6, and the 300-run stress passes 300 of 300.
The 83 failing names are the 88 of §20 less the five consumer reds, which
`training` and `docs` cleared; none is an untraced regression. The
substitution repair and the §3.6 race repair are accepted without a further
`review`. The band pass of §7.6 is done, and the reconciler reports no
cleared row. The residuals of §21.6 go to the Phase 5 checkpoint; none holds
the wave.**

Read from the uncommitted tree on `cfb2eae1` after every Wave 3 row of the
dispatch log except `arch`'s, which edits `design/arch/` only. Binary SHA-256
prefix `895caba7`. `qa` built with `cargo nextest run --no-run`, ran
`cargo nextest run --no-fail-fast` once with no other agent running tests,
then the stress run of §21.3.

### 21.1 The run

- **8,779 run, 8,696 passed, 83 failed, 1 skipped, 316 s.** No timeout; no
  test binary ended on a signal; five tests slow. Load 5.3 at the start and
  9.9 at the end (1-minute average). The count equals `test`'s last run.
- **Build warnings: none from a workspace crate.** The `nix v0.28.0` notice
  stands.
- **The 83 names are a subset of the 88 of §20, compared as sorted lists.**
  Nothing fails here that passed there. The five that left are the consumer
  reds of §19.2: `examples::every_example_runs_with_documented_exit`,
  `examples::every_example_links_and_executes_with_documented_exit`,
  `examples::program_tests_example_reports_four_passes_under_test_mode`,
  `user_samples::samples_getting_started` and `user_samples::samples_testing`.

### 21.2 The failing set, reconciled by name

| Group | Cells | Traces to |
|---|---|---|
| The opening set of §1.3, less the cells now green | 77 | As §19.2: 1018 (6, the exemplar residue among them), 1067 (2), 1071 (7), 1073 (2), 1074 (6), 1075 (9), 1076 (15), 1080 (4), 1082 (4), 1097 (3), 1103 (6), 1104 (3), T-0985 (6), T-NARROW (3), T-1036 (1), the document gate (1) |
| `s126_operator_global_*` | 5 | R-OPMAP; row PN-1 in Wave 4 |
| `public_api_relocations` | 1 | The Phase 5 checkpoint |
| **Total** | **83** | |

- **The document gate's red is the S125 carry and two `ACT-1111` citations.**
  `check_documents.py` exits 1 with 505 findings: 502 `ignored-path`, the
  class of §1.4, and two `source-symbol` findings in `ACT-1111`, which `arch`
  closes at the checkpoint (dispatch log, W3 `arch` row on RP-1 citations).
  A `sprints/archive/sprint-126.md` anchor finding seen during this pass was repaired by
  its owner before the pass ended.

### 21.3 Condition 23 is final

| Item | Reading |
|---|---|
| Closure measurement of §19.6 | `s126_trace_reenter_balance_run` under `--stress-count 300`, alone, after the full run: **300 of 300 passed** in 157 s. At intake the same command failed 19 of 300 |
| Attribution | `design`(int) placed it as a late release: the driver returned before spark workers finished the tail after the result. Reading 1 of §19.6 holds and reading 2 is refuted: with the report taken after every task ends, no count is short |
| Module evidence | `ivar::tests::driver_returns_only_after_a_live_spark_task_ends`, red before the change, green after and red again under a planted early drop (`dev`'s record); its control `driver_observations_hold_when_main_awaits_the_tail`; three rows on the live-task count. All green in this run |

- **The balance clause is final, and so is condition 23.** The marginal
  harness's assumption that the ambient residual repeats exactly now holds
  for a sparking `--run` child.
- **Not covered by this closure:** a REPL turn that runs while workers
  compile a loaded module's children, whose macro clauses can spark
  (`design/int/io-integration.md` §3). `arch` is deciding it. If the ruling
  changes behaviour or names an observable, `qa` allocates its condition
  then. Until then a `Child::repl` marginal whose turn loads such a module
  is exposed to the same false red; no current cell is known to.

### 21.4 Acceptance of the late repairs

| Repair | Disposition | Reading |
|---|---|---|
| `test`: a REPL refusal, including a multi-line one, is visible to both observers (§20.2; `review` finding 1) | **Accepted** | Single- and multi-line plants red before, failing on the observers' acceptance of the refusal; green after with a valid control returning `Int 42` |
| `test`: failure arms no longer cancel into the success value (`review` finding 2) | **Accepted, with a limit** | Four direct cancellation plants and three division-remainder plants red before, each failing because the success exit byte was accepted; 51-row census. *Limit:* three adjacent ownership loops took the same structural repair with no plant of their own; the four plants are their grouped detection proof |
| `test`: valid program output beginning `Error:` (`review` finding 3) | **Accepted** | The red with a wrong print symbol and a missing platform was a setup failure and is not counted; the valid-fixture red is. Batch and REPL controls printing `Error: example` pass |
| `test`: a diagnostic substituted for a declared print (the last `review` finding) | **Accepted; no re-review** | Three proofs red before, each on its clause assertion: "a diagnostic cannot substitute for a missing declared print", "declaring the diagnostic as a print must not hide the refusal", "a refused pair cannot pass by declaring its diagnostic as output". Seven focused cells green after. A declared line is exempt only when its own turn ends in a typed result, and a refused turn ends in `Error:`. Only the proofs and controls declare a printed error; no production cell does, so the exemption cannot hide a cell's refusal |
| `dev`(intrinsics): the §3.6 module test's race (`review` on DQ-1) | **Accepted; no re-review** | The thunk's drop glue waits for the caller's release before its 200 ms tail, so the worker's reference is always the last and the caller can no longer find the count at 1. The subject still fails only on order: the control, where `main` waits for the tail itself, holds the same observations. Re-red under the early-drop plant. *Limit:* a five-second spin bound; beyond it the cell fails loudly |

- **Advisory, to `test`.** `assert_no_repl_error` splits turns on a prompt
  matched by `\w+`, which does not match a dotted module prompt such as
  `p.b>`. Turns then merge. The `Error:` scan reads every line whatever the
  split, so no refusal is hidden; only the same-turn check of a declared
  print can read a later turn. No cell declares a print in such a session.
- **The two timing names of `dev`'s DQ-1 run are unattributed, not load
  failures.** `tests/AGENTS.md` forbids that disposition. Both passed in
  `test`'s two later full runs, ten of ten in isolation and in this run.
  The dispatch log does not name them. `sprint` records the names; a
  recurrence is defect intake to `qa`.

### 21.5 The band pass

`spec_coverage_reconcile.py` reported 54 cleared rows; it now reports none,
with no dead citation and no missing name. `spec_link_check.py` passes. Each
row was judged against cells green in this run.

| Disposition | Rows |
|---|---|
| **Restored to the earlier state**; the cited cells assert no removed policy | §3.1 heading (partial, ACT-1097), §4.8.1, §4.11 and its paragraph, §4.12.2, §4.12.9, §9.12 (pass 1; the clause-execution paragraph cites §9.9.4), §12.4.1 and its paragraph, §12.7.2.2, A.1, A.3 heading, `str-eq`, REPL §5.1 heading |
| **Restored with new cells** | §3.1's `String` row and statement (C-STR-LEN to C-REPLACE, `+Neg` on the statement), §4.12 heading, §4.12.2 item 1 (`+Neg`: C-NEST, C-FOREIGN, C-Q18), §4.12.3 (1087, 1090 and C-DIV-TRACE green; two rows still have no cell), §4.12.3's library paragraph (`+Neg`, with the C-LIB-COV twin), §9.9.4 (C-MACRO-DIV), §12.3.3 (C-VSET-SOME, C-VSET-NONE, C-VSET-LINEAR), §12.4.3 (the panic cells removed), §12.7.2 (`catch-runtime-error` unbound), §12.7.2.1 (C-DIV, C-VGET, C-VSET-NONE), §12.7.3 (partial), §12.7.4.2, §12.7.7 (C-NO-RAISE), A.3's `div-i64`, `vec-get`, `vec-set`, `str-len`, `substring`, `char-at`, `split` and `replace` rows, A.1's `String` row, REPL §5.1's continuation paragraph (`+Neg`), REPL §16.5 (C-DISCOVER) |
| **Partial** | §7.5: method dispatch tested; a global named as an operator is replaced in value position (the five R-OPMAP reds, PN-1); the inline SHOULD has no cell. §12.7 heading: float division by zero has no cell |
| **Statements with no cell** | §6.5.3, §10.12.7 item 3, §12.7.4, §12.7.4.1, §12.7.6 (the `platform_errors` cells are the §7.4 fence, not evidence here), §12.7.8, §12.7.9 |
| **Uncovered as before the rewrite** | §10.12.7 heading and item 6, §10.12.8 heading, §10.12.9 heading and item 3, §10.12.10, §12.4.4, REPL §10.3 and row R8 |
| **Uncovered, corrected** | §3 heading becomes a partial rollup. §3.2.6 `Pair` has no cell: its former citation, `vec_as_function_return_type`, exercises `Vec` |

**§7.7.1 (flagged by `spec`).** The annotation now matches the
illustration: `+` on `Int` and `Float` on the suite's test prelude; `-`,
`*`, Float `/`, `num.int/quot` (truncation, zero divisor, `Int.MIN / -1`)
and `num.int/rem` on the reference library through
`stdlib_conformance::s124_stdlib_selftests_num`, a maintenance check of the
library's self-tests, green in this run. `(/ 7 2)` as a type error has no
cell. §7.7's rollup is updated to match. The section stays non-normative;
the pending ruling on §5.3.3 does not change this evidence.

**Advisory, to `test`.** Two `spec_03_types` cells,
`vec_as_function_argument` and `vec_as_function_return_type`, cite §3.2.6
for `Vec`, which is §3.2.7.

### 21.6 Residuals and carries for the Phase 5 checkpoint

**Carries with failing tests, listed only:** the 77 opening reds of §21.2 by
their defects, the five R-OPMAP reds (PN-1, Wave 4) and the public-API
baseline.

**Residuals, for the user's approval:**

| Residual | Harm if wrong | Why no cell now |
|---|---|---|
| Float division by zero (§12.7.3) has no end-to-end cell | A non-IEEE result in one mode | It is Cranelift's `fdiv` in every mode, and no S126 change touched it. The stdlib self-test asserts only that two infinities agree (`review` advisory with `dev`(stdlib)) |
| `(/ 7 2)` refused under the reference library (§7.7.1) | An illustration that misleads | Non-normative; the library's `Fractional` has no `Int` instance |
| `Pair` (§3.2.6) has no dedicated cell | A seeded `Pair` that does not construct or destructure | Reached only as a test-discovery element; it has had no dedicated cell since S87 |
| A REPL turn while workers compile children (§21.3) | Late releases read early by `/mem` or a REPL marginal | `arch` is deciding |
| Drain on normal completion (§10.12.7 item 6) and §10.12.10 | A program that ends before its detached strands | Uncovered since S122; `arch` recorded the same gap |

**The per-`Some` allocation note of §19.7 has not gone to `arch`.** No
dispatch row or design document carries it. It is optional, at `arch`'s
discretion, and needs no user decision.

### 21.7 The `fixed=` list

**Unchanged from §19.8: 24 lines, none stamped yet.**

| Defect | Lines | File |
|---|---|---|
| C-REENTER (`activation-state-overwrite`) | 8 | `tests/trace_unrecorded_forms.rs`, the balance cell's line included |
| T-STACK (`missing-runtime-check`) | 5 | `tests/spec_12_runtime.rs` |
| 0977 (`cancellation-scope-escape`) | 3 | `tests/concurrency_cancellation.rs` |
| T-POLL-REUSE (`consuming-force`) | 2 | `tests/spec_10_io.rs`, the two `run_mode_reused_poll_leaf_*` cells |
| 1087 (`enumeration-miss`) | 2 | `tests/trace.rs` |
| 1090 (`shared-state-write-race`) | 1 | `tests/trace.rs` |
| R-SUBSTR (`host-abort-in-primitive`) | 3 | `tests/substring_no_abort.rs` |

- **DQ-1 adds no line.** Its deterministic reproduction is `dev`'s module
  test, and the balance cell already carries C-REENTER's line; a cell
  carries one.
- **Outside the list:** `spec_10_io::run_mode_reused_launched_poll_step_performs_each_force`
  carries a `consuming-force` line with no `fixed=`, although S125 repaired
  it (S125 evidence, T-F3). Its stamp names S125's commit; `test`'s upkeep.

### 21.8 Handoffs

| To | Item |
|---|---|
| `sprint` | (1) Wave 3 is adequate. (2) Record the two unnamed timing names of `dev`'s DQ-1 run (§21.4). (3) The residuals of §21.6 go to the user at the checkpoint. (4) Route the per-`Some` note to `arch` if wanted |
| `test` | The `fixed=` stamps of §21.7 at the commit; the advisories of §21.4 and §21.5; T-F3's S125 stamp |
| `arch` | The DQ-1 REPL residual: if the ruling names an observable, return it to `qa` for a condition |

## 22. Row DQ-2: evidence allocation (2026-12-02)

**Verdict: two conditions allocated. Condition 30 holds the widened
execution wait: seven `dev` module rows, red first where the design says, and
two `test` end-to-end cells for the refuted path. Condition 31 holds the test
runner's move onto the driver: `dev`'s rows 9 and 10 and one `test` cell. A
restored-parent variant of E2 is not allocated (§22.1). One existing module
row asserts the meaning DQ-2 removes and must be rewritten, not renamed.**

Written without a run, because `dev` is building. Read:
[interfaces, row DQ-1's section and row DQ-2](../../design/arch/interfaces.md#the-driver-returns-quiescent-row-dq-1);
[safety register](../../design/arch/safety-invariants.md) R24;
[int §7.1](../../design/int/int.md#71-cache-hit-flow-inside-register_module),
*No load in flight*;
[io integration §1.3](../../design/int/io-integration.md#13-no-other-host-thread-runs-compiled-code-during-a-call)
and [§3](../../design/int/io-integration.md#3-open-gaps);
[test runner §6.2](../../design/int/test-runner.md#62-execute) and
[§10](../../design/int/test-runner.md#10-unit-test-design). In source:
`src/scheduler.rs` (`ModulePool`, `enter_restored_locked`,
`try_unblock_locked`, `advance_restored_parent_locked`,
`wait_cached_loads_settled`) and `src/scheduler/tests.rs`; the cells named
below.

**The harms, ranked.**

1. **A wait that never returns** holds every code turn of the session. DQ-2
   adds this harm: before it, a module stranded in flight did not hold
   execution.
2. **A turn refused that today's rule does not refuse.** `arch` conditioned
   the row on the refused set staying unchanged.
3. **A turn that executes while a load compiles**, which is R24 property 4.
   Spark tails from the concurrent macro clauses are live at the driver's
   return. The `/mem` reading and a REPL marginal then read a state that is
   not settled.
4. **A test's spark tail outlives its driver call.** The test runner is then
   a second host site that runs compiled code outside the driver.

### 22.1 Condition 30: C-NO-LOAD-IN-FLIGHT, module rows

**30. C-NO-LOAD-IN-FLIGHT: a REPL step runs compiled code only when no load
that can still run compiled code is in flight. The wait returns, and refuses
only on a failed cached load.**
[Int §7.1](../../design/int/int.md#71-cache-hit-flow-inside-register_module),
*No load in flight*. This is a **safety fence** on R24 property 4 and the
**acceptance evidence** for row DQ-2's design condition. Module evidence for
`dev`(`src/`) in `src/scheduler/tests.rs`, plus S1 at session tier. `qa`
allocates the seven rows the design states and adds none.

| Row | Harm | Wrong implementation rejected | Red as built |
|---|---|---|---|
| E1 | 3 | Today's wait, which reads cached loads only | The wait returns at once |
| E2 | 3 | A wait that takes *published* as settled, reusing the declaration-readiness fact | The wait returns at once |
| E3 | 3 | A wait that reads only the modules a worker holds, or skips `TypecheckBlocked` | The wait returns at once |
| E4 | 2 | A wait that refuses on any `Failed` module | Green; red under `dev`'s plant |
| E5 | 1 | A whole-world in-memory wait, which parks on a terminal module such as the REPL's | Green; red under `dev`'s plant |
| E6 | 3 | A shutdown that returns readiness while a module is in flight | Returns readiness |
| S1 | 3 | Any of E1 to E3 reached through a real turn: the turn names `p` only, and `p`'s declared child `c` is held in flight | `execute_compiled_expr` is reached before `c` is terminal |

**Fixture properties `qa` requires beyond the design's text:**

1. **Each row parks the wait first, then makes the transition**, as the
   design says for E1 to E4. That makes a lost wakeup fail the row.
2. **E2 observes an intermediate state.** The wait is still parked after the
   child is terminal and before the parent is. A row that only checks the
   end state passes a wait that ignores a published parent.
3. **E3 observes an intermediate state.** The wait is still parked after the
   blocker is terminal and while the blocked module sits requeued in a queued
   pool.
4. **E6 asserts the error and the module.** The wait returns
   `InmemIncomplete` naming the module in flight, and does not return `Ok`.
5. **S1 holds `c` through a hook.** It reads a record at the execution point
   against the hook's release, and the turn's value is correct after the
   release. The turn names `p` only, so `c` is reached through `p`'s
   declaration alone.
6. **Every wait is bounded and every held thread is released on every
   path**, failing ones included, as row 8 of condition 29 is. A row that can
   hang is returned. This is residual 10 of §18.4 applied in advance.
7. **E4 and E5 detection proofs are `dev`'s recorded plants.** `qa` reads
   the logs and does not repeat them.

**An existing row inverts.** In `src/scheduler/tests.rs`,
`fresh_registration_in_the_cached_set_is_not_a_cached_load` ends by asserting
"the execution wait must not wait on fresh work". By then a worker has taken
the fresh module, which is `TypecheckWorking`. Under DQ-2 that clause is
false by design, and the row then fails on its timeout.

- **Disposition:** `dev` rewrites the clause to the new meaning (the wait
  parks until the module is terminal) or removes it in favour of E1. The
  claim-request leg stays unchanged.
- **Not a fixture defect:** adding a priority worker so that the clause
  passes would hide the meaning change. This is `arch`'s condition 3 on the
  build.
- **The other callers:** the three callers in the test module of
  `src/process_form/cache_restore.rs` are each checked against their intent
  in the same way.

**A restored-parent variant of E2 is not allocated.**

- **The restored parent is already classified.** While it awaits its
  children it sits in `TypecheckBlocked` (`enter_restored_locked`), which E3
  classifies, and it runs no clauses.
- **No wait can see it apart from its child.** It is advanced in the same
  locked step as its last child's typecheck-done sweep (`try_unblock_locked`
  calls `advance_restored_parent_locked`). A wait therefore never observes
  the child terminal while the parent is still in flight.
- **What such a row alone would reject:** a classification by something
  other than the pool. The design's exhaustive match excludes that, and
  `review` reads the match.
- **The real-session leg stays covered** by
  `cache::s124_restored_parent_child_object_removed_repl` and its control:
  a code turn after `/mod app`, where a restored `P` awaits a fresh `c` that
  imports `super`.
- *Falsifier:* a restored parent still in `TypecheckBlocked` after its last
  child is terminal. If that is seen, the row is owed.

**What the rows cannot show:** that the shipped binary's macro expansion of a
declared child happens inside the pools that the match classifies as in
flight. S1 holds `c` by a hook, not by a running clause. §22.2 covers that.

### 22.2 Condition 30: end-to-end cells

Two cells for `test`. Cell 30a is the **safety fence**. Cell 30b is the
**negative leg** of 30a's instrument.

**Cell 30a: the refuted path, in a bare REPL session.**

- **Fixture.**
  - `p.cl` defines `x` and a macro `m`, and declares `(mod c)`. The clause
    of `m` does sparked work that allocates on the runtime heap throughout
    and lasts about one to two seconds in the debug build. It expands to a
    literal it computed.
  - `p/c.cl` holds `(import [super [m]])` and `(defn y [] (m))`.
- **Turns.**
  1. `(p/x)`.
  2. `/mem`.
  3. An idle interval longer than the clause's work, with no code turn,
     such as `/sh sleep 3` or a staged pause.
  4. `/mem`.
  5. `(p.c/y)`.
  6. `/quit`.
- **Clause 1, reachability and deadlock.** `(p/x)` and `(p.c/y)` print their
  exact values. No response is `Error:`. The session exits 0 with an empty
  standard error, within the harness bound.
- **Clause 2, the settled reading.** The two `/mem` snapshots are equal in
  every field. Trace:
  [int §7.1](../../design/int/int.md#71-cache-hit-flow-inside-register_module),
  *Cost* (the `/mem` window closes on a settled state), and the amendment
  of row DQ-1, which names that settled reading.
- **Wrong implementations rejected.**
  - Today's wait, which reads cached loads only: clause 2. The first
    snapshot falls inside `c`'s clause.
  - A match that omits the pool in which a declared child expands its
    macros: clause 2.
  - A wait that parks for ever on a published parent whose child waits on
    it through `super`: clause 1, by timeout.
  - A wait that refuses the turn: clause 1.
- **Fixture properties.**
  - The turn names `p` only, never `p.c`. A turn naming `p.c` waits for `c`
    itself and passes on today's source.
  - `c` uses the macro in a definition, so the clause runs during `c`'s
    compile and not in a later turn.
  - The clause's work spans the first snapshot on today's source. `test`
    chooses its length so that this holds.
  - The session is cold, in a fresh directory, with no cache entry.
- **Red first.** On today's source, clause 2 is red in 10 of 10 repeats.
  `test` records the rate.
  - If `test` cannot reach 10 of 10, it returns the measured rates to `qa`
    and does not widen the clause's tolerance.
  - `dev` is building DQ-2 in the shared tree. The red must therefore be
    taken on a binary built before the change, or on a reverted copy, and
    `sprint` sequences it.

**Cell 30b: the instrument's negative leg.** The same session, except that
`p/c.cl` holds `(defn y [] 7)` and uses no macro.

- **Clause:** the two snapshots are equal, in 10 of 10 repeats, on today's
  source and on the DQ-2 build.
- **What it shows:** the idle interval, the commands and the background
  workers move no counter. Without 30b, an inequality in 30a cannot be
  attributed to the overlapping compile.

**What the cells cannot show.**

- A wrong build fails 30a by rate, not by construction.
- The cells do not show the spark tail as such. Clause 2 sees any runtime-heap
  activity of the overlapping compile, which is the property DQ-2 promises.
- They do not cover a cache-restored `p`. The cells of the next paragraph
  cover that.
- They do not cover a host thread that is missing from the io integration
  §1.3 table.

**Real-session deadlock checks that stay green.**

- **Parks the new wait on a child that waits on its parent through
  `super`:** cell 30a.
- **Code turns after loading a parent whose children import `super`:**
  `spec_08_modules::s124_parent_switch_definition_with_two_super_children_survives_restart`,
  and `cache::s124_restored_parent_child_object_removed_repl` with its
  control `…_both_files_removed_control_repl`. Each children's compile may
  already have finished when the code turn's wait runs.
- **Regression only:** `spec_08_modules::s124_modules_super_repl`,
  `s124_parent_path_and_super_exports_repl`, and the six
  `spec_09_macros::s125_q4_*_repl` cells. Each loads its modules at startup,
  behind the whole-world wait, so none parks the new wait.

### 22.3 Condition 31: C-RUNNER-DRIVER

**31. C-RUNNER-DRIVER: the test runner calls each test through the program
driver, so a test's spark tails end before its result is released and before
the next test starts.**
[Test runner §6.2](../../design/int/test-runner.md#62-execute) step 1. This
is a **safety fence** on R24 for the test child, and it ranks fourth.

- **Rows 9 and 10, for `dev`(`src/`),** as test runner §10 states them.
  - Row 9 is red against the direct call, on the *released* flag. A red on
    setup or on the stand-in does not count.
  - Row 10 is green with and without the driver.
  - Both are bounded.
- **One cell, for `test`.**
  - *Fixture:* `--test` over a project with three tests, in fully qualified
    order:
    1. a test that sparks and passes;
    2. a test that sparks and fails with a reason;
    3. a test that does not spark and passes.
  - *Clause:* the three outcome lines are exact, the reason text is exact,
    the summary is exact, and the run exits 1 within the harness bound.
  - *Wrong implementations rejected:*
    - a driver call from a test child that hangs after a sparking test,
      because driver state does not settle between calls in that child;
    - a driver entered from a thread that is not a host thread, seen as a
      hang;
    - the IO flag passed, so the result word is misread.
  - *Not red first:* the direct call passes this cell. The cell is
    composed reachability for a compiled spark in the real test child. Rows
    9 and 10 run in the test process with a Rust stand-in, and no existing
    `--test` cell sparks.
- **Stay green:**
  `test_runner::test_mode_runs_every_test_reports_fq_lines_and_matches_run_tests`
  (pass, fail and panic through the driver) and the `s126_abnormal_child_*`
  cells.
- **What it cannot show:** the order of a tail against the code owner's
  drop. The test child keeps its module tables mapped until it exits, so no
  end-to-end observation separates the orders. Row 9 does.

### 22.4 What makes R24 property 4 final

Property 4 becomes **structural at the execution point** when all of the
following hold:

1. E1, E2, E3, E6 and S1 are each recorded red on today's source or a
   reverted copy, failing on a clause assertion and not on setup. Each is
   green on the DQ-2 build. E4 and E5 are green, with their planted reds
   recorded.
2. `review` reads three things in source: `ModulePool::is_in_flight` is an
   exhaustive match; `ExecutionReadiness` has one constructor, which is the
   widened wait; and the execution point and the test runner's `prepare`
   cannot reach the driver without that value.
3. The inverted clause of §22.1 is rewritten or removed. No test caller of
   the wait keeps the cached-only meaning.
4. Cell 30a's red is recorded as above, and 30a and 30b are green on the
   DQ-2 build. If 30a cannot be made red reliably, it is accepted for clause
   1 only, and the settled reading becomes a residual for the user.
5. In `qa`'s full run on the DQ-2 build, every cell of §22.2's stay-green
   list is green, nothing times out, and no failing name falls outside the
   reference set.
6. `qa` runs one round of the §16.3 pair stress, 8,400 restarts, as
   residual 7 of §18.4 asks of a wave that touches a load route. Code turns
   now wait for fresh siblings, so a hang or a new refusal of any text would
   show there.

**What stays asserted.** That the wait suffices stays
**asserted-with-a-named-falsifier**, as R24 and io integration §1.3 record:
a load registered by anything but the eval thread, or a thread that runs
compiled code and is missing from §1.3's table. No cell here measures it.

**Condition 31 is not part of property 4's finality.** R24 names the test
runner's direct call under property 5. The test child meets property 4's
obligation through the same readiness value, which `run_tests` takes before
any test runs (item 2).

**E6 is required.** Int §7.1's evidence list makes property 4 structural with
"E1 to E3 and S1". `arch`'s grade in interfaces and R24 adds E6. `qa` reads
E6 as required: without it, a shutdown during the wait returns readiness
while a compile runs. `design`(int) aligns its sentence.

### 22.5 Handoffs

| To | Item |
|---|---|
| `dev`(`src/`) | Rows E1 to E6 and S1, red first, with §22.1's fixture properties; the inverted clause of `fresh_registration_in_the_cached_set_is_not_a_cached_load`; the `cache_restore` test callers checked against intent; rows 9 and 10 |
| `test` | Cells 30a and 30b; the condition 31 cell; 30a's red taken on a pre-DQ-2 binary, with the rate recorded |
| `design`(int) | Align int §7.1's grade sentence with E6. Advisory: the deadlock argument says every module in flight is driven by the priority pool. A module in `TypecheckBlocked`, a restored parent included, is released by a sweep, not by a queue. The argument holds through the sweep; only the wording needs changing |
| `review` | §22.4 item 2, in its reading of the DQ-2 change-set |
| `qa` | Accept the reds; the pair-stress round and the full run at the close |
| `sprint` | Sequence 30a's red before DQ-2 lands, or against a reverted copy. R24 property 4 is final only on §22.4 |

## 23. Row DQ-2: adequacy, and R24 property 4 (2026-12-02)

**Verdict: DQ-2 is adequate. Conditions 30 and 31 are accepted, and so are
the repaired rows. R24 property 4 is final against every item of §22.4: it
is structural at the execution point. That the wait suffices stays
asserted with a named falsifier. The full run fails exactly the 83 names of
§21, and 30a is green. Three pair-stress rounds give 25,200 restarts with no
deviation. The scheduler-lock gap is accepted as a diagnostic residual and is
not owed. No run log in DQ-2's run-output directory is retained.**

Read from the uncommitted tree on `cfb2eae1` after `dev`'s repair row (P5,
`review` findings). No other agent ran tests. Binary SHA-256 prefix `cea821dd`,
`src/scheduler.rs` `d54c26c5`. Read in source: `src/scheduler.rs`
(`ModulePool::is_in_flight`, `ExecutionReadiness`, `wait_execution_ready`,
the `#[cfg(test)]` park counter), `src/scheduler/tests.rs`,
`src/eval/execution_wait_tests.rs`, `src/pipeline.rs` (`AT_EXECUTION`),
`src/session_v4/test_runner/run.rs` and `run/tests.rs`, the three test callers
in `src/process_form/cache_restore.rs`, `tests/repl_load_quiescence.rs` and
the condition 31 cell in `tests/test_runner.rs`.

### 23.1 The run

- **8,791 run, 8,708 passed, 83 failed, 1 skipped, 406 s.** No timeout, and
  no test binary ended on a signal. Ten tests were slow, all in
  `stdlib_conformance`, `trace` or `user_samples`. Load was 1.5 at the start
  and 7.6 at the end (1-minute average).
- **The 83 names equal §21's, compared as sorted lists.** Nothing fails here
  that passed there, and nothing left the set. 30a is the one name `test`'s
  pre-DQ-2 run added, and it is green here.
- **Build warnings: none from a workspace crate.** The `nix v0.28.0` notice
  stands.

### 23.2 Conditions 30 and 31, and the repaired rows

| Row or cell | Disposition | Reading |
|---|---|---|
| E1, E2, E3 | **Accepted** | Each confirms that the wait has parked (`assert_parked_first`, by the counter), then makes the transition. E2 and E3 then hold the intermediate state of §22.1 items 2 and 3 for 100 ms: the wait is still parked once the child or blocker is terminal and the parent or blocked module is not. Red before DQ-2 (`dev`'s record). A planted missing `notify_settled` turned them red at 5.13 s, so a lost wakeup fails the row |
| Park counter | **Accepted** | It rises under the scheduler lock before `completion.wait`, which releases that lock atomically. A reader that sees the count can therefore act only while the waiter is parked. It is test-only and counts each call once. A re-park after a spurious wake is not counted, and no row needs it to be |
| E4 | **Accepted** | Parks first, then fails the fresh module, and reads readiness. Its detection proof is `dev`'s planted refusal on any `Failed` module. Its red on old source is the park-first assertion, which old source cannot meet. `review` read that as expected, and so does `qa` |
| E5 | **Accepted** | No park, by design: a terminal module with no in-memory completion is ready at once. Its detection proof is `dev`'s planted whole-world wait |
| E6 | **Accepted** | Parks first, then shuts the scheduler down, and asserts `InmemIncomplete` naming the module, as §22.1 item 4 requires |
| S1 | **Accepted** | The turn runs on its own eval thread with a 10 s bound. At the bound the scheduler is shut down from a third thread, so a turn stuck inside the lock still fails the row. The hook observes once: `released` is true and the pool is `TypecheckDone`. The value is 41. A planted hang turned it red at 10 s |
| Rows 9 and 10 (condition 31) | **Accepted** | `run_one` runs on its own thread with a 10 s bound. On timeout the stand-in's flags are set so that its tail can end. Row 9 fails on the *released* flag, and row 10 is its control. A planted hang turned them red at 10 s |
| Inverted clause and test callers (§22.1) | **Accepted** | `fresh_registration_in_the_cached_set_is_not_a_cached_load` now parks on the fresh module and reads readiness once it is terminal. The claim leg is unchanged and no worker was added. `execution_wait_is_ready_at_once…` makes its fresh module terminal first. `assert_cached_load_refused` uses a bounded wait. The three `cache_restore` callers run in sessions with workers and assert "every load in flight settles", which is the new meaning |
| Cell 30a | **Accepted: both clauses** | Red 10 of 10 on the pre-DQ-2 binary (`e3f615b1`, built from `cfb2eae1`). Every red failed the clause-2 assertion "the first snapshot must already be settled", and the values were exact, with no refusal and no hang. The cell file measured is byte-identical to the tree's (`00d6c330`). `dev` read 10 of 10 green on DQ-2, and it is green in this run |
| Cell 30b | **Accepted** | Green 10 of 10 before DQ-2, and green here. Both snapshots read zero counters |
| Condition 31 cell | **Accepted** | It is composed reachability, as §22.3 says, and is green before and after |

**Limits.**

- The reds of E1–E3, E6 and S1 on old source, and the plants of E4 and E5,
  are `dev`'s record in the dispatch log. No log was kept. `qa` did not
  repeat them, as §22.1 item 7 allows.
- 30a's fixture differs from §22.2 in one respect. A serial heap-work
  prefix keeps the clause running before it sparks, because DQ-1 drains
  sparks that are already live before the first snapshot. The cell still
  discriminates the overlapping compile, which is the property DQ-2
  promises.

### 23.3 §22.4, item by item

| Item | State |
|---|---|
| 1. Reds and greens of E1–E6 and S1 | **Met** (§23.2) |
| 2. `review`'s three source readings | **Met.** `review` (session 638b162f) found one readiness constructor and no bypass, with the refusal before the park. `qa` confirmed each in source. `is_in_flight` names all seven pools with no wildcard. `ExecutionReadiness` has a private field and one constructor, at `wait_execution_ready`'s ready arm. `execute_compiled_expr` takes it by value, `prepare` takes `&ExecutionReadiness`, and `run_tests` waits before `prepare` |
| 3. No test caller keeps the cached-only meaning | **Met** (§23.2) |
| 4. 30a red, then 30a and 30b green | **Met, both clauses.** The settled reading is not a residual |
| 5. `qa`'s full run | **Met** (§23.1). Every cell on §22.2's stay-green list passed: the `s124_parent_switch…_survives_restart`, `s124_restored_parent_child_object_removed_repl` and `…_both_files_removed_control_repl` deadlock cells; the regression-only `s124_modules_super_repl`, `s124_parent_path_and_super_exports_repl` and six `s125_q4_*_repl` cells; and §22.3's `test_mode_runs_every_test…` and seven `s126_abnormal_child_*` cells |
| 6. One pair-stress round | **Met** (§23.4) |

- **Property 4 is final: structural at the execution point.** No REPL step
  and no test child reaches the driver without the value that only the
  widened wait constructs. E1–E3, E6 and S1 gate the wait's meaning, and
  30a fences it end to end.
- **Still asserted, with its falsifier.** That the wait suffices: a load
  registered by anything but the eval thread, or a host thread that runs
  compiled code and is missing from io integration §1.3's table. No cell
  measures it.
- **Closed by this row:** the DQ-1 REPL residual of §21.3 and §21.6, "a REPL
  turn while workers compile children". 30a is that turn.

### 23.4 The pair stress

The instrument of §16.3 with §18.3's deviation tests: 28 workers on 14
cores, 300 pairs a worker. Each session's exit status, three values,
`error`/`warning` text in any case and standard error are checked. Rounds 2
and 3 also recorded each session's wall time.

| Round | Restarts | Deviations | Wall | CPU (user + sys) | Session wall, p50 / p99 / max |
|---|---|---|---|---|---|
| 1 | 8,400 | 0 | 17 m 57 s | 6 m 43 s + 2 m 44 s | not recorded |
| 2 | 8,400 | 0 | 50 s | not recorded | 71 / 119 / 173 ms |
| 3 | 8,400 | 0 | 47 s | 6 m 40 s + 3 m 02 s | 68 / 114 / 172 ms |

- **Every first and every restarted session** printed 41, 42 and 16 and
  exited 0, with no error or warning text, an empty standard error and no
  core file. That is 50,400 sessions.
- **Round 1's wall time is the host's, not the binary's.**
  - Its CPU time equals round 3's, so the binary did the same work. A spin
    would add CPU time.
  - All 28 workers finished within one second of each other, so no single
    session stalled.
  - Under the same 28-way load, 560 pairs took 2 to 3 s on both the Wave 2
    binary and the DQ-2 binary, in alternating runs.
  - No session in rounds 2 and 3 took longer than 173 ms.
  - *Falsifier:* a timed round whose maximum session time is in seconds.
- **What it shows.** Code turns now wait for fresh siblings, and none hung or
  was refused in 25,200 loaded restarts. That bounds each face below about
  one in 8,400 at 95% confidence on this host. Residual 7 of §18.4 stands:
  the closure is statistical, and the suite does not run it.

### 23.5 The scheduler-lock gap: accepted as a diagnostic residual, not owed

`dev`'s gap: the scheduler rows are not bounded against a waiter that holds
the scheduler mutex for ever. The row's own lock calls (`take_typecheck_of`,
the park probe, `ExecutionWait`'s shutdown in `Drop`, and
`bounded_execution_wait`'s scoped join) would then block, and the lib test
would hang instead of failing.

- **The wrong implementation is narrow.** `Condvar::wait` releases the lock
  by construction. To hold it for ever, a change must loop under the lock
  without reaching the wait, for example by replacing the park with a
  `continue`.
- **Such a change cannot pass the suite.** It stops every scheduler
  transition, so every REPL and `--run` end-to-end cell fails at its harness
  bound. 30a, S1 and the deadlock cells of §22.2 fail among them. A green
  run therefore still excludes the fault. What is lost is the row naming it;
  the cost is a diagnosis.
- **This is residual 10 of §18.4 again,** with the same harm. It joins that
  residual for the checkpoint and is not a new one.
- **The control is out of proportion.** Running every scheduler call off
  its thread would wrap each row's setup for a fault that is already caught.
  A cheaper control turns any lib-tier hang into a red: a nextest
  `slow-timeout` with `terminate-after` on the `cranelisp` lib binary in
  `.config/nextest.toml`. It is optional, and it is `test`'s to propose to
  `sprint`. `qa` does not require it.

### 23.6 DQ-2's run output: nothing is retained

`tests/perf/` holds measurement harnesses. The directory holds run output:
two full-suite logs (2.3 MB), name lists, calibration logs, provenance JSON
and the ten-repeat logs.

- **Nothing in it is irreplaceable.** The facts a claim needs are recorded
  in §23.2: binary and fixture hashes, the 10 of 10 rate, the failing
  assertion and 30b's control. They can be reproduced from `cfb2eae1` and
  the committed cell. The failing-name lists duplicate §21.2 and §23.1.
- **Nothing cites it.** No document, test or harness names the path.
- **Disposition:** `test` deleted the whole directory in Wave 4.

### 23.7 The `fixed=` list

**25 lines, none stamped yet:** §21.7's 24, plus 30a's line in
`tests/repl_load_quiescence.rs`, class `shared-state-write-race`. DQ-2
closed it, so `test` stamps it at the commit. Its locus token names the
scheduler's former cached-only wait, which has since been renamed to
`wait_execution_ready`. Per
`tests/AGENTS.md`, the token stays and the prose after it names today's
seam. That is `test`'s upkeep.

### 23.8 Bands

No band edit. Condition 30 is a design guard (int §7.1); no spec row states
it. REPL §3.7 specifies `/mem`'s format and its delta window, not a settled
state at a turn's start. Spec §16.2 already reads `[Tested+Neg]` at
section level.

### 23.9 For `arch`, the checkpoint, and handoffs

| To | Item |
|---|---|
| `arch` | **R24 regrade.** (4) For the REPL and the test child: structural at the execution point (§23.3). "The wait suffices" stays asserted with io integration §1.3's falsifiers. (5) The test runner's direct call is gone: `run_one` calls through the driver, gated by row 9, whose detection proof is red first and red under a planted hang, with row 10 as its control. Macro clauses keep §3.5's falsifier. The "Landed S126 W3 (uncommitted)" wording and the "until it lands" sentence need the same update |
| `test` | Delete DQ-2's run-output directory (§23.6; done in Wave 4). Stamp 30a's `fixed=` line, with locus prose naming `wait_execution_ready` (§23.7). Optional: propose the nextest `terminate-after` override (§23.5) |
| `sprint` | (1) DQ-2 is adequate, and R24 property 4 is final. (2) For the Phase 5 checkpoint: §21.6's residual "a REPL turn while workers compile children" is closed (§23.3). The lock gap joins residual 10 of §18.4 (§23.5). Residual 7 is re-measured, with 0 deviations in 25,200 restarts (§23.4). The other residuals of §21.6 stand. (3) No re-review is needed |

## 24. The Wave 4 close: row PN-1 (2026-12-02)

**Verdict: Wave 4 is adequate. The full run fails 78 names, exactly
`test`'s 78: §21's 83 less the five R-OPMAP cells, which are green. Every
one is traced. The termination re-proof is accepted with two stated limits.
Of the end-to-end fault-kind cells `arch` names, one is owed: condition 32,
C-BACKSTOP-END, a strengthening of an existing cell, for `test` before the
Phase 5 checkpoint. It does not hold the wave. Cells for the runtime-defect
and configuration kinds are not owed. Nothing in the PN-1 CLIF capture directory
is retained.**

Read from the uncommitted tree on `cfb2eae1` after every Wave 4 row of the
dispatch log. `design` was editing `design/backend/` only. Binary SHA-256
prefix `65ba5fb8`. Read in source: `crates/cranelisp-intrinsics/src/panic.rs`
and `panic/tests.rs`, the backstop arm of `reactor.rs`,
`runtime_switches/tests.rs`, `tests/spec_07_traits.rs`,
`tests/platform_errors.rs`, `tests/test_runner.rs` and
`tests/concurrency_fanout_web.rs`. Read from `dev`'s plant logs:
`P2.log` to `P9.log`, `p1.log` and `p1b.log`. They are in the session
scratchpad and are not retained.

### 24.1 The run

- **8,791 run, 8,713 passed, 78 failed, 1 skipped, 303 s.** No timeout, and
  no test binary ended on a signal. Five tests were slow, all in
  `stdlib_conformance`, `trace` or `user_samples`. Load was 1.8 at the
  start (1-minute average).
- **Build warnings: none from a workspace crate.** The `nix v0.28.0` notice
  stands.
- **The 78 names equal `test`'s, compared as sorted lists.** `test`'s
  comparison against `dev`(backend)'s 82 clears four names and adds none:
  `clif_golden_lane_no_drift` and the three `golden_clif_w0b` cells for
  `ctor_def`, `synth_accessor` and `macro_clause`.

### 24.2 The failing set, reconciled by name

| Group | Cells | Traces to |
|---|---|---|
| The opening set of §1.3, less the cells now green | 77 | As §21.2: 1018 (6), 1067 (2), 1071 (7), 1073 (2), 1074 (6), 1075 (9), 1076 (15), 1080 (4), 1082 (4), 1097 (3), 1103 (6), 1104 (3), T-0985 (6), T-NARROW (3), T-1036 (1), the document gate (1) |
| `public_api_relocations` | 1 | The Phase 5 checkpoint |
| **Total** | **78** | |

- **By binary:** `spec_07_traits` 37, `spec_08_modules` 10, `spec_05_definitions`
  9, `spec_10_io` 7, `repl_negative` 4, `spec_03_types` 3, `regression` 2,
  `constrained_file_cluster_narrowing` 2, and one each in `citation_drift`,
  `exemplar_ownership_residue_s116`, `public_api_relocations` and
  `spec_09_macros`.
- **The document gate's red:** `check_documents.py` exits 1 with 509 findings.
  502 are `ignored-path`, the class of §1.4. Two are §21.2's `ACT-1111`
  symbols, for `arch` at the checkpoint. Five are Wave 4 staleness outside
  `tests/plan/`, listed for their owners in §24.8. `qa` repaired the three
  that Wave 4 left in `tests/plan/`.

### 24.3 Row PN-1's evidence

| Evidence | Disposition | Reading |
|---|---|---|
| R-OPMAP, five cells | **Accepted; the defect is closed** | Red since §6.2, each on its exit or REPL value. Green in this run in Run, Link and the REPL, for all ten spellings and for the `String` row. Both controls are green |
| `operator_as_first_class_value` | **Accepted** | The fence for the map's deletion stays green: a trait operator bound as a value still dispatches |
| Backend module tests, four red first | **Accepted on `dev`'s record and `review`'s reading** | Among them `match_fallthrough_block_is_a_trap_with_no_call`, the module-only carry of §7.4. `review` (302886c6) found that the tests discriminate |
| C-NO-RAISE, three cells | **Final** | Green. §15's "final when row PN-1 lands" is met: no `raise`, message or panic branch remains in the backend |
| `platform_errors`, the §1.8 fence | **Accepted as a fence** | Both overlapping-trap cells and the three per-mode cells are green |
| Test runner classification | **Accepted on `review`'s reading** | It matches §16. The runner's module tests are `dev`'s |
| CLIF goldens, 16 | **Accepted** | §24.6 |

- **The panic category is gone from emitted code by construction.** No
  intrinsics export ends the process, and a new one is a public addition
  that the gate reports. R13's emitted half has no subject left.
- **The `platform_errors` helper is weaker than §7.4 asked.** It requires a
  non-zero, non-signal status, where the design reports status 1. Its
  `error: runtime panic:` clause can no longer fire. The fenced property is
  the guard's per-thread arming, which the helper still discriminates. The
  status is the terminator's, and the terminator's module cells read it. This
  is advisory to `test` (§24.8).

### 24.4 The termination re-proof: accepted, with two limits

[Process lifecycle §1.7](../../design/intrinsics/process-lifecycle.md#17-evidence-seams)
names the detection proof: a terminator that returns instead of exiting.
`review` (d0b989bd) required it for the converted cells. `dev` ran nine
production plants against the 14 termination cells. Each plant was reverted
byte for byte, and `sprint` confirmed that no marker remains.

| Plant | Fault planted | Cells red |
|---|---|---|
| P1 | The terminator returns | 11 of 14: every child cell that ends by a fault. Before the repair, the concurrent cell hung until nextest killed it at 186 s. After the repair it fails in 11 ms |
| P2 | No claim: every caller wins | `termination_is_claimed_once` (the second claim reads `Won`); `exhaustion_report_is_one_line_once_per_process` (two reports) |
| P3 | No flush before the report | `terminator_flushes_prior_output_before_the_report` |
| P4 | The report is written twice | 11 of 14, each on a report count of 2 |
| P5 | Parity is checked after a fault | `armed_parity_stands_down_after_a_fault` |
| P6 | The dispatch guard swallows the fault | The guard, detached-strand, serial and async cells |
| P7 | The supervisor swallows a runtime defect | `supervisor_ends_the_process_on_a_runtime_defect` (`RESUMED-AFTER-DEFECT`) |
| P8, P9 | Serial order reversed; async order reversed | The serial cell; the async cell |

- **Every one of the 14 cells is red under at least one plant.** Each red
  fails on its clause assertion: status, report count, order, resumption or
  claim. None fails on setup. All 14 are green in this run.
- **The two child repairs are accepted.**
  - *Bounded wait.* The concurrent child polls its threads for 10 s instead
    of joining them. A join would hang when a terminator wrongly returns,
    because the claim's loser parks forever. The repair turns that hang into
    a fast red.
  - *Held stderr.* The child holds stderr for 200 ms while both raisers
    pass the claim, so a missing claim prints two reports instead of the
    first `exit` usually ending the process before the second write.
- **Limit 1: the P2 race.** The concurrent cell detects a missing claim in
  49 of 50 runs (`dev`'s record; the 50-run log was not kept, and P2.log
  predates the repair). This does not leave the claim unproven:
  `termination_is_claimed_once` detects P2 deterministically on the pure
  transition, and the exhaustion cell detects it in a real process. The
  concurrent cell's own job, one report naming one of two concurrent
  faults, is shown by P1 and P4 deterministically.
- **Limit 2: one P1 red shows as a signal.** Under P1,
  `fault_in_a_bind_continuation_ends_the_process` read status `None`. The
  returning terminator hands control back into a frame that cannot continue,
  so the child dies on a signal. The cell asserts "the fault status, not a
  signal or success", so it fails on its own clause, not on setup. A signal
  ending is one of the wrong outcomes the clause names. The other ten P1
  reds read status 0 or `RESUMED-AFTER-FAULT`.
- **No re-review is needed.** The repairs are test-only, and this reading
  covers them. R13's "2 of 3" note on the concurrent leg is stale. The leg
  now detects in 49 of 50, and the claim has a deterministic detector
  beside it (§24.9, to `arch`).

### 24.5 End-to-end fault-kind cells: one owed

`arch` records that R13 cites module cells because no end-to-end cell exists
for the runtime-defect, backstop or configuration kinds. The PN-1 row expected
`qa` to allocate them. Each kind is judged on whether a legitimate caller can
reach it and what a process-level cell would add to the module child cells,
which already run the real terminator in a real process.

| Kind | Reachable by a legitimate program? | Decision |
|---|---|---|
| Runtime defect | No. It is a Rust panic in runtime code inside a supervised strand, that is, a defect. An end-to-end cell would need a planted production entry | **Not owed.** `supervisor_ends_the_process_on_a_runtime_defect` and `fault_in_a_detached_strand_ends_the_process` observe the supervisor's arm and the terminator in a child process, and P7 proves detection |
| Configuration fault | No. Only a host that installs the switches after a read, or that passes a malformed capture, reaches it: a compiler defect | **Not owed.** `an_install_after_a_read_is_refused` and `a_malformed_install_is_refused` are child cells on the real install entry |
| `OneShot` backstop expiry | **Yes.** A `--run` program in `OneShot` mode whose armed leaf never readies reaches it, with `CRANELISP_REACTOR_BACKSTOP_MS` scaled | **Owed as condition 32.** The production arm, `OnBackstop::ExitProcess`, has no module cell. Its only module cell drives the `Panic` test seam. The existing end-to-end cell observes only that the process ended |

**32. C-BACKSTOP-END — a `OneShot` backstop expiry ends the process
through the terminator: status 70, one diagnostic line, no signal.**
[Process lifecycle §1.1](../../design/intrinsics/process-lifecycle.md#11-one-terminator)
(the fault-kind table), [reactor §8](../../design/intrinsics/reactor.md#8-liveness--no-progress-detection-not-a-wall-clock-cap).
This is a **safety fence** on a previously observed harmful failure: FIXME
0479's backstop panicked across the `cannot_unwind` driver boundary, raising
`SIGABRT` and a core dump about a second late. It ranks below every open
acceptance condition.

- Harm: a hung batch program that core-dumps instead of ending cleanly, or a
  supervisor that misreads the ending because the status or the report is
  wrong.
- Wrong implementations: the production arm panics, the FIXME 0479 shape,
  and dies on `SIGABRT`; the arm calls `std::process::exit` directly,
  bypassing the claim and the flush; the arm exits with status 1 or 0; the
  report spans lines or is missing.
- Seam: case B of
  `tests/concurrency_fanout_web.rs::idle_armed_server_survives_then_serves`.
  Its stderr is already piped. After the idle wait, case B reads the child's
  exit status and its stderr.
- Clauses: status code 70, not a signal; exactly one stderr line containing
  `OneShot backstop exceeded`; no `runtime defect` line. Case A is
  unchanged and is the control.
- Detection proof: one plant, with the production arm calling `panic!`.
  The status clause must turn red, and the cell must be green after the
  revert. Record the plant's red in the return.
- Required before the Phase 5 checkpoint. It does not hold Wave 4: the
  backstop's wiring predates the wave, and the wave only made its status
  crate-private.

### 24.6 The PN-1 CLIF capture directory: nothing is retained

The directory holds the recapture's run output: before and after captures,
per-entry diffs, `provenance.json`, `attribution.json`, `comparison.json`,
two full-suite logs and failing-name lists, 3.3 MB in 71 files.

- **`qa` read the attribution.**
  - 13 entries carry frame attribution: 127 frames, 75 changed and 80
    panic-call triples removed. In every frame the remaining instructions
    keep their order, and RC operations keep their block and order.
  - The three entries without frame attribution, 02, 03 and 05, change only
    `u0` catalog indices, each down by one, from the removed catalog row.
  - `provenance.json` records double captures that are byte-identical for
    all 16 entries, with source and golden hashes and the binary hash.
- **The durable record is the commit message.** The
  [CLIF baseline manifest](../fixtures/clif_baseline/MANIFEST.md) requires a
  re-capture to attribute every changed frame to the change's seam in its
  commit message. The attribution above is that record. The goldens
  themselves are committed fixtures.
- **Nothing cites the directory** except the dispatch log, which is
  `sprint`'s. The name lists duplicate §24.1 and §24.2.
- **Disposition, as in §23.6:** `test` deletes the whole directory before
  the commit. The golden commit message states the attribution: 16 entries
  re-captured; frames changed only by the removed panic-call triples, their
  declarations and the renumbering, and catalog indices down by one; double
  captures identical; no RC operation moved; the binary hash.

### 24.7 The band pass for Wave 4

`spec_coverage_reconcile.py` reports no dead citation, no missing name and
no cleared row. `spec_link_check.py` passes.

| Row | Disposition |
|---|---|
| §7.5 | **`[S126 — partial: Tested+Neg …]`.** The five R-OPMAP cells and the `plus` control join the dispatch cells. The negative leg is that no primitive replaces an operator-named global in value position. The inline-instruction SHOULD still has no cell, so the row stays partial |
| §7.6 | **`[Tested]` → `[Tested+Neg]`.** The ten-spelling and `String` cells add the wrong outcome, a substituted primitive, to `operator_as_first_class_value` |
| §12.7 heading and §12.7.1–§12.7.9 | **Unchanged.** Every cited cell is green in this run. §12.7.7 (C-NO-RAISE) is final. §12.7.8's permission now covers the match fallthrough trap, which no cell can reach; it stays a statement with no observable. §12.7.6 keeps the `platform_errors` cells as the §1.8 fence |
| §6.5.3 | **Unchanged.** A permission with no observable. The trap is `dev`'s module row, as §7.4 carries it |

### 24.8 Residuals and carries for the Phase 5 checkpoint

**Carries with failing tests, listed only:** the 77 opening reds of §24.2
by their defects, and the public-API baseline.

**Owed before the checkpoint:** condition 32 (§24.5), for `test`.

**Residuals, for the user's approval:** §21.6's, as §23.9 left them. Wave 4
adds none. The runtime-defect and configuration kinds have no end-to-end
cell by decision, not as residuals: no legitimate program reaches them, and
their child cells run the real terminator.

**Advisories, to `test`, for upkeep with no adequacy weight:**

- `tests/platform_errors.rs`: assert status 1, as the design reports, and
  drop the `error: runtime panic:` clause, which can no longer fire.
- `tests/test_runner.rs::result_lines` still accepts a `PANIC:` outcome as a
  result line. Accepting it would let a reintroduced category parse as an
  ordinary result. Drop it.
- The other absence clauses that name `runtime panic`, in `spec_12_runtime`
  and `repl_redefinition`, and comments in `match_owned_temporary_scrutinee_0810`,
  `spec_06_pattern_matching` and `spec_10_io`, are vacuous. Remove them with
  Wave 5's stale comments.

**Document findings outside `tests/plan/`, for their owners:** the
`sprints/archive/sprint-126.md` link to the deleted DQ-2 directory (`sprint`);
[`sprints/s126-architecture-review.md`](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/sprints/s126-architecture-review.md)'s `raise.rs` path and
`operator_primitive_name` symbol (`sprint`, already queued); `src/AGENTS.md`
line 122's anchor to the renamed io-integration section (`dev`(`src/`),
already queued by `design`(int)).

### 24.9 The `fixed=` list

**30 lines, none stamped yet:** §23.7's 25, plus R-OPMAP's five in
`tests/spec_07_traits.rs`, class `spelling-keyed-decision`. Row PN-1 closed
them.

| Defect | Lines | File |
|---|---|---|
| C-REENTER (`activation-state-overwrite`) | 8 | `tests/trace_unrecorded_forms.rs` |
| T-STACK (`missing-runtime-check`) | 5 | `tests/spec_12_runtime.rs` |
| R-OPMAP (`spelling-keyed-decision`) | 5 | `tests/spec_07_traits.rs`, the five `s126_operator_global_*` subjects |
| 0977 (`cancellation-scope-escape`) | 3 | `tests/concurrency_cancellation.rs` |
| R-SUBSTR (`host-abort-in-primitive`) | 3 | `tests/substring_no_abort.rs` |
| T-POLL-REUSE (`consuming-force`) | 2 | `tests/spec_10_io.rs` |
| 1087 (`enumeration-miss`) | 2 | `tests/trace.rs` |
| 1090 (`shared-state-write-race`) | 1 | `tests/trace.rs` |
| 30a (`shared-state-write-race`) | 1 | `tests/repl_load_quiescence.rs` |

- R-OPMAP's locus token names the deleted map's function. Under the
  defect-repro notation the token stays and the prose after it names the
  ordinary value path. That is `test`'s upkeep.
- The note on T-F3's S125 stamp in §21.7 stands.

### 24.10 Handoffs

| To | Item |
|---|---|
| `sprint` | (1) Wave 4 is adequate. (2) Condition 32 for `test` before the checkpoint. (3) The PN-1 capture directory's disposition (§24.6). (4) The document findings of §24.8 that are `sprint`'s. (5) No re-review is needed |
| `test` | Condition 32 (§24.5). Delete the PN-1 capture directory under `tests/perf/`, with the attribution in the golden commit message (§24.6). The `fixed=` stamps of §24.9 at the commit. The advisories of §24.8 |
| `arch` | R13: the concurrent leg's "2 of 3" note becomes "49 of 50 under the held-stderr child, with `termination_is_claimed_once` as the deterministic detector of a missing claim" (§24.4). R13 may add condition 32 as its end-to-end cell for the backstop kind once it lands. The runtime-defect and configuration kinds have none by decision (§24.5) |

## 25. The Wave 5 close (2026-12-02)

**Verdict: Wave 5 is adequate. The full run fails 77 names, which are §24's
78 less T-1036. All 77 are traced, and none is a regression. Condition 32 is
final. Rows TM-1 and WO-1 are accepted, and T-1036 is closed. Of the three
leads, the first is a confirmed defect, R-META-SPAN. A batch run that
restores a module whose file a REPL definition turn rewrote locates its
refusal by the text from before the rewrite. It predates the wave and is
attributed to `src/`. Its reproduction is owed to `test` before the
checkpoint, and because the settling target admits no red attributed to
`src/`, its fix or carry is a scope decision. The other two leads are closed
with no defect. The document gate is in scope: the settling target requires
no maintenance red. `qa` has repaired its own 276 findings.**

Read from the uncommitted tree on `cfb2eae1` after every Wave 5 row of the
dispatch log. The binary's SHA-256 prefix is `fb2efc2a`. These were read in
source:

- `tests/concurrency_fanout_web.rs` (case B);
- `tests/spec_09_macros.rs` (the two T-1036 cells);
- the backend's `intrinsic_call` tests;
- `design/int/io-integration.md` §1.4;
- `design/int/s125-binary-clean.md` §6.3;
- `src/session_v4/lifecycle.rs::write_backing_file`;
- `src/worker/tests.rs`.

These logs were read: `dev`(intrinsics)'s `plant-red.log` and
`revert-green.log`, and `test`'s return and document routing. They are in the
session scratchpad or `/tmp` and are not retained. The probes ran in scratch
directories.

### 25.1 The run

- **8,799 run, 8,722 passed, 77 failed, 1 skipped, 288 s.** No test timed
  out, and no test binary ended on a signal. Four tests were slow, all in
  `stdlib_conformance`, `trace` or `user_samples`. The 1-minute load average
  was 0.9 at the start and 8.5 at the end.
- **Build warnings: none from a workspace crate.** The `nix v0.28.0` notice
  stands. `cargo fmt --all --check` passes across the workspace.
- **The 77 names equal `test`'s,** compared as sorted lists. Against §24's
  78, one name is cleared and none is added. The cleared name is
  `spec_09_macros::s125_1036_cached_written_location`.

### 25.2 The failing set, reconciled by name

| Group | Cells | Traces to |
|---|---|---|
| Typecheck carries | 70 | 1067 (2), 1071 (7), 1073 (2), 1074 (6), 1075 (9), 1076 (15), 1080 (4), 1082 (4), 1097 (3), 1103 (6), 1104 (3), T-0985 (6), T-NARROW (3) |
| 1018, `cranelisp-platform` (§2) | 5 | `s124_print_balance_{concat,literal}_{link,run}` and `sudoku_warm_serial_solve_retains_nothing` |
| The document gate | 1 | §25.7 |
| `public_api_relocations` | 1 | The Phase 5 checkpoint |
| **Total** | **77** | |

- **A correction to §21.2 and §24.2.** Those tables gave 1018 six cells.
  It has five, as §1.3 lists them. Their stated totals were right, but their
  group counts summed to one more than the total.
- **By binary:** `spec_07_traits` 37, `spec_08_modules` 10,
  `spec_05_definitions` 9, `spec_10_io` 7, `repl_negative` 4,
  `spec_03_types` 3, `regression` 2, `constrained_file_cluster_narrowing` 2.
  `citation_drift`, `exemplar_ownership_residue_s116` and
  `public_api_relocations` have one each.
- **Against the settling target:** no red is attributed to
  `cranelisp-primitives`, `cranelisp-intrinsics` or `src/`. Two maintenance
  reds remain: the document gate and the public-API baseline. R-META-SPAN
  will add one red attributed to `src/` when `test` commits it (§25.4).

### 25.3 Wave 5's evidence

| Evidence | Disposition | Reading |
|---|---|---|
| Condition 32, C-BACKSTOP-END | **Final** | Case B asserts status `Some(70)`, exactly one line containing `OneShot backstop exceeded`, and no `runtime defect`. Case A is unchanged and green as the control. The planted `panic!` in `OnBackstop::ExitProcess` failed the status assertion at line 463 with `unix_wait_status(6)` (SIGABRT, the FIXME 0479 shape). That is the clause's red, not a setup failure. `qa` confirmed `reactor.rs` byte-identical to `dev`'s pre-plant copy. Green in this run |
| T-1036 | **Closed** | Red at §24's run on its location clause (`refusal uses written expansion origin`), after its cache-hit precondition had passed. Green in this run, with its cold twin |
| WO-1 module rows | **Accepted on `dev`'s record and `review`'s reading** | The six `src/` rows, the types publication and decode rows, and `cache_meta_round_trips_written_origin` are green in this run. Each was red first on `dev`'s record, the round-trip under a planted `serde(skip)`. `review` (b0315d3b) found that they discriminate |
| The 19 location cells of io integration §1.4 | **Accepted** | Green in this run: `test_runner`'s three, and the `main` location cells and controls in `spec_10_io` |
| TM-1, `Trace.modules` removed | **Accepted; structural** | The field is absent, so nothing can read or write it. The trace cells are green, and the cache fixtures moved to schema 42 with WO-1 |
| Public API, types −2/+2 | **For `arch` at the checkpoint** | This rests on `arch`'s scratch listing. `qa` did not regenerate it; the baseline is regenerated at the checkpoint |
| `no_compile_declares_runtime_panic` | **Accepted** | Module evidence for §7.4's row. It asserts first that the catalog was declared, so an empty module cannot pass it vacuously. Its planted twin `_detects_a_planted_declaration_neg` declares `runtime/panic` in both modes, and the check names it. Both are green |
| `test`'s §24.8 advisories | **Done** | `platform_errors` asserts status 1; `result_lines` accepts only `ok` and `FAILED:`; the vacuous clauses and comments are gone |

- **Limit of condition 32's count clause.** It counts lines that contain the
  phrase. A report split across lines with the phrase on one of them would
  pass. The terminator's one-line write is pinned by its module cells
  (§24.4), so this costs nothing here.
- **Advisory, to `test`.** In `tests/concurrency_fanout_web.rs`, the doc
  comment for the deleted `FAULT_ROUTE` constant remains and now sits above
  `OK_ROUTE`'s comment. Remove it.

### 25.4 Lead 1: R-META-SPAN, confirmed

`design`(int) read this in source (io integration §1.4, Residual). `qa`
reproduced it with the binary.

| Probe | Located at | `(make)` or `bad` in the file |
|---|---|---|
| `m.cl` holds a macro `make` producing `bad`, which references `discover-tests`, followed by six blank lines and then `(make)`. A REPL session runs `(import [m [bad]])`, `/mod m`, `(defn extra [] 1)` and `/quit`. The rewritten `m.cl` keeps one blank line. Then `--run p.cl`, with the trace reading `cache hit (.meta valid) for m` | `m.cl:3:7`, `72..78` | `3:1`, `66..72` |
| The same file with the cache deleted (control) | `m.cl:3:1`, `66..72` | `3:1` |
| Two blank lines removed instead of six | `193..199` | `191..197` |
| A directly written `defn bad` after the blank lines | `m.cl:3:7`, `22..66` | `3:1`, `16..60` |
| 200 blank lines removed | `m.cl:6:1`, `215..259`: line 6 of a five-line, 80-byte file. Exit 1, no crash | `3:1` |

- **The mechanism is confirmed at its seam.** In every case the restored
  span equals the form's offset in the file as it was read before the
  rewrite. The shift equals the bytes the regeneration removed: 6, 2 and 6.
- **Sibling control.** T-1036 restores the same module from a cache that a
  REPL session wrote without a definition turn into `m`. It is green, and so
  is the cold leg above. The only difference between the hot cases is the
  rewrite.
- **Mechanism, as io integration §1.4 states it.** `write_backing_file`
  writes the regenerated file and records its hash for the cache. It then
  marks the module's object stale, so the `.meta` is rewritten from the live
  table. That table's spans and origins describe the text as it was read or
  entered.
- **Falsifier:** a restore from such a `.meta` that locates at the
  rewritten file's position.
- **Attribution: `src/`, entered before Wave 5.** The write path is
  unchanged by the wave, and it predates row WO-1. Before WO-1, a written
  definition restored from the cache had no origin and fell back to its
  restored declaration span, which is stale in the same way. That part is a
  reading; `qa` did not build the checkpoint binary. Row WO-1 carries the
  stale span into the origin.
- **Severity.** The result is a wrong line and column in a batch refusal, up
  to a position past the end of the file. Exit status, refusal and message
  are right. No data is lost and nothing crashes.
- **A coverage defect, and a design premise.** Every cache-restored
  location cell fills the cache from a session that does not rewrite the
  module. No cell crosses a REPL definition turn with a later batch restore.
  Io integration §1.4's "the spans stay valid because the restore matched
  the file's hash" was asserted, not measured. It fails here because the
  hash is the regenerated file's and the spans are not.
- **Authority:** [REPL §5.5](../../repl/spec/05-error-presentation.md):
  a compiler-stage error MUST carry the span of the form the user wrote.

**R-META-SPAN.** The reproduction is for `test`, as one failing cell in
`tests/spec_09_macros.rs` beside T-1036, with `// spec: repl/spec.md §5.5`.
Its `defect:` line names `locus=src/session_v4/lifecycle.rs::write_backing_file`,
`found=S126`, `owner=/dev`. `test` chooses the class from the vocabulary.

- Fixture: the first probe's `m.cl` and `p.cl`. The REPL turn is
  `(import [m [bad]])`, `/mod m`, `(defn extra [] 1)`, `/quit`.
- Preconditions, asserted:
  - `m.cl` differs from what was written, so the rewrite happened;
  - `.cranelisp-cache/m.o` exists; <!-- doc-check: literal reason="Runtime working path named on purpose" -->
  - superseded by §26.1: the batch run does not restore `m`.
- Clauses: exit 1. The reported `m.cl:L:C` and the `at A..B` start both
  equal the position of `(make)`, computed from the rewritten file's
  content rather than written into the test.
- Wrong outcomes it must reject:
  - the pre-rewrite offset, which is today's outcome;
  - a missing or `0..0` location from a fix that drops the span;
  - a cache miss that hides the defect. Under §26 a miss is the design,
    and the further run of §26.1 reaches the restore instead.
- Controls: a cold leg in the same cell, with the cache deleted, locates
  correctly and is green today. T-1036 is the no-rewrite twin.
- `--run` only. `--link` reads the same restored table, so a second mode
  would add cost and nothing more.
- The cell must be red today on the location clause, not on a
  precondition. `test` returns the red's assertion text.

**Scope.** The settling target admits no failing test attributed to `src/`.
Committing this red is therefore a scope decision for `sprint` and the user:

- fix it in Phase 5, with `design`(int) choosing between invalidating the
  module's cache entry and re-spanning the table against the regenerated
  text, then `dev`(`src/`); or
- carry it on its red with the user's approval.

`qa` recommends the fix. `src/` took the larger change this wave, and
*clean house* applies. The seam is the one row WO-1 just touched, and the
correction is local. Either way the red is committed first.

### 25.5 Lead 2: the two §6.3 pins exist under other names

S125 binary clean §6.3 names three existing-behaviour pins. Two were not
located by name. Both are in `src/worker/tests.rs` and green in this run.

| Pin as §6.3 states it | Test | What it observes |
|---|---|---|
| A compile failure restores every snapshotted slot | `ordinary_replacement_compile_failure_restores_prior_instance_and_session_state` | A real compile mutates the candidate GOT, then fails. The prior pointer and session state are restored (S122 fault injection) |
| A successful redefinition retains the displaced owner and inserts one drop-glue row per type | `prepared_publish_installs_entry_drop_glue_and_planned_retention_only` | After a publish over a prior owner, the retention pool holds exactly the unrelated entry and the displaced owner, and a `String` drop-glue row is present |

- **No evidence gap.** The first pin covers one target, not several. The
  snapshot set is built in one loop, so a second target adds nothing a
  plausible wrong build would fail differently. The second pin asserts
  that a row is present, not how many. The glue map is keyed by module and
  type, so a second row per type cannot be represented.
- `design`(int) cites the two tests by name in §6.3. That edit is
  `design`'s.

### 25.6 Lead 3: the `cargo fmt` delta is formatting-only

The question is whether the workspace `cargo fmt` changed anything in
`tests/regression.rs` or `crates/cranelisp-frontend/src/ast_builder/tests.rs`
beyond layout. `qa` checked this mechanically:

- **Both files were already rustfmt-clean at `cfb2eae1`.** Running
  `rustfmt --edition 2024` from stdin over the committed versions leaves
  them byte-identical. Both are clean now, and so is the workspace.
- So the formatting pass could change only lines that the uncommitted
  edits had already changed. rustfmt changes layout only, so every content
  change in either diff is an authored edit.
- **Frontend.** `git diff -w` shows one content change: TM-1 step 2's
  removal of `modules` and its assertion. Only the match arm's braces were
  reshaped.
- **`tests/regression.rs`.** Every content change is one of `test`'s walk
  edits, which §9, §19 and §21 accepted:
  - fixtures migrated to `Option`-returning `vec-get` and `vec-set`;
  - the output contract;
  - `.user("")` isolation;
  - pass-count assertions.
- **Disposition:** formatting-only, certified. No owner action.

### 25.7 The document gate: in scope; green at the checkpoint

**Decision: greening the gate is in this sprint's scope, and it should be
green at the Phase 5 checkpoint.** A failing cell is not kept as the
record. There are three reasons:

1. **The scope already requires it.** The approved settling target reads
   "no maintenance red".
2. **The red has been blind since S122.** A gate that is always red cannot
   show a new finding. Wave 5 added three stale live citations: §24's
   deleted directory, `sprints/archive/sprint-126.md`'s citation of a marshal test file
   that does not exist, and a section reference. They showed only as a changed count that someone had
   to read. Root `AGENTS.md` §Assurance calls a check like this "continuously
   measured" only when it can fire.
3. **The cost is small and mechanical.** 502 of the 505 findings were
   `ignored-path`. Each is a session-local log, a build-output path or a
   runtime working path, named on purpose in a retained record or in
   operating guidance. The shared contract's repair for these is one
   trailing literal annotation per line. That needs no declaration change,
   no baseline and no exception list.

Class: a **maintenance check** on the currency of the documents. Its red
blocks claims that rest on the documents' citations. It does not block
product acceptance. Phases 6a and 6b edit `user/`, `examples/` and
`repl/`. Greening the gate at the checkpoint means it flags their drift as
it happens.

**Done by `qa`.**

- 315 lines in `tests/plan/` now carry a literal annotation that gives the
  reason: a session-local log named as provenance and not retained, a build
  output path, or a runtime working path.
- §24's four mentions of the deleted capture directory are reworded.
- The checker now reports **229 findings and none in `tests/plan/`**.

**Owed, by owner:**

| Owner | Findings | Repair |
|---|---|---|
| `sprint` | 215 in `sprints/archive/` (255 lines), `sprints/METHOD.md:286`, four in ACT-1117, one in ACT-1032 (three lines) | Literal annotations on the archive and `.local` lines. ACT-1117's `fn/result.cl`, `compare/eq.cl`, `compare/ord.cl` and `text/display.cl` are short spellings of `stdlib/` files and should be spelled in full. They are not literals | <!-- doc-check: literal reason="Quotes the short spellings being repaired" -->
| `test` | 5: `tests/AGENTS.md` lines 328, 352, 353 and 668, and `tests/scripts/asan/README.md:12` | Literal annotations in its own files. These are operating paths named on purpose. No declaration change is needed |
| `spec` | 1: `repl/spec/00-cli-invocation.md:76`, `myproject/user.cl` | An illustrative path; a literal annotation | <!-- doc-check: literal reason="Quotes an illustrative path" -->
| `arch` | 2: ACT-1111's `cranelisp_collect_trace` and `cranelisp_trace_format` | Close or repoint ACT-1111 at the checkpoint, as §21.2 recorded |

The gate passes when the checker exits 0 with no baseline. `qa` re-runs it
at the checkpoint, after the `arch` item.

### 25.8 The band pass for Wave 5

`spec_coverage_reconcile.py` reports no dead citation, no missing name and
no cleared row. `spec_link_check.py` passes.

| Row | Disposition |
|---|---|
| REPL §5.5 (flagged by `arch`) | **Updated.** The cache case was "reported at `0..0`, with no cell (ACT-1036)". It now cites `s125_1036_cold_written_location` and `s125_1036_cached_written_location`: a macro-produced function restored from the cache is located at its macro call. The row stays partial for two reasons: FIXME 0915's subject face, and R-META-SPAN, whose cell is owed. The sprint tag moves to S126 |
| REPL §16.6 | **Unchanged.** It already cites `run_neg_refuses_discover_tests_reference_restored_from_cache` for the refusal. The location is §5.5's |
| Condition 32 | **No row.** It is a design guard (process lifecycle §1.1, reactor §8). No spec row states the backstop's ending |

### 25.9 Residuals and carries for the Phase 5 checkpoint

**Carries with failing tests, listed only:** the 75 defect reds of §25.2 by
their defects (typecheck 70; 1018 5). The public-API baseline, at the
checkpoint. R-META-SPAN, unless it is fixed (§25.4).

**Owed before the checkpoint:**

- R-META-SPAN's red, from `test`.
- The document gate's owner repairs (§25.7).

**Residuals for the user's approval, consolidated across waves:**

| Id | Residual | Source | Harm if wrong |
|---|---|---|---|
| P5-1 | macOS is not observed: the Mach-O loader path, the Darwin `ucontext_t` reads, C-STACK, C-ALLOC, C-PROBE, condition 25 | §14.3, §16.8 item 1 | A host fault on a shipped platform. `qa` recommends one Phase H gate run on macOS |
| P5-2 | x86-64 is unrun for C-STACK and C-PROBE | §16.8 item 5 | Probe or exhaustion behaviour differs on that architecture |
| P5-3 | A frame above the exhaustion window ends on its signal without the line | §7.5 | By design (backend §7.9) |
| P5-4 | The exit-status child ending has no end-to-end cell | §7.5 | Not the target module. No test function can produce it |
| P5-5 | `/clif` after a recompile shows the first compile | §16.8 item 2 | A misleading display. It executes nothing |
| P5-6 | The test runner's drain point has no end-to-end cell | §16.8 item 3 | A `trace` inside a test omits frames on a first launch |
| P5-7 | A macro clause is not a drain point | §16.8 item 4 | No shipped module has a `trace` form in a clause body |
| P5-8 | The load-route windows are held at module tier only | §18.4 item 6 | A restart refuses or faults too rarely for one run to show |
| P5-9 | Restart closure is statistical | §18.4 item 7; §23.4 | 0 deviations in 25,200 restarts. `qa` re-measures at any wave that touches a load route |
| P5-10 | §17.2's attribution was not observed in a failing process | §18.4 item 8 | About 1 in 42,000 loaded restarts, as a refused turn |
| P5-11 | The scheduler-lock gap | §23.5 | A hang instead of a named red. A green run still excludes the fault |
| P5-12 | Float division by zero has no end-to-end cell | §21.6 | A non-IEEE result in one mode |
| P5-13 | `(/ 7 2)` is refused under the reference library | §21.6 | A non-normative illustration misleads |
| P5-14 | `Pair` has no dedicated cell | §21.6 | A seeded `Pair` that does not construct |
| P5-15 | Drain on normal completion (§10.12.7 item 6, §10.12.10) | §21.6 | A program ends before its detached strands |
| P5-16 | `(split "" sep)` with a non-empty separator is not asserted | §7.5 | A.3's keep-every-piece rule now gives `[""]`. No cell reads it |

- **Closed since they were listed:**
  - §18.4's items 9 and 10 (trait-home readiness; unbounded rows 5 and 6),
    closed by `dev`(`src/`) in Wave 2 as the dispatch log records. The rows
    are green in this run, and `qa` did not re-read their plants.
  - §21.6's "REPL turn while workers compile children", closed at §23.3.
- **Optional, for `arch`:** the per-`Some` allocation note of §19.7.

### 25.10 The `fixed=` list

**31 lines, none stamped yet:** §24.9's 30, plus T-1036's in
`tests/spec_09_macros.rs::s125_1036_cached_written_location`, class
`error-swallow`. Rows TM-1 and WO-1 closed it.

- T-1036's locus token names `crates/cranelisp-backend/src/cache/serialize.rs`.
  The fix lives in the types table and `src/`. Under the defect-repro
  notation the token stays, and the prose after it names today's seam,
  `SymbolTable::written_origin`. That is `test`'s upkeep.
- Condition 32 adds no line. It strengthens a fence; it does not reproduce
  a defect.

### 25.11 Handoffs

| To | Item |
|---|---|
| `sprint` | (1) Wave 5 is adequate. (2) R-META-SPAN's scope decision, with `qa`'s recommendation to fix it in Phase 5 (§25.4). (3) The document gate is in scope; route the owner repairs of §25.7, including the archives. (4) The consolidated residuals of §25.9 go to the user at the checkpoint. (5) No re-review is needed: the wave's test-side changes are read here, and `review` (b0315d3b) covered TM-1 and WO-1 |
| `test` | R-META-SPAN's red (§25.4). The five literal annotations of §25.7. The `FAULT_ROUTE` comment (§25.3). The 31 `fixed=` stamps at the commit, with T-1036's locus prose (§25.10) |
| `design`(int) | Name the two §6.3 pins (§25.5). Io integration §1.4: the restore's "spans stay valid" premise is refuted by R-META-SPAN, and the residual is now a confirmed defect. If R-META-SPAN is fixed, the design chooses the correction |
| `arch` | ACT-1111's two citations at the checkpoint (§25.7). The types −2/+2 listing against the regenerated baseline |
| `spec` | One literal annotation, `repl/spec/00-cli-invocation.md:76` (§25.7) |

### 25.12 Addendum: the band pass for the operator rulings (2026-12-02)

The user's two rulings of 2026-12-02, "Operator traits in the spec" and
"Operators are nothing special", make operator symbols ordinary symbols
whose use is a library or developer choice. `spec` rewrote the prose and
left the annotations. Each row below was read against its current text and
its cited cells, in source. No cell was run: every cited cell is outside
§25.2's failing set, and no source has changed since that run.

| Row | Disposition |
|---|---|
| §1.4.2 | **`[Tested]` → `[Tested+Neg]`.** It adds the reader's digit refusal and its signed-number control. The note's clause "spelling does not select a resolution or dispatch mechanism" now cites two R-OPMAP cells. The malformed second `Tested` is removed |
| §4.6.3 | **Restored with current names.** Nine of the thirteen names in the S124 "stale names" row no longer exist. The row now cites thirteen live cells. The trait-method cells use the suite's test prelude, which defines `+` and `=` as trait methods, so they meet the now-conditional example. The row stays partial: the `(- 5)` example and multi-signature arity selection have no cell |
| §5.3.3 | **`[Tested]` → `[Tested+Neg]`.** The operator bullet is gone, and no cited cell traced to it. The two binder-refusal cells now cover the surviving binder bullet |
| §7.5 | **Partial → `[Tested+Neg]`.** The only gap was the inline-instruction SHOULD, which is now removed. The cells now evidence the surviving rule: an operator-spelled global resolves like any global in call and value position, and an operator-spelled trait method dispatches as any method does. The `Num` table is non-normative and is not graded |
| §7.6 | **Unchanged.** Its cells still discriminate "follow the rules of the binding named" for both binding kinds |
| §7.7 | **Narrowed.** The retired `(/ 7 2)` gap is replaced by `(* 3.0 4.0)`, which has no cell |
| §7.7.1 | **Narrowed.** `/`, `num.int/quot` and `num.int/rem` are no longer claimed by the text and leave the row. The self-tests evidence `-` and `*` on `Int` only. `-` and `*` on `Float` have no cell |
| REPL §4.1.8 | **`[Tested]` → partial.** The three cited cells read only a function type and the absence of an error. Nothing reads the `Trait.method` name or the `deftrait` classification. The new sentence about operator-spelled bindings that are not trait methods has no cell either. This is a spelling-keyed risk of R-OPMAP's class, at the display seam. `test` may add a cell when it is scheduled. It is not owed this wave |
| §11.4a.2, appendix D N6 | **No annotation.** Both are non-normative, and no cell traces to them |

**Retired cells.** No cell traces only to removed text. Two comments are
stale: `spec_07_traits::operator_plus_int`'s `// spec:` line calls `+` "a
Num method", which is now a test-prelude choice; and
`stdlib_trait_impls`'s `FIXME(/dev FIXME 0150 …)` lines cite a closed FIXME.
Both are `test`'s upkeep.

**Gates.** `spec_coverage_reconcile.py` reports no dead citation, no
missing name and no cleared row. `spec_link_check.py` passes. The document
checker reports no finding in `spec/` or `repl/spec/`. Its two remaining
findings are ACT-1111's, for `arch` (§25.7).

**For `spec`.** §4.6.3's first example block still shows `(+ 1)` at
`(fn [Int] Int)` with no condition. Unlike the rewritten paragraph below
it, it does not say that this assumes a library binding.

## 26. R-META-SPAN under the regeneration key (2026-12-02)

**Verdict: `design`'s revision of the R-META-SPAN cell is right, with two
additions. The location clause still discriminates the defect. The
no-restore clause and the later-hit clause discriminate the fix, provided
the later run comes before the cold leg deletes the cache. Two existing
cells flip and one changes what it reaches without flipping. `dev`'s module
tests need one further leg: an importer recorded after the rewrite must not
be restored. The extra cold compile needs no cost measurement.**

Authority: [int §7.6.5](../../design/int/int.md#765-a-regenerated-modules-key-r-meta-span),
which is designed and not in source, and
[REPL §5.5](../../repl/spec/05-error-presentation.md). Read in source:

- `tests/spec_09_macros.rs::s126_meta_span_after_repl_backing_file_rewrite`;
- `tests/cache.rs`;
- every test file that reads `CRANELISP_MODULE_TRACE`, a cache hit, a cache
  object's modification time or a cache snapshot;
- `src/main.rs` and `src/agent/pull.rs`, the regeneration call sites;
- `src/session_v4/lifecycle.rs`: `write_backing_file` and
  `preload_entry_slot_assignments`.

Probes ran with the debug binary from the working tree, which does not yet
contain the fix, in session scratch directories that are not retained.

### 26.1 R-META-SPAN: the revised cell

`test` revises `s126_meta_span_after_repl_backing_file_rewrite` in place.
Its run order becomes REPL session, hot, warm, then cold:

| Run | Clauses, in order |
|---|---|
| REPL session | Unchanged. `m.cl` differs from the original, and `.cranelisp-cache/m.o` exists | <!-- doc-check: literal reason="Runtime working path named on purpose" -->
| Hot `--run p.cl` | Exit 1, and the refusal names `discover-tests`. **Then the location clause:** `m.cl:L:C` and `at A..B` equal the position of `(make)` computed from the rewritten file. **Then the no-restore clause:** the trace has no `cache hit (.meta valid) for m` line |
| Warm `--run p.cl`, unchanged, before any cache deletion | `m.cl` is byte-identical to the rewritten text. The trace has `cache hit (.meta valid) for m`. Exit 1, and the same location and span as the hot run |
| Cold `--run p.cl`, cache deleted | Unchanged: no hit for `m`, and the same location and span |

- **The location clause still discriminates the defect.** Before the fix,
  the hot run restores `m` and locates at the pre-rewrite offset, which
  §25.4 measured. Because the location clause comes before the no-restore
  clause, the red stays on location. After the fix, the hot run compiles
  `m` from the rewritten file, so the location clause is the cold control's
  observation in a different run. That is expected: the defect is that a
  restore located wrongly, and under the fix it does not restore.
- **The no-restore clause is a design guard.** REPL §5.5 requires only the
  location. The miss is int §7.6.5's rule ("a wholesale restore refuses
  it"). It rejects a fix that restores and re-spans, the alternative §7.6.5
  rejects. The cell's `// spec:` line adds `design/int/int.md §7.6.5`.
- **The no-restore clause is an absence, armed by the warm run.** The module
  trace prints hits and nothing for a miss. The warm run's hit line, in the
  same cell, proves that the trace fires for `m`, so the hot run's missing
  line is meaningful. No further observable is needed.
- **The warm run is where the restore is exercised.** It rejects:
  - a fix after which `m` misses on every run, for example one that keeps
    the regeneration key when the batch compile records `m`, or one that
    stops writing the entry;
  - an entry written by the batch miss that still holds a pre-rewrite span.
    The warm run restores the batch-written entry and must locate exactly.
- **The warm run must precede the cold leg.** After the cold leg, the
  entry comes from a compile with no REPL history, which T-1036 already
  covers. Only a warm run directly after the hot miss observes the entry
  that the miss wrote.
- **The `m.o` precondition stays.** Under §7.6.5, faithful writes continue,
  so the REPL session still writes `m`'s pair. The precondition now also
  rejects the other alternative §7.6.5 names: retiring the module's files
  at the write.
- **Red first.** The existing red, on the location clause, carries over.
  `test` reruns the revised cell before `dev`'s change and returns the
  assertion text. It must fail on location, not on the `m.o` precondition.
- Class: acceptance evidence for REPL §5.5's cache case and for int §7.6.5.
  `--run` only, as §25.4 states.

### 26.2 Cells the rule changes

int §7.6.5 keys a module when a regeneration write succeeds. In the REPL that
happens after a defining eval turn or an eval turn that returns nothing, such
as `import`, `mod` or `platform` (`src/main.rs`). Agent pulls also write
(`src/agent/pull.rs`). Writes go to the current module, which is `user`
unless the session ran `/mod M`. A cell is affected if, after such a write
to a module, it expects a later process to restore that module, or to
restore an importer recorded after the write. `qa` searched every file that
observes the cache:

| Cell | Under the rule | Revision |
|---|---|---|
| `spec_09_macros::s126_meta_span_after_repl_backing_file_rewrite` | **Flips.** Its hit precondition can never pass | §26.1 |
| `cache::cache_repl_rewrite_of_restored_module_then_lookup_change_matches_uncached_run`, edge-supplied leg (`hit_after_rewrite`) | **Flips.** The unchanged run after `DEFINE_H` misses `a` | See below |
| The same cell, qualified-only leg | Green. The cached run after editing `r` misses `a` because of the key, not because of lookup dependencies | None. See below |
| `cache::cache_restored_text_after_abi_change_preserves_importer_calls_across_modes` (K-6) and its ABI-preserving sibling | Green. The REPL rewrites `user.cl` byte-identically, so leg 4 now misses `user` instead of restoring it | Comment only |
| `cache::cache_repl_expression_turn_in_restored_module_keeps_warm_hit_and_matches_uncached_run` | Green. An expression turn does not write | None |
| `test_runner::run_neg_refuses_discover_tests_reference_restored_from_cache`, `spec_09_macros::s125_1036_cached_written_location`, `cache::cache_restored_parent_enrols_private_test_child` | Green. The REPL's `import` turn writes `user.cl`, and the restored module is not `user` | None |
| `generated_definition_persistence::s125_ps3_inline_module_no_ghost_restore` | Green. The inline-module guard refuses the write, so no key is recorded | None. This is the nearest control that only a successful write keys |
| REPL restart cells (`repl_persist`, `repl_persist_redefine`) | Green. They observe values, not hits, and the entry slot preload accepts the key | None |

- **The edge-supplied leg's revision.** The REPL session clause is
  unchanged. Replace the first unchanged run's hit with three clauses:
  - it exits 11;
  - it does not hit `a`;
  - a second unchanged run exits 11 and hits `a`.

  The edit of `r`, the uncached oracle and the final hit then run as they
  do now. The second run arms the first run's absence, as in §26.1. This
  leg is red before the fix, on the no-hit clause, which is the rule's
  second end-to-end witness. Its fixture is a callee-edged dependency, not
  a macro module. Rename `hit_after_rewrite` to say that the leg settles
  the cache after the rewrite. Add `design/int/int.md §7.6.5` to the
  `// spec:` line.
- **The qualified-only leg loses its REPL-specific discrimination, and that
  is accepted.** S122's defect (56e4d2e1) was a REPL-written record that
  dropped lookup dependencies and was then restored. Under the rule, a
  REPL-written record is never restored wholesale, so that harm has no
  route. The leg stays as a composed outcome check: the cached run equals
  the uncached oracle. The batch QR-1 cells still discriminate the record's
  lookup edges.
- **K-6's comment.** Its comments describe leg 4 as restoring a reverted
  dependency. Under the rule, `user` is recompiled, so the comment should
  say so. Probed: after the REPL edit and revert, the REPL-written
  `user.meta.json` gives `f` slot 2, while a fresh compile gives slot 0.
  The leg's value assertions still discriminate an importer call bound to
  the wrong layout.
- **The census is a reading, not a run.** `dev`'s full run after the fix
  confirms it. `qa` attributes a new red to the rule only if the cell
  crosses a successful regeneration write and then expects a restore of
  that module or of an importer recorded after the write. Every other new
  red is a regression.

### 26.3 Module evidence for `dev`(`src/`)

`design`'s three tests stand, renumbered here as items 1, 3 and 4. Item 2
is added, and item 3 is sharpened:

1. **`a_regenerated_dependency_is_compiled_from_its_rewritten_file`.** As
   designed. It is red before the change, on the "not a cached module"
   assertion or on the span.
2. **Add an importer leg, red before the change.** Session 1 rewrites `m`
   through a definition turn. Then, after the turn, it imports a module `q`
   that imports `m` and was not loaded before, so `q`'s record is written
   against `m`'s regeneration key. Session 2 registers an entry that
   imports `q`. Assert that neither `m` nor `q` is a cached module.
   - *Wrong implementation it rejects:* `record_loaded_module` returns the
     key, but `build_dependency_record` reads a plain hash from another
     source. The importer is then restored over a freshly compiled `m`,
     which is the slot-layout hazard of §7.6.3 rule 2.
   - *Why the designed tests miss it:* test 2's third bullet checks only
     the matching function. Test 1's entry is never cached.
   - *Why not end-to-end:* the harm is a call through the wrong slot, which
     a value need not show. The discriminating observation is whether `q`
     is restored, and that is a module-tier fact. It may extend test 1 or
     stand beside it.
3. **`src/cache.rs` unit tests.** As designed. The first bullet also
   asserts that the key's string form differs from a derivation key built
   from the same plain hash, because §7.6.5 states that inequality as well.
4. **`a_regenerated_entry_preloads_its_slots_and_relocates_from_its_file`.**
   As designed. It is green before the change, so its detection comes from
   the change's own sequence. `dev` records it red with the key introduced
   and `preload_entry_slot_assignments` not yet accepting it, then green.
   No planted fault is needed. It is the only guard for the REPL's slot
   stability after a definition turn. Probed today, a REPL restart after
   definition turns prints `entry metadata preloaded for user`. No
   end-to-end cell is allocated: if the preload regressed, the entry would
   still be recompiled from source, so the visible harm is renumbering,
   not a wrong value.

Completion for `dev`: tests 1, 2 and 3 red before the change, on their
clauses, and green after it. Test 4 red at the intermediate step and green
at the end. The revised cells of §26.1 and §26.2 green. A full run whose new
reds and newly green cells are reconciled by name against §26.2.

### 26.4 Completion for `test`

- §26.1's revision, and the R-META-SPAN cell red before `dev`'s change on
  its location clause, with the assertion text returned.
- §26.2's edge-supplied leg, red before the change on its no-hit clause,
  with the text returned.
- K-6's comment.
- The `// spec:` additions of §26.1 and §26.2.

### 26.5 The extra cold compile: no cost observation

After a regeneration write, the next process compiles the written module
and its importers from their files once, and hits afterwards. `qa`
allocates no measurement, for these reasons:

- **The cost has a bound.** It is one cold compile of the module and its
  importer closure, and it happens once per REPL session that wrote the
  module, not once per turn. It is the same work the cache already does
  when the user saves that file from an editor, which REPL §14.7 describes.
- **The common case costs nothing.** Definitions in `user`, the REPL's own
  module, reach the entry path. An entry is always compiled from source,
  and the preload accepts the key. The miss applies only to a module
  written through `/mod M` that a later entry imports.
- **A wrong cost is caught by evidence that already exists.** If a module
  missed on every run or recompiled more than its importer closure, that
  would show as a failed warm-run hit clause (§26.1 and §26.2). The suite
  is small-fixture, and every wave close records its duration (288 s at
  §25.1). A material change there is intake.
- **Falsifier:** a run after a `/mod M` definition session that recompiles
  a module outside `M`'s importer closure, or one that recompiles `M` on
  the run after that.

### 26.6 Handoffs

| To | Item |
|---|---|
| `test` | §26.4 |
| `dev`(`src/`) | §26.3, after `test`'s reds are returned. The full-run reconciliation against §26.2 |
| `design`(int) | Optional. §7.6.5's test list can take the importer leg (§26.3 item 2) and the derivation-key inequality (item 3) |
| `sprint` | Sequence: `test` (§26.4), then `qa` accepts the reds, then `dev`. Then `qa` reads the full run, and `review` inspects the `src/` change |

### 26.7 Addendum: the warm-hit clause, the importer evidence and `review`'s finding (2026-12-02)

**Verdict: the change is not yet adequate. `review`'s finding is confirmed by
measurement: an importer recorded before a byte-identical regeneration is
restored over a freshly numbered dependency, and the run ends on SIGSEGV. It
is condition 33, attributed to the §7.6.5 rule and realised in `src/`; it
needs `design`(int) before `dev`. The warm-hit clause is an evidence fault,
not a product fault: `test` revises the cell. The importer leg is adequate
module evidence for what it covers. Apart from condition 33, `dev`'s full run
reconciles.**

Read in source: `src/main.rs` (`Action::Run`),
`src/session_v4/lifecycle.rs` (`trampoline`, `wait_object_complete`,
`write_backing_file`, `preload_entry_slot_assignments`), `src/scheduler.rs`
(`wait_object_complete`), `src/cache.rs` (`regeneration_key`,
`record_regenerated_source`), `src/cache/dependency_record.rs`
(`ModuleSources::current_key`), `src/exe.rs` (`refuse_dev_session_externs`),
`src/session_v4/persistence_tests.rs` (the three §7.6.5 tests) and
`tests/cache.rs` (K-6 and the edge-supplied leg). Read: `dev`'s full-run log
and failure list, and `review`'s finding as relayed by `sprint`. Probes used
the working-tree debug binary in session scratch directories, which are not
retained.

#### The warm-hit clause: `test` revises the cell

- **Existing behaviour settles it; no requirement opposes it.** A `--run`
  refused at the batch gates in `trampoline` returns before
  `wait_object_complete`, which is where the manifest is flushed
  ([int §7.7, *Who writes*](../../design/int/int.md#77-one-generation-beside-an-entry-act-1083);
  [REPL lifecycle §4.1](../../design/int/repl-lifecycle.md#41-cache-write-after-module-compilation)).
  `--link` waits for objects before its refusal, and a run whose `main`
  returns a nonzero code also writes; that is why the edge-supplied leg,
  which exits 11, is green. No specification row requires any run to write
  the cache. A refused run writing nothing is therefore not a product
  question, and this sprint does not raise it.
- **§7.6.5 overstates.** "That compile writes a read-built entry, and the
  next run hits" holds for a session that drains its object work: a run
  that completes, a `--link`, a REPL at exit. It does not hold for a `--run`
  refused before execution. `design`(int) corrects the sentence; the
  correction is wording and does not block.
- **The revision.** Between the hot and warm runs, `test` inserts a settling
  REPL session, the T-1036 writer: stdin `(import [m [bad]])` then `/quit`,
  with no definition turn in `m`. It must exit 0. The cell asserts nothing
  about whether that session hits `m`. Under the current product it misses
  and writes the read-built entry; if a refused run ever writes, it hits
  that entry instead. Either way the warm run restores an entry built by
  reading the rewritten file, so the cell stays neutral on a question no
  requirement decides. The hot run's clauses are unchanged.
- **What it still rejects.** A fix that misses `m` on every run fails the
  warm hit. An entry written after the miss that carries pre-rewrite spans
  fails the warm location. These are §26.1's two purposes. §26.1's "directly
  after the hot miss" becomes "after the first compile of `m` from the
  rewritten file and before the cold leg".
- **Probed.** REPL rewrite, then hot `--run` (no hit, `m.cl:3:1` at
  `66..72`), then the settling session (no hit for `m`), then warm `--run`
  (hit for `m`, `m.cl:3:1` at `66..72`) and a second warm run (the same).
- **§26.5's bound.** After a regeneration, the written module and its
  importers are compiled once per session that drains its object work, not
  once per process. A program refused at the batch gates recompiles them on
  every refused run. Every cold module behaves the same way under a refused
  run today, so no measurement is allocated.

#### The importer leg: adequate module evidence for importers recorded after the write

- `an_importer_of_a_regenerated_module_is_not_restored` asserts that `q`
  is not cached and has a written `.meta` as its precondition. It was red
  first on `dev`'s record. It rejects §26.3's named wrong implementation.
- The key lives in one carrier, the module's recorded loaded source, which
  both the module's entry and every importer's member key read. That is
  structural, so no second reader can drift from the first.
- No end-to-end cell is owed for this leg. The hot run's no-restore clause
  already covers the real REPL write path for the module.
- **Its limit is condition 33.** The leg records `q` after the write.
  Nothing in §26.3 covers an importer recorded before it.

#### Condition 33: C-IMPORTER-BEFORE-REGEN (confirmed; blocking)

**Observed.** The fixture has four files. `m.cl` holds `(defn a [] 10)` and
`(defn f [] 20)`. `w.cl` is empty. `q.cl` imports `m`'s `f` and defines
`(defn qf [] (f))`. `p.cl` imports `q`'s `qf` and its `main` returns
`(primitives/pure (qf))`.

| Step | Subject | Control |
|---|---|---|
| A: REPL on `m.cl` | `(defn f [] "s")`, `(defn f [] 20)`, `/quit`. The persisted slot of `f` is 3 | Same |
| B: REPL on `m.cl` | Prints `entry metadata preloaded for m`. `/mod w`, `(import [q [qf]])`, `(qf)` shows `:primitives/Int 20`. Then `/mod m`, `(defn f [] 20)`, `/quit`. `m.cl` is byte-identical to the control's | `/mod w`, `(import [q [qf]])`, `(qf)`, `/quit` |
| `--run p.cl` | **SIGSEGV (139).** Hit for `q`, no hit for `m` | Exit 20. Hits for `q` and `m` |
| `--run --no-cache p.cl` | 20 | 20 |

- **Mechanism.** `q`'s record keys `m` by its plain hash and `m`'s preloaded
  layout. The byte-identical regeneration records the regeneration key for
  `m` and rewrites `m`'s `.meta` with the same layout. In the batch run,
  `ModuleSources::current_key` derives `m`'s current key from the file's
  plain hash and the stored layout, so `q` validates and restores. `m`
  misses on its own key and compiles with fresh numbering. `q`'s object then
  calls a slot that fresh `m` never filled. The control differs only in the
  regeneration, and there everything restores consistently.
- **Preconditions of the harm.** The regeneration must render the file
  byte-identically; otherwise the plain hash changes and `q` misses. The
  persisted layout must also differ from fresh numbering; otherwise a stale
  restore calls the right slots.
- **Introduced by the change.** Before it, the regeneration recorded the plain
  hash, so `m` restored beside `q`, as in the control. This is inferred and
  was not run against `cfb2eae1`.
- **Attribution.** The rule of
  [int §7.6.5](../../design/int/int.md#765-a-regenerated-modules-key-r-meta-span),
  *Importers miss*, covers only importers recorded after the write. An
  importer recorded before it is validated against the member's file and
  stored layout, whether or not that member will restore. This is the §7.6.3
  rule 2 hazard that §7.6.5 names. The design gap belongs to `design`(int).
  The realisation is `src/`, at `ModuleSources::current_key` and the write
  in `write_backing_file`. Class `artifact-underkey`: the importer is
  validated under a key that omits whether the stored layout is the one the
  run will link. Its face is a call through an unfilled slot.
- **Rank.** It ranks above R-META-SPAN: a process dies where the uncached run
  prints the right value.

**Evidence allocated.**

1. **`test`: one end-to-end cell, now, red on the current tree.** It goes in
   `tests/cache.rs` and reproduces the subject and control above.
   - *Subject clauses:* `--run p.cl` exits 20, and the `--no-cache` oracle
     exits 20.
   - *Preconditions:* session B prints the preload line and
     `:primitives/Int 20`; `m.cl` is byte-identical before and after
     session B's definition; `q`'s `.meta` exists after session B.
   - *Control clauses:* exit 20 with hits for both `q` and `m`. The control
     arms the restore path.
   - *What it does not assert:* whether `q` hits under the fix. That is
     `design`'s choice of rule, and the required observable is the value.
   - `// spec: design/int/int.md §7.6.5; §7.6.3` and
     `// defect: class=artifact-underkey locus=src/cache/dependency_record.rs::ModuleSources::current_key found=S126 owner=/dev`.
   - Return the red's text. It is expected to be the signal status against
     exit 20.
   - Class: safety fence for §7.6.3 rule 2, and acceptance evidence for the
     revised §7.6.5 once `design` states it.
2. **`dev`(`src/`): one module test, after `design`.** It is the session-tier
   twin: an importer recorded before a byte-identical regeneration whose
   persisted layout differs from fresh numbering. It asserts the outcome
   `design`'s rule fixes, such as `q` not cached, or `q` and `m` both
   cached. Its control is the same sequence without the regeneration, in
   which both are cached. Build it red first.
3. **Measurement inside the design window.** Whatever rule `design` chooses
   is run against this fixture and the subject of §26.1 before it binds.

#### `dev`'s full run, read by name against §26.2

- **8,806 run, 8,728 passed, 78 failed, 1 skipped, 293 s.** No timeout, no
  signal, and no workspace build warning.
- **The failures by binary equal §25.2's, plus one in `spec_09_macros`:**
  - `spec_07_traits` 37, `spec_08_modules` 10, `spec_05_definitions` 9,
    `spec_10_io` 7, `repl_negative` 4, `spec_03_types` 3, `regression` 2,
    `constrained_file_cluster_narrowing` 2;
  - `citation_drift`, `exemplar_ownership_residue_s116` and
    `public_api_relocations` have one each;
  - every name belongs to a carry group of §25.2.
  - *Limit:* this compares counts by binary and name families, not a stored
    sorted list.
- **The one new red** is `s126_meta_span_after_repl_backing_file_rewrite`
  at its warm-hit clause (`tests/spec_09_macros.rs`, "unchanged warm run must
  restore m"). It crosses a successful regeneration write and expects a
  later restore. The rule did not cause it: the cell's expectation of where
  the read-built entry comes from is wrong, and the revision above repairs
  it. It is not a regression.
- **Each §26.2 cell has its predicted outcome.** The edge-supplied leg, K-6
  and its sibling, the expression-turn cell, the three restored-module cells
  and the PS-3 controls all pass.
- **No cell flipped green.** No green flip was predicted.
- **Module evidence.** The three `src/cache.rs` tests and the three
  persistence tests pass. All were red first on `dev`'s record; the preload
  test was red at the intermediate step. `test`'s two reds were on their
  intended clauses (location `3:7` at `72..78`; a hit where none is
  allowed), per the dispatch log. These are accepted.

#### Handoffs

| To | Item |
|---|---|
| `design`(int) | Condition 33: extend §7.6.5 to importers recorded before a regeneration, measured against this fixture. Correct the read-built-entry sentence for refused runs |
| `test` | The settling session in `s126_meta_span_after_repl_backing_file_rewrite`. Condition 33's cell and control, red now, with the text returned |
| `dev`(`src/`) | After `design`, condition 33's module test red first, then the fix. A full run reconciled against §26.2 and this addendum |
| `qa` | Accept condition 33's red, then read the next full run. `review` re-inspects the revised `src/` change |

### 26.8 Addendum: the restore verdict, read in one full run (2026-12-02)

**Verdict: the R-META-SPAN fix, with condition 33's rule, is adequate.
Condition 33 is final, and the module evidence is accepted. The four new
reds are changed by design, not regressions: each removes a dependency's
object, and a member whose object is missing no longer restores, so its
importer misses. `test` revises the four cells. The two races they guarded
keep their regression protection at the module tier. The S124 cells become
the end-to-end witness of the missing-object face. The 1090 subject reaches
its mixed restore by another route. One planted fault is owed by `dev`,
because the S124 scheduler rows become the only guard of their face.**

Read: `dev`'s full-run log and failure list; `tests/cache.rs`
(`s124_restored_parent_child`, condition 33's cell); `tests/trace.rs`
(`s124_mixed_restore_trace`); `src/process_form/cache_restore.rs`
(`try_cache_hit_load`); the S124 fix `a205a29f`; the scheduler and worker
module rows named below; [int §7.6.5](../../design/int/int.md#765-a-regenerated-modules-key-r-meta-span),
*A member that will not restore*; and int §6.11, *A restored parent*.
Probes used the working-tree debug binary, which carries the change, in
session scratch directories that are not retained.

#### The run

- **8,814 run, 8,733 passed, 81 failed, 1 skipped, 286 s.** No timeout, no
  signal, and no workspace build warning; the `nix v0.28.0` notice stands.
- **77 of the 81 equal §25.2's 77,** compared as sorted name lists. The
  other four are the cells below. No name is cleared.
- **Green, as predicted:** condition 33's cell; the R-META-SPAN cell
  with its settling session; the edge-supplied leg; the six restore-verdict
  rows; and the persistence tests 1, 2, 4 and 5. Each of the `src/` rows
  failed first on `dev`'s record.

#### The four reds: changed by design

| Cell | Failing clause | What the rule does |
|---|---|---|
| `cache::s124_restored_parent_child_object_removed_{run,link,repl}` | `parent_hit == !remove_metadata` (line 3698): `P` does not hit | `P`'s record names its declared child `P.c`. With `P/c.o` removed, `P.c`'s verdict is *does not restore*, so `P` has no current key for it and misses. Both are compiled, and the result is 7 |
| `trace::s124_1090_mixed_restore_subject` | "launch 1 must restore m" (line 1709) | `m`'s record names `p`. With `p.o` removed and no live table for `p` when `m` is checked, `m` misses. The score is 51 |

- **§26.2's census test does not cover them.** It applied to cells that
  cross a regeneration write. Condition 33's rule reaches further: a
  member's `.meta` with a missing object, a `.meta` without an entry, or a
  stale entry now fails its importer whether or not a REPL wrote it. The
  rule names the missing-object face (int §7.6.5, *The general gap*), and
  `restore_verdict::a_member_whose_object_is_missing_fails_its_importer`
  pins it. Its evidence list did not foresee these cells.
- **Searched further.** Only these two fixtures remove a dependency's
  object (`tests/cache.rs:3669`, `tests/trace.rs:1703`).
  `repl_lifecycle_matrix::missing_object_file_with_intact_meta_session_starts_and_recompiles`
  removes the entry's own object, so it has no importer, and it is green.
  Every cell that corrupts or truncates a `.meta` is green.
- **Controls.**
  - *S124:* the `both_files_removed_control` legs are green with `P`
    missing, as before. Probed: object-only removal gives no hit for `P`
    and exit 7.
  - *1090:* a sibling that differs only in `app.cl` importing `p` was
    probed. `p` then holds a live table before the turn loads `m`, so rule 1
    keys `p` by that table. `m` hits, `p` does not, and the score is 51, in
    5 of 5 launches with the six bulk modules and 3 of 3 without them. The
    original fixture gives no hit for `m` in 3 of 3. The claimed cause
    alone, that `m`'s member neither restores nor is live, flips the
    restore.
  - *Refuter:* a fixture red on a value or score clause, or an `m` that
    misses with `p` live.

#### The S124 restored-parent completion

int §6.11 names two faces of the race:

- **Face 1** is a child that misses while the parent's key matches. Its
  listed causes, an absent `.o` and a refused sidecar, are now inside the
  verdict, so the parent misses with the child. The remaining routes are
  §7.6.5's named residual: the trait-home preparation, the platform
  re-resolution, and a source edit between the two queries. Rule 1 does not
  reopen it: a declared child that imports `super` cannot hold a live table
  before its parent is checked. `qa` found no deterministic end-to-end
  route.
- **Face 2** is the interval inside one restore before a child that hits
  is enrolled. It is unchanged, and every warm restore of a parent with
  declared children reaches it.

**Disposition.**

- The three object-removed cells no longer guard the race. They stay as the
  only end-to-end witness of condition 33's missing-object face: three
  modes, and a declared child rather than an import. `test` replaces the
  clause with `!parent_hit` in both legs. The value clauses are unchanged.
  - The `// defect:` lines stay as the corpus record.
  - The prose under them says that a missing child object now makes the
    parent miss, and names the module rows below as the race's guard.
  - The control legs remain; they cover rule 3, a child with no `.meta`.
- The race's regression protection is the module rows of int §6.11:
  - in `src/scheduler/tests.rs`:
    `restored_parent_whose_child_misses_completes_only_after_the_child`,
    `restored_parent_whose_children_hit_is_terminal_only_after_the_walk`,
    `a_failed_missed_child_refuses_the_restored_parent` and
    `restored_parent_object_loaded_while_waiting_completes_in_memory_with_the_parent`;
  - in `src/session_v4/index_worker.rs`: the two burn-down rows.

  All pass in this run. They assert the pre-fix wrong state directly: the
  parent is terminal, and in-memory completion is reached, before the child
  completes.
- **Owed, `dev`(`src/`).** No red of these rows is on record, and they are
  now face 1's only guard. Plant the pre-`a205a29f` behaviour once:
  register a restored parent with declared children as terminal at
  registration. Observe `restored_parent_whose_child_misses_completes_only_after_the_child`
  fail on its "not terminal" clause, then revert. One module run; no other
  row needs a plant.

#### 1090: the mixed restore

- **The race's discriminating evidence was already module-tier.** §16.4
  closed 1090 on `src/worker/tests.rs::covered_set_at_planning::a_member_publishing_after_the_table_copy_is_a_gap`
  and its control, with `dev`'s red-before rows and planted faults. Both pass
  in this run. The end-to-end subject was corroboration only, as
  [binary design §6.1](../../design/int/s125-binary-clean.md#61-read-publication-before-the-tables-1090)
  states.
- **`test` revises the subject** to the route probed above:
  - `app.cl` also imports `p`, and `p.o` is still removed before each
    launch;
  - each launch hits `m`, does not hit `p`, and scores 51;
  - the launches drop from 30 to 10, the control's count. The 30 were
    sized for a 2-in-30 race rate, and this route does not reach the race;
  - the comment says the mixed state is reached through rule 1 and that the
    worker pair guards the race.
- **Limit.** On the revised route, `p` has published before the turn plans
  its trace form. The cell corroborates the mixed-restore state and its
  recorded frames, not the publication window.
- **For `design`(int).** Can rule 1 key a member whose table exists but has
  not published? If it can, both windows have a live end-to-end route. The
  module rows guard both in either case, so the question does not block.

#### Condition 33 and the module evidence

- **Condition 33, C-IMPORTER-BEFORE-REGEN, is final.**
  - *Clauses:* the cell asserts the §26.7 clauses: the preload line, the
    byte-identical file, `q`'s `.meta`, the control's two hits, the
    `--no-cache` oracle at 20, and the subject at 20. It asserts nothing
    about `q`'s hit, as allocated.
  - *Detection:* its red against the pre-fix tree is `test`'s report as
    relayed. `qa` observed 139 on the identical fixture with the pre-fix
    binary (§26.7). `qa` has not seen `test`'s returned text.
  - *Class:* safety fence for §7.6.3 rule 2, and acceptance evidence for
    §7.6.5's revised rule.
- **Module evidence accepted.** Tests 5 and 6 of int §7.6.5 failed first on
  `dev`'s record and pass here. Test 6's missing-object, entry-less and
  live-table rows are the unit tier of the faces above.
- **Cost.** `dev`'s warm `exemplar/tests.cl` reading is within noise,
  against §7.6.5's falsifier. It is accepted on `dev`'s record; `qa` did not
  repeat it.

#### The adequacy reading for R-META-SPAN

The defect is closed:

- its cell is green on the location, no-restore and warm-hit clauses;
- the regeneration face of condition 33 is green end to end;
- no red in this run is attributed to `src/`.

The suite settles when `test`'s four revisions land. `qa` reads them in
focused runs of the `cache` and `trace` binaries; no further full run is
needed for them.

- **`fixed=` list: 33 lines.** §25.10's 31, plus R-META-SPAN's line
  (`partial-record-update`) and condition 33's (`artifact-underkey`).
- **Band.** REPL §5.5 now cites the R-META-SPAN cell, and its rewritten-file
  clause is no longer owed. The row stays partial on FIXME 0915's subject
  face. Spec §4.12.3, the heading and the whole-program row, is updated when
  the 1090 revision is accepted:
  - "compiled concurrently" is the worker pair's observable;
  - the row's "ACT-1090 … fails" has been stale since §16.4.

#### Handoffs

| To | Item |
|---|---|
| `test` | The S124 clause and prose, and the 1090 subject's route, clauses, launch count and comment, all above. Focused runs, with the outcomes returned. Two more `fixed=` stamps at the commit |
| `dev`(`src/`) | The one planted fault against the §6.11 scheduler row, recorded red, then reverted |
| `design`(int) | §7.6.5's *What changes for evidence*: name the object-removal cells as changed by the rule. §6.11 face 1: its listed causes now make the parent miss, and the remaining route is §7.6.5's residual. The rule-1 question above, which does not block |
| `arch` | The tracing architecture's §5.1, *A mixed restore* (`design/arch/tracing.md`), still says the 1090 subject fails. The 1090 closure recorded in section 16 of this delta made that stale |
| `sprint` | R-META-SPAN is adequate. Sequence `test`'s revisions and `dev`'s plant, then `qa`'s focused reading. `review`'s re-inspection of the `src/` change stands as dispatched |

### 26.9 Addendum: the final reading of R-META-SPAN and condition 33 (2026-12-02)

**Verdict: §26.8's obligations are met. R-META-SPAN, condition 33 and
Wave 5 are settled for the Phase 5 checkpoint, provided `review`'s
re-inspection of the `src/` change returns no open finding. The four
revised cells are green, and the plant detected the race. The optional
unit row of int §7.6.3 is not owed. The failing set entering the
checkpoint is §25.2's 77 by name.**

Read: `tests/cache.rs` (`s124_restored_parent_child`), `tests/trace.rs`
(`s124_mixed_restore_trace`), `src/session_v4/index_worker.rs` (the helper
`restored_parent_pending_on_its_child` and the two burn-down rows),
`src/cache/dependency_record.rs` (`ModuleSources`, `live_layout`) and its
`restore_verdict` and `slot_layout` rows, [int §7.6.3](../../design/int/int.md#763-slot-layout-identity-act-1052),
*Tables that have not published*, [int §6.11](../../design/int/int.md#611-module-cycles-at-publication),
and [tracing §5.1](../../design/arch/tracing.md), *A mixed restore*. Also
read: `test`'s log of the `cache` and `trace` binaries, and `dev`'s full-run
failure list against §25.2's.

#### The run

- **`qa`'s focused run: 1,803 passed, none failed.** It covered the `cache`,
  `trace` and `spec_09_macros` binaries and the root crate's lib tier. No
  workspace build warning; the `nix v0.28.0` notice stands. `test`'s own
  log of `cache` and `trace` gives 199 of 199.
- **Green:**
  - the three `s124_restored_parent_child_object_removed_*` cells and
    their three `both_files_removed_control` legs;
  - `s124_1090_mixed_restore_subject` and its all-restored control;
  - the R-META-SPAN cell;
  - the six scheduler rows and the two burn-down rows of §6.11;
  - the persistence tests;
  - every `restore_verdict` and `slot_layout` row.
- **No full run.** Since `dev`'s 81-failure run, only two kinds of change
  have been made:
  - `test`'s edits to `tests/cache.rs` and `tests/trace.rs`, whose binaries
    ran here;
  - `src/scheduler.rs`, which `cmp` shows is byte-identical to `dev`'s
    pre-plant backup.

  `dev`'s 81 names, less §25.2's 77, are exactly the four revised cells.
  All four pass here.

#### §26.8's obligations

| Obligation | Reading |
|---|---|
| S124 clause and prose | **Met.** Both legs assert `!parent_hit` ("a missing child object must make its parent miss"). The value clauses are unchanged. The `// defect:` lines stay, with `fixed=S124/a205a29f`. The prose names the scheduler rows and the burn-down pair as the race's guard |
| 1090 route, clauses, count, comment | **Met.** `app.cl` imports `p` in both legs. With `p.o` removed, each launch hits `m`, does not hit `p` and scores 51, across 10 launches. The comment says that rule 1 reaches the mixed state and names the worker pair as the race's guard. The control's added import keeps it all-restored |
| The planted fault | **Met, on `dev`'s record.** The planted fault marked a restored parent terminal at registration, and the four scheduler rows each failed on their race clause. `qa` did not see the reds. It confirmed that the restore is byte-identical and the rows green |
| `design`(int), `arch` | **Met.** int §7.6.5, *What changes for evidence*, names the object-removal cells. §6.11 face 1 names §7.6.5's residual as its remaining route. Tracing §5.1 cites the worker pair and the revised subject. The document checker's earlier finding on the cell-name prefix is gone |

#### The two burn-down rows: detection through their setup helper is adequate

- **The failure is on an observation of the defect.** The helper's "both in
  flight" assertion reads `pending_count() == 2` after the armed index has
  popped both modules. A parent popped while it is not terminal stays
  pending. Under the plant, the parent is terminal at registration, so it
  completes at the pop and the count is 1. The assertion is the race's
  wrong state, a terminal parent while its child is in flight, observed at
  the index seam. It is not a construction or stub failure. This satisfies
  the clause-not-setup rule for that observation.
- **§26.8 overstated these two rows.** Their own clauses do not guard the
  race. `pending_count() == 0` after the child's hook guards the
  settled-restorations carrier (int §6.11, *Settled restorations*). Under
  the plant, both clauses would pass: the parent never waits, so nothing
  needs the carrier. The four scheduler rows are the race's guard. The
  helper's check is a second observation at another seam.
- **The carrier's own detection is not on record.** No red exists for these
  clauses (S124 `a205a29f` landed them without one). In source, a no-op
  `index_worker::on_restorations_settled` leaves the parent pending, so
  the clauses read as discriminating. That reading is not a grade, so the
  carrier is residual P5-19.

#### The optional unit row of int §7.6.3: not owed

`design`(int) proposes this row: a member with a complete matching table
whose scheduler state is not terminal keys its importer `Valid`; with an
empty table, `Stale`. The wrong implementation it would reject is rule 1
gated on publication.

- **The independence from publication is structural.** `ModuleSources`
  holds project paths, the tables and the object cache, but no scheduler
  and no published set. `live_layout` reads only the table. A gate on
  publication needs a new field in `ModuleSources`, which changes the
  constructor at every validity reader, and `review` would see it.
- **Both halves already have rows.**
  `restore_verdict::a_member_with_a_matching_live_table_is_keyed_by_it_alone`
  keys a member by a table alone, in a harness with no scheduler state.
  `slot_layout::a_moved_authored_slot_changes_the_key_and_an_unchanged_one_does_not`
  shows that a table whose layout differs from the recorded one changes
  the key. An empty table is one such layout.
- **In this harness, the proposed row would duplicate the first one.** The
  harness cannot express "not terminal" without adding the scheduler that
  the structural argument excludes.
- *Falsifier:* `ModuleSources` or `ValidityQuery` gains a scheduler or a
  published-set reference. The row is then owed.

#### Settlement for the checkpoint

- **R-META-SPAN is closed** (§26.8, *The adequacy reading*). Its line is
  `partial-record-update`, at
  `tests/spec_09_macros.rs:2477`.
- **Condition 33 is final** (§26.8). Its line is `artifact-underkey`, at
  `tests/cache.rs:31`.
- **Wave 5's evidence (§25.3) stands.** Nothing in §26 reopens it.
- **Conditions on settlement:**
  - `review`'s re-inspection of the revised `src/` change returns no open
    finding;
  - `test` stamps the `fixed=` list below at the commit.

#### The failing set entering the checkpoint

- **77, by name: §25.2's list.** It is `dev`'s 81 less the four revised
  cells.
- **75 after `arch`'s two checkpoint items:**
  - The document gate (`citation_drift`) closes when ACT-1111's two
    citations are closed or repointed (§25.7). The checker reports those
    two findings and no others.
  - `public_api_relocations` closes when the baselines are regenerated.

  The other 75 reds are carries: typecheck 70 and 1018 5.
- **Attribution rule for a later run.** A red outside those 77 names is a
  regression unless it traces to an open defect.

#### The `fixed=` list: 33 lines, none stamped yet

| Defect | Lines | File |
|---|---|---|
| C-REENTER (`activation-state-overwrite`) | 8 | `tests/trace_unrecorded_forms.rs` |
| T-STACK (`missing-runtime-check`) | 5 | `tests/spec_12_runtime.rs` |
| R-OPMAP (`spelling-keyed-decision`) | 5 | `tests/spec_07_traits.rs`, the five `s126_operator_global_*` subjects |
| 0977 (`cancellation-scope-escape`) | 3 | `tests/concurrency_cancellation.rs` |
| R-SUBSTR (`host-abort-in-primitive`) | 3 | `tests/substring_no_abort.rs` |
| T-POLL-REUSE (`consuming-force`) | 2 | `tests/spec_10_io.rs` |
| 1087 (`enumeration-miss`) | 2 | `tests/trace.rs` |
| 1090 (`shared-state-write-race`) | 1 | `tests/trace.rs`, `s124_1090_mixed_restore_subject` |
| 30a (`shared-state-write-race`) | 1 | `tests/repl_load_quiescence.rs` |
| T-1036 (`error-swallow`) | 1 | `tests/spec_09_macros.rs`, `s125_1036_cached_written_location` |
| R-META-SPAN (`partial-record-update`) | 1 | `tests/spec_09_macros.rs`, `s126_meta_span_after_repl_backing_file_rewrite` |
| Condition 33 (`artifact-underkey`) | 1 | `tests/cache.rs` |

- **1090's line keeps its stamp.** The revised subject no longer reaches
  the publication window. Its `// defect:` line stays as the corpus record,
  as the S124 lines do. §16.4 closed the defect.
- The S124 restored-parent lines already carry `fixed=S124/a205a29f` and
  are not in the count.

#### Band

[Spec §4.12.3](../../spec/04-expressions.md#4123-what-is-traced) is
updated now that the 1090 revision is accepted:

- **The heading.** "A restored module's dependency compiled concurrently" is
  replaced by two observations:
  - a rebuilt dependency is recorded end to end, by the revised subject;
  - a dependency still compiling at planning is waited for, at the module
    tier, by the worker rows
    `an_unpublished_member_behind_a_restored_member_is_a_gap_until_it_publishes`
    and `a_member_publishing_after_the_table_copy_is_a_gap`.
- **The whole-program row.** The stale "ACT-1090 … fails" note is replaced
  by the same citations, and by the limit that no end-to-end cell holds the
  window open. The row stays partial on the REPL prompt and the
  later-turn gap.

Gates: `spec_coverage_reconcile.py` reports no dead or missing citation;
`spec_link_check.py` passes. The document checker's two findings are
ACT-1111's.

#### Residuals for the user's approval, consolidated

P5-1 to P5-16 stand as §25.9 lists them. §26 adds:

| Id | Residual | Source | Harm if wrong |
|---|---|---|---|
| P5-17 | §6.11 face 1 is held at module tier only. It is reached through §7.6.5's residual routes: trait-home preparation, platform re-resolution, and a source edit between the two queries | §26.8; int §7.6.3, *Tables that have not published* | A reader of a restored parent's completion runs before its rebuilt child publishes. The entry then fails with a `resolved_target` miss, as S124 observed |
| P5-18 | The 1090 publication window, and the second window of rule 1, have no end-to-end cell. The revised subject corroborates the mixed state only | §26.8; tracing §5.1 | A trace form omits a still-compiling dependency's frames on one launch |
| P5-19 | The settled-restorations carrier has no recorded red. Its two burn-down rows discriminate by reading only. A `dev` plant that makes `on_restorations_settled` a no-op would close it | This addendum | The `/search` burn-down never completes after a warm restore of a parent with declared children, so the completion notice never appears. Nothing executes wrongly |
| P5-20 | After a regeneration, a `--run` refused at the batch gates writes no cache. It recompiles the written module and its importers on every refused run | §26.7 | Repeated cold compiles of one importer closure. No requirement asks a refused run to write |
| P5-21 | The qualified-only leg of the REPL-rewrite cell no longer discriminates S122's REPL-written record | §26.2 | None while REPL-written records are never restored wholesale. The batch QR-1 cells still hold the lookup edges |

#### Handoffs

| To | Item |
|---|---|
| `sprint` | (1) R-META-SPAN, condition 33 and Wave 5 are settled for the checkpoint, on the two conditions above. (2) Expected failing set: 77 by name, then 75 after `arch`'s two checkpoint items. (3) The residuals P5-1 to P5-21 go to the user. (4) No further `qa` run is needed before the checkpoint unless the tree changes outside `tests/` |
| `test` | The 33 `fixed=` stamps at the commit |
| `dev`(`src/`) | Optional, to close P5-19: plant a no-op `on_restorations_settled` once, observe both burn-down rows fail on `pending_count() == 0`, and revert. Not owed this sprint |
| `arch` | ACT-1111's two citations and the baseline regeneration at the checkpoint (§25.7), unchanged |

## 27. The Phase 5 residuals: tests, kept, dropped and registered (2026-12-03)

**The user's decision (2026-12-03, "yes"):** residuals P5-4 to P5-6,
P5-11 to P5-14, P5-16 and P5-19 get tests that close them; P5-7 and P5-15
get tests expected to go red, and the user decides fix-now or carry once
the red exists; P5-8, P5-9, P5-10, P5-17 and P5-18 stay residuals; P5-3,
P5-20 and P5-21 are dropped; P5-1 and P5-2 move to a platform risk
register.

Read: §7.5, §14.2, §14.3, §16.8, §21.6, §23.5, §25.9 and §26.9; [binary
design §6.2](../../design/int/s125-binary-clean.md#62-1087-the-owed-trace-recompile);
[process lifecycle §1.1](../../design/intrinsics/process-lifecycle.md#11-one-terminator)
and §1.10; `src/session_v4/test_runner/child.rs` and its tests;
`src/session_v4/index_worker.rs`; `.config/nextest.toml`; the cited spec
rows. Probes: the debug binary, built from the working tree (no source
under `src/` or `crates/` is newer), on aarch64 Linux, in scratch
directories. No suite was run.

### 27.1 Where a reading changes the decision

| Id | Decision | Reading | Consequence |
|---|---|---|---|
| P5-15 | Group 2, expected red | **Green in Run and Link.** `main` returns at about 50 ms. Three detached strands then log at 400 ms, and the process waits for them: `MLLL`, exit 53, about 0.42 s | No red exists to decide on. Condition 34 is green-on-write |
| P5-7 | Group 2, expected red | **Cannot be constructed.** A clause body runs only code that its own module reaches statically. Frames go missing only for a module that the prelude's unpublished edges reach, and such a module would be reachable from the clause only by a function value passed at run time, as in the 1087 fixture. A macro receives only `Sexp` values. A clause in a prelude dependency that names such a module directly puts that module in its own closure, and the probe of that shape recorded the frame on a cold launch | Kept as a residual with a falsifier (§27.4). The probe found the intake of §27.3 |
| P5-5 | Group 1 | **The behaviour is not a requirement.** [REPL §3](../../repl/spec/03-slash-commands.md) says only that `/clif` shows Cranelift IR. The binary design records the first-compile display and names its trigger: "a REPL rule that `/clif` shows the running code". A cell asserting either display would encode one reading of authority that allows both | **Returned for a ruling, not allocated.** If the user rules that `/clif` shows the code that runs, `test` writes the cell, and it fails against the design as built. If not, the residual is dropped as working as designed |
| P5-13 | Group 1, a stdlib self-test | **A self-test cannot express a refusal.** A self-test is a library function, and a body containing `(/ 7 2)` does not compile. The spec text no longer has the illustration (§25.12). The refusal is the library's contract in [`stdlib/plan-stdlib.md` §3.3](../../stdlib/plan-stdlib.md#33-module-notes), *Division* | Allocated as a stdlib conformance cell for `test` (condition 39), a maintenance check of that contract |
| P5-4 | Group 1, a module cell | **The classification and reason text already have module rows.** Their input is a scripted `ChildExit`. What no row executes is the path from a real process to that input: spawn, stderr relay, wait and `exit_of` | Condition 40 is that path, for `dev`(`src/`) |

### 27.2 Conditions, ranked by harm

#### 34. C-DRAIN-END — a program waits for its detached strands (P5-15)

[Spec §10.12.7](../../spec/10-io.md#10127-launch-and-continue) item 6.
**Acceptance evidence**, for `test`. Expected green on write.

- **Risk.** The process ends when `main` completes, and the effects of
  in-flight detached strands are lost.
- **Wrong implementations it must reject:**
  1. exit on `main`'s completion;
  2. a drain that waits for the first strand only;
  3. a drain present in Run and absent in Link, or the reverse.
- **Fixture,** on `poll-pool`: `main` binds `(fan 3 50 3)` from the
  `s124_0977_*` cells, then logs `M` after 1 ms and returns `fan`'s value.
  `fan` launches three detached `poll-log` strands of 400 ms, each logging
  `L`.
- **Clauses,** in Run and Link:
  1. stdout is exactly `MLLL`. `M` before every `L` shows that `main`'s
     last effect completed while the strands were in flight. Three `L`s
     show the drain. Wrong implementations 1 and 2 give `M` and `ML`.
  2. exit status 53.
- **Control:** `s124_0977_inline_control` already shows that an effect
  that is not launched produces no log after its race is lost. No new
  control is needed.
- **The REPL** prints `MLLL` before `(main)`'s value. Item 6 governs
  program termination and says nothing of a REPL turn, so no REPL clause is
  allocated.
- [§10.12.10](../../spec/10-io.md#101210-reference-control-patterns--graceful-shutdown-and-cancel-on-disconnect)
  is not part of this condition. Its two uncovered rows need a platform
  disconnect or shutdown-signal effect that no platform provides. Their
  launched-work cancellation is held by the `s124_0977_*` cells. Their
  status notes still cite ACT-0977, which is closed. That is a band repair
  for `qa`, with no new cell.

#### 35. C-TEST-DRAIN — the test runner's drain point records the frames (P5-6)

[Spec §4.12.3](../../spec/04-expressions.md#4123-what-is-traced), at the
drain point that [binary design §6.2](../../design/int/s125-binary-clean.md#62-1087-the-owed-trace-recompile)
item 4 names for the runner. **Acceptance evidence**, for `test`. Green on
write: `qa` read `ok` on a cold launch.

- **Risk.** The drain in `run_tests` is lost, and a `trace` form in a test
  omits a dependency's frames on a first launch.
- **Wrong implementations it must reject:**
  1. no drain in `run_tests`;
  2. a drain only at `eval.rs` and the trampoline.
- **Fixture:** `tests/trace.rs`'s `s124_prelude_child_fixture(false)`. The
  same app module adds
  `(defn test-one-pf-frame [] (if (eq-i64 (frames) 1) None (Some "p/f frame missing")))`,
  where `frames` counts `p/f` frames under `(m.c/run f)`.
- **Clauses,** `--test --no-cache`, cold:
  1. the report line is `app/test-one-pf-frame ... ok`, and the exit is 0;
  2. **vacuity guard:** `CRANELISP_GOT_TRACE=1` shows a second `JitWrite`
     of `module=m.c symbol=run` after the compile's. The control is the
     same fixture with `m` removed from the prelude's exports, so `m.c` is
     not owed. It shows one write. `qa` read two and one.
- **Return to `qa`, not a fix,** if the process that executes the test is
  not the process that drained. A process that restored from the cache is
  correct without any drain (C1), so the cell would then be vacuous for
  this drain point. Under REPL `/run-tests`, `qa` saw the parent drain and
  the child compile once, with no drain write, so no REPL leg is allocated
  until `test` establishes which process runs the test.
- **Detection.** Wrong implementation 1 leaves the first compile. Its
  failure is the red recorded for `s124_1087_subject_run_first_launch`
  before S124's fix, at a different drain point. Clause 2 shows that the
  fixture reaches the owed state.

#### 36. C-FDIV-ZERO — float division by zero is IEEE 754 in every mode (P5-12)

[Spec §12.7.3](../../spec/12-runtime.md#1273-arithmetic-policy), *Float
arithmetic*. **Acceptance evidence**, for `test`. Green on write: the REPL
shows `inf.0`, `-inf.0` and `NaN.0`.

- **Wrong implementations it must reject:** a trap or abort; a zero
  result; one `NaN` for every case; the sign of a negative zero divisor
  lost; a constant-folded path that differs from the run-time one in one
  mode.
- **Fixture,** without a prelude, through `run_through_all_modes`:
  `div-f64` applied to literal operands and, separately, to operands passed
  through a function parameter. Cases: `1.0/0.0`, `-1.0/0.0`, `0.0/0.0` and
  `1.0/-0.0`.
- **Clauses,** read through comparison primitives so that no display
  format is assumed: `gt-f64` against `1.0e308` for `+Inf`; `lt-f64`
  against `-1.0e308` for both `-Inf` cases; `(eq-f64 x x)` false for `NaN`.
  Every mode gives the same value.

#### 37. C-PAIR — `Pair` constructs, destructures and must be imported (P5-14)

[Spec §3.2.6](../../spec/03-types.md#326-pair-type). **Acceptance
evidence**, for `test`. Green on write.

- **Wrong implementations it must reject:** fields swapped; a single type
  parameter; `Pair` auto-imported.
- **Fixture:** `first` and `second` of different types, `Int` and `String`.
- **Clauses:**
  1. in every mode,
     `(match (primitives/Pair 7 "x") [(primitives/Pair a b) (add-i64 a (str-len b))])`
     gives 8;
  2. in the REPL, a swap function's type is
     `(Fn [(primitives/Pair a b)] (primitives/Pair b a))`, and
     `(swap (Pair 1 "z"))` is `(Pair "z" 1)` at
     `(primitives/Pair primitives/String primitives/Int)`;
  3. **negative,** in the REPL: bare `Pair` without an import is refused
     with `undefined variable: Pair`; after `(import [primitives [Pair]])`
     it constructs.

#### 38. C-SPLIT-EMPTY — splitting the empty string keeps its one piece (P5-16)

[Appendix A.3](../../spec/appendix-a-builtins.md#a3-primitive-functions-host-implemented),
`split`. **Acceptance evidence**, for `test`. Green on write.

- **Wrong implementation it must reject:** `[]`, which the join identity
  also admits; the keep-every-piece rule does not.
- **Clauses:** `(split "" ",")` and `(split "" ",,")` are each `[""]` with
  length 1. The existing `(split "" "")` cell, which gives `[]`, is the
  sibling that differs only in the separator.

#### 39. C-STDLIB-INT-DIV — the reference library has no `Int` `/` (P5-13)

[`stdlib/plan-stdlib.md` §3.3](../../stdlib/plan-stdlib.md#33-module-notes),
*Division*. **Maintenance check** of the library's contract, for `test`,
in `tests/stdlib_conformance.rs` under its named exception. It is not
language evidence; spec §7.7.1 is non-normative.

- **Clauses,** with the workspace stdlib prelude:
  1. `(/ 7 2)` is refused with a type error. `test` records the message
     substring it reads; `qa` expects it to name `Fractional` or `Int`;
  2. **control:** `(/ 7.0 2.0)` gives `3.5`.
- `num.int/quot` and `rem` are already held by the library's self-tests.

#### 40. C-CHILD-STATUS — a real child's status ending reaches the reason (P5-4)

[REPL §16.2](../../repl/spec/16-test-discovery.md#162-running-tests),
*Child ending without a result*, non-zero status. **Acceptance evidence at
module tier**, for `dev`(`src/`), in the test runner's child tests. No test
function can produce this ending end to end (§7.5).

- **Wrong implementations it must reject:** `exit_of` maps a signal to a
  status or the reverse; stderr not piped, so the final line is lost; the
  relay keeps the first line and not the last.
- **Fixture:** the production launch path, with a stand-in executable in
  place of the binary, such as a shell script. The script writes the record
  that opens one test, writes two stderr lines, and exits with status 3. A
  second script opens a test and kills itself with a signal.
- **Clauses:**
  1. `ChildExit::Status(3)`, and the reason is exactly
     `test process exited with status 3 without a result: <second line>`;
  2. `ChildExit::Signal(n)`, and the reason names that signal.
- Expected green on write. `dev` states in its report whether any part of
  the launch path could not take a stand-in, and that part becomes a
  residual.

#### 41. The settled-restorations carrier's red (P5-19)

[Int §6.11](../../design/int/int.md#611-module-cycles-at-publication),
*Settled restorations*. **Detection proof**, for `dev`(`src/`). No new cell.

- Replace the body of `index_worker::on_restorations_settled` with nothing,
  and run
  `a_restored_parent_completed_by_its_child_leaves_the_burndown` and
  `a_restored_parent_refused_by_its_child_leaves_the_burndown`.
- **Expected:** both fail on `pending_count() == 0`, reading 1, and not on
  the helper's "both in flight" assertion.
- Revert. Return both failure messages, and confirm by `cmp` that the file
  is byte-identical to its pre-plant copy. Nothing is committed.

#### 42. C-LIB-HANG-BOUND — a hung lib-tier row fails by name (P5-11)

**Maintenance check**, for `test`, in `.config/nextest.toml`. It closes
the scheduler-lock gap of §23.5.

- **Authority:** root `AGENTS.md` §Testing, *Eight-minute timeout
  expectation*.

- An override on the root crate's lib binary
  (`package(cranelisp) & kind(lib)`) with a `slow-timeout` whose
  `terminate-after` ends a hung test. `test` sets the period from the
  slowest current lib test with a margin of at least three times, and
  keeps the bound under two minutes.
- **Detection proof,** not committed:
  1. `cargo nextest list` with the filter lists the scheduler rows and no
     end-to-end binary;
  2. one throwaway test that parks for ever, under the same filter and
     settings, is reported as terminated by name.
- What it cannot show: which lock was held. The row's name is the whole
  diagnosis it buys.

### 27.3 Intake: a macro clause that calls another module's function faults on a cache hit

**R-MACRO-WARM.** Confirmed as a symptom by `qa`'s probes; the mechanism
is a hypothesis.

- **Reproduction,** three files, no prelude. `p.cl` defines
  `(defn f [:Int n] (add-i64 n 1))`. `c.cl` is
  `(import [macros [SexpInt]]) (defmacro tm [] (SexpInt (p/f 1)))`.
  `app.cl` imports `c [tm]`, and its `main` returns `(add-i64 40 (tm))`.
  - The first `--run` exits 42.
  - The second, with `c` and `p` restored, ends on `SIGSEGV`, every time.
  - The REPL start and an edited `app.cl` fault the same way.
  - `--no-cache` exits 42.
- **Siblings,** each differing in one thing and green on the second run:
  1. `app` imports `tm` and never expands it;
  2. `tm` is expanded only inside `c`, as in
     `cache_qualified_reference_in_macro_clause_body_change_matches_uncached_run`;
  3. the clause calls `add-i64`, a primitive;
  4. `c` imports `p [f]`, but the clause does not call it.
  The same fault occurs with an imported `f` in place of `p/f`.
- **Observed:** with `CRANELISP_MODULE_TRACE=1` and `CRANELISP_GOT_TRACE=1`,
  the trace reads `cache hit` for `c` and `p` and then ends. No GOT write
  for `p` or `c` precedes the fault.
- **Hypothesis:** another module's expansion calls the restored clause
  before `p/f`'s slot is written. The provisional class is
  `null-got-slot`, and the provisional locus is the restore path in
  `src/`. Refuted if a GOT write of `p/f`'s slot precedes the fault, or if
  the fault does not need the third module.
- **Severity.** The compiler, not a program, faults on a conforming
  program on every warm launch. It is outside the focus module.
- **Owed now:** `test` commits the reproduction as a failing, un-ignored
  cell with siblings 1 and 2 as controls, traced to
  [spec §9](../../spec/09-macros.md) and module caching. `qa` then
  attributes it at its seam before `dev` is dispatched. Fix-now or carry
  is the user's decision, through `sprint`.

### 27.4 Kept and dropped

The user's decision, verbatim: "Kept as residuals: P5-8, P5-9, P5-10,
P5-17, P5-18. These are statistical or have no deterministic route."
"Dropped: P5-3 (by design), P5-20 (a cost with no requirement), P5-21 (no
harm while REPL-written records are never restored)."

| Id | Disposition |
|---|---|
| P5-8, P5-9, P5-10, P5-17, P5-18 | **Kept**, as §25.9 and §26.9 state them |
| P5-7 | **Kept**, as not constructible (§27.1). *Falsifier:* a program in which a clause body's `trace` reaches a function in a module that is reached only through the prelude's unpublished edges. That program is then the red |
| P5-5 | **Open:** the ruling of §27.1 |
| P5-3, P5-20, P5-21 | **Dropped** |
| P5-11 | **Closed by condition 42** when it lands. The hang stays excluded by the end-to-end cells, as §23.5 states |

### 27.5 The platform residuals are registered

P5-1 and P5-2 are now rows of the [risk register](risks.md#unobserved-release-hosts-standing-since-s126),
*Unobserved release hosts*, with their falsifier runs. They leave the
sprint's residual list. The register records one fact this delta did not:
C-ALLOC's cells are Linux-only, so no macOS run can falsify C-ALLOC.

### 27.6 Completion criteria

**For `test`:**

1. Conditions 34 to 39 and 42 exist, with `// spec:` lines naming the
   sections above. Conditions 34 to 38 run in the modes each names.
2. Each clause's wrong implementation is named in the cell's comment, as
   §27.2 lists it.
3. Condition 35's vacuity guard is read in the process that executes the
   test, or the cell returns to `qa` with that reading.
4. Condition 42's two detection readings are returned. Nothing planted is
   committed.
5. R-MACRO-WARM's reproduction is committed red, with its two controls
   green, and the red's message is returned.
6. Return the clause map, each cell's first result, and any fixture found
   unconstructable, with the property that failed.

**For `dev`(`src/`):**

1. Condition 40's two rows, green, with their names.
2. Condition 41's two failure messages, the revert, and the `cmp` reading.
3. Any part of condition 40's launch path that could not take a stand-in.

### 27.7 Handoffs

| To | Item |
|---|---|
| `sprint` | (1) Dispatch `test` and `dev`(`src/`) with §27.6. They touch disjoint files, but both edit source, so run them serially. (2) P5-15 reads green, so group 2 has no red for the user to decide. (3) The P5-5 ruling of §27.1 goes to the user. (4) R-MACRO-WARM is a new compiler fault on a conforming program; its fix-now or carry is the user's once the red exists. (5) The register is a section of the existing risk register, not a new file (§27.5) |
| `test` | §27.6 |
| `dev`(`src/`) | §27.6 |
| `qa` | The §10.12.10 status notes that cite the closed ACT-0977; R-MACRO-WARM's attribution; acceptance of the returns |

### 27.8 Addendum: the returns, R-MACRO-WARM's attribution and the checkpoint list (2026-12-03)

Read: `test`'s cells for conditions 34 to 39 and R-MACRO-WARM; `dev`'s
condition 40 rows in `src/session_v4/test_runner/child/tests.rs`;
`supervise_tests` in `src/session_v4/test_runner/child.rs` and
`run_test_supervisor` in `src/main.rs`; the `.config/nextest.toml` override;
`src/expander.rs` (`invoke_clause`, `macro_execution_snapshot`);
`src/process_form/macro_resolution.rs` (`SymbolTableMacroResolver::recognize`);
`src/process_form/cache_restore.rs`; `src/got_trace.rs`; [int §7.1](../../design/int/int.md#71-cache-hit-flow-inside-register_module).
Probes ran on the debug binary, built from the working tree, in scratch
directories.

#### The run

- **8,828 run, 8,752 passed, 76 failed, 1 skipped, 286 s.** No test timed out
  and no test binary ended on a signal. Three tests were slow, all in
  `stdlib_conformance` or `user_samples`. The 1-minute load average was 8.1 at
  the end.
- **The 76 are §25.2's 75 defect reds plus R-MACRO-WARM.** By binary:
  `spec_07_traits` 37, `spec_08_modules` 10, `spec_05_definitions` 9,
  `spec_10_io` 7, `repl_negative` 4, `spec_03_types` 3, `regression` 2,
  `constrained_file_cluster_narrowing` 2, `exemplar_ownership_residue_s116` 1
  and `cache` 1. That is §25.2 by binary, with the `cache` cell added.
- **`arch`'s two checkpoint items are closed.** `citation_drift` and every
  `public_api_relocations` cell are green.
- **Every new cell is green** except R-MACRO-WARM, which is red as intended.
- The root crate's lib tier passed 1,460 of 1,460 on its own. Its slowest test
  took 0.59 s alone and 0.77 s under the full run.

#### Acceptance of conditions 34 to 42

| Condition | Cell | Verdict |
|---|---|---|
| 34 C-DRAIN-END | `concurrency_cancellation::s126_drain_end_run_and_link` | **Adequate.** Exact `MLLL` and exit 53 in Run and Link reject wrong implementations 1 to 3 |
| 35 C-TEST-DRAIN | `trace::s126_test_runner_drain_records_dependency_frame`, `…_unowed_control` | **Adequate.** The vacuity guard counts writes in the process that runs the test. `--test`'s supervisor builds no session and compiles nothing (`run_test_supervisor`; `supervise_tests` doc). The relayed `[GOT]` lines therefore come from the child, which drains in `run_tests` and never calls the trampoline. Two writes with the owed state and one without |
| 36 C-FDIV-ZERO | `spec_12_runtime::s126_float_division_zero_ieee_all_modes` | **Adequate.** Literal and parameter operands, all four cases, and a finite control, through comparison primitives in every mode |
| 37 C-PAIR | `spec_03_types::s126_pair_heterogeneous_fields_all_modes`, `…_requires_import_control` | **Adequate.** Mixed field types reject a swap and a single parameter; the swap type and value are read; bare `Pair` is refused, then constructs after import |
| 38 C-SPLIT-EMPTY | `unicode_string_scalars::s126_split_empty_nonempty_separator` | **Adequate in substance.** Length 1 and the sole piece `""` for both separators. **A traceability repair is owed:** its `// spec:` anchor `§A.3 split` does not resolve (`spec_link_check.py`, the only mis-cite). `test` changes it to `§A.3 — split …` |
| 39 C-STDLIB-INT-DIV | `stdlib_conformance::s126_reference_library_refuses_int_division` | **Adequate as a maintenance check.** The refusal message names `Fractional`, and `(/ 7.0 2.0)` gives `3.5` |
| 40 C-CHILD-STATUS | three `a_real_child_*` rows | **Adequate.** The real `ProcessLauncher::run_child` spawns, relays, waits and calls `exit_of` against a stand-in script. Status 3 with the second stderr line, `SIGKILL`, and a passing control. `dev` reported that each of the three wrong implementations was planted and caught |
| 41 settled restorations | the two burn-down rows | **Adequate.** `dev` read both fail on `pending_count() == 0` and restored the file, which `cmp` confirmed |
| 42 C-LIB-HANG-BOUND | `.config/nextest.toml` override | **Adequate.** A planted parked test was reported `TIMEOUT [10.009s]` by name, and the run did not hang. The bound is 10 s: 13 times the slowest lib test under full load and inside two minutes. No lib test came near it in this run |

**Closed:** P5-4 (condition 40), P5-6 (35), P5-11 (42), P5-12 (36), P5-13
(39), P5-14 (37), P5-15 (34), P5-16 (38) and P5-19 (41). P5-16 closes in
substance now; its citation repair is a maintenance item for `test`.

#### `supervise_tests`'s `current_exe()`: no residual

- Every end-to-end `--test` cell in `tests/test_runner.rs` and `tests/trace.rs`
  runs `supervise_tests`. So does condition 35. A wrong executable choice that
  fails to start the compiler fails them all.
- **Limit:** a choice that reads `argv[0]` would pass, because the harness
  starts the binary by absolute path. The choice is one standard-library call
  with no branch, so no residual is opened. If the selection ever gains logic,
  allocate a cell then.

#### R-MACRO-WARM: attributed

The intake hypothesis of §27.3 was a null GOT slot. **It is confirmed at its
seam, and one of §27.3's observations is withdrawn.**

- **Withdrawn:** "no GOT write for `p` or `c` precedes the fault". The GOT
  trace collects in a ring buffer that is flushed at session end
  (`src/got_trace.rs`), and a `SIGSEGV` loses it. Its absence was not
  evidence.
- **Observed at the seam.** A `SIGSEGV` reporter preloaded into the compiler
  recorded the fault:
  - the program counter is 0, and the fault address is null;
  - the caller is the restored clause `tm$macro-clause$0`. Its body moves 1
    into `x0`, loads a slot address from its relocation table, loads the slot
    and branches to the value. `p/f(1)` is called through a slot that holds 0;
  - the stack is `expander::expand_scoped` into `invoke_clause`.

  The clause's own slot is non-null, because `invoke_clause` runs only from a
  finalized entry. `c`'s object is loaded and `p`'s is not.
- **Control, differing only in the cause.** `p` gains `(defmacro pm []
  (SexpInt 0))`, and `app` imports both macros.
  - `(add-i64 (pm) (tm))` expands `pm` first. That claims `p`'s cached
    object load, and every warm run exits 42 (4 of 4).
  - `(add-i64 (tm) (pm))` runs `tm`'s clause before `p` loads. Every warm run
    after the cold one ends on `SIGSEGV` (3 of 3).
- **Mechanism.** Before a clause from a restored module runs,
  `SymbolTableMacroResolver::recognize` claims or awaits the cached object
  load of the macro's home module only. Code the clause reaches in another
  restored module is not waited for, so its slots can still be empty. A cold
  run cannot fault this way, because `p` is compiled before `c` can be.
- **Where it entered: design, as a named residual that has now been
  observed.** [Int §7.1](../../design/int/int.md#71-cache-hit-flow-inside-register_module),
  *Not covered (open residuals)*, *Macro clause execution*, states this gap and
  its trigger: "a crash in a clause that calls into another restored module".
  The list's lead, "None is observed", is now false. The code realises the
  design as written, so this is not an implementation slip in `src/`.
- **Class:** `null-got-slot` stands. The locus is
  `src/process_form/macro_resolution.rs::SymbolTableMacroResolver::recognize`,
  replacing the provisional `src/cache`. `test` updates the `// defect:` line.
- **Refuted if:** after the clause's home and every restored module its
  object references are loaded before it runs, the subject still faults; or
  the `pm`-first twin faults.
- **Severity.**
  - The compiler crashes on a conforming program on every warm launch, in
    Run, Link and the REPL. The program never runs.
  - `--no-cache` and the cold run are correct, so nothing is silently wrong.
  - The trigger is a user macro whose clause calls a function in a second
    user module, expanded from a third module with both restored. A
    stdlib-prelude program using `cond` and `->` passed three warm runs.
  - It is outside the focus module.
- **Size of fix, as `qa` reads it: small to moderate, and design first.**
  - **`design`(int):** decide which loads the recognizer must claim or await
    before a clause runs. The likely set is the restored modules the home's
    object references, transitively, as the restore walk already enumerates
    them (`reference_edges`). Record the deadlock argument for a pool worker
    that claims more than one load, which §7.1 says cannot use the global
    execution wait.
  - **`dev`(`src/`):** iterate the existing claim-or-await over that set at
    one site, with a module-tier row that holds a referenced load
    outstanding. No inter-crate public-API change is expected.
  - **`qa`'s risk:** the completeness of the enumeration. §7.6.1 records it
    as asserted, not measured. A transitive variant, where `p/f` calls `q/g`,
    is the cell that would show it.

#### Residuals for the checkpoint

| Id | Disposition |
|---|---|
| P5-1, P5-2 | In the [risk register](risks.md#unobserved-release-hosts-standing-since-s126) (§27.5) |
| P5-3, P5-20, P5-21 | Dropped, by the user's decision |
| P5-4, P5-6, P5-11 to P5-16, P5-19 | Closed above |
| P5-5 | **Resolved by the user's ruling:** it became condition 43's defect, now fixed (§27.9, §28.2) |
| P5-7 | Kept, as not constructible, with its falsifier (§27.4) |
| P5-8, P5-9, P5-10, P5-17, P5-18 | Kept, as §25.9 and §26.9 state them |
| R-MACRO-WARM | **Fixed in source** under the user's fix-now ruling. Both cells, `cache::s126_macro_warm_cross_module_expansion` and `…_transitive_cross_module_expansion`, are green (§28.2) |

#### Expected failing set

**76:** 70 typecheck carries, 5 for 1018, and R-MACRO-WARM. It is not "75
plus one" on top of the earlier 77, because `arch`'s two checkpoint reds are
gone. If R-MACRO-WARM is fixed now, the set is 75. A red outside these names is
a regression unless it traces to an open defect.

**Superseded by §28.3:** R-MACRO-WARM and conditions 43 to 46 are fixed, so
the expected set is 75: 70 typecheck carries and 5 for 1018.

#### Band

- [Spec §10.12.7](../../spec/10-io.md#10127-launch-and-continue-detached-effects-s124--partial-rollup-was-s96-evidence-delta-1414-row-64)
  item 6 cites condition 34.
- §10.12.10's two rows no longer cite the closed ACT-0977. They are uncovered
  only because no platform provides the effect, and they point to item 5 for
  the launched-work cancellation.
- [§12.7.3](../../spec/12-runtime.md#1273-arithmetic-policy) cites condition 36.
- [§3.2.6](../../spec/03-types.md#326-pair-type) is `Tested+Neg` with
  condition 37's cells.
- Appendix A.3's `split` row adds condition 38.
- §4.12.3's heading adds condition 35.
- Condition 39 is a maintenance check and enters no spec row.

`spec_coverage_reconcile.py` reports no dead or missing citation.
`spec_link_check.py` reports one mis-cite: condition 38's, owed by `test`
above.

#### Handoffs

| To | Item |
|---|---|
| `sprint` | (1) Conditions 34 to 42 are accepted, and P5-4, P5-6, P5-11 to P5-16 and P5-19 are closed. (2) R-MACRO-WARM is attributed, so the user can decide whether to fix it now or carry it. A fix routes to `design`(int) and then `dev`(`src/`). (3) The user's ruling on P5-5 is still owed. (4) The expected failing set is 76 |
| `test` | (1) Condition 38's `// spec:` anchor. (2) R-MACRO-WARM's `// defect:` locus becomes `src/process_form/macro_resolution.rs::SymbolTableMacroResolver::recognize`, and the comment cites this section. (3) If the fix is scheduled: the transitive twin (`p/f` calls `q/g`), red with the present cell |
| `design`(int), if the fix is scheduled | Int §7.1, *Macro clause execution*: the load set and the deadlock argument. The "None is observed" lead is now false whatever the user decides |

### 27.9 Addendum: P5-5 under the user's ruling (2026-12-03)

**The ruling.** [REPL §3.1](../../repl/spec/03-slash-commands.md#31-command-inventory)
now requires `/clif` and `/disasm` to show the code that `<name>` currently
runs, including the new compile after a redefinition or a recompile. The
user's words: "now. why would the user want to see old code?"

**P5-5 reproduces, on the drain's recompile and not on a redefinition.**
`qa` ran the 1087 fixture by hand on the current debug binary (newer than every
`.rs` under `src/` and `crates/`), as a REPL start with no cache and
`CRANELISP_CODEGEN_DUMP=m.c::run`, input `(main)` then `/clif m.c/run`: <!-- doc-check: literal reason="Fixture module and symbol names, not paths" -->

| Leg | Runs | Score | `m.c::run` codegens | Frame registrations in each codegen | In `/clif` | <!-- doc-check: literal reason="Fixture symbol name, not a path" -->
|---|---|---|---|---|---|
| Subject: `p/f` reached through the unpublished prelude edge | 5 | 41 every run | 3 or 4 | first 2, later 4 | **2** |
| Control: the prelude-function fixture, nothing owed | 3 | 41 every run | 2 | 4 each | 4 |

A score of 41 means the code that ran recorded the `p/f` frame, which the
first compile does not record (§16.6). So the running code is the recompile,
and `/clif` shows the first compile. In the control, `/clif` matches every
codegen except for a trailing blank line. `/info m.c/run` reports 464 bytes in
the subject and 744 in the control, so the recorded code size is also the
first compile's.

**Attribution: confirmed at its seam.** `src/trace_recompile.rs::compile_from_view`
calls `compile_to_module` with `capture_clif` set to `false` and discards the
`CompilationArtifacts`. `recompile` never writes `shared.introspection`. The
drain therefore installs new code behind an introspection record that keeps
the first compile's `clif_ir` and `code_size`. The control separates the drain
from the capture: with no owed target, the same fixture shape shows the
running code. This is the residual that binary design §6.2 accepted, and the
ruling has now triggered it. Class: `partial-record-update`. The writer is the
drain's recompile.

**`/disasm` has the same locus, and its unsafe precondition is false.**
`produce_disasm` reads the live slot's address, which is the new code, for the
recorded `code_size`, which is the old length. Its `SAFETY` note says that
`code_size` is the length of the compilation at that address. Here the old
length is shorter than the new code, so the read stops short. A recompile
shorter than its first compile would read past the end of the function. That
case is not constructed: the recompile adds frame registrations, so it grows.
This is asserted, with a falsifier: a drain recompile whose code is shorter
than its first compile. The fix that captures `clif_ir` must also capture
`code_size`. One module row covers both.

**Intake: `/disasm` on aarch64 stops at the first inline literal.** In both
legs, `/disasm m.c/run` prints 9 instructions and stops after
`ldr x4, #lit; b #past-lit`. The function is 464 or 744 bytes. The control
`(defn g [:Int x] (add-i64 x 1))` prints through to `ret`. In
`crates/cranelisp-backend/src/lib.rs::disasm_host`, capstone's `disasm_all`
stops at the first word it cannot decode. That word is the 8-byte constant
Cranelift places inline after `ldr`. The mechanism is read from the output's
shape and the control. No fix has been planted to confirm it. This breaks the
`/disasm` MUST whatever the recompile does, and it also prevents a `/disasm`
content cell from discriminating P5-5's `/disasm` leg. It predates the ruling.
Fixing it now or carrying it is the user's decision once the red exists.

#### 43. C-CLIF-CURRENT: `/clif` after the drain's recompile shows the running code (P5-5)

REPL §3.1, `/clif` row. Acceptance evidence, for `test`. Expected red.

- **Wrong implementation:** the introspection record keeps the first
  compile's CLIF after the drain installs a recompile (today's behaviour), or
  it holds a codegen that was never installed.
- **Fixture:** `s124_prelude_child_fixture(false)` in REPL mode with
  `CRANELISP_CODEGEN_DUMP=m.c::run`, with stdin `(main)` then `/clif m.c/run`. <!-- doc-check: literal reason="Fixture module and symbol names, not paths" -->
  It goes in `tests/trace.rs`, which has the fixture.
- **Clause:** the score is 41, and the `/clif` body after its
  `; clif ir for m.c/run` header equals the **last**
  `; === CLIF m.c::run ===` block on stderr, with surrounding whitespace <!-- doc-check: literal reason="Fixture symbol name, not a path" -->
  trimmed from both. Do not count external-name references: that would encode
  the codegen's numbering.
- **Control:** `s124_prelude_child_fixture(true)` under the same clause. It is
  green today.
- **Limit:** "the last dump is the installed compile" is read from this
  fixture, where every codegen after the first is identical. If a later
  codegen is never installed, such as an object-only write, and it differs
  from the installed one, the clause would encode the wrong compile. The
  falsifier is two different codegens after the first one.
- **`// defect:`** `class=partial-record-update
  locus=src/trace_recompile.rs::compile_from_view found=S126 owner=/dev`.
  Its `// spec:` line names `repl/spec/03-slash-commands.md` §3.1.

**Module row, for `dev`(`src/`), with the fix.** After a drain recompile, the
target's introspection `clif_ir` and `code_size` are the recompile's. The row
must fail on the present `false` and discarded artifacts. It must also cover
a refused install: a refused target keeps its old code and its old record.

#### 44. C-DISASM-WHOLE: `/disasm` shows the whole function (intake)

REPL §3.1, `/disasm` row. Acceptance evidence, for `test`. Expected red on
aarch64.

- **Wrong implementation:** the disassembly stops at inline data, or covers
  fewer bytes than the function holds.
- **Fixture:** a concrete function whose aarch64 code holds an inline literal.
  `m.c/run` of the condition 43 control holds one. `test` may reduce it to a
  smaller function that shows the `ldr`-literal-`b` shape.
- **Clause:** the `/disasm` output contains a `ret`.
- **Control:** `(defn g [:Int x] (add-i64 x 1))`, called once, then
  `/disasm g` contains `ret`. It is green today.
- **`// defect:`** `locus=crates/cranelisp-backend/src/lib.rs::disasm_host
  found=S126`. No class in the vocabulary fits: the mechanism is a decoder
  that stops on data. `qa` will add `decode-stops-on-data` to the vocabulary,
  in `tests/AGENTS.md`, which is outside this brief's files. That addition
  goes through `sprint`.

#### The redefinition cell

`tests/repl_introspection.rs::s126_clif_redefinition_neg_no_superseded_body`
stays as the positive leg of the ruling's *redefinition* clause, with
`s126_clif_single_definition_control` as its control. It already carries a
`// spec:` line for REPL §3.1 that names the new requirement, so nothing is
owed there. It does not close P5-5. A plain redefinition publishes through the
worker, which captures CLIF. The drain does not publish through the worker,
and that is where the residual is. Condition 43 carries the *recompile*
clause.

#### Disposition

| Item | Now |
|---|---|
| P5-5 | **No longer a residual. It is a defect, reproduced and attributed**, and condition 43's red will be its record |
| §16.8 item 2 | Superseded by condition 43 |
| Binary design §6.2, *`/clif` shows the first compile* | The trigger it named has fired. `design`(int) strikes the residual and states the capture |
| Expected failing set | Grew by 2 while conditions 43 and 44 were red (44 on aarch64 only). Both are now fixed in source and green (§28.2) |
| Band | Set in §28.6 |

#### Handoffs

| To | Item |
|---|---|
| `test` | Conditions 43 and 44, each a subject and a control, the subjects red |
| `design`(int) | Binary design §6.2: replace the `/clif` residual with the requirement that a drain recompile updates `clif_ir` and `code_size` |
| `dev`(`src/`) | After `design`, the condition 43 fix with its module row |
| `dev`(backend), if scheduled | Condition 44: disassemble the whole function across inline data |
| `sprint` | (1) P5-5 is now a defect on the focus module, not a ruling. (2) Condition 44 is new intake, so the user decides whether to fix it now or carry it once it is red. (3) The `decode-stops-on-data` class goes into `tests/AGENTS.md` |

### 27.10 Addendum: introspection of a multi-function compile, and qualified `/disasm` (2026-12-03)

Read: [binary design §6.2](../../design/int/s125-binary-clean.md#62-1087-the-owed-trace-recompile),
*Introspection follows the installed code*; [int §4.3](../../design/int/int.md#43-introspection-placement-decision-38-mode-conditional);
[REPL §3.1](../../repl/spec/03-slash-commands.md#31-command-inventory) and
[§3.10](../../repl/spec/03-slash-commands.md#310-module-qualified-arguments-to-introspection-commands-s102);
`CompilationArtifacts` and `produce_disasm` in
`crates/cranelisp-backend/src/lib.rs`; `record_compiled_artifacts` and
`inline_jit_codegen_for_names` in `src/worker.rs`; `handle_clif` and
`handle_disasm` in `src/repl/commands.rs`; `get_introspection` in
`src/repl/mod.rs`; the memory module of the `cranelift-jit` 0.116.1 crate. Probes: the debug
binary, newer than every `.rs` under `src/` and `crates/`, on aarch64 Linux
(4 KiB pages), in fresh scratch directories, REPL with `--no-cache` unless
stated. No suite was run.

#### Lead 1: every member of a compile records the whole compile — confirmed

**Fixture.** `two.cl` defines `aa` as `(add-i64 n 1)` and `bb` as
`(mul-i64 n 7)`. The REPL imports both, calls `(aa 1)`, then `/mod two`.

| Command | Subject: `two.cl`, two functions | Control: the same bodies as two REPL turns, or `one.cl` with `aa` alone |
|---|---|---|
| `/clif aa` | `%aa` and `%bb` | `%aa` only |
| `/info aa`, `/info bb` | 20 bytes each | 8 and 12 bytes |
| `/disasm aa` | `aa`'s two instructions, then `bb`'s three | `aa`'s two instructions |
| `/disasm bb` | `bb`'s three instructions; the read covers 20 bytes from `bb`'s address | `bb`'s three instructions |

20 is exactly 8 + 12. A warm launch with the cache on reads the same. The
sibling differs only in how many functions one compile holds, so the mechanism
is the compile's membership, not the bodies.

**Mechanism, at its seam.** `compile_to_module` concatenates each function's
CLIF and sums its code sizes into one `CompilationArtifacts`; the per-function
`FunctionArtifacts` is crate-private and discarded. `record_compiled_artifacts`
writes that one value into the record of every name in the batch, and so does
step 7 of `inline_jit_codegen_for_names`. The backend's own documentation still
says that JIT mode compiles one symbol per call; publication now compiles a
module's batch in one call, so the premise that made the aggregate harmless is
false. *Refuted if* a two-function compile records different sizes for its
members.

- **Class:** `aggregate-as-member`, proposed below. **Locus:** the writer,
  then `record_compiled_artifacts` in `src/worker.rs`. PF-1 deleted it; the
  one writer is now `src/code_facts.rs::record_installed_code`, and the one
  read is `src/code_facts.rs::read_owner_code`. The repair needs per-function
  results across the `cranelisp-backend` public API.
- **Against the ruling:** a defect. REPL §3.1 requires `/clif` and `/disasm`
  to show the code `<name>` runs, and §3.6 reports its code size. It occurs on
  every REPL load of a module with two or more functions, which is most files.
  REPL-typed definitions compile one per turn and are correct. Run and Link
  keep no introspection and are unaffected.

**What the over-long `/disasm` read reaches.** `produce_disasm` builds a slice
of the recorded size from the live address. Its `SAFETY` note, that the size
belongs to the compilation at that address, is false for every member of a
multi-function compile. This supersedes the falsifier of §27.9: the read past a
function's end needs no drain.

- `cranelift-jit` is built without `selinux-fix`. Code memory comes from the
  global allocator in page-rounded regions. Functions fill a region in order,
  and a function that does not fit starts a new region elsewhere.
- With 300 functions of 28 bytes (8400 bytes in all), the last, `f299`, sits
  196 bytes into an `r-xp` page. Its read range ends 4500 bytes later, inside
  the adjacent `rw-p` allocator mapping, read from `/proc/<pid>/maps` while the
  REPL was live. The first, `f000`, printed 146 functions, 4088 bytes of
  neighbouring code.
- **Observed on aarch64:** capstone stops at the first word it cannot decode.
  The unused tail of a region read as zeros in every probe, so the output
  stopped there and showed only neighbouring code.
- **Not observed:** that tail comes from `alloc`, not `alloc_zeroed`, so it may
  hold stale heap bytes that decode. On x86_64 a zero byte pair decodes as an
  instruction, so the decoder runs to the slice end. In both cases the read
  then leaves the code mapping. It faults if the range reaches an unmapped or
  `PROT_NONE` page, such as the unreserved end of a thread's arena.
  *Asserted, with a falsifier:* on x86_64, a `/disasm` of the first function
  of a batch larger than one page printing addresses past that page, or the
  REPL ending on a signal.
- **Severity: medium.** A wrong answer from a `MUST` on an ordinary workflow,
  plus a read outside the allocation in the compiler process. The read is
  reached only by a human `/disasm`. It writes nothing, does not affect
  generated programs and was not observed to fault.

**For the user's fix-or-carry decision.**

- *The repair* is per-function CLIF and size returned by `compile_to_module`.
  That changes `cranelisp-backend`'s public API, so it goes through `arch`.
  Then `dev`(backend), then `dev`(`src/`) for the writer. Binary design §6.2's
  planned single writer would carry the per-function values unchanged, and the
  drain's recompile of condition 43 has the same hazard when its batch has
  several targets.
- *Interim choice, for `design`(int):* the binary can stop recording a summed
  size against several members, leaving `/disasm` refusing and `/info`
  printing `? bytes`. That removes the over-long read with no API change, but
  does not make `/clif` correct. `qa` does not recommend splitting the joined
  CLIF text: that would encode the dump format.
- *Carrying it* leaves condition 45 red, and §27.9's condition 44 and condition
  43 still read correct output, since their functions compile alone.

#### 45. C-INTRO-PER-FN: each member of a multi-function compile introspects as itself (lead 1)

REPL §3.1, the `/clif` and `/disasm` rows, and §3.6. **Acceptance evidence**,
for `test`. Expected red. It goes in `tests/repl_introspection.rs`.

- **Wrong implementations it must reject:**
  1. the batch aggregate recorded against each member (today);
  2. every member given the first or the last member's record;
  3. sizes made per-function while the CLIF stays joined, or the reverse.
- **Fixture:** `two.cl` as above, no prelude function needed; REPL stdin
  `(import [two [aa bb]])`, `(aa 1)`, `/mod two`, then the commands below.
- **Clauses:**
  1. `/clif aa` holds exactly one `function` header, and it names `aa`.
     `/clif bb` holds exactly one, naming `bb`.
  2. The sizes `/info` prints for `aa` and `bb` equal those of a reference
     session that defines the same two bodies as separate REPL turns.
  3. `/disasm aa` and `/disasm bb` each contain exactly one `ret`.
- **Control:** the subject's commands on `one.cl`, which holds `aa` alone.
  Clauses 1 to 3 hold today.
- **`// defect:`** `class=aggregate-as-member found=S126 owner=/dev`, with
  `locus=` naming the writer at the time, `record_compiled_artifacts` in
  `src/worker.rs`. The token keeps that historical seam after PF-1 deleted it
  ([notation](../AGENTS.md#defect-repro-notation-defect)); today's writer is
  `src/code_facts.rs::record_installed_code`.

**Vocabulary addition**, for `tests/AGENTS.md` through `sprint`:
`aggregate-as-member` — a value computed over a set is recorded as a fact of
each member, so every member reports the set. Class the WRITER. Distinct from
`partial-record-update` (the carriers disagree on generation; here they agree
and are wrong) and `artifact-underkey` (a cached artifact served under an
incomplete key).

#### Lead 2: qualified `/disasm` finds no code — confirmed

**Fixture.** `one.cl` defines `aa` as `(add-i64 n 1)`. The REPL runs
`(import [one []])` and defines `user`'s own `aa` as `(mul-i64 n 9)`.

| From `user` | Output |
|---|---|
| `/clif one/aa` | `one`'s CLIF |
| `/disasm one/aa` | `no disassembly available` |
| `/disasm user/aa` | `no disassembly available` |
| `/disasm aa` | `user`'s `mov`, `mul`, `ret` |
| `/mod one`, then `/disasm aa` | `one`'s `add`, `ret` |
| `/mod m.c`, then `/disasm m.c/run`, on a dotted submodule | `no disassembly available` |

`user/aa` and `aa` name one symbol and differ only in spelling. <!-- doc-check: literal reason="Fixture symbol name, not a path" -->
That refutes a module-loading cause. The `/mod m.c` row refutes a dependence on the current
module.

**Mechanism, at its seam.** `handle_disasm` reads `code_size` through
`get_introspection`, which resolves a qualified spelling, but builds the
symbol for `produce_disasm` from `current_module_path()` and the raw spelling.
So it looks up `user::one/aa`, which does not exist. The two lookups name the
same symbol for every bare spelling, so no spelling pairs one function's size
with another's address: the face is a refusal, never a wrong read. The code is
unchanged since S110.

- **Class:** `wrong-scope-lookup`. **Locus:**
  `src/repl/commands.rs::handle_disasm`.
- **Against the spec:** a defect against REPL §3.10. Its leading `MUST`
  covers every introspection command, and `/info` prints `m.c/run` for the
  user to paste back. The bullet list naming six commands omits `/clif`,
  `/disasm`, `/sexp` and `/ast`; the leading sentence already decides them, so
  this is a `spec` tidy, not a ruling.
- **Severity: low.** A refusal with a workaround (`/mod`), no wrong output and
  no memory hazard.
- **Record repair:** §27.9 reports `/disasm m.c/run` printing 9 instructions.
  This binary cannot produce that from `user`, and the handler predates the
  reading, so the reading came through `/mod m.c`. Condition 44's mechanism
  and its control do not depend on the spelling. Its subject keeps `test`'s
  `/mod m.c`, then `/disasm run`, until condition 46 is fixed.
- **Not allocated:** from `user`, `/clif aa` on an imported bare `aa` reports
  no CLIF while `/info aa` answers. §3.10 requires the imported bare form only
  of `/sig` and `/info`, so this is a usability finding for `spec`, not a
  defect.

#### 46. C-DISASM-QUALIFIED: `/disasm` resolves a module-qualified name (lead 2)

REPL §3.10 and the §3.1 `/disasm` row. **Acceptance evidence**, for `test`.
Expected red. It goes in `tests/repl_introspection.rs`.

- **Wrong implementations it must reject:**
  1. the code looked up in the current module under the raw spelling (today);
  2. the qualifier stripped and the bare name looked up in the current module,
     which shows `user`'s `aa` for `one/aa`;
  3. a qualifier honoured only when it names the current module.
- **Fixture:** as above, with `user`'s `aa` differing from `one`'s, which
  rejects wrong implementation 2.
- **Clauses**, in one session:
  1. from `user`, `/disasm one/aa` prints instruction lines identical to
     those `/disasm aa` prints after `/mod one`;
  2. from `user`, `/disasm user/aa` prints instruction lines identical to
     those of `/disasm aa`.
  Addresses are part of each line; the code is the same live code, so they
  match.
- **Control:** `/disasm aa` from `user`, and `/clif one/aa` from `user`.
  Both are green today.
- **`// defect:`** `class=wrong-scope-lookup
  locus=src/repl/commands.rs::handle_disasm found=S126 owner=/dev`.

#### Disposition and handoffs

**Status:** conditions 45 and 46 are fixed in source and their subjects are
green (§28.2).

| To | Item |
|---|---|
| `test` | Conditions 45 and 46, each a subject and a control, the subjects red; return the reds' messages |
| `arch` | Lead 1's repair: per-function CLIF and code size from `compile_to_module`, a `cranelisp-backend` public-API change |
| `design`(int) | The single writer of binary design §6.2 records per-function values; whether to stop recording a summed size against several members in the interim |
| `dev`(`src/`) | Condition 46's fix, with a module row on `handle_disasm`'s resolved symbol; it needs no `arch` gate |
| `spec` | REPL §3.10's command list omits `/clif`, `/disasm`, `/sexp` and `/ast`; whether the imported-bare rule extends to `/clif` and `/disasm` |
| `sprint` | (1) Lead 1 is a medium-severity defect needing `arch`; the user decides fix-now or carry once condition 45 is red. (2) Lead 2 is low-severity and its fix is local to `src/`. (3) The `aggregate-as-member` class goes into `tests/AGENTS.md`. (4) After the cells land, `qa` sets the bands of the `/clif` and `/disasm` rows in the REPL command inventory, outside the files of this brief |

## 28. Severity grades and the carry table (2026-12-03)

**Every red in the checkpoint set is graded, per defect, on the user's A–D
scale ([method, *Severity*](../../sprints/METHOD.md#delivery-principles)).
No carried defect is attributed to the focus module, `cranelisp-primitives`
with `cranelisp-intrinsics`. Fourteen defects on 75 cells are carried: four
A, five B and five C, all in `cranelisp-typecheck` except 1018 in
`cranelisp-platform`. The five defects fixed in Phase 5 are graded too: two
A and three C.**

Read without a run: the defect records cited per row; the failing set of
§25.2 and §27.8; the `// defect:` lines of the cells. Grades follow the
intake rules of the [plan](PLAN.md#defect-intake-and-severity). They
supersede the free-text severities of §27.8 to §27.10 ("medium", "low").

### 28.1 Carried defects

| Defect | Cells | Grade | Module | Reason, from the record |
|---|---|---|---|---|
| 1067 | 2 | **A** | `cranelisp-typecheck` | The compiler aborts on a legal program: inference recursion exhausts the worker stack at about 57 nested applications, and at quoted depth 14 (§3) |
| 1071 | 7 | **A** | `cranelisp-typecheck`, provisional | An imported parametric implementation's instance calls through an empty slot: signal 11 in six cells, a refused link in the seventh ([S124 register](s124-evidence-delta.md#1415-defects-carried-by-failing-tests)) |
| 1076 | 15 | **A** | `cranelisp-typecheck` | Dispatch selects on the first argument, not the `self` position: signal 11 (subject c), a wrong value (b), refusals (a, d, e) (S124 register) |
| 1103 | 6 | **A** | `cranelisp-typecheck` | A user trait spelled `Num`, `Eq`, `Ord` or `Display` has its body replaced by a primitive: a wrong value in every mode, with no diagnostic (S124 register) |
| 1074 | 6 | **B** | `cranelisp-typecheck`, provisional | An implementation body's call to a multi-signature function of its own cluster is refused, in files and at the REPL. Only the REPL has a recorded workaround, an earlier turn (S124 register) |
| 1075 | 9 | **B** | `cranelisp-typecheck` | Selecting a polymorphic function from a spelling with several candidates is refused at codegen as undefined. No workaround is recorded (S124 register) |
| 1104 | 3 | **B** | `cranelisp-typecheck`, provisional as to the site | The built-in `Vec` cannot be an implementation target, applied or as a constructor, so no trait reaches the built-in collection (S124 register) |
| T-NARROW | 3 | **B** | `cranelisp-typecheck`, provisional | A file's `Int` use of a constrained function narrows its scheme, so a legal `Float` use is refused at the REPL and under `--run` ([S125 §17.3](s125-evidence-delta.md#173-constrained_clause_nonoverlapping_arity_dispatches_two_instantiations-repl_cached-leg-a-pre-existing-typecheck-defect-newly-exposed)) |
| 1018 | 5 | **B** | `cranelisp-platform` | Programs are correct. Frees made inside the platform crate bypass the host ledger: `CRANELISP_ALLOC_PARITY` aborts a conforming program, `RC_STATS`, `/mem` and balance cells under-count, the debug live set keeps a freed address, and quarantine and scrub are skipped (§2) |
| 1073 | 2 | **C** | `cranelisp-typecheck`, provisional | A program that must be a type error is refused at codegen, naming an internal symbol. The refusal is right and the diagnostic is wrong (S124 register) |
| 1080 | 4 | **C** | `cranelisp-typecheck`, provisional | A return-annotation mismatch is refused at the right site with the right types, in exchanged roles (S124 register) |
| 1082 | 4 | **C** | `cranelisp-typecheck`, provisional | A reference through a module alias is reported against the alias in three cells, and refused in one REPL order; the module's own name and the other order work (S124 register) |
| 1097 | 3 | **C** | `cranelisp-typecheck` | An unimported bare primitive type in a trait signature is accepted. Nothing runs wrongly; a program that relies on it breaks when the rule is enforced (S124 register) |
| T-0985 | 6 | **C** | `cranelisp-typecheck` | A user type spelled `Float` is refused as a type constructor; the same file with the type renamed runs ([S125 §6](s125-evidence-delta.md#6-the-settled-delta-for-test-w1)) |

### 28.2 Defects fixed in Phase 5

The user ruled these fixed now. All five are fixed in source, and every
subject cell below is green. The grades record what each defect was.

| Defect | Subject cells, now green | Grade | Module | Reason |
|---|---|---|---|---|
| R-MACRO-WARM | `cache::s126_macro_warm_cross_module_expansion`, `…_transitive_cross_module_expansion` | **A** | `src/` (entered at `design`(int) §7.1) | The compiler ended on `SIGSEGV` on a conforming program, every warm launch, in every mode (§27.8) |
| Condition 45 | `repl_introspection::s126_intro_per_fn_neg_no_batch_aggregate` | **A** | `src/`, with a `cranelisp-backend` public-API change | Every member of a multi-function compile reported the whole compile, and `/disasm` read past a function's end into an adjacent `rw-p` mapping. Per-function artifacts now reach the one writer, `src/code_facts.rs::record_installed_code`, and the one read, `src/code_facts.rs::read_owner_code`, refuses a piece whose address is not its target's live slot (§27.10) |
| Condition 43 | `trace::s126_clif_current_neg_no_superseded_recompile` | **C** | `src/` | `/clif` and the recorded size showed the first compile after the drain's recompile (§27.9) |
| Condition 44 | `trace::s126_disasm_whole_neg_not_truncated_at_inline_literal`, aarch64 only | **C** | `cranelisp-backend` | `/disasm` stopped at the first inline literal (§27.9) |
| Condition 46 | `repl_introspection::s126_disasm_qualified_neg_no_wrong_scope` | **C** | `src/` | A qualified `/disasm` refused (§27.10) |

Condition 45's API change landed, so §27.10's interim is not needed.
`qa` confirms the set against the next full run after `review`.

### 28.3 The carry table

The checkpoint set, now that R-MACRO-WARM and conditions 43 to 46 are fixed:
75 failing cells, 70 typecheck carries and 5 for 1018. Each cell is
defects / failing cells.

| Module | A | B | C | D | Total |
|---|---|---|---|---|---|
| `cranelisp-typecheck` | 4 / 30 | 4 / 21 | 5 / 19 | 0 / 0 | 13 / 70 |
| `cranelisp-platform` | 0 / 0 | 1 / 5 | 0 / 0 | 0 / 0 | 1 / 5 |
| `cranelisp-primitives`, `cranelisp-intrinsics` (focus) | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| **Total** | **4 / 30** | **5 / 26** | **5 / 19** | **0 / 0** | **14 / 75** |

### 28.4 The focus module

- **No carried defect is attributed to the focus module,** so the no-carry
  rule removes nothing from the table.
- **1018 sits at the focus boundary.** The free is made in
  `cranelisp-platform`'s `CLHeap::dec_rc`, which is where it is attributed.
  The ledger it blinds is `cranelisp-intrinsics`'s. `arch`'s open choice
  (§2.3) decides where the repair lands: a third host callback changes the
  intrinsics side of the ABI; redefining the ledger changes the cells. The
  user may treat 1018 as in focus. Neither reading makes it an A.
- **Provisional attributions that could move:** 1071's cells return to `qa`
  for the backend and `src/` if `dev`(typecheck)'s probe refutes the
  hypothesis; 1082's REPL-order cell names a reader in `src/`. Neither
  candidate is the focus module, but a move to `src/` would break the
  settling target's "none to `src/`".
- **A correction to §27.9's handoff:** condition 43 is attributed to `src/`,
  not to the focus module. It is scheduled under the settling target's `src/`
  clause and the user's fix list.
- **1067's two further sites,** the binary's expander and the frontend's
  builder (§3.2), hold no cell. They are not in the table.

### 28.5 Handoffs

| To | Item |
|---|---|
| `sprint` | The carry table of §28.3 for the checkpoint: 14 defects on 75 cells, 4 A, 5 B, 5 C, none in the focus module. 1018's focus-boundary reading (§28.4) is for the user. The A grades (1067, 1071, 1076, 1103) are typecheck's, for the S127 focus |
| `test` | None. A future `// defect:` line needs no grade field; the grade lives in the intake record |

### 28.6 Addendum: the Phase 5 checkpoint run, doctests and the band (2026-12-03)

#### The run

- **8,854 run, 8,779 passed, 75 failed, 1 skipped, 310 s.** No test timed out
  and no test binary ended on a signal. Four tests were slow, all in
  `stdlib_conformance` or `user_samples`. The tree held all of Phase 5,
  uncommitted, including PF-1 with private fields.
- **The 75 equal §28.3, traced by name.** Each red's `// defect:` line or
  record names its defect, and the per-defect counts equal §28.1:
  1067 (2), 1071 (7), 1073 (2), 1074 (6), 1075 (9, three of them
  `spec_10_io::s124_1065_prelude_bind_*`), 1076 (15), 1080 (4), 1082 (4),
  1097 (3), 1103 (6), 1104 (3), T-0985 (6), T-NARROW (3), and 1018 (5). By
  binary the set is §25.2's, without `citation_drift` and
  `public_api_relocations`. No red is a regression.
- **`dev`'s green claims of §28.2 hold.** Both R-MACRO-WARM cells and the
  subjects of conditions 43 to 46 passed, with their controls. Condition 44's
  cells ran because the host is aarch64. `citation_drift` and all five
  `public_api_relocations` cells passed, so PF-1's regenerated backend
  baseline matches the source.
- `sudoku_warm_serial_solve_retains_nothing` still carries its historical
  FIXME 0917 `// defect:` line, as §8's handoff to `test` recorded. The red is
  1018's (§1.3). This is not a gap in this reconciliation.

#### Intake: the backend doctests

`cargo test --doc --workspace --no-fail-fast` ran once, in 4 s on a warm build:
one passed, one failed and five were ignored.

- **The passing doctest** is `FunctionArtifacts`'s `compile_fail,E0616`: a
  caller outside the crate cannot write `code_size`, which `produce_disasm`'s
  `# Safety` note relies on. `qa` proved the pattern detects in a scratch
  crate. A private field passes. A public field fails, and so does a different
  error code.
- **The failing doctest** is `vec_codegen.rs`, line 873, on
  `emit_vec_rc_dec_with_drop`. It is an indented pseudocode block in a doc
  comment, which rustdoc compiles as Rust. It entered in S60 (`7e59df02`).
  Phase 5 edited two of its lines but did not cause the failure.
  - **Grade D** and module `cranelisp-backend`, owner `dev`(backend). Every
    fact in it is correct, and the compiler and the suite do not run it. It
    makes `cargo test --doc` fail for every user.
  - **Focus flag:** no.
  - **Repair:** fence the block as `text`. This is a one-line edit in the
    module's sources, and it needs no cell.
- **Doctests do not join the suite.** [PLAN, *Strategy*](PLAN.md#strategy--two-tiers-no-middle)
  records the rule.
  - The doctest's risk is a caller outside the crate gaining write access to
    `code_size`. That already fails a suite cell:
    `crates/cranelisp-backend/public-api.txt` lists public fields and methods,
    so a public field, setter or constructor adds a line, and
    `public_api_relocations` fails. That change is also behind `arch`'s gate.
  - nextest cannot run doctests. Adding them would need a test that shells out
    to Cargo, which [tests guidance](../AGENTS.md#--link--platform-prerequisites-nextest-setup-script)
    forbids, or a second gate command. Either one buys no observation that the
    baseline does not already make.
  - Rustdoc examples stay documentation, and no condition cites them as
    evidence.

#### Band

REPL §3.1 now bands the two rows:

- **`/clif`:** `Tested+Neg` with the redefinition pair and conditions 43 and
  45.
- **`/disasm`:** `Tested+Neg` with conditions 44, 45 and 46.
  - Its limit is stated in the row: no e2e cell runs `/disasm` after a
    redefinition or recompile.
  - That clause rests on the one writer, `record_installed_code`, and on
    `dev`'s module row `a_stale_piece_is_refused_by_every_command`.
  - §27.9's falsifier for a short recompile is superseded. Under PF-1, a
    record whose address is not the live slot is refused, not read.

#### Checkpoint summary

**Carries:** 14 defects on 75 cells, as §28.3 states, by grade and by module.

| Module | A | B | C | D | Total |
|---|---|---|---|---|---|
| `cranelisp-typecheck` | 4 / 30 | 4 / 21 | 5 / 19 | 0 / 0 | 13 / 70 |
| `cranelisp-platform` | 0 / 0 | 1 / 5 | 0 / 0 | 0 / 0 | 1 / 5 |
| Focus module | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| **Total** | **4 / 30** | **5 / 26** | **5 / 19** | **0 / 0** | **14 / 75** |

- **Fixed in Phase 5:** five defects, two A and three C (§28.2).
- **Outside the failing set:** the doctest is one D defect in
  `cranelisp-backend`. It has no cell, and none is owed.

**Residuals:**

| Id | Disposition |
|---|---|
| P5-1, P5-2 | Registered as [unobserved release hosts](risks.md#unobserved-release-hosts-standing-since-s126) |
| P5-3, P5-20, P5-21 | Dropped by the user's decision |
| P5-4, P5-6, P5-11 to P5-16, P5-19 | Closed (§27.8) |
| P5-5 | Resolved by the user's ruling: condition 43's defect, fixed |
| P5-7 | Kept: not constructible, with its falsifier (§27.4) |
| P5-8, P5-9, P5-10, P5-17, P5-18 | Kept, as §25.9 and §26.9 state them |
| R-MACRO-WARM | Fixed under the user's fix-now ruling |

#### Handoffs

| To | Item |
|---|---|
| `sprint` | (1) The run reconciles: 75 reds, all carried, no regression, and every Phase 5 fix is green. (2) The doctest repair for `dev`(backend), grade D, needs no cell. Schedule it at the user's choice; it does not block the checkpoint |
| `dev`(backend) | Fence the pseudocode block on `emit_vec_rc_dec_with_drop` as `text` |

## 29. Intake: a name qualified with its own module reaches that module's imports (2026-12-03)

**Confirmed, and wider than the lead. A module-qualified name that names the
current module resolves to the current module's whole bare-scope candidate
set, imports included. So when a module defines `f` and also imports `m/f`,
`user/f` names both. This happens in the shared resolver in `cranelisp-types`, <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
not in the REPL. Program code is refused as well as introspection: `(user/f 2)`
fails in the REPL and under `--run`. Defect, grade C, module
`cranelisp-types`, not in the focus module. No ruling is needed.**

Read: [REPL §3.10](../../repl/spec/03-slash-commands.md#310-module-qualified-arguments-to-introspection-commands-s102);
[language spec](../../spec/08-modules.md) §8.6.1, §8.6.4, §8.6.5 rule 1 and
§8.6.6; `resolve_qualified_candidates` and `resolve_candidates_with_prelude`
in `crates/cranelisp-types/src/resolve.rs`; `resolve_candidates` in
`src/repl/mod.rs`; the S113 ruling recorded in
`tests/qualified_self_reference_mc_x3.rs`. Probes: the debug binary, newer than
every `.rs` under `src/` and `crates/`, on aarch64 Linux. Each probe ran in a
fresh scratch directory with no prelude and `--no-cache`. No suite was run.

### 29.1 Reproduction and controls

`m.cl` defines `f` as `(add-i64 n 1)`. The subject session in `user` runs
`(import [m [f]])`, then defines its own `f` as `(mul-i64 n 9)`.

| Input, from `user` | Subject: local `f` and imported `m/f` | Control |
|---|---|---|
| `(user/f 2)` | `ambiguous bare name 'f'; surviving declarations: m/f, user/f` | Without the import: `18` |
| `--run`, `prog.cl` with `main` returning `(pure (prog/f 2))` | The same refusal, exit 1 | Without the import: exit 18. With `m/f` written instead: no error |
| `/sig user/f` | Two lines, `m/f` and `user/f` | Without the import: one line | <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
| `/clif user/f` | Refused; offers `/clif :(Fn [primitives/Int] primitives/Int) user/f` | Without the import: `user`'s CLIF |
| That offered line, pasted | Refused again, offering the same two lines | `/clif :(…) m/f` pasted: `m`'s CLIF |
| `/disasm user/f` and its offered line | Refused, as for `/clif` | — |
| `(m/f 2)` | `3` | — |
| `(f 2)` | Ambiguous, as §8.6.5 requires | — |

**The control that isolates the cause.** `j.cl` defines `f` and also imports
`k/f`. The spelling `j/f` is the same in both rows below, and only the current
module differs:

- From `user`, `/sig j/f` and `(j/f 2)` reach `j`'s `f` alone.
- After `/mod j`, `/sig j/f` lists `j/f` and `k/f`, and `(j/f 2)` is refused
  as ambiguous.

**Mechanism, at its seam.** When the qualifier names the current module,
`resolve_qualified_candidates` returns `resolve_unqualified_candidates` over
the caller's first-hop view with `public_only` false. That is the bare spelling's
candidate set, private import exposures included. For any other module, the
function admits only public exposures, so `j`'s private import of `k/f` drops
out. Both `ResolutionScope::resolve` and `resolve_candidates` go through this
arm. The REPL's `resolve_candidates`, `/sig`, `/info`, `/doc`, `/clif`,
`/disasm` and the typechecker therefore all agree, and all are wrong.
*Refuted if* `/sig j/f` from `j` lists one candidate while `/sig user/f`
from `user` lists two.

**Where it entered.** The S113 ruling made a reference qualified with its own
module legal as "another spelling of the local binding". It was implemented as
"the bare name", which was the same thing while a spelling could have only one
candidate. The candidate-set walk in S121 (`992cb595`) kept that delegation,
but under §8.6.4 a local definition and an import may now share a spelling. The
lead's attribution to `src/` does not stand, because `src/repl/mod.rs` passes the
spelling through unchanged.

### 29.2 Classification

- **Defect, not a spec question.** §8.6.5 rule 1: a canonical
  module-qualified name `home/name` selects that declaration directly. `user`
  is the terminal home of `user/f` and not of `m/f`. §8.6.1 says a qualified <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
  name bypasses layer 2, the module scope where imports live. The S113 ruling
  names "the local binding". All three decide the case, and REPL §3.10
  requires the printed `user/f` to paste back. <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
- **Class:** `wrong-scope-lookup`. A qualified name is looked up in the
  module's bare scope, when it should be looked up as a qualification target.
  The face is `wrong-reject`.
- **Grade C.** A conforming program is refused at compile time, with a located
  but misleading diagnostic, which calls a qualified spelling "bare". There is
  no crash and no wrong value. Renaming the import, as in
  `(import [m [(f mf)]])`, is a workaround and was verified. When the two
  candidates have the same type, no spelling inside the module reaches the
  local definition without that rename.
- **Module:** `cranelisp-types`, at
  `crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates`.
  **Focus:** no. The focus is `cranelisp-primitives` with
  `cranelisp-intrinsics`.
- **Not in the cell, routed to `spec`.** Suppose the module *exports* `m/f`
  and also defines `f`. `user/f` then lists both, the same as in the import <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
  case. Rule 1's first sentence selects `user`'s own `f`. Its second sentence,
  "a qualifier that names a re-exporting module … is not canonical enough",
  can be read the other way. `qa` reads the first sentence as deciding the
  case, because `user/f` is the canonical identity of exactly one terminal. <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
  The wording should still say so. Separately, when `user` only imports `f`,
  `user/f` reaches `m/f` today. This condition neither requires that nor <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
  forbids it.
- **Prelude collisions are unaffected, read from source and not observed.**
  The own-module arm does not union prelude candidates.

### 47. C-QUAL-OWN-HOME: a name qualified with its own module selects that module's declaration

[Language spec](../../spec/08-modules.md) §8.6.5 rule 1 and §8.6.1;
[REPL §3.10](../../repl/spec/03-slash-commands.md#310-module-qualified-arguments-to-introspection-commands-s102).
**Acceptance evidence**, for `test`. Expected red.

The language legs go beside the MC-X3 family in
`tests/qualified_self_reference_mc_x3.rs`, and the introspection legs go in
`tests/repl_introspection.rs`.

- **Risk:** a module cannot name its own definition by its canonical name once
  it imports the same spelling. Every introspection refusal for that name
  offers a line that is refused again, which breaks §3.10's paste loop.
- **Wrong implementations it must reject:**
  1. the own-module qualified spelling given the bare candidate set (today);
  2. a fix in the REPL alone, filtering `src/` candidates while program code
     is still refused, or the reverse;
  3. one candidate chosen by order. `m/f` sorts first, so the values differ;
  4. the local definition made to shadow the import for the *bare* spelling
     as well, which §8.6.4 forbids;
  5. own-module qualification moved to the committed tables, which loses the
     staging view the S113 fix needs: a file's `main` references `prog/f`
     inside the same cluster.
- **Fixture:** `m.cl` as in §29.1. `user`'s `f` is `(mul-i64 n 9)`, so `user`'s
  `f` gives 18 for 2 and `m`'s gives 3. The two have the same type, so no
  annotation can separate them. No prelude.
- **Clauses:**
  1. REPL: `(user/f 2)` prints `:primitives/Int 18`.
  2. `--run`, in `prog.cl` (import `m [f]`, define `f`, `main` returns
     `(pure (prog/f 2))`): exit 18 and no diagnostic.
  3. `/sig user/f` prints exactly one line, naming `user/f`. <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
  4. `/clif user/f` prints exactly one `function` header, and its body holds
     `iconst.i64 9`.
  5. `/clif f` still refuses and lists two lines. Each line, pasted, prints
     exactly one `function` header: `iconst.i64 9` for `user/f` and <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
     `iconst.i64 1` for `m/f`.
  6. `/disasm user/f` prints instructions containing exactly one `ret`, with
     no `names several definitions`.
  7. **Negative:** `(f 2)` is still refused as ambiguous, naming `m/f` and
     `user/f`. <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
- **Controls, green today:** the same session without the import, where
  clauses 1 to 4 hold; from `user`, `(j/f 2)` on the §29.1 `j.cl` gives
  `j`'s value; `(m/f 2)` gives `3`.
- **`// defect:`** `class=wrong-scope-lookup
  locus=crates/cranelisp-types/src/resolve.rs::resolve_qualified_candidates
  found=S126 owner=/dev`.

**Module evidence, for `dev`(types).** One row in
`crates/cranelisp-types/src/resolve/tests.rs`. Build a current module that
holds a local `f` and a private import exposure of `m/f`. Then:

- `ResolutionScope::resolve_candidates("cur/f")` returns exactly the local
  canonical;
- `resolve("cur/f")` returns it without `Ambiguous`;
- bare `"f"` still returns both.

The row must run against the first-hop view with the local `f` staged and not
yet committed, which keeps the S113 property. No public-API delta is
expected, and `public-api.txt` should not change. `cranelisp-types` is `arch`'s
crate, so `arch` confirms the change before `dev` starts. The rustdoc on
`resolve_candidates_with_prelude` should state the own-module rule.

### 29.3 Handoffs

| To | Item |
|---|---|
| `sprint` | A grade C defect outside the focus module. Fix it now or carry it on condition 47's red, at the user's choice. The fix is local to one private function |
| `test` | Condition 47: subject clauses 1 to 7 and the controls. Return the reds' messages |
| `arch` | Confirm that the own-module qualified arm of `cranelisp-types` may select by terminal home, with no public-API delta, before `dev`(types) starts |
| `dev`(types) | The fix and the module row of §47, once `arch` confirms |
| `spec` | §8.6.5 rule 1: state that a qualifier naming the terminal home selects that home's declaration even when the module also re-exports the spelling. Optionally, also state whether `cur/f` reaches a privately imported `f` |

## 30. Phase 6b: turn latency, the hard puzzle, ACT-1114, three leads and the band (2026-12-03)

**Turn latency is measured in three cases, with no target. The hard puzzle's
slowdown, from about 8 s to about 23 s, is the accepted cost of the robust
primitives' `Option` results: the S125 compiler runs the S126-shaped source as
slowly and allocates the same. ACT-1114 is met on substance, but its census
should be retargeted before closure. One new intake, grade C, outside the
focus module. No other new defect.**

Read: the binary built from the working tree (debug, newer than every source);
a release build of the working tree; binaries built from `77103eb0`
(2026-11-20) and `cfb2eae1` (the checkpoint), each from `git archive` in a
scratch directory, with every file's modification time reset so that no
stale build output was reused. All runs were made on aarch64 Linux, in an
OrbStack virtual machine with 14 cores and 31 GB, in scratch directories.
Unrelated processes, a database server and a browser test run from
another project, kept the one-minute load average between 5 and 14
throughout. The figures are single-shot orders of magnitude, not a benchmark.
One focused nextest run read the band's cells (§30.7). No full suite was run.

### 30.1 Turn latency, for the user to set targets (REPL §7.2)

**Method.**

- A driver writes one line to the REPL's standard input and times, on a
  monotonic clock, until the next primary prompt. The prompt follows the
  displayed result directly. The driver discards no turn and repeats none.
- Each cell is a fresh process in a fresh copy of a template project. The
  project holds `m.cl` (one definition) and the exemplar's `grid`, `solver`,
  `form` and `html`. `user.cl` is removed before each process, because the
  REPL writes an `import` there that a later session would load at startup.
- The default stdlib prelude is used. Parallel evaluation stays on. No
  statistics or trace variable is set.
- Every cell first runs `(+ 1 2)`, then waits either 0 s or 3 s at the prompt,
  then runs the measured turn, then `(+ 9 10)`.
- "From source" means the cache holds only the prelude. "From the cache" means
  the cache holds every module.

**Results, in milliseconds.** A range covers the 0 s and 3 s waits and any
repeat. Release figures come from a release build of the same tree.

| Case | Measured turn | Modules the turn loads | Debug | Release |
|---|---|---|---|---|
| Loads nothing | `(+ 3 4)` | none | 15–19 | 6–10 |
| New module from source | `(m/f 2)` | `m`, 1 definition | 39–59 | 20–21 |
| | `(num.int/abs -3)` | `num.int` and its test module, 63 lines | 140–153 | 46–50 |
| | `(solver/digit-string 5)` or `(import [solver [solve]])` | 6 modules, about 1,100 lines | 1,080–1,230 | 282–294 |
| New module from the cache | `(m/f 2)` | `m` | 24–26 idle; up to 108 just after startup | 10–25 |
| | `(num.int/abs -3)` | as above | 27–28 idle; up to 148 just after startup | 12–31 |
| | `(solver/digit-string 5)` | 6 modules | 200–288 | 39–56 |

Startup to the first prompt took 0.70 s with a warm cache and 1.6–1.7 s with
none in debug. In release it took 0.12 s and 0.40 s.

**Two observations bear on the targets.**

- **A cache load just after startup costs more.** In debug, the first load
  from the cache within about a second of the prompt took 92 to 148 ms. After
  3 s idle, the same load took 24 to 28 ms. Startup work continues after the
  prompt appears, and an early load waits for it. In release the difference
  is about 15 ms.
- **An `import` from the cache returns before its load is complete.** In
  debug, `(import [solver [solve]])` from the cache returned in 85 to 168 ms.
  The next turn, `(+ 9 10)`, then took 118 to 127 ms where it normally takes
  about 17. After 3 s idle, the next turn took 31 to 35 ms. A qualified call
  that needs the module waits for the whole load: 200 to 288 ms. The cost is
  real either way, so a target for this case should be set against the
  qualified-call figure. This is not a §7.2 nonconformance: the next turn
  waits, as the rule requires.

The 2,000 ms cell, `tests/build_confidence.rs::perf_simple_eval_latency_under_2000ms`,
stays a coarse guard. No cell measures the three cases, because no target
exists yet to measure against.

### 30.2 The hard puzzle: accepted cost of `Option` results, not a regression

**Verdict.** The slowdown is real; it is not a difference in measurement.
It enters with the robust-primitives change (row RP-1), whose `vec-get` and
`vec-set` return `Option`, and every `Some` is a heap node. That design is
approved (§19), and [ACT-1121](../../sprints/actions/ACT-1121-release-tier-option-cost.md)
holds its release-tier cost for `arch`. The compiler did not regress.

**The method** is the exemplar plan's (warm, serial with
`CRANELISP_NO_LENIENT=1`, debug, single shot). The entry is a one-line `main`
calling `solver/test-hard-puzzle`, and allocations come from a separate
`CRANELISP_RC_STATS=1` run.

| Binary | Sources | Wall | Allocations | Bytes allocated |
|---|---|---|---|---|
| `77103eb0` (2026-11-20) | its own exemplar and stdlib | 8.3 s | — | — |
| `cfb2eae1` (checkpoint) | its own exemplar and stdlib | 8.3 s | 6,723,412 | 217,660,112 |
| `cfb2eae1` (checkpoint) | **the S126 exemplar and stdlib**, with `vec-get`/`vec-set` shimmed to return `Option` | 20.8 s | 20,561,203 | 660,469,424 |
| Working tree | its own exemplar and stdlib | 23.0 s; 20.7 s repeated | 20,561,418 | 660,477,067 |
| Working tree | as above, `row-of` without recursion | 19.9 s | — | — |

- **The plan's "about 7 s" (2026-11-20) reproduces as 8.3 s** on that day's
  binary. The 2.8-fold change is not a measurement artifact.
- **The control that isolates the cause.** On the checkpoint binary, the
  S126-shaped sources reproduce the working tree's figures: 20,561,203
  allocations against 20,561,418, and the same wall time within the noise.
  Only the compiler differs between those two rows. *Refuted if* the checkpoint
  binary ran the S126-shaped source near 8 s.
- **The mechanism, at its seam.** A loop of 1,000 extra `vec-get` calls adds
  exactly 1,000 allocations and 32,000 bytes (`RC_STATS`). The hard puzzle's
  13,838,006 extra allocations account for 442,816,955 extra bytes, also
  32 bytes each, so every extra allocation is consistent with a `Some` node.
  ACT-1121 calls the node 16 bytes; `RC_STATS` counts 32 with its header.
- **The exemplar's own change is minor.** `row-of` now counts rows
  recursively, to avoid the `Option` of `quot`. Replacing it with a
  comparison chain saved about 1 s, inside the run-to-run noise.

Grade: none. This is not a defect. Module: none. The exemplar plan's
record (`Option` cost as a design decision) stands.

### 30.3 ACT-1114: met on substance; retarget the census before closing

**Verdict.** Narrow ACT-1114 to one remaining step, and close it in this
sprint once that step lands. Do not carry it.

- **Clause 1, "no ADT offset is defined in primitives": met.** Read in
  source: the only memory addressing in primitives' production code is in
  `crates/cranelisp-primitives/src/adt.rs`, at `HeapAdt::TAG_OFFSET` and
  `HeapAdt::field_offset`. No other production file uses `.add(`,
  `.offset(`, `.field(` or a pointer cast to address memory. The two casts in
  `declaration_macro.rs` take a function's address, not memory.
- **Clause 2, "the census or a named residual covers the module": met only
  nominally.** `crates/cranelisp-primitives/src/abi_facts/tests.rs::adt_layout_is_taken_only_from_heap_adt`
  fires on a planted `OFFSET:` and is silent when it is absent (`dev`'s
  detection proof). It misses an abbreviated, spaced or lowercase constant,
  and literal arithmetic, which is the likeliest copy. The census keys on how
  an offset is *named*, and a copy need not be named at all.
- **Why the narrowing is the right control.** A local offset only does harm
  when it is used to address memory. So the census should pin the addressing
  operations, which every spelling must pass through, to `adt.rs`: `.add(`,
  `.offset(`, `byte_add`, `.field(`, `ptr::read`, `ptr::write`, and
  `as *const`/`as *mut` used as a dereference. Its `alloc_with_rc(` row
  already pins allocation. This is one test edit in the focus module.
- **Residual if it is not done:** a primitives offset copied without one of
  the four named tokens would go unnoticed until `HeapAdt` changes. The
  macro and marshalling cells would then fail. Detection would still come,
  but late.
- **Completion:** the retargeted census fails on a planted `.add(16)` in
  `marshal.rs` and is silent once the plant is removed. Then close ACT-1114,
  and record the census's scope in `design/primitives/primitives.md` §2.4.

### 30.4 Lead from `training`: `Int` and `Float` in one program, refused in batch

**Classification: a known guard. It is T-NARROW (grade B, `cranelisp-typecheck`),
in a second form that its cells do not reach. One cell is owed. The probes
also found one new intake.**

Fixture: `/tmp/cranelisp-training-s126-ktinomb7/two-types.cl`, with a user
trait `Show` implemented for `Int` and `Float`, and `describe-any` calling
`show`. Probes run `--run --no-cache` with the examples-local prelude.

| Variant | Result |
|---|---|
| `main` calls `describe-any` at `Int` and at `Float` (the lead) | Refused: `expected primitives/Int, got primitives/Float` |
| The same, but `describe-any` is in an imported module | Runs |
| The same, but `describe-any` is annotated `[:a v]` | Refused, as in the lead |
| `int-use` calls it at `Int`; `main` calls it at `Float` (the T-NARROW form) | Refused, as in the lead |
| Only `Float` uses | Runs |
| An unconstrained `idt` used at `Int` and `String` in one definition | Runs |
| The REPL, one definition per turn | Runs (`training`'s control) |

- **Mechanism, at its seam.** With the file's definitions and an `Int` caller
  in `user.cl`, `/sig describe-any` prints `(Fn [primitives/Int]
  primitives/Int)`. Without that caller, it prints a polymorphic type. So a
  constrained definition in the file's cluster takes its callers' types
  before it is generalised. This is T-NARROW's provisional locus. *Refuted
  if* moving the callers out of the cluster still narrowed the scheme. It
  does not: the imported-module variant runs.
- **Why a cell is owed.** T-NARROW's cells put the narrowing use in a
  different definition. A fix that gave each calling *definition* one
  instantiation would turn them green and still refuse the lead. One cell
  beside T-NARROW, `--run` and REPL-loaded-file legs, rejects that fix: one
  definition uses the file's constrained function at `Int` and at `Float`.
  The control is the same program with the function in an imported module.
  It is `test`'s, with the `// defect:` line of T-NARROW's cells.

**New intake: a file-defined constrained function displays without its
constraint.** Loaded from `user.cl`, `(defn add2 [a b] (+ a b))` shows as
`:(Fn [a a] a) user/add2`. Entered as a turn, the same definition shows
`:(Fn [:num.num/Num a :num.num/Num a] a)`. A user trait behaves the same way.
The bound is still enforced: the file-loaded `describe-any` refuses `String`
and `Bool` with `no impl of trait`.

- **Grade C.** The displayed type is a different type, not a format, and the
  REPL's self-documentation depends on it. Nothing runs wrongly. Defining the
  function at the prompt shows the true type, which is the workaround.
- **Module:** provisional. Both paths use one renderer, so the scheme recorded
  for a file-cluster definition differs from the scheme recorded for a turn.
  That points to `cranelisp-typecheck`'s cluster generalisation, which may share
  T-NARROW's root, or to the `src/` file-load path that records it. The probe
  that decides: compare the published `Scheme` of `add2` after a file load and
  after a turn. **Focus:** no.
- **Not already known.** `tests/multi_sig_variant_display_constraint_drop.rs`
  pins a different path, the per-variant display of a multi-signature
  function. No cell pins a file-loaded single-signature function.
- **For `test`:** a narrow red with REPL [§1.4](../../repl/spec/01-display-format.md)'s
  inline-constraint format as its spec. `user.cl` defines `add2`, and
  `/sig add2` must print `:num.num/Num`. A turn-defined `add3` is the green
  control. Use `class=display-envelope-mirror` until attribution settles it.

### 30.5 Lead: `param_names` and `param_modes` arity

**Classification: not a defect. It is an authoring invariant of the focus
module with no guard, and it holds today. A module test is owed to `dev`
(primitives) now.**

- **Read in source.** All 52 declaration rows with a scheme in
  `crates/cranelisp-primitives/src/declarations.rs` have exactly as many
  `param_names` as the scheme has parameters. Most ownership summaries are
  derived from the scheme (`copy_fresh_for_type`, `uniform_for_type`). The
  four written by hand, `alias_of_zero`, `vec_get`, `vec_set` and `vec_push`,
  match their rows' arity. Nothing asserts any of this.
- **Harm if broken.** The backend takes a callable's arity from
  `param_names.len()` (`compiler/context.rs`), and so does the cache's
  summary bound (`cache/serialize.rs`). A short `param_modes` misindexes
  ownership at the consume seam. A future row with a mismatch would therefore
  give a wrong release or a refusal, an A-class face, with no diagnostic.
- **Control.** The cheapest is one unit test over the whole inventory:
  `param_names`, `param_modes` and a non-empty `param_flow` each equal the
  scheme's arity. Its detection proof is a planted short `param_names` on one
  row. The structural alternative is for the declaration macro to take names
  and types as one list. `dev` may choose it; it changes no public API.

### 30.6 Lead from `stdlib`: `trace-call-string` on a nullary call

**Recorded. A library defect, grade D, module `stdlib/` (`core.trace`), fixed
in the sprint, red first.**

- `trace-call-string` rendered a call with no arguments as `(h )`; it now
  renders `(h)`. The fix matches `SNil` before adding the separating space.
- `qa` repeated the detection reading in scratch copies of the stdlib.
  With the old line restored, `/run-tests core.trace.test` reported 7 passed
  and 3 failed, each with `expected (h) … but got (h ) …`. With the fix, 10
  passed.
- The suite runs these self-tests through
  `stdlib_conformance::s124_stdlib_selftests_core`, so no further cell is
  needed. As a stdlib defect, it is outside the e2e suite's language
  authority.

### 30.7 The band

One run of 43 cells, selected by name (the six reds are condition 47's):
`cargo nextest run --no-fail-fast -E 'test(/s126_(clif|intro|disasm|body|own_home)/) | test(/two_overload_arms_both_disassemble|a_recompiled_arms_old_artifact_is_refused/) | (binary(cranelisp) & test(/code_facts::/))'`
gave 37 passed and 6 failed. Each red fails on the clause, with `ambiguous bare
name 'f'; surviving declarations: m/f, user/f` or its `prog` form.

| Where | Band |
|---|---|
| REPL §3.1, `/clif` and `/disasm` rows | Adds the selection cells and, for `/disasm`, PF-2's module tests F and G |
| REPL §3.6, the code-size line | `Tested+Neg`: e2e for `N bytes` per member; unit rows for the total, both `?` forms and the absent line. Limit: no e2e cell reads `/info` on restored code |
| REPL §3.10, concrete-body selection | `Tested+Neg` for overloads, generic instances, imports, unmatched and non-concrete qualifiers, macros, templates, primitives and cached code. Limits: a type's refusal has no cell. A name qualified with its own module is red on condition 47 |
| REPL §7.2 | The wait has condition 30's cell; the three cases are measured in §30.1, with no cell |
| Language §8.6.5 rule 1 | The own-module case is red on condition 47; its bare-name negative and controls are green |

### 30.8 Handoffs

| To | Item |
|---|---|
| `sprint`, for the user | The latency table of §30.1, to set the three targets. The hard puzzle is accepted cost under ACT-1121; no defect (§30.2). The new intake, grade C, outside the focus module (§30.4). Condition 47 is still fix-or-carry at the user's choice (§29.3) |
| `dev`(primitives) | §30.3: retarget the ADT layout census at addressing operations, with its detection proof. §30.5: the inventory arity test, with its detection proof. Both are module evidence in the focus module |
| `design`(primitives) | §30.3: once the census lands, record its scope in §2.4, and close ACT-1114 |
| `test` | §30.4: the second T-NARROW form, and a narrow red for the display intake, with its control |

## 31. Phase 6b acceptance (2026-12-03)

**Adequate with three conditions. The suite shows 79 failures: the 75
Phase 5 carries, the three new Phase 6b repros, and one red that traces to
no defect. That red is an unsound comparison in a test, not a product
regression, and `test` must repair it before the Phase 7 checkpoint. Condition
47 is green. The focus module carries nothing. Of the five leads, one becomes a
module test owed now, one is accepted as covered, one changes attribution,
and two are new defects of grade C outside the focus module, each needing a
red.**

Read: the working tree on `cfb2eae1`, uncommitted, 542 changed paths; a fresh
debug build of every target (`cargo build --all-targets`, one warning: the
`nix` future-incompatibility note); a debug binary of `cfb2eae1` built from
`git archive` in a scratch directory, for the pre-existing checks. Probes ran in
scratch directories with `--no-cache`, and with no prelude unless named.
Host: aarch64 Linux, OrbStack.

### 31.1 The suite

`cargo nextest run --no-fail-fast`: **8,900 run, 8,821 passed, 79 failed,
1 skipped, 308 s.** No timeout or signal. Three slow cells.

- **75 carries, equal to §28.3 by name and per defect:** 1067 (2), 1071 (7),
  1073 (2), 1074 (6), 1075 (9), 1076 (15), 1080 (4), 1082 (4), 1097 (3),
  1103 (6), 1104 (3), T-0985 (6), T-NARROW (3), 1018 (5).
- **Three Phase 6b repros, red on their clauses with green controls:**
  `constrained_file_cluster_narrowing::s126_t_narrow_same_caller_int_and_float_{repl,run}`
  (T-NARROW, second form) and
  `repl_introspection::s126_file_loaded_sig_retains_inferred_constraint`
  (§31.3, lead 1).
- **One red with no defect:**
  `repl_introspection::s126_body_selection_generic_instances_neg_no_arbitrary_instance`
  (§31.3, lead 5).
- **Green, as claimed:** all eleven `s126_own_home_*` cells (condition 47)
  and all 13 of `qualified_self_reference_mc_x3`; `citation_drift`;
  `public_api_relocations`; `examples` 9/9; `user_samples` 22/22;
  `stdlib_conformance`, including the new self-tests; the exemplar
  binaries except 1018's guard.

**Carries by module and grade** (defects / failing cells). The new repros
join existing defects (T-NARROW) or add one C (lead 1):

| Module | A | B | C | D | Total |
|---|---|---|---|---|---|
| `cranelisp-typecheck` | 4 / 30 | 4 / 23 | 6 / 20 | 0 / 0 | 14 / 73 |
| `cranelisp-platform` | 0 / 0 | 1 / 5 | 0 / 0 | 0 / 0 | 1 / 5 |
| Focus: `cranelisp-primitives`, `cranelisp-intrinsics` | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| **Total** | **4 / 30** | **5 / 28** | **6 / 20** | **0 / 0** | **15 / 78** |

The display defect's module is provisional (§31.3). The instrument red is
not a carry and is not in the table.

### 31.2 Own-module qualifiers: two further defects

Both were present at `cfb2eae1`, so neither was introduced by this phase.
Both are §8.6.1 or §8.6.5 rule 1, which decide them; no ruling is needed. Both
are grade C (a conforming program is refused; renaming is the workaround),
module `cranelisp-typecheck`, not the focus module.

**A. A self-qualified dotted member is ambiguous (the lead).** `m.cl`
declares `(deftype T (MkT [:primitives/Int x]))`. `prog.cl` imports `m [T]`,
declares its own `T` the same way, and `main` returns
`(match (prog/T.MkT 4) [(MkT v) v])`.

| Run | Result |
|---|---|
| Subject, `--run` | `ambiguous name 'T' from module 'prog'; qualify one of: m/T, prog/T`, exit 1 |
| Subject, REPL (`user/T.MkT 2`) | The same refusal | <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
| Control: no import | exit 4 |
| `cfb2eae1`, subject | The same refusal |

Mechanism, read in source: `normalize_self_qualified` collapses a dotted
member to its bare spelling (arm 3, `design/typecheck/typecheck.md` §3.7),
and the bare parent `T` has two candidates. *Refuted if* a fix confined to
`cranelisp-types` turned the subject green, which would place the defect in
the dotted core's parent lookup instead. Class `wrong-scope-lookup`.

**B. A self-qualified call reaches a lexical binder.** This was found while
probing A. A `fn` parameter, `let` or `match` binder named like the module's
definition captures the qualified spelling:

```
(defn f [:primitives/Int n] :primitives/Int (primitives/mul-i64 n 9))
(defn g [:(Fn [primitives/Int] primitives/Int) f] :primitives/Int (prog/f 5))
(defn main [] (primitives/pure (g (fn [x] x))))
```

| Run | Result |
|---|---|
| Subject, `--run` | `codegen failed for g in prog: call to 'prog/f' reached codegen with no resolved_target carrier`, exit 1 |
| Subject, REPL, parameter and `let` forms | The same codegen refusal |
| Control: the binder renamed `h` | exit 45, and `:primitives/Int 45` in the REPL |
| `cfb2eae1`, subject | The same refusal |

§8.6.1: a qualified name bypasses layer 1, so `prog/f` names the module's
`f`, and 45 is required. Mechanism, read in source: arm 1 of
`normalize_self_qualified` collapses whenever `state.env` binds the member.
That covers the recursion local the S113 ruling meant, and every lexical
binder too. The reference then records no global target, and the backend's
keyed read misses. The face is `carrier-loss`; the class is
`wrong-scope-lookup` (the qualified spelling looked up in layer 1). *Refuted
if* restricting arm 1 to the definition's own recursion binding left the
subject red.

Two cells owed to `test`, each `--run` and REPL with the control above,
`// defect: … locus=crates/cranelisp-typecheck/src/checker.rs::normalize_self_qualified found=S126 owner=/dev`.

### 31.3 The five leads

| Lead | Classification | Disposition |
|---|---|---|
| 1. File-loaded `/sig` drops a same-file trait's constraint | Defect, grade C, module `cranelisp-typecheck`, provisional. **Not a display defect**: the published scheme lacks the constraint | Carried on its red. Retag the cell's class when `dev`(typecheck) confirms the seam |
| 2. `review`'s fixture-order advisory | Accepted as covered; no change required | Closed |
| 3. A self-qualified call whose arguments match only the import, now refused | Correct per §8.6.5 rule 1. Unpinned | One module test owed to `dev`(typecheck) now |
| 4. `cur/T.m` with a local and an imported `T` | Defect A of §31.2 | A red owed to `test` |
| 5. `s126_body_selection_generic_instances_neg_no_arbitrary_instance` | Test defect: its comparison is unsound. It failed again in this run | Repair owed to `test` before the checkpoint |

**Lead 1.** Fixture: trait `Combine` with one impl for `Int`, and
`(defn add2 [a b] (combine a b))`.

| Where the forms are | `/sig add2` |
|---|---|
| `user.cl`: trait, impl, `add2` (the cell) | `(Fn [a a] a)` |
| `user.cl`, with the impl after `add2` | `(Fn [a a] a)` |
| `m.cl`, loaded by `(m/add2 1 2)` | `(Fn [a a] a)` |
| `user.cl`: trait and `add2`, no impl | constraint shown |
| `m.cl` holds trait and impl; `user.cl` imports them and defines `add2` | constraint shown |
| `user.cl` holds trait and impl; `add2` at the prompt | constraint shown |
| All three forms in one REPL turn | constraint shown |

The drop needs a file-loaded module that declares the trait, implements it,
and defines the constrained function. It occurs in any module, so it is not
the `user.cl` path. The renderer is faithful: for the file-loaded `add2`,
`(add2 "a" "b")` is refused *in expansion*, at monomorphisation, while the
prompt-defined twin is refused by typecheck with the same message and no
expansion frame. So the scheme recorded at publication has no constraint, and
`display-envelope-mirror` does not describe it. Module `cranelisp-typecheck`,
provisional: the file path and the turn both call `check_forms`, but over
different cluster splits made in `src/cluster.rs`. **The probe that decides:**
a typecheck unit test that runs `check_forms` on the three forms split as the
file path splits them, and reads `add2`'s published scheme. Constraint absent
puts it in typecheck. Constraint present puts it in the `src/` split, and moves
the defect to `src/`. That would break the settling target's "none to `src/`".
*Refuted if* that unit test shows the constraint. Grade C stays: the bound is
still enforced, though late. *Falsifier for the grade:* a program in which an
unconstrained published scheme lets a type with no implementation reach
codegen or run.

**Lead 2.** The advisory is right about `cranelisp-types`' three module
tests: `cur` sorts before `m`, so an implementation that took the first
candidate of the whole set would pass them. Two existing observations reject
that implementation already, so the fixture order need not change:

- `crates/cranelisp-typecheck/src/program/body/tests.rs::own_module_qualified_call_selects_local_over_import`.
  The current module is `test` and the import is `m/f`, which sorts first and
  returns `String`. Taking the first candidate gives `String` against the
  asserted `Int`.
- Condition 47's e2e cells. `m/f` sorts before `user/f` and `prog/f`, and the <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
  values differ (3 against 18). §47's wrong implementation 3 names the case.

Reversing the types fixture costs one rename and would add a third witness.
It is optional, for `dev`(types) the next time it touches the file.

**Lead 3.** Probed: `m.cl` defines `f` on `String`; the REPL defines its own
`f` on `Int`. `(user/f "s")` is refused with `type mismatch: expected
primitives/Int, got primitives/String`; `(m/f "s")` gives 7; `(user/f 2)`
gives 18. The refusal is what §8.6.5 rule 1 requires. The harm it guards: a
later implementation that falls back to the whole candidate set when the
own-home candidate fails to typecheck would call `m/f` silently, a wrong
result (grade A face). Neither condition 47 nor the existing module tests
reject that implementation, because their two candidates take the same
arguments. **Allocation: one module test, `dev`(typecheck)**, beside
`own_module_qualified_call_selects_local_over_import`. A local `f` on `Int`
and an imported `f` on `String`; `(test/f "s")` must fail with a type
mismatch and must record no carrier for `m/f`. The control is
`(m/f "s")`, which checks. Detection proof: a planted fallback to the bare
set turns it red. No e2e cell: the decision is typecheck's alone, and
condition 47's cells already cover the path end to end.

**Lead 4.** Defect A of §31.2. Its red is owed to `test`, beside condition
47's cells.

**Lead 5.** The failure in this run shows the mechanism:

```
left:  … "ldr x4, #<address>", "b #<address>", "str x0, [x0, #0x3ae0]", "blr x4", …
right: … "ldr x4, #<address>", "b #<address>", "str x0, [x0, #0x3e00]", "blr x4", …
```

The `ldr` loads an 8-byte literal, and `b` jumps over it. The literal holds
an address that differs between the selected instance and the control
function. When its low word happens to be a valid encoding, the disassembler
prints it as an instruction, here `str`. `s126_native_ops` drops only
`.byte` lines and normalises only hexadecimal runs of eight digits or more,
so the address bits reach the comparison as an immediate. The cell passes or
fails depending on where the code was placed. That is the test's defect, not
`/disasm`'s: REPL §3.1 requires the disassembled native code, and decoding an
inline word linearly is what a disassembler does (condition 44 required that
decoding continue past it). The cell's intent is sound: the heap body calls a
release function and the scalar body does not. Only its normalisation is not.

- **Repair, for `test`:** in `s126_native_ops`, drop the lines that lie
  between an unconditional `b` and its target, which removes inline literals
  however they decode. Keep the instruction count and the `blr`, so the
  scalar and heap controls still differ.
- **Detection proof:** the helper applied to the two responses above gives
  equal sequences, and a response whose call has been removed still differs.
- Apply the helper to every cell that uses it, since the overload cell
  shares it.
- Not `flaky`: the outcome is a deterministic function of code placement.

### 31.4 Changes not reviewed separately

All four are adequate.

| Change | Read | Judgment |
|---|---|---|
| stdlib self-tests and the `trace-call-string` fix | the `core.trace` module of that time and its new self-test (10), since renamed `core.tracing` (Q-0060, S130), then at `stdlib/core/tracing.cl` and `stdlib/core/tracing/test.cl`; `stdlib/num/num/test.cl` (9), `stdlib/core/syntax/test.cl` (16), `stdlib/seq/lazy/test.cl` (26) | Adequate. Each test asserts one exact value. The infinity checks reject 0.0, NaN and the wrong sign, as §30.6 required. `show-ms` handles `div-i64`'s `None` with a stated reason. The nullary fix has its red-first record (§30.6). `stdlib_conformance` is green |
| Exemplar `form.cl` and `tests.cl` | Diff | Adequate. `parse-field-index` returns `Option Int`, and its tests assert `Some 32` and `None`. `process-pair` uses `get`'s `None` in place of the `count` guard. `substring` calls follow the start-and-length signature; the corrected `(substring result 9 10)` now reads the ten cells the assertion names. The `vec-reduce` runner lists 46 tests, and the exit counts them (`dev` planted one failure and saw 45) |
| Primitives census and arity tests | `crates/cranelisp-primitives/src/abi_facts/tests.rs::adt_layout_is_taken_only_from_heap_adt`, `crates/cranelisp-primitives/src/declarations/tests.rs::every_callable_row_matches_its_scheme_arity` | Adequate, and §30.3 and §30.5 are discharged. The census keys on 18 addressing operations, with one named exception. The arity test checks `param_names`, `param_modes`, any non-empty `param_flow` or `spark_ops`, and the result index on every callable row. Harvest rows carry no names and are skipped by construction. Detection proofs are recorded |
| Typecheck miss-branch tests | `program/body/tests.rs`: `own_module_qualified_miss_is_undefined_without_gap`, `own_module_alias_qualified_miss_is_undefined_without_gap`, `foreign_module_qualified_miss_still_yields_gap` | Adequate. Each asserts the message and the pending gap. The foreign control keeps the load gap, so a fix that removed every gap fails it. `dev` caught each of its three planted faults with exactly one test. The renamed staging test now states what it checks. Lead 3 adds one more test to this family |

### 31.5 The acceptance arrangement

Every run used the fresh debug binary, `target/debug/cranelisp`, built from the <!-- doc-check: literal reason="Generated default compiler binary" -->
working tree.

| Run | Configuration | Result |
|---|---|---|
| `exemplar/tests.cl` | Scratch copy; `CRANELISP_LIB=stdlib`, `CRANELISP_PLATFORM_PATH=target/debug`; `--run --no-cache` | exit 46, 3.8 s |
| | The same with `CRANELISP_NO_LENIENT=1` (serial) | exit 46, 2.2 s; warm-cache reruns exit 46 |
| | `--link -o tests-bin`, then the executable | Linked; exit 46 |
| Examples harness | `cargo nextest run --no-fail-fast --test examples`, and in the full suite | 9/9, 71 s |
| `user_samples` | `python3 tests/scripts/user_samples.py --binary target/debug/cranelisp`, and in the full suite | 103 fresh groups executed, no failure reported; 22/22 cells in the suite |
| Demo | `DEMO_FAST=1 … demo-player.py repl/demos/13-failures-and-inspection.demo` | exit 0. The six refusals are the narrated ones. The tree was unchanged afterwards |
| Document checker | `python3 .agents/tools/check_documents.py --root . --config standing-documents.toml` | 502 documents, 0 findings, exit 0, before and after this section and the band edits. `spec_coverage_reconcile.py`: 1,510 live citations, none dead |

### 31.6 The band

- **Language §8.6.5 rule 1:** red becomes `Tested+Neg` with condition 47's
  cells and the typecheck unit row. Defects A and B are recorded as gaps with
  no cell yet.
- **REPL §3.10:** the condition 47 introspection cells move to `Tested+Neg`.
  The limit now names defect A.
- The T-NARROW and lead 1 reds are not cited in the band. They are carries,
  recorded here and in the cells' `// defect:` lines.

### 31.7 Must be done before the Phase 7 checkpoint

1. `test`: repair `s126_native_ops` (lead 5) with its detection proof, so the
   suite's only red that traces to no defect is gone.
2. `test`: reds for defects A and B of §31.2, each in two modes with its
   control. Without them neither defect is recorded.
3. `dev`(typecheck): the lead 3 module test, with its detection proof.

Not blocking: the lead 1 probe that decides the module (for S127 or the next
typecheck change), the types fixture reversal (lead 2), and the Phase 7
`fixed=` stamps already queued for `test`.

### 31.8 Handoffs

| To | Item |
|---|---|
| `sprint` | §31.1's carry table: 15 defects on 78 cells, none in the focus module. Items 1–3 of §31.7 before the checkpoint. Defects A and B are grade C, pre-existing, outside the focus module, and carried on their reds unless the user chooses to fix them now |
| `test` | §31.3 lead 5 repair; §31.2 reds A and B; retag lead 1's cell from `display-envelope-mirror` once its module is settled |
| `dev`(typecheck) | Lead 3's module test. When it is next scheduled, lead 1's deciding probe, and A and B's fix at `normalize_self_qualified` arms 1 and 3 (with `arch`, whose conditions set those arms) |
| `arch` | Arm 1's "§4.6 shadow" admits every lexical binder, against §8.6.1 (defect B). Arm 3 leaves a self-qualified dotted parent ambiguous (defect A) |

## 32. Phase 6b re-acceptance after the canonical-qualifier ruling (2026-12-04)

**Adequate. The suite fails 78 cells, exactly the known guards: the 75
Phase 5 carries and the three Phase 6b repros of §31.1. Nothing else fails.
The instrument red of §31.3 lead 5 is repaired. Defects A and B of §31.2 are
fixed under the user's ruling, and their six reds are green. The carry table
of §31.1 stands unchanged, and the focus module carries nothing. Neither open
edge is a defect today. One needs a cell that is not blocking, and the other
waits on `spec`.**

Read: the working tree on `cfb2eae1`, uncommitted, after `dev`(typecheck)'s
canonical-qualifier change and `sprint`'s citation repair; the sprint plan's
ruling "Own-module qualified names are canonical" and its dispatch log;
`design/typecheck/typecheck.md` §3.7; the test sources named below. Probes
used the debug binary built by the run, in scratch directories with
`--no-cache` and no prelude. Host: aarch64 Linux, OrbStack.

### 32.1 The suite

`cargo nextest run --no-fail-fast`: **8,922 run, 8,844 passed, 78 failed,
1 skipped, 276 s.** No timeout or signal. Two cells were slow, both in the
stdlib and user-sample harnesses, and both passed.

- **Compared by name with the §31 run:** the failing set is §31.1's 79 less
  `repl_introspection::s126_body_selection_generic_instances_neg_no_arbitrary_instance`,
  which passes. No cell fails now that passed then.
- **The 78:** 75 carries, by defect as §31.1 lists them, and the three
  Phase 6b repros (`constrained_file_cluster_narrowing::s126_t_narrow_same_caller_int_and_float_{repl,run}`,
  `repl_introspection::s126_file_loaded_sig_retains_inferred_constraint`).
- **Green, as claimed:** all 25 of `qualified_self_reference_mc_x3`,
  including the four shadow cells, the two dotted cells and their six
  controls; the condition 47 introspection cells; `citation_drift` (3/3);
  `own_module_qualified_call_refuses_argument_fitting_only_import` and the
  other `cranelisp-typecheck` module cells.

**Carries by module and grade** (defects / failing cells), unchanged from
§31.1:

| Module | A | B | C | D | Total |
|---|---|---|---|---|---|
| `cranelisp-typecheck` | 4 / 30 | 4 / 23 | 6 / 20 | 0 / 0 | 14 / 73 |
| `cranelisp-platform` | 0 / 0 | 1 / 5 | 0 / 0 | 0 / 0 | 1 / 5 |
| Focus: `cranelisp-primitives`, `cranelisp-intrinsics` | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| **Total** | **4 / 30** | **5 / 28** | **6 / 20** | **0 / 0** | **15 / 78** |

Defects A and B never entered this table: §31 recorded them with no cell, and
they are fixed. Their reds were observed failing for the stated reasons
before the fix (`test`, session e08f0508 and session 476cee6f) and are green
after it. `dev`'s planted environment collapse turned the binder cells, the
register cell and four end-to-end cells red with the located error, and they
were silent once it was removed. That is the detection proof for
`refuse_qualified_local_verdict`. `review` (session d5c377e3) found nothing.

### 32.2 §31.7's items

1. The `s126_native_ops` repair: done, with an inline-word fixture red before
   and green after. Its subject passes in this run.
2. Reds for defects A and B: done, and now green as regression guards. Their
   `// defect:` lines need `fixed=` stamps at the Phase 7 commit, with the
   queued list.
3. The lead 3 module test: done, with a planted collapse-always as its
   detection proof.

### 32.3 The two open edges

**Edge 1: an own-module dotted constructor in pattern position.**
`(cur/T.MkT v)` as a pattern does not reach `normalize_self_qualified`. It
takes the qualified walk of constructor patterns, which since condition 47
filters by terminal home in `cranelisp-types`.

| Probe, `m.cl` declares `T` with `MkT`; `prog` imports `m [T]` and declares its own `T` | Result |
|---|---|
| `--run`: `(match (prog/T.MkT 4) [(prog/T.MkT v) v])` | exit 4 |
| `--run`, the same without the import (control) | exit 4 |
| `--run`: `(match (m/T.MkT 4) [(prog/T.MkT v) v])` | refused: `type mismatch: m/T vs prog/T` |
| REPL in `user`, both patterns written `user/T.MkT` and `m/T.MkT` | 2; mismatch refused; 3 | <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
| REPL `/sig user/T.MkT` and `/sig m/T.MkT` | one line each, naming its own parent | <!-- doc-check: literal reason="Language symbol in module user, not a path" -->

The third row is the discriminating control: a walk that took the imported
`T` would accept it and refuse the first row.

- **Not a defect.** The behaviour is what §8.6.5 rule 1 and §6.2.1 require,
  in both modes and in introspection.
- **Risk:** two paths in `cranelisp-typecheck` decide one own-module
  question, so value and pattern positions can drift apart (class
  `resolver-mirror` if they do). The face would be a refusal of a conforming
  pattern or a mismatch accepted against the wrong parent's type. A wrong
  value is not possible, because the two `T`s are nominally distinct. Grade C
  if it ever occurs.
- **Evidence:** unpinned. The existing dotted cells write the pattern bare,
  `(MkT v)`. **Allocation: one end-to-end cell for `test`**, a twin on the
  existing dotted fixture under `--run`. It contains the first row, with
  value and pattern both written self-qualified, and the third row as its
  negative. It is a coverage cell, not a repro, so it carries no
  `// defect:` line. Required before the S126 close; not blocking the Phase 6b
  verdict, because the property is measured correct today.
- **Owner of the asymmetry:** `design`(typecheck). §3.7's open edge says the
  `OwnDotted` scope "does not apply". Restate it as two paths with one
  answer, measured by this cell, or converge them at the next typecheck
  change to the pattern path.

**Edge 2: `cur/f` where the module only imports `f`.** When no candidate's
terminal home is the current module, `cranelisp-types` returns the bare
candidate set (`arch`'s condition C2).

| Probe, REPL in `user`, `m.cl` defines `f` as `n + 1` | Result |
|---|---|
| `(import [m [f]])`, then `(user/f 2)` | `:primitives/Int 3` |
| `/sig user/f` | one line naming `m/f` |
| Define a local `f` as `n * 9`, then `(user/f 2)` | `:primitives/Int 18`, no diagnostic |
| `--run`: `prog` imports `m [f]`; `main` returns `(prog/f 2)` | exit 3 |

- **Not a defect under the current text.** §8.6.1 sends a qualified name to
  the named module's table. §8.6.5 rule 1 selects a *canonical* name directly
  and says nothing about a non-canonical qualifier with a single candidate.
  The ruling "user/f must be the fqname" settles the case where the module
  defines `f`. It does not settle whether `user/f` may name `m/f`. Either <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
  reading fits the text, so `qa` writes no condition for it (contract: an
  ambiguity goes to `spec`, not into a test).
- **Hazard, for the ruling:** the third row. Defining `f` changes what an
  unchanged `user/f` reference calls, silently and with the same type. The <!-- doc-check: literal reason="Language symbol in module user, not a path" -->
  same spelling written in another module is refused, since a private import
  is not exposed (§29.1). Refusing `cur/f` without a local `f` would remove
  both the silent change and the asymmetry. Accepting it keeps today's
  behaviour, and the third row is then intended.
- **Grade, if refusal is ruled:** C. A non-canonical spelling would be
  accepted (`silent-accept`), and its face is a changed call after a later
  edit, with no crash.
- **Owner:** `spec`, for the user's ruling. §29.3 already routed this. It is
  a question available now, so it goes to the user through `sprint` in this
  phase, not to an action. After the ruling: if refusal is chosen, one red
  for `test` (rows 1 and 4 refused, naming `m/f`; the local-definition row as
  the control) and the fix in `cranelisp-types` behind `arch`, whose C2
  changes. If acceptance is chosen, one coverage cell pinning rows 1 to 3.

### 32.4 The band

- **Language §8.6.1:** a second `Tested+Neg` bracket cites the four shadow
  cells, their four renamed-binder controls and three typecheck units,
  including the binder check's own cell.
- **Language §8.6.5 rule 1:** the gap bracket for A and B is replaced. The
  dotted value-position cells, their controls and two typecheck units are
  cited as `Tested+Neg`. The limits name edge 1 (no cell) and edge 2 (with
  `spec`). B's cells cite §8.6.1, where they trace.
- **REPL §3.10:** the defect A limit is removed. The remaining limit is that
  self-qualified dotted introspection is observed correct with no cell. No
  introspection cell is owed for it: `/sig` reads the same `cranelisp-types`
  resolution that condition 47's cells exercise.

### 32.5 Verdict

**Phase 6b is adequate.** Concluding it settles:

- the user-facing surfaces, docs, examples, demo and exemplar, accepted in
  §31.5 on a tree whose language behaviour has since changed only in
  own-module qualification. No sample, example or demo depends on the
  shadow-wins behaviour: `user_samples` 22/22, `examples` 9/9 and the
  exemplar cells pass in this run, except 1018's carried guard;
- the carry set entering Phase 7: 15 defects on 78 cells, none in the focus
  module, each on a failing, un-ignored cell;
- own-module qualification as canonical in value, call and dotted value
  positions, with the binder check as the measured grade.

It leaves for Phase 7: edge 1's cell, the edge 2 ruling, the `fixed=` stamps,
and the non-blocking items of §31.7.

### 32.6 Handoffs

| To | Item |
|---|---|
| `sprint` | The verdict and carry table above. Put edge 2 to the user through `spec` now. Schedule edge 1's cell before close |
| `test` | Edge 1: one `--run` twin cell on the dotted fixture, with the negative row. `fixed=` stamps for the A and B cells at the Phase 7 commit |
| `spec` | Edge 2, for the user's ruling, with the hazard row of §32.3 |
| `design`(typecheck) | Restate §3.7's edge 1 as two paths with one measured answer, or record the convergence when the pattern path is next changed |

## 33. Phase 6b final re-acceptance after the import-only ruling (2026-12-04)

**Adequate. The suite fails 78 cells, the same 78 by name as §32.1. The three
import-only reds are green, and the focus module carries nothing. Edges 1 and
2 of §32.3 are closed. The `seed_specific_import` note is a fixture-fidelity
defect in `cranelisp-typecheck`'s module tests, grade D, carried. Two
observations made while probing go to `sprint`: one question for `spec` and
one lead for intake. Neither blocks.**

Read: the working tree on `cfb2eae1`, uncommitted, after `spec`'s §8.6.1 and
§8.6.5 edits, `test`'s cells, `dev`(types)'s fix and `review` (session
76fbea1b, no findings); the sprint plan's rulings "Import does not define a
qualified name" and "Candidate sets kept"; `resolve_qualified_candidates` and
its module tests. Probes used the debug binary built by the run, in a scratch
directory with `--no-cache` and no library path.

### 33.1 The suite

`cargo nextest run --no-fail-fast`: **8,933 run, 8,855 passed, 78 failed,
1 skipped, 356 s.** No timeout or signal. Five slow cells, in the stdlib and
user-sample harnesses, all passing.

- **Compared by name with the §32 run:** identical; no cell on either side
  only.
- **Green, as claimed:** all 33 of `qualified_self_reference_mc_x3`,
  including the three import-only cells, their four controls and the dotted
  pattern cell; `citation_drift` (3/3); the types and typecheck module cells
  named in the band.
- **Red before the fix on their clauses** (`test`, session 77d1d76e): the
  REPL printed the imported function's result, `--run` exited 3 and `/sig`
  named `m/f`. `dev`'s typecheck cell was red first on a private exposure.
- **D4** (`arch`): no other cell changed state, so no cell spelled a private
  exposure through its own module.

**Carries by module and grade** (defects / failing cells), unchanged from
§32.1:

| Module | A | B | C | D | Total |
|---|---|---|---|---|---|
| `cranelisp-typecheck` | 4 / 30 | 4 / 23 | 6 / 20 | 0 / 0 | 14 / 73 |
| `cranelisp-platform` | 0 / 0 | 1 / 5 | 0 / 0 | 0 / 0 | 1 / 5 |
| Focus: `cranelisp-primitives`, `cranelisp-intrinsics` | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| **Total** | **4 / 30** | **5 / 28** | **6 / 20** | **0 / 0** | **15 / 78** |

The import-only defect (C, `cranelisp-types`) never entered the table: it was
found, pinned and fixed inside the phase. The fixture defect of §33.2 has no
failing cell and is not in the table.

### 33.2 The `seed_specific_import` helpers

- **Fact:** `seed_specific_import` in the typecheck
  [program test support](../../crates/cranelisp-typecheck/src/program/test_support.rs)
  and its copy in the
  [checker tests](../../crates/cranelisp-typecheck/src/checker/tests.rs),
  with both `seed_glob_import` helpers, install
  `Visibility::Public` exposures. Their comments say they mirror an `import`,
  which installs a private one. A public exposure is an export.
- **Is it a test defect:** yes, of fixture fidelity. It became live with this
  ruling: before it, own-module resolution did not read visibility, so the two
  were indistinguishable to every caller.
- **Harm today:** none found. No caller spells a seeded name through the
  current module, except `own_module_dotted_member_selects_local_parent`,
  where the home-first step decides before visibility is read. The one cell
  that needs a private exposure (`tc_with_imported_f`) seeds it directly and
  says why.
- **Risk:** a later cell that asserts reach through the current module's
  qualifier, or through a re-export of it, passes because the fixture
  exported the name. A cell asserting refusal fails loudly instead, as
  `dev`'s did.
- **Grade D**, module `cranelisp-typecheck` (module tests), owner
  `dev`(typecheck). Not the focus module, no product behaviour, and found
  after the review round, so it is carried
  ([correction-loop stop rule](../../sprints/METHOD.md#25-mid-sprint-adjustment)).
- **Correction:** seed `Visibility::Private` in the four helpers, run the
  typecheck tier, and attribute every cell that changes state: each one
  depended on an export it called an import. The copy in the
  checker tests should become a use of the shared one. This rides an action,
  since no failing cell can hold it.

### 33.3 Edges closed, and what probing found

- **Edge 1** (§32.3) is closed by
  `s126_own_home_dotted_pattern_run_selects_local_parent`, which holds the
  first and third rows of that table.
- **Edge 2** is closed by the ruling: refusal. The hazard row of §32.3 is
  gone, since the local-definition control is now the only way the
  self-qualified spelling resolves without an export.

| Probe, `--run`, `m` defines `T` with `MkT` and `f` as `n + 1` | Result |
|---|---|
| `prog` imports `m [T]`; value `(prog/T.MkT 4)` | refused: undefined variable |
| The same, pattern `(prog/T.MkT v)` | refused: unknown constructor in pattern |
| The same, bare `T.MkT` in both positions (control) | exit 4 |
| `prog` exports `m [f]`; `(prog/f 2)` | exit 3 |
| `prog` exports `m [T]`; type position `:prog/T` | accepted |
| `prog` exports `m [T]`; value `(prog/T.MkT 4)` | refused: undefined variable |
| `x` exports `m [T]`; another module writes `(x/T.MkT 4)` | refused: module `x` has no member `T.MkT` |
| `x` exports `m [f]` and defines a private `f` as `n * 9`; `(x/f 2)` inside `x`, and from another module | 18 inside; 3 outside |

- **Rows 1 to 4** agree with the ruling. Rows 1, 2 and 4 have no end-to-end
  cell; the types unit cells hold the rule they rest on. No cell is
  allocated: a wrong outcome here is a refusal or acceptance of a spelling,
  never a wrong value.
- **Rows 6 and 7, a lead:** a dotted member is not reachable through a
  module that re-exports its parent, from inside or outside, though the
  parent is. §8.5.2 derives dotted access from the parent resolving by
  qualified reference. Row 7 takes the foreign-module path, which this
  sprint did not change, so it predates the sprint. Provisional grade C
  (`wrong-reject`; the home qualifier or the bare dotted form works). Not
  attributed: no control has separated export registration from the
  qualified walk.
- **Row 8, a question for `spec`:** one spelling names two declarations,
  depending on where it is written. Rule 1's first sentence supports the
  inside answer, and its last sentence can be read to refuse both. The text
  does not decide it, so current behaviour stands and no condition is
  written.

### 33.4 The band

- **Language §8.6.5 rule 1:** a third `Tested+Neg` bracket cites the three
  import-only cells, their four controls and four module cells. A fourth
  cites the dotted pattern cell. The "with `spec`" limit is removed. The
  limits now name what §33.3 observed without a cell, and the rule's last
  sentence as not assessed.
- **Language §8.6.1:** unchanged. Its new sentence restates rule 1 and
  cites it, and the cells trace there.
- `spec` left rule 1's bracket in place when it changed the prose. The
  earlier brackets were re-read against the new text and still hold: none
  rested on an import answering a qualified name.

### 33.5 Verdict

**Phase 6b is adequate.** Concluding it settles:

- the user-facing surfaces accepted in §31.5, on a tree whose language
  behaviour has since changed only in own-module qualification:
  `user_samples`, `examples` and the exemplar cells pass in this run, except
  1018's carried guard;
- the carry set entering Phase 7: 15 defects on 78 cells, none in the focus
  module, each on a failing, un-ignored cell;
- own-module qualification: a name qualified with the current module means
  that module's declaration or its export, never a binder and never an
  import, measured in both modes and in introspection.

It leaves for Phase 7: the `fixed=` stamps, the action of §33.2, the two
items of §33.3 and the non-blocking items of §31.7.

### 33.6 Handoffs

| To | Item |
|---|---|
| `sprint` | The verdict and carry table. File the §33.2 action to `dev`(typecheck). Route row 8 to `spec` as an open question and rows 6 and 7 to `qa` intake |
| `test` | `fixed=` stamps for the three import-only cells at the Phase 7 commit, with the A and B cells of §32.6 |
| `dev`(typecheck) | §33.2, when the action is scheduled |
| `spec` | Row 8 of §33.3, as an open question for the user |

## 34. Phase 7 close: the definition/export restriction, the stamps and the closing carry (2026-12-04)

**Nothing here stops the close. The suite fails 80 cells: §33.1's 78 and the
two new reds for the definition/export restriction. The restriction is a
requirement ruled today and not implemented: grade C, module `src/`
provisional, not the focus module, carried on its two reds. All ten former
§8.6.4 cells still validate the prose and return to the band. The 54
`fixed=` stamps are correct. The closing carry is 16 defects on 80 cells.**

Read: [§8.6.4](../../spec/08-modules.md#864-module-scope-candidate-registration)
as `spec` recorded it in `e95e4eb3`, against its parent; the ten tests the
heading named; `test`'s four cells and 54 stamps, uncommitted; the export
installer and the staging commit in `src/`; `SymbolTable::expose_candidate`
in `cranelisp-types`. Probes ran in scratch directories with `--no-cache`
and no library path.

### 34.1 The suite

`cargo nextest run --no-fail-fast`: **8,937 run, 8,857 passed, 80 failed,
1 skipped, 331 s.** No timeout or signal.

- **Against §33.1:** four cells more, two of them red, and 78 other reds.
  §33's list of names was not kept, so the 78 were compared by count, not
  by name.
- **No stamped cell is red**, and no red cell's `// defect:` line carries
  `fixed=`.

### 34.2 The restriction: intake and attribution

- **Requirement:** a module that defines `f` and also exports a different
  canonical declaration under the name `f` is rejected at compile time,
  even if its own `f` is private (user ruling, 2026-12-04; scheduled S127).
  It answers row 8 of §33.3.
- **Entered at the requirement.** The prose before the ruling permitted the
  combination, and the behaviour conformed to it. No role's work regressed,
  and no earlier allocation could have held a condition for it.

All rows: `m` defines `f` returning 23; `x` exports `m [f]`.

| `x` also contains | Observed | Outcome |
|---|---|---|
| `(defn- f [] 11)`, before or after the export | `(x/f)` from `user` | exit 23, no diagnostic, under `--run` and `--link`; `:primitives/Int 23` at the REPL |
| `(defn f [] 11)`, before or after the export | `(x/f)` from `user` | refused in `user`: `ambiguous bare name 'x/f'; surviving declarations: m/f, x/f` |
| `(defn f [] 11)` and `(defn g [] 5)` | `(x/g)` from `user` | exit 5: `x` itself is accepted |
| nothing (control) | `(x/f)` | exit 23 |
| `(defn- g [] 11)` (control) | `(x/f)` | exit 23 |
| `(import [m [f]])` in place of the export (control, permitted) | `(x/f)` inside `x` | exit 11 |

At the REPL, in `user`, with the definition and the export as separate
inputs in either order: both are accepted, a bare `(f)` is ambiguous between
the two declarations, and `(user/f)` returns 11.

- **Class** `silent-accept`. **Grade C:** an illegal program is accepted and
  nothing legal runs wrongly. The public form's refusal lands in the
  referencing module, a wrong-layer diagnostic, which is also C.
- **Symptom confirmed; mechanism provisional.** The controls differ from the
  subjects only in the same-named definition. Visibility, form order and
  mode do not change acceptance of `x`.
- **Read in source, not observed at its own seam:** `install_exports`
  installs public exposures through `SymbolTable::expose_candidate`, which
  appends a foreign candidate beside an own binding without comparing them.
  `commit_staging_to_live` publishes definitions against the recorded
  export set and checks closure only. A file's exports install before its
  definitions commit, so the admitting write differs by form order at the
  REPL.
- **Module `src/`, owner `dev`(`src/`), provisional.** Both writers and the
  recorded export set are in `src/`. No control separates the two writers,
  and where the gate belongs is `design`(int)'s decision.
- **What would refute it:** a design that makes an own binding beside a
  public foreign candidate unrepresentable in `SymbolTable`. The module is
  then `cranelisp-types`, and the change passes `arch`'s public-API gate.
- **The `// defect:` lines:** `locus=src/imports.rs::install_exports` in
  place of `src/process_form/form_dispatch.rs`, which only classifies the
  form. `test` edits the two lines and removes the comment that names the
  seam provisional; this section carries that.

### 48. C-DEF-EXPORT: a module that defines `f` cannot export a different `f`

**48. C-DEF-EXPORT.** Compiling a module that defines `f` and exports a
different canonical declaration as `f` fails with a diagnostic located in
that module, in every mode, whether `f` is private or public and whether
or not any module refers to `x/f`.

- **Risk and harm:** one spelling, `x/f`, names two declarations depending
  on where it is written (row 8 of §33.3). A reader of `x` and a caller of
  `x` disagree about what runs.
- **Wrong implementations the cells must reject:**
  1. accept the module (today);
  2. refuse only at a reference to `x/f`, as the public form does today;
  3. refuse only a public definition;
  4. refuse only one order of the two forms;
  5. refuse an export with no same-named definition, or a definition beside
     an import of the same spelling, which §8.6.4 still permits.
- **Seam:** the exit status and diagnostic of `--run` and `--link`, and the
  REPL's response to the input that completes the pair.
- **Fixture properties:** the two declarations return different values. A
  subject whose `user` never names `x/f` separates 2. Private and public
  subjects separate 3. At the REPL, the two forms as separate inputs in
  both orders separate 4. The diagnostic names `x.cl`.
- **Held now:** the private form through `--run` and the REPL, each with
  its no-definition control (four cells). They reject 1 and half of 5.
- **Residual, S127, for the user's approval through `sprint`:** cells for 2,
  3, 4, `--link` and the import control; and a diagnostic assertion that
  names the module. Today's assertion accepts any error text containing
  `export`, `conflict` or `already defined`. The requirement is scheduled
  S127 and the correction is not in this sprint, so no red is added at the
  close.
- **Before the gate lands** (`dev`(`src/`), inside its design window): build
  the standard library, the examples and the exemplar with the gate and
  count the modules it refuses. A library module that defines a name and
  re-exports another module's declaration under it is refused. That count
  was not taken here.

### 34.3 The §8.6.4 band

- **The ten former cells were re-read against the new prose and all still
  validate it.** The ruling removed one pair from the permission: a
  definition beside an export of a different declaration. No fixture among
  the ten has that pair.

| Cells | Prose they validate, unchanged by the ruling |
|---|---|
| `def_over_import_repl_rejected` | A local definition beside an import: both register, and the later use is ambiguous |
| `deftrait_over_prelude_mode_parity_all_modes` | A local trait beside a prelude binding, in three modes |
| `glob_and_reexport_of_same_terminal_dedup`, `distinct_terminal_overlap_collides` | Terminal identity. The re-exporting module defines nothing |
| `type_named_like_other_types_ctor_matches_its_own_ctors` | A type and a derived constructor sharing a spelling in one module |
| The three `s124_modules_alias_*`, `s124_modules_mnt_different_later_form`, `s124_modules_q4_conflict_import_first` | Module-routing names are not candidate sets |

- **Heading:** `[S127 — partial: Tested+Neg …]` with the ten cells. It is
  partial because the restriction beneath it is nonconforming.
- **The restriction:** `[S127 — nonconforming: …]`, naming the two reds,
  the two controls and the faces with no cell.
- **Not evidenced, before or after:** the removed `convert` example's three
  candidates on one spelling. The new example is informative.

### 34.4 The `fixed=` stamps

**Correct: 54 stamps, each a pure suffix on an existing `// defect:` line.**

- **Against the plan:** the 33 lines of §26.9's list, R-MACRO-WARM's two and
  conditions 43 to 46 (§28.2), condition 47's six, defects A and B's six
  (§32.2) and the three import-only cells (§33.6). The counts by class and
  file match exactly.
- **Each commit is an S126 commit that changes its line's locus file.** One
  exception: T-1036's locus is the backend's cache serializer, and its
  stamp names the backend commit, which changes that module's tests and the
  written-origin lowering, not `serialize.rs`. §25 records T-1036 closed
  with row WO-1, so the stamp stands.
- **Not repeated:** the red-before reading of each cell, recorded in the
  sections above.

### 34.5 The closing carry

Defects / failing cells. One row is new.

| Module | A | B | C | D | Total |
|---|---|---|---|---|---|
| `cranelisp-typecheck` | 4 / 30 | 4 / 23 | 6 / 20 | 0 / 0 | 14 / 73 |
| `cranelisp-platform` | 0 / 0 | 1 / 5 | 0 / 0 | 0 / 0 | 1 / 5 |
| `src/`, provisional (condition 48) | 0 / 0 | 0 / 0 | 1 / 2 | 0 / 0 | 1 / 2 |
| Focus: `cranelisp-primitives`, `cranelisp-intrinsics` | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| **Total** | **4 / 30** | **5 / 28** | **7 / 22** | **0 / 0** | **16 / 80** |

Each defect is on a failing, un-ignored cell, so none needs an action.

[§35.5](#355-the-closing-carry-restated) restates this table with three
defects found on 2026-12-05.

### 34.6 Handoffs

| To | Item |
|---|---|
| `sprint` | The closing carry: 16 defects on 80 cells, none in the focus module. Condition 48's residual for the user's approval. Row 8 of §33.3 is answered by the ruling |
| `test` | Before the commit: the locus token on the two condition 48 lines (§34.2). In S127: condition 48's residual cells and the diagnostic assertion |
| `design`(int), `dev`(`src/`) | S127: where the gate sits; the corpus count before it lands |
| `arch` | Only if the gate becomes a `SymbolTable` invariant |

## 35. Phase 7 close: private names in a submodule (2026-12-05)

**For a private function, macro, trait and type name the compiler does what
the ruling says. Three defects sit at the edges, all grade C, none in the
focus module and none caused by the ruling. No failing cell holds them yet:
`test` writes three reds with their controls before the commit. Of the six
cleared rows, two return as they were, two return partial and two are
nonconforming. One sentence of §8.2.3 goes back to `spec`.**

Read: the user's statement of 2026-12-05 ("private symbols are not private
for submodules (may be imported). we are not saying: private symbols are
automatically imported in submodules"); `spec`'s uncommitted edit
(`git diff spec/`); the six former covering sets; the visibility filters in
`src/imports.rs`, `src/process_form/dependency.rs` and
`cranelisp-types`' `resolve.rs`. Probes ran the debug binary of the S126
tree in scratch directories with no prelude and no library path; `--run`
used `--no-cache`. Twelve former and restored cells were run and pass. No
full suite was run.

### 35.1 Conformance

Every fixture: `p` defines the name, `(mod c)` declares the child, `main`
calls `(p.c/run)` and names nothing in `p`. Each private subject has a
twin differing only in the missing `-`.

| Face | Private subject | Public twin |
|---|---|---|
| `p.c` imports `[p [hid]]`; `p.c.g` does the same | exit 42 | exit 42 |
| `p.c` writes `(p/hid)` with no import | exit 42; also `--link` and the REPL | exit 42 |
| `p.c` writes bare `(hid)` with no import | refused, `undefined variable: hid`; also `--link` | refused the same way |
| `p.c` imports `[p [*]]`, then bare `(hid)` | refused, `undefined variable: hid` | exit 42 |
| Root module `q` imports `[p [hid]]` | refused, `'hid' is not public in 'p'` | exit 42 |
| `q` writes `(p/hid)` | refused, `` `hid` is private to module `p` ``; also `--link` and the REPL | exit 42 |
| `p.b` imports `[p.a [hid]]` (a sibling) | refused, not public | exit 42 |
| `defmacro-` imported, and qualified, from `p.c` | exit 42 | exit 42 |
| `deftrait-` and its method imported from `p.c` | exit 42 | exit 42 |
| `deftype-`: type and constructor imported from `p.c`; `:p/Box` in an annotation | exit 42 | exit 42 |

- A parent that imports from, or qualifies into, the child closes a cycle
  ([§8.3](../../spec/08-modules.md#83-import)), so the permission serves a
  submodule its ancestor does not depend on. The first probes failed on
  that cycle, in the public twin too.

### 35.2 Three defects

| | Observed | Control | Class, grade | Module, owner |
|---|---|---|---|---|
| **D1** | `p.c` writes `(p/Bx 42)` or the pattern `(p/Bx v)` for the constructor of `(deftype- Box (Bx [:Int v]))`: refused, `module 'p' has no member 'Bx'` | Public twin: exit 42. Private `(p/hid)`, `:p/Box`, and the constructor imported: exit 42. `p` qualifying its own constructor: exit 42 | `wrong-reject`, C: the import is a workaround | `cranelisp-typecheck`, `dev`, provisional |
| **D2** | `p.c` holds `(export [p [hid]])` for private `hid`; `main` imports `[p.c [hid]]`: exit 42 | `main` writes `(p.c/hid)`: refused as private to `p`. `(export [p [*]])`: `hid` not exported. `p` exporting `[p.c [hid]]`: refused | `silent-accept`, C | `src/`, `dev`(`src/`) |
| **D3** | `p` holds `(mod- internal)`; `main` imports a name from `p` and writes `(p.internal/leaf)`: exit 42 | `main` imports `[p.internal [leaf]]`: refused, naming §8.2.3. `p` and `p.c` reaching `p.internal`: exit 42 | `silent-accept`, C | `src/`, `dev`(`src/`) |

- **Symptoms confirmed; mechanisms provisional.** Each control differs from
  its subject in one property.
- **D1, not read at its seam.** `src/process_form.rs` writes the diagnostic
  when typecheck reports the qualified name unresolved. `visibility_check`
  in `cranelisp-types` admits the subtree, and the function and type-name
  faces pass through it. The constructor route therefore fails before or
  beside that check. Suspected locus:
  `crates/cranelisp-typecheck/src/checker.rs::resolve_constructor_entry`.
  **Refuted if** the constructor entry is found and `visibility_check` is
  what refuses it; the module is then `cranelisp-types`.
- **D2, read in source.** `collect_name`, then in `src/imports.rs` (the function was removed by S127 wave 3), serves `import` and
  `export` and admits a private candidate whenever the current module is in
  the source's subtree. An export then publishes it. The qualified face
  refuses because resolution follows the chain to `p` and checks there.
- **D3, read in source.**
  `check_private_submodule_import`, then in
  `src/process_form/dependency.rs` (the function was removed by S127 wave 3), runs for
  an `import` only; a qualified reference has no such check. The same
  function returns without checking when the declaring parent is not
  loaded: `main` importing `[p.internal [leaf]]` with nothing naming `p`
  exits 42. Whether that program is legal is not decided here
  ([§8.2.5](../../spec/08-modules.md#825-file-resolution)); it is a lead
  for `design`(int).
- **All three predate the ruling.** The earlier prose required the same
  outcome in each case.
- **Entered at coverage.** No cell reached a private name from the subtree,
  exported one from it, or qualified through a private submodule. The one
  `mod-` cell asserts only a failing exit, and its fixture's `main` returns
  `Int`: with `mod` in place of `mod-` it fails the same way, on
  `main must return IO _`.

### 49. C-PRIVATE-SUBTREE: a private name is reachable from the subtree, by import or qualifier only

**49. C-PRIVATE-SUBTREE.** A module in the defining module's subtree
compiles and runs when it imports a private name of an ancestor or writes
it qualified. Without an import the bare name is undefined there. A module
outside the subtree is refused on both routes, and no export makes the name
importable. A private submodule's names follow the same rule.

- **Withdrawn in part** (user ruling, 2026-12-05): "no export makes the name
  importable" and wrong implementation 4. The current statement is
  [S127 condition 49](s127-evidence-delta.md#49-c-private-subtree-restated).

- **Risk and harm:** a private name is either unusable where the ruling
  permits it, or leaves the subtree.
- **Wrong implementations the cells must reject:**
  1. refuse the subtree's import or qualified reference (today, D1);
  2. put an ancestor's private names in a submodule's scope with no import,
     or through `[*]`;
  3. admit a sibling or an unrelated module;
  4. let a subtree module export the name onward (today, D2);
  5. check a private submodule on `import` only (today, D3);
  6. decide differently for functions, types, constructors, macros and
     traits.
- **Seam:** exit status and diagnostic of `--run`; `--link` and the REPL for
  the import, qualified and bare faces.
- **Fixture properties:** §35.1's shape. `main` returns `IO`, so a refusal
  can only be the one under test. Every refusal asserts the diagnostic
  names the private name. Every subject has its public twin.
- **Required before the commit:** one red for each of D1, D2 and D3, with
  the control in its row of §35.2. `// defect:` tokens: `class` and `owner`
  from the table; `locus` the function §35.2 names, D1's marked provisional.
- **Residual, S127, for the user's approval through `sprint`:** the passing
  cells of §35.1 for wrong implementations 2, 3 and 6 and the three modes;
  and repair of the negatives listed in §35.3.

### 35.3 The band

| Row | Outcome |
|---|---|
| §2.6 | **Restored** `[Tested …]`. The cell checks that `defn-` builds a private definition, which is what the section still states; access is deferred to §8.7.3 |
| §5.8 | **Restored** `[Tested …]`, as it was. Only the `mod-` bullet changed, and it defers to §8.2.3 and §8.7.3. The three cells never evidenced that bullet |
| §5.11 | **`[S127 — partial …]`**, as it stood before the clearing ([S124 §14.14](s124-evidence-delta.md), row 30): one cell, a private function used in its own module |
| §8.2.3 | **`[S127 — nonconforming …]`**: D3. The former cell is not restored (§35.2) |
| §8.3.1 | **`[S127 — partial: Tested+Neg …]`**: both former cells hold. Unevidenced: a private name imported from the subtree |
| §8.7.3 | **`[S127 — partial: Tested+Neg …]`** on five cells: own-module use, refusal of an outside import and of an outside qualified reference with its public twin, and the private constructor. Unevidenced: the subtree bullet and a glob. Nonconforming: D1 and D2 |

- **Not restored at §8.7.3:** `glob_import_excludes_private_neg`. Its `main`
  returns `Int` and it asserts only a failing exit, so the public twin
  fails too.
- **The same weakness, for `test` in S127:**
  `glob_import_private_not_accessible_via_qualified_ref_neg`,
  `export_private_name_not_reexported_neg`,
  `defmacro_dash_private_not_importable_neg` and
  `private_deftype_not_importable_neg`, whose fixture fails on an unknown
  `Int` in both forms. Each refuses for the right reason today. The rows
  that cite them were not in this delta and are unchanged.
- **§8.5.4 edge 9 and §8.6.6** carried no annotation and carry none now.
  Their evidence is §8.7.3's.

### 35.4 Heading anchors

- The user asked for coverage annotations to leave spec headings
  (ACT-1124, closed at the S127 clean-up step; its record is in Git
  history and in the S127 evidence delta). Until then a heading's rendered anchor contains its annotation,
  and every annotation edit renames it.
- **No inbound link fails the document checker.** Six links target the six
  headings: five to `#873-private-name-semantics` and one to
  `#823-private-submodule-declaration`, all in `spec/`, all in the short
  form. The checker accepts a short fragment against a heading that
  continues with an annotation. No link uses a long form.
- **In a renderer that matches anchors exactly, none of the six lands on its
  heading**, before this edit or after it. ACT-1124 repairs that.

### 35.5 The closing carry, restated

Defects / failing cells. The last two rows are new and have no cell yet.

| Module | A | B | C | D | Total |
|---|---|---|---|---|---|
| `cranelisp-typecheck` | 4 / 30 | 4 / 23 | 6 / 20 | 0 / 0 | 14 / 73 |
| `cranelisp-platform` | 0 / 0 | 1 / 5 | 0 / 0 | 0 / 0 | 1 / 5 |
| `src/`, provisional (condition 48) | 0 / 0 | 0 / 0 | 1 / 2 | 0 / 0 | 1 / 2 |
| `cranelisp-typecheck`, provisional (D1) | 0 / 0 | 0 / 0 | 1 / 0 | 0 / 0 | 1 / 0 |
| `src/` (D2, D3) | 0 / 0 | 0 / 0 | 2 / 0 | 0 / 0 | 2 / 0 |
| Focus: `cranelisp-primitives`, `cranelisp-intrinsics` | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| **Total** | **4 / 30** | **5 / 28** | **10 / 22** | **0 / 0** | **19 / 80** |

With the three reds of condition 49 the total is 19 defects on 83 cells.

### 35.6 Handoffs

| To | Item |
|---|---|
| `sprint` | Three reds before the commit, or the carry table counts defects that no cell holds. Condition 49's residual for the user's approval. The §8.2.3 sentence below |
| `spec` | §8.2.3 no longer says that importing from a private submodule, or qualifying through it, is the access §8.7.3 governs, and "counts as such a reference" has lost its antecedent. D3 rests on the reading the earlier prose stated |
| `test` | Before the commit: D1, D2 and D3 as reds with controls (condition 49). In S127: the residual cells and the five weak negatives of §35.3 |
| `dev`(`cranelisp-typecheck`), `dev`(`src/`) | S127: D1; D2 and D3. D1's locus is to be probed before it is corrected |
| `design`(int) | Whether a private submodule's check holds when its declaring parent is not loaded (§35.2, D3) |
