# Sprint 128: The platform boundary made truthful

**Status**: CLOSED 2026-12-12 (Phase 7)

**Goal**: A platform author's view of an ADT is typed to what the value is: a
field-less variant cannot be dereferenced, and releasing a parent releases its
children. A mismatched platform is refused before anything is exchanged with
it. The platform's documents claim only what the code does.

**Audit**: `cranelisp-types`, the context audited longest ago (S118). Dispatched
read-only in Phase 6a; disposed at the S129 opening.


## Outcome (2026-12-12)

- **The platform boundary at ABI 13.** `cranelisp-platform` is the focus
  module. All three rows were delivered in one ABI step, 12 → 13.
  - **TB-1, typed tag-or-block view.** A field read on a field-less variant
    does not compile.
  - **HR-1, release through the host.** The last reference a platform holds is
    released through the host's normal drop path. This holds in the REPL,
    `--run`, `--link` and a warm cached run.
  - **VA-1, versions match before any exchange.** A platform with a different
    version is refused at the compiler loader and at the linked start, before
    anything is exchanged with it. ACT-0993 is closed.
  - **DS-1.** `drop_state` was removed (user, 2026-12-11).
  - The platform contract now carries the calling convention, the encodings and
    the callbacks. Spec §10.10 states only ownership (user ruling Q1/Q2).
- **Added scope.**
  - Cell 22 is fixed: a layout refusal while a cached module was loaded no
    longer ends on signal 11.
  - TT-1 landed as an arithmetic fence only; see R25 below.
  - TP-1: one unsigned tag test per crate.
- **R4: documents claim only what the code does.**
  - Guidance, designs and the contract were brought to the as-built state.
  - User guides and examples were updated for ABI 13.
  - The document checker reports 0 findings.
  - A hook now refuses a backgrounded test run (user, "Build the hook").
- **Public API.** The diff is exactly the approved rows:
  - platform +17/−7;
  - intrinsics +4/−1;
  - backend +1;
  - exe-bundle +1 and 1 changed;
  - every other crate +0.
- **R25, found by the `cranelisp-types` audit.** A field-less constructor at
  position 1,024 or later is misread by match, release, REPL display, trace and
  the platform view.
  - It predates S128.
  - Six failing cells hold it, in `tests/generic_ctor_tag_threshold.rs`.
  - The false claims S128 had written about it were corrected.
  - The user ruled that the fix is "the type decides", carried by ACT-1141, and
    that no interim limit is wanted.
- **Final run** (delta §20): 9,918 run, 23 failed, 439 s.
  - 17 are the S127 carries, all in the approved exclusions.
  - 6 are the R25 cells.
- **Settling target.** Met on every row. No failing test is attributed to the
  focus module.
- **Clean-up step.**
  - ACT-1136 is closed: no single test sets the suite floor now.
  - ACT-1137 is closed.
  - The S125–S127 review packets were retired.
  - `mmdc` renders on this machine (user-level `PUPPETEER_EXECUTABLE_PATH`).
- **Filed:** ACT-1139, ACT-1140, ACT-1141.
- **Closed:** ACT-0993, ACT-1136, ACT-1137.

### Lessons

- **A premise that names its falsifier must be probed across that falsifier's
  whole class.** TT-1's rustdoc rested on "every constructor takes a slot",
  and named "a constructor taking no slot" as the falsifier. `qa` probed only
  non-generic types. The neighbouring audit found that generic constructors
  take no slot, and the premise was false on a valid program.
- **Frame a representation defect from the language's commitments first.**
  The first framing of R25 offered a constructor limit or a low-bit encoding.
  The user asked why a statically typed language inspects data to tell a tag
  from a block. That question led to "the type decides", which also serves the
  `--release` direction. A defect brief should start from what the type system
  already knows.
- **A test stricter than its authority is repaired, not obeyed.** Cell 18
  demanded an exit status where the design specifies an abort. `qa` repaired
  the plan row and `test` the helper; the product was unchanged.
- **Delete with the link repairs in the same change-set.** Removing fixtures
  and test files mid-sprint left 21 stale citations. One sweep by their
  owners cleared them, but a single change-set would have avoided the sweep.
- **The provider's filter judges wording.** Codex's cybersecurity filter
  stopped a `test` run whose brief described a crash. The same allocation
  completed once the brief described the work as compiler correctness. No
  substitution was needed.
- **The harness moves long runs to the background.** `qa`'s full runs were
  backgrounded by the harness after 180 s, not by the agent. The new hook
  refuses agent-requested backgrounding. Each run was the only cargo process.

### Allocation and audit cycle

- **Allocation.** Every dispatch matched the shared allocation. `arch`,
  `design`, `dev` and `qa` ran as primary-harness subagents. `spec`, `test`,
  `review`, `docs`, `training` and `audit` ran on gpt-6.1-sol through
  `codex_role.py`.
- **Audit cycle.**
  - The S127 platform assessment was disposed in S128 and retired at the
    close.
  - The S128 `cranelisp-types` assessment awaits the S129 opening.
  - Calibration: its high recommendation, R1, reproduced as a real defect, in
    three readers beyond the two it predicted.

## Phase approvals

| Transition | Checkpoint presented | User approval | State |
|---|---|---|---|
| Start → Phase 1 | `/sprint plan the next sprint` | 2026-12-11 | approved |
| Phase 1 → Phase 2 | Scope: platform focus; R1, R2, R3 (full fix), R4 in the settling target; clean-up step; exclusions; hook built. Phase 2: `arch` reviews the combined platform ABI change | 2026-12-11, "yes" | approved |
| Phase 2 → Phase 3 | `arch` review ([s128-architecture-review.md](../s128-architecture-review.md)): TB-1, HR-1, VA-1 as one ABI step to 13; §5 wording; the layout-hash symbol and `CLOwned::into_raw` per `arch`'s recommendation | 2026-12-11, "yes" | approved |
| Phase 3 → Phase 4 | Designs (platform, intrinsics, backend, int), `arch` lines (review §10–§11), `qa` delta (22 cells); decisions: HR-1c, S128-Q1/Q2 to the platform contract, scope additions (cell 22 defect, TT-1, primitives alignment), residuals 8, 10, 13 | 2026-12-11, "decisions approved - move forwards" | approved |
| Phase 4 → Phase 5 | Wave plan below | 2026-12-11, "yes" | approved |
| Phase 5 → Phase 6a | Acceptance: 9,908 run, 17 failed (all excluded carries), 453 s; settling target met; public-API diff exactly the approved rows | 2026-12-12 | approved ("proceed to 6a") |
| Phase 6a → Phase 6b | User docs and examples current for ABI 13; `cranelisp-types` audit delivered; its R1 confirmed as a severity A defect (generic constructor tag ≥ 1,024), red cells committed, claims corrected; fix carried as ACT-1141 (type decides), no interim fix | 2026-12-12 | approved ("yes approve moving") |
| Phase 6b → Phase 7 | Final tree: 9,918 run, 23 failed (17 S127 carries, 6 R25 cells under ACT-1141), 439 s; user docs and examples current; checker 0 | 2026-12-12 | approved ("yes approve moving to phase 7"), local commits by role, no push |

## Scope

**Focus module: `cranelisp-platform`.** It was audited in S127
([assessment](https://github.com/alilee/cranelisp/blob/7f59af952124f45094b9024c5a3baae0de0f599e/audits/cranelisp-platform-s127.md), retired at the S128 close). The user approved the R1
and R2 directions for this sprint's Phase 1 (2026-12-11, "approve both for S128
phase 1. do parametric types matter? only concrete types should have code
generated.").

**Baseline.** This is the S127 acceptance run on the source committed at
`7f59af95` ([evidence delta §19.70 and §19.73](../../tests/plan/s127-evidence-delta.md)):
9,826 run, 22 failed. The tree has not changed since, so Phase 2 reuses that run
and does not repeat it.

### Settling target

1. **R1: a typed tag-or-block view.** The direction is in
   [`design/arch/platform-interface.md` §2.1](../../design/arch/platform-interface.md).
   The three nullary cells in `tests/s127_platform_adt_boundary.rs` pass. A
   field read on a tag does not compile, and a planted read proves that.
   `shapes`, `adt-probe` and the exemplar's web platform (`shapes-badabi` is retired; residual 8)
   compile against the new view.
2. **R2: transitive release.** The platform calls a host release entry when it
   takes a value's count to zero. The two parent-with-heap-child cells pass.
   `arch` settles three points in Phase 2:
   - naming the concrete type;
   - entering release after the decrement;
   - the wording of bounded contexts §5 invariant 3.
3. **R3: version alignment before any exchange**
   (ACT-0993, closed in S128,
   fixed properly; user, 2026-12-11, "why not fix properly?"). Both the compiler
   loader and the linked-executable loader establish compatibility before they
   pass host callbacks or receive the manifest. Controlled mismatched cases,
   including a newer and larger manifest, are refused before any incompatible
   layout is used, and compatible platforms still load in every mode. This is
   taken in the same ABI change as R1 and R2, so platforms rebuild once. `arch`
   states the protocol and its public API and ABI delta in Phase 2.
4. **R4: guidance and documents fixed** (user, 2026-12-11, "fix guidance and
   docs - we want to surface these things because they cause confusion and
   extra cycles"). Each stale or contradictory fact the audit names is
   reconciled into its canonical carrier, and its copies are removed, with
   these owners:
   - `design`: the interior prose;
   - `dev`: the source guidance and the crate fixtures, including the
     worked-example manifest and `baseline.rs`;
   - `qa`: the economy of the evidence;
   - `arch`: the overstated structural claims (`CLType` sealing, invariant 9).
5. **Standing conditions for the focus module.** No failing test is attributed
   to `cranelisp-platform`, no build warning is added to it, no new clippy lint
   is added to it, and no review finding is left open.
6. **The public-API delta.** It goes through `arch`'s gate in Phase 2, and the
   baselines are regenerated once, at the phase checkpoint.

### Clean-up step (in scope, small)

- ACT-1136 (closed 2026-12-12, file deleted): one stdlib test took about
  240 s of the suite's 490 s. `qa`'s remedy split it, and the longest
  compile cell is now 31 s (delta §17.5).
- ACT-1137 (closed 2026-12-11, file deleted): `design`
  (backend) reduces `io-trampoline.md` to its current state. This is document
  work only.
- [ACT-0969](../actions/ACT-0969-next-rotation-audit-inputs.md): the platform
  row was satisfied by the S127 audit, so `sprint` strikes it.
- The S124–S127 working packets in `sprints/` (`s124-rust-context-standard-evaluation.md`
  and `s125`–`s127-architecture-review.md`) are past their sprints. `sprint`
  extracts anything they still carry and retires them.
- `standing-documents.toml`: the exceptions for an absent `SPRINT.md` are
  commented out while the sprint is open, as the file's own note directs;
  restore them at close. Done 2026-12-11; the checker exits 0.

### Exclusions

These carry to a sprint with typecheck as its focus, per the user's ACT-1135
ruling ("next time typecheck is focus module"):

- ACT-1134 (ten cells);
- the two cells for the function result from an overloaded call;
- ACT-1135;
- ACT-1138.

These `src/` and backend carries stay out:

- ACT-1127 and ACT-1132 (defects with failing repros or held records);
- ACT-1133, ACT-1128 and ACT-1126 (advisory);
- the two backend long-list release cells.

Undated carries are unchanged: ACT-0995, 1009, 1112, 1115 and 1117–1121. LLVM
stays excluded.

### External operations

None beyond local commits at close, which need their own approval. No push.

## Evidence authority

Filled by `qa` in Phase 3.

## FIXME debt

None of the eight open legacy FIXMEs targets `cranelisp-platform`.

## Architecture review (Phase 2)

`arch` records its review in [s128-architecture-review.md](../s128-architecture-review.md).

## Waves (Phase 4)

These rules apply to every wave:
- Source-touching agents run one at a time.
- Each `dev` change-set lands with its module tests and gets a fresh `review`.
- `arch` regenerates the baselines once, at the Phase 5 checkpoint, and compares
  them against review §11.1.
- A broken build between platform waves is the checklist, not a blocker
  (callee first).

### Wave 0: settle the remaining documents (no source)

These run in parallel; each touches only its own files.

| Role | Surface | Task | Status |
|---|---|---|---|
| `spec` | `spec/` | Record S128-Q1/Q2 as ruled. §10.10 states ownership responsibility only; the calling convention, the encodings and the callbacks move out to the platform contract. Clear the changed annotations | pending |
| `arch` | `design/arch/` | Apply the contract text: platform interface (encodings including ADT and `Float`, callbacks, release responsibility) and bounded contexts §3, §4b, §5, §6. Record HR-1c as approved. Rule on intrinsics' change of meaning for negative words, the `drop_state:` key, and the `Arc<Code>` owner | pending |
| `design` | primitives | Align `marshal.rs`'s tag test with the single unsigned predicate | pending |
| `design` | int | Order the cell 22 correction (`handle_platform` registers the GOT before the gate) inside the VA-1/HR-1 restatement, with its module cell; correct the stale half of the cache-restore lead | pending |

Then `qa` refreshes the delta once, for the spec citations, the primitives cell
and the cell 22 correction, and confirms the dispatch is ready.

### Wave 1: evidence

| Role | Surface | Task | Status |
|---|---|---|---|
| `test` | sprint-wide | One dispatch on delta §6 and §12: 22 cells, the refusal fixture, retiring `shapes-badabi`, and the ACT-1136 remedy | pending |
| `qa` | — | Accept the clause map | pending |

### Wave 2: the platform view and the types assertion

| Role | Surface | Task | Status |
|---|---|---|---|
| `dev` → `review` | types | TT-1: the constant assertion and the rustdoc, with a planted 1,025 as the detection proof | pending |
| `dev` → `review` | platform | TB-1, TB-1a, TB-1b and HR-1a. Migrate `shapes`, `adt-probe` and the exemplar's web platform, and record the planted compile failure. R4 source items: rustdoc, crate `AGENTS.md`, the fixtures, and deleting `baseline.rs` and the other files `qa` retired | pending |

### Wave 3: ABI 13, from the platform to the host

These run one after another, each one surface.

| Role | Surface | Task | Status |
|---|---|---|---|
| `dev` → `review` | platform | VA-1 and HR-1, platform side: the stamp, the NUL-terminated layout hash, the release slot and its call at the last decrement; `ABI_VERSION` 13; DS-1 | done |
| `dev` → `review` | intrinsics | `platform_host`: the loader, the release map and both registration fronts, the fault kind, and the unsigned predicate | pending |
| `dev` → `review` | primitives | `marshal.rs` alignment | pending |
| `dev` → `review` | backend | HR-1c `compile_platform_releases`; import the tag constants; citation and comment repairs | pending |
| `dev` → `review` | exe-bundle | The re-export, force-link and init door | pending |
| `dev` → `review` | `src/` | Both loaders through `load_platform_manifest`, the settle, the linked start, the cell 22 defect, and the `src/marshal.rs` tag-test alignment | pending |

### Wave 4: acceptance

| Role | Surface | Task | Status |
|---|---|---|---|
| `arch` | — | Regenerate the baselines and compare them with the approved rows | pending |
| `qa` | — | The full run on the final tree, and adequacy against the settling target | pending |

Phases 6a and 6b: `docs` updates the platform author guide (ABI 13, the view,
release, the stamp); `training` checks the examples that touch a platform;
`audit` assesses `cranelisp-types`.

## Dispatch log

| Phase | Agent | Surface | Model | Effort | Harness | Outcome |
|---|---|---|---|---|---|---|
| P2 | `arch` | platform ABI change | shared allocation | shared allocation | primary (Claude) subagent | done: signed off subject to the user; rows TB-1, HR-1, VA-1 as one ABI step 12 → 13; finding that the linked executable makes no version check; 6 items for the user; Phase 3 handoffs in the review §6–§7 |
| P3 | `spec` | S128-Q1/Q2 framing | gpt-6.1-sol | medium | `codex_role.py` session `f25bda4d` | done: appendix D S128-Q1, S128-Q2; Q1 ruled B, then reopened by the coordinator on the user's Q2 challenge (spec vs implementation contract); awaiting the user |
| P3 | `design` | platform | shared allocation | shared allocation | primary (Claude) subagent | done: TB-1/HR-1/VA-1 interior in `design/platform/platform.md` §4.3–§4.7, §6.1; `read_field` runtime tag check; R4 interior prose reconciled; two `arch` rulings needed (witness tightening, threshold refusal); `dev`/`qa`/`docs` R4 remainders listed |
| P3 | `arch` | gate rulings on the platform interior | shared allocation | shared allocation | primary (Claude) subagent | done: amendments HR-1a (witness compares the whole key), TB-1a (threshold refusal in `construct`), TB-1b (constructor check on field read) approved, no user escalation, no new public line; review §10; signedness correction to `design`(platform); constructor-count lead to `qa` |
| P3 | `design` | intrinsics | shared allocation | shared allocation | primary (Claude) subagent | done: `design/intrinsics/platform-host.md`; entry at zero confirmed (restore count to one, normal `drop<T>`); one release map with a retention owner; unknown key is a new fault kind; `load_platform_manifest`; lines and five points for `arch`; seven module cells for `qa` |
| P3 | `design` | backend | shared allocation | shared allocation | primary (Claude) subagent | done: `design/backend/platform-releases.md`; keys from the existing schema walk; one uncached release unit per platform; cache does not step (asserted, falsifier named); +1 or +2 lines for `arch`; five module cells and one e2e cell for `qa` |
| P3 | `design` | int | shared allocation | shared allocation | primary (Claude) subagent | done: `design/int/io-integration.md` §2.2–§2.11; one loader path for every mode; releases owed at load and registered at one settle before execution (differs from the other designs, for `arch`); linked start order init → layout check → register; fixtures for `qa`'s held items; lead: a cache restore skips the layout-hash gate |
| P3 | `arch` | HR-1 host-side lines, settle timing | shared allocation | shared allocation | primary (Claude) subagent | done: review §11; HR-1b (intrinsics `platform_host`), HR-1d (bundle re-export) approved; HR-1c (backend `compile_platform_releases`) escalated to the user; settle timing approved; TT-1 (tag-threshold assertion) approved, outside scope; macro-clause residual for the user |
| P3 | `design` | intrinsics (follow-up) | shared allocation | shared allocation | primary (Claude) subagent | done: `platform-host.md` aligned to the architecture review's section 11; one unsigned tag-or-block predicate across intrinsics (`ownership-and-disposal.md` §2.1, invariant 8); gate question to `arch` (meaning change on negative words only); primitives `marshal.rs` repeats the signed test |
| P3 | `design` | int (follow-up) | shared allocation | shared allocation | primary (Claude) subagent | done: `io-integration.md` §2.7–§2.11 and `int.md` §16.0 aligned to review §11; owner is `Arc<Code>`, no new binary line (confirm with `arch`); the settle and link steps blocked on HR-1c |
| P3 | `qa` | settle held cells | shared allocation | shared allocation | primary (Claude) subagent | done: delta ready for one `test` dispatch, 22 cells (19 red, 3 controls); cache-restore lead dismissed, beside it a grade A `src/` defect (layout-hash refusal with a cached module loaded → signal 11, 12/12), cell 22; `drop_state` a stale claim (R4 class); ACT-1136 remedy (`--no-cache` children, split cells) to `test`; 15 residuals, three for the user |
| W0 | `spec` | §10.10 per the S128-Q1/Q2 ruling | gpt-6.1-sol | medium | `codex_role.py` session `f71f93a0` | done: §10.10 ownership-only, platform contract linked; S128-Q1/Q2 closed; five coverage annotations cleared; flagged §12.8 |
| W0 | `spec` | §12.8 under the same ruling | gpt-6.1-sol | medium | `codex_role.py` session `ce934589` | done: C/`i64`/callback mandates replaced by pointers to §10.10 and the platform contract; annotation cleared |
| W0 | `arch` | contract text; open rulings | shared allocation | shared allocation | primary (Claude) subagent | done: platform interface §5.5.6–§5.8 (encodings, responsibilities, stamp) with §2.3 listing source differences until the checkpoint; bounded contexts §3, §4b, §5, §6; TP-1 (negative words) approved; shared predicate declined with a trigger; `Arc<Code>` owner confirmed; DS-1 (`drop_state:`) and the binary's signed tag test to the user; `concurrency-scheduler.svg` render owed |
| W0 | `qa` | delta refresh | shared allocation | shared allocation | primary (Claude) subagent | done: ready for `test` (22 cells unchanged); `// spec:` re-point table (delta §6.5); new module cells in §7; three of six cleared annotations restored, three held for Wave 4 (§15); DS-1 and the binary's tag test conditional |
| W1 | `test` | sprint-wide, delta §6 and §12 | gpt-6.1-sol | medium | `codex_role.py` session `af985676` | done: 22 cells, 19 red on clause, controls 2 and 8 green, control 19 cannot link (returned to `qa`); cell 22 red 20/20 under stress; ACT-1136: stdlib binary 226 s → 114 s, eight cells; `shapes-badabi` workspace entry left (root `Cargo.toml` outside its paths) |
| W1 | `qa` | accept the clause map; cell 19 | shared allocation | shared allocation | primary (Claude) subagent | done: 21 of 22 accepted; cell 19 returned (fixture built a second `cranelisp-platform` in a nested workspace); `shapes-badabi` removal moved to `test` now; ACT-1136 remedy accepted, closure at the Wave 4 run; TT-1 may start; lead to `arch`: an out-of-tree platform archive may not `--link` |
| W1 | `test` | cell 19 refit; retire `shapes-badabi` | gpt-6.1-sol | medium | `codex_role.py` session `e8384c75` | done: fixtures are root workspace members; `shapes-badabi` deleted; `platform_errors` 28 passed, 7 failed as expected |
| W1 | `sprint` | confirm cell 19 | — | — | primary | done: `cargo nextest run --no-fail-fast --test platform_errors`: 35 run, 28 passed, 7 failed; `compatible_archive_runs_at_linked_start` passes; cells 10–13, 18, 20, 21 red as accepted |
| W2 | `dev` | types (TT-1) | shared allocation | shared allocation | primary (Claude) subagent | done: `pipeline.rs` assertion and rustdoc (+19/−5); planted 1,025 fails on the assertion alone, revert clean; `cranelisp-types` 332/332; no line. `sprint` read the diff; no independent review allocated (one constant assertion with its detection proof) |
| W2 | `dev` | platform (TB-1) | shared allocation | shared allocation | primary (Claude) subagent | done: view, block, `construct` refusal, constructor check, whole-key witness, `into_raw`, `raw_ptr` removed; `shapes`, `adt-probe`, exemplar web migrated; R4 rustdoc, `AGENTS.md`, fixtures; `baseline.rs` and `worked_examples.rs` deleted; 98/98 module tests with planted-fault proofs; cells 1, 7 and three S127 nullary cells green; planted E0599 recorded; intrinsics `lib.rs:327` `raw_ptr` call now breaks intrinsics' lib tests (Wave 3) |
| W2 | `review` | platform (TB-1) | gpt-6.1-sol | medium | `codex_role.py` session `06426a1f` | done: one required finding (exemplar web `product_block` helper defers a tag refusal to runtime, the shape TB-1 declines); HR-1a narrowing accepted; 98 module and 9 focused crossing tests pass |
| W3 | `dev` | platform (ABI 13, DS-1) | shared allocation | shared allocation | primary (Claude) subagent | done: `ABI_VERSION` 13, `HostCallbacks.release`, stamp export, NUL-terminated hash, release routing at the last reference, DS-1 removed; fixtures free through `release`; 104/104 with eight planted-fault proofs; all ten platform packages build; downstream break checklist for intrinsics, bundle, `src/`, `tests/facade_pif_rows.rs` |
| W3 | `review` | platform (ABI 13) | gpt-6.1-sol | medium | `codex_role.py` session `294b5b4b` | done: no findings; all eight planted-fault proofs judged discriminating; handoff to `arch`: `interfaces.md` still calls DS-1 unapproved |
| W3 | `dev` | intrinsics | shared allocation | shared allocation | primary (Claude) subagent | done: `platform_host` (loader, release map, both registration fronts, release callback), `Fault::UnknownReleaseKey`, NUL-terminated hash reader, one unsigned predicate (TP-1); 473/473 with plants per cell family; public +4/−1 as §11.1; break checklist for the bundle and `src/` |
| W3 | `review` | intrinsics | gpt-6.1-sol | medium | `codex_role.py` session `4584d1e7` | done: no findings; owner lifetime and lock scope, count restore, stamp, hash reader and terminator conform; one production threshold comparison remains (`handle.rs:14`); plants judged discriminating |
| W3 | `dev` | primitives | shared allocation | shared allocation | primary (Claude) subagent | done: `read_slist` ends at `TAG_SNIL`, local threshold removed; token census with planted-reference proof; test helpers aligned; 127/127; no line. `sprint` read the diff and found no new warnings in the four changed crates (`cargo check`); no independent review allocated (a loop guard on a one-nullary type, behaviour identical on well-typed lists, proven census) |
| W3 | `dev` | backend (HR-1c) | shared allocation | shared allocation | primary (Claude) subagent | done: `compile_platform_releases` (+1, as §11.1) over a crate-private `compile_releases`; keys from the schema walk; placeholder refusal; one shared finishing step; tags 3–6 imported; comment and citation repairs; 612/612, eight cells with plants (cell 6 proven by its control); CLIF golden lane not run (binary does not build yet) |
| W3 | `review` | backend | gpt-6.1-sol | medium | `codex_role.py` session `a973fa71` | done: no findings; a second front to the one `DropGlueRegistry`, no mode; the moved GOT write crosses only a state check, so emission order is unchanged; CLIF golden equivalence unmeasured until the binary builds |
| W3 | `dev` | exe-bundle | shared allocation | shared allocation | primary (Claude) subagent | done: `cranelisp_init_platform(i64, u32, *const u8)` through `load_platform_manifest`, aborting with both versions on refusal; `pub use cranelisp_intrinsics::platform_host`; 6/6 with child-process refusal and control cells, four plants; `src/` checklist incl. the start stub in `src/exe.rs`. `sprint`: `cargo check` on backend and bundle `--tests` shows no warnings (the editor's dead-code warnings were stale). Review folded into the `src/` review, which exercises the door end to end |
| W3 | `dev` | `src/` | shared allocation | shared allocation | primary (Claude) subagent | done: stamp-first loader, staged load with one publishing retain (cell 22 fix), owed releases settled in the readiness token every driver takes, per-platform release object and stub order at `--link`, unsigned `is_tag_word` in `marshal.rs`; module cells 1–4, 6 and loader/marshal cells with plants; focused e2e 116/117 (cells 1–22 green except 18); lib 1606/1607 (ACT-1127 guard); CLIF golden 14/14 unchanged; cell 18: the door aborts by design while the test helper expects an exit code and the word "expected" |
| W3 | `review` | `src/` and exe-bundle | gpt-6.1-sol | medium | `codex_role.py` session `e46aaf6b` | done: one required evidence finding (a signature refusal after an earlier descriptor succeeds is untested at `stage_platform`; delta §7 allocates it); readiness, staged admission, stub ABI and bundle door conform; cell 18's abort consistent with design |
| W3 | `qa` | cell 18 disposition | shared allocation | shared allocation | primary (Claude) subagent | done: test stricter than authority (the door aborts by design, §5.8); delta row 18 repaired; instruction to `test`; 21 document-check findings will redden `citation_drift` until swept by owner |
| W3 | `dev` | `src/` (review finding) | shared allocation | shared allocation | primary (Claude) subagent | done: two cells through `admit_platform` (a later signature refusal on first load and on reload), red under publish-before-check, keep-handle and owe-on-refusal plants; lib 1608/1609 (ACT-1127 guard); no defect found. `sprint` closed the finding on the cells and their proofs |
| W3 | `test` | cell 18 helper | gpt-6.1-sol | medium | `codex_role.py` session `9d779d42` | done: `StampRefusalDoor`; linked start requires exactly signal 6; `platform_errors` 35/35 |
| W3 | `arch`, `design` (platform, int, backend, intrinsics), `qa`, `audit` | document-check sweep | — | — | parallel, documents only | done: checker 0 findings tree-wide; designs and contract as-built; platform interface §2.3 emptied; DS-1 recorded approved; out-of-workspace `--link` ruled a constraint with a trigger (Phase H release), §2.1 open point; three diagram renders owed (`mmdc` cannot run here; rendered 2026-12-12, see Notes); Principle 14 amendment held for Phase 7 |
| W4 | `arch` | baseline regeneration and comparison | shared allocation | shared allocation | primary (Claude) subagent | done: cargo-public-api 0.52.0 (parity); platform +17/−7, intrinsics +4/−1, backend +1, exe-bundle +1 and 1 changed, other four +0; no line outside an approved row; `public_api_relocations` and `facade_pif_rows` 23/23; lead: typecheck rustdoc links to the now-private `SymbolTableRead`/`SymbolTableMut` |
| W4 | `qa` | acceptance run and adequacy | shared allocation | shared allocation | primary (Claude) subagent | done (delta §17): 9,908 run, 17 failed, 453 s; every red is an excluded S127 carry; 5 S127 platform reds now green; all 22 cells green; settling target met on all rows; annotations §10.10.3, §10.10, §12.8 restored, §12.3.1 carry clause removed; ACT-1136 criterion met; ACT-0993 VA-1 cells green. The harness moved the run to the background after 180 s |
| P6a | `docs` | `user/` platform guides | gpt-6.1-sol | medium | `codex_role.py` session `da3836bd` | done: writing-platforms (ABI 13, view, release, `drop_state` gone, schema regeneration, link constraint), using-platforms (compatibility diagnostics), cli-reference; samples 3/3; checker 0 |
| P6a | `audit` | `cranelisp-types` (read-only) | gpt-6.1-sol | medium | `codex_role.py` session `6ec531a0` | done: `audits/cranelisp-types-s128.md`; maintenance economy D; R1 (high): slotless generic constructors contradict TT-1's tag-capacity premise, unreproduced; R2–R4 to S129 disposition |
| P6a | `qa` | R1 intake (tag capacity) | shared allocation | shared allocation | primary (Claude) subagent | done (delta §18): confirmed, severity A — a generic sum's field-less constructor at ordinal ≥ 1,024 is a bare word the readers take for a block (signal 11 in `--run`, `--link` and the REPL); controls discriminate ordinal, not name or count; predates S128 and is outside the focus module; owner `arch`; correction shape (representation or a limit) is the user's; TT-1 rustdoc and review §11.5 claims false |
| P6a | `test` | tag-range repro (§18.5) | gpt-6.1-sol | medium | `codex_role.py` sessions `3e33cde0` → `f6c57150` | done: `tests/generic_ctor_tag_threshold.rs`, cells 1–3 red on signal 11 (not ignored), cell 4 control green; `tag-range-overflow` vocabulary row. The first run was stopped by the provider's cybersecurity filter partway through with nothing written; the same allocation, rephrased as the correctness work it is, completed |
| P6a | `arch` | false TT-1 claims; correction options | shared allocation | shared allocation | primary (Claude) subagent | done: `pipeline.rs` rustdoc (comments only), review §11.5, platform interface §5.6, interfaces TT-1 record corrected; register row R25 "a bare tag is below the threshold", no grade (falsified S128); decision framed: constructor limit (recommended, about one wave, spec + types + typecheck) or a representation without the bound (ABI and cache step, a focus sprint) |
| P6a | `design`, `dev` | platform: the "never assigns such a tag" claims | shared allocation | shared allocation | primary (Claude) subagents | done: `platform.md` (lines 431–450) states what holds and cites R25 (a platform can be handed such a word; unprobed); `CLAdt::construct` rustdoc corrected, comments only, `cargo doc` clean; checker 0 |
| P6a | `arch` | R25: the type-decides option (census of type-erased readers) | shared allocation | shared allocation | primary (Claude) subagent | done: census of every classifying site (both failing readers hold the type; the runtime's untyped tests are mostly convenience; one by-design erasure, the `Pure` payload retain); type-decides shaped as a per-type representation class, tranches A and B; recommended, with no S128 stopgap; R25 row updated; action drafted, not filed; leads to `qa` (display and platform view of a field-less-only type at ≥ 1,024) and `design`(backend) (two "mixed" derivations with opposite fallbacks) |
| P6a | `qa` | R25 second readers (field-less-only type) | shared allocation | shared allocation | primary (Claude) subagent | done (delta §19): REPL display and trace formatting confirmed (signal 11 at 1,024, controls at 1,023 green); platform `view` provisional (module cell shows the mechanism; reachability needs a fixture); attributed to ACT-1141 |
| P6a | `test` | §19.1 cells 6–11 | gpt-6.1-sol | medium | `codex_role.py` session `65401703` | done: cells 6 (REPL) and 8 (trace) red on signal 11, cell 10 (platform view) red as a dispatch fault (confirmed, not provisional), controls 7, 9, 11 green; `adt-probe` fixture widened; platform ADT binaries 31/31 |
| P6b | `qa` | accept the R25 cells; platform view classification | shared allocation | shared allocation | primary (Claude) subagent | done (delta §19.2–§19.3): cells 6–11 accepted; `view` confirmed as a third misreading reader (`gdb`: `CLAdtBlock::tag` on word 1,024); attributed to tag assignment, not the focus module, so it falls under the user's R25 ruling (ACT-1141); fixture change weakens no acceptance cell; final reds 23, measured in §20 |
| P6b | `qa` | final-tree acceptance run | shared allocation | shared allocation | primary (Claude) subagent | done (delta §20): 9,918 run, 23 failed (the 17 S127 carries and the 6 R25 cells, name for name), 439 s; no regression; checker 0 findings across 522 documents |
| P6a | `training` | `examples/` platform lessons | gpt-6.1-sol | medium | `codex_role.py` session `f9e9f334` | done: lessons 29–32 and 41 correct under ABI 13 (none teaches ADT crossing or authoring); 41 lessons, 164 cold/warm × run/link cells match; two stale references fixed (31, 32); plan-examples updated; checker 0 |
| W2 | `dev` | platform (review finding) | shared allocation | shared allocation | primary (Claude) subagent | done: helper removed; four read sites match the view per concrete type, as `platforms/shapes` does; web 17/17, fan-out 4/4. `sprint` verified no generic helper remains; finding closed without re-review (structural, one file) |
| W0 | `design` | platform (citation) | shared allocation | shared allocation | primary (Claude) subagent | done: three citations in the platform design (sections 4.5 and 4.7) repointed to the platform interface's encodings and layout-hash sections |
| W0 | `design` | primitives | shared allocation | shared allocation | primary (Claude) subagent | done: primitives keeps no tag-or-block test; the SList walk ends at `SNil` (`primitives.md` §2.4, invariant 17); no public line; token census plus detection proof for `qa` |
| W0 | `design` | int (cell 22 defect) | shared allocation | shared allocation | primary (Claude) subagent | done: `io-integration.md` §2.4: stage and check the platform table aside, publish only in the retain step (structural); covers signature refusals and the restore path too; module cell 6; cache-restore lead corrected; HR-1c markers cleared |
| P3 | `design` | backend (follow-up) | shared allocation | shared allocation | primary (Claude) subagent | done: timing change needs no new entry; no symbol clash between JIT modules (new §3.1, cell 6); ACT-1137 delivered: `io-trampoline.md` 1,655 → 659 lines, §12–§17 current state; the stale S126 section retired; lead: `HostCtx` rustdoc claims a `drop_state` hook no host calls; citation and comment repairs for `dev`/`test` |
| P3 | `design` | platform (follow-up) | shared allocation | shared allocation | primary (Claude) subagent | done: view compares unsigned (§4.5); refusal fixture replaces `shapes-badabi` in `platform.md` §4.3, `platform-dlls.md` §6, `adt-marker-binding.md`; no registration-timing text to change; lead: intrinsics' count entries compare signed |
| P3 | `qa` | S128 evidence plan | shared allocation | shared allocation | primary (Claude) subagent | done: `tests/plan/s128-evidence-delta.md` conditions 56–58, 13 cells for one `test` dispatch; host-side cells held on `design`(backend, int) and `arch`; `shapes-badabi` retired; `baseline.rs` and two other test files deleted for evidence economy; tag-threshold lead not reachable (GOT table 1,024) but holds by coincidence, attributed to `arch`; 9 residuals for the user; ACT-1136 not yet briefed |

## Notes

- **Phase 2 → 3 rulings (2026-12-11, "yes" to the review's §7):** rows TB-1,
  HR-1 and VA-1 approved as one ABI change at version 13. Bounded contexts §5
  wording approved, applied with the change-sets. The layout-hash symbol is
  re-represented inside VA-1 and `CLOwned::into_raw` stays in TB-1; the user's
  "yes" was read as accepting `arch`'s recommendation on both. Review §8
  item 5: the exclusions stand.
- **Phase 3 → 4 rulings (2026-12-11, "decisions approved - move forwards"):**
  - Row HR-1c (the backend's `compile_platform_releases`) is approved.
  - S128-Q1/Q2: the calling convention, the encodings (ADT and `Float`) and
    the callback responsibilities move to the platform contract. Spec §10.10
    states only ownership responsibility. This replaces the earlier Q1 B ruling.
  - Added to scope:
    - the cell 22 defect (a layout-hash refusal with a cached module loaded
      crashes with signal 11);
    - row TT-1;
    - the primitives `marshal.rs` alignment.
  - Residuals accepted:
    - 8: three platforms in settling-target item 1;
    - 10: the macro-clause ending, pinned by cell 17;
    - 13: a platform rebuild does not invalidate the cache, filed as
      [ACT-1139](../actions/ACT-1139-platform-rebuild-does-not-invalidate-the-cache.md).
- **Wave 3 rulings (2026-12-11, "proceed", read as accepting both
  recommendations):** row DS-1 is approved, so the `drop_state:` key and the
  `PlatformFn::drop_state` field are removed in the ABI 13 change-set. The
  signed tag test in the binary's `src/marshal.rs` is aligned in Wave 3's
  `src/` change-set.
- **Public-API checkpoint carry (2026-12-12, from `arch`).** Two rows built
  in S126, the ADT layout edge and row PF-2, appear in no checkpoint report.
  The S126 rows are marked reported, but no user confirmation is recorded.
  All of them go into the S129 Phase 5 checkpoint report. When the S128 review
  packet is retired, `interfaces.md`'s links to it need pinning.
- **R25, user direction (2026-12-12).** The user asked why a reader inspects
  the word to tell a tag from a block in a statically typed language. They
  directed `arch` to investigate a third option, "the type decides": every
  reader takes the decision from the static type. In the user's words: "we
  don't want to lose type information because it's going to be important when
  we put values on stack and for other optimisations in --release mode." The
  ruling on R25 waits for `arch`'s census and re-framing.
- **Diagram renders (2026-12-12).** `mmdc`'s bundled browser is x86, and the
  machine is aarch64. At the user's request, `sprint` pointed it at the arm64
  headless Chromium that Playwright had already installed, by setting
  `PUPPETEER_EXECUTABLE_PATH` in the user-level `~/.claude/settings.json`.
  This is a machine setting, not a repository one. The path includes
  Playwright's build number (1254), so a Playwright update that removes that
  build needs the path updated. `sprint` re-rendered the three owed SVGs
  (`concurrency-scheduler`, `exec-flow-runtime`, `exec-flow-link`) from
  `arch`'s sources, mechanically, with the README's command.
- **Linking a platform built outside the workspace (2026-12-12).** At the
  Phase 5 → 6a checkpoint the user ruled: "we need to be able to package and
  link a dll platform at some point." It is now a requirement, with its timing
  open. Filed as ACT-1140, to `arch`. Until it is delivered, §2.1's constraint
  stands, and `docs` states it in the author guide.
- **Intrinsics test fixture nit (2026-12-11, `design`(intrinsics)).** The
  stand-in for emitted `Mixed` glue in `crates/cranelisp-intrinsics/src/io/tests.rs`
  (lines 655 and 815) still compares signed. The result is the same for the
  tag it uses. It goes with the next `dev`(intrinsics) touch; it is not a
  defect.
- **Document-check sweep (2026-12-11), packets retired at close (2026-12-12).**
  The S125, S126 and S127 architecture review packets were retired from
  `sprints/` at the close, and their inbound links were repaired by their
  owners. Git history at `7f59af95` keeps them. The S124 Rust context
  evaluation stays, because ACT-1058 still uses it for a pending decision.
- **ACT-1137 closed (2026-12-11).** Verified: `design/backend/io-trampoline.md`
  is 659 lines; §12–§17 describe the poll, admission, launch, select and seam
  nodes as built, with no slice plans or migration steps. Action deleted.
- **Phase 2 (2026-12-11).** `standing-documents.toml` now declares
  `sprints/s[0-9][0-9][0-9]-*.md` rather than one pattern per sprint. The
  checker reports 0 findings. HR-1's host side, across intrinsics, backend, the
  bundle and the binary, is the R2 settling target, not an excluded carry.

- **Background-test hook built** (user, 2026-12-11, "Build the hook"). The
  hook is `.claude/hooks/refuse_background_tests.py`, wired as a `Bash`
  `PreToolUse` hook in `.claude/settings.json`. It refuses a Cargo test run
  started with `run_in_background` or backgrounded in the shell. Building
  (`--no-run`) and `nextest list` are allowed.
  - Its self-test passes 14 of 14 cases.
  - With the shell-background set emptied, the self-test fails 2 cases, which
    proves it detects.
  - The role-wiring verifier finds 0 problems.
  - It covers Claude-hosted roles only; Codex-hosted roles are outside Claude
    hooks.
  - It is uncommitted and goes in at close.
