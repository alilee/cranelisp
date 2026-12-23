# Sprint 129: The type decides, behind one representation

**Status**: CLOSED 2026-12-12 (Phase 7)

**Goal**: Whether a sum-type value is a bare tag or a block is decided from its
type, by one encapsulated representation that every producer and reader asks,
so the encoding can be revised without touching them.

**Audit**: `src/`, next in the rotation (last audited S121). Dispatched
read-only in Phase 6a.

## Outcome (2026-12-12)

- **The type decides tag or block, behind one representation.** The focus
  module is `cranelisp-types`.
  - `SumRepr` (`Tags`, `Blocks`, `TagOrBlock`) is derived on demand from the
    type. Every producer and reader asks it. The inline limit (1,024) is one
    private value, and `NULLARY_TAG_THRESHOLD` has left the public API.
  - All 22 cells of `tests/generic_ctor_tag_threshold.rs` pass. R25 is graded
    by property: two `unconstructable`, two `gated`, four asserted with named
    falsifiers. The user closed ACT-1141 on that grading ("close it").
  - D1: a mixed type whose field-less tags do not fit is held as blocks
    (§C.6.2, §12.1.4). D2: no second policy and no encapsulation measurement.
  - D3: platforms at ABI 14 read each type's case from the schema;
    `construct` checks the field count; an unparseable schema warns and loads
    at the REPL and is refused under `--run`.
  - `CACHE_SCHEMA_VERSION` 43 → 44.
- **Public API.** The diff is exactly the approved rows: types +18/−1,
  intrinsics +2/−2, backend +1/−1, every other crate 0.
- **Types audit.** R3: the rustdoc states current contracts, and ACT-0966 is
  closed. R4: `unwrap_io` unwraps only `primitives/IO`. R2 is deferred as
  ACT-1142. The assessment is disposed and retired.
- **User-facing (6a/6b).** `user/` D1–D7, `examples/` T1–T6 (replay 164 of
  164), the exemplar's schema preamble. The `src/` audit's R4 small corrections
  (designs, `src/AGENTS.md`, cheatsheet, retired citations in three crates,
  `nice_worker` formatting).
- **Defects found and fixed in 6b** (user, "now" and "fix now"):
  - F-1: the exemplar answers every puzzle; the guess step stops at the first
    solution, giving up `par-map-reduce` there (hard puzzle 23 s → 12 s).
  - L2: a confirmed agent edit no longer empties a held module's file.
  - L-4, L-5, L-6, submit before consent: commands that run code are refused
    beside a held module; the refusal names each held file and its own
    ancestor; `/time` and `/mem` refuse a definition after expansion,
    including in `begin`; an agent submit is refused before consent. Review's
    blocking finding on L-6 (a failed expansion admitted a publishing
    `begin`) was fixed and re-reviewed clean.
- **Rulings recorded.** §10.12.7 item 1 covers waiting, not computation
  between effects (spec, `effect-concurrency.md` Appendix B, user guide,
  exemplar plan). `/time` and `/mem` take no definition (REPL §3.1, §3.7). A
  REPL `begin`'s completed members stay, whatever the failure (§5.13.2, REPL
  §15.4). The §C.6.2 copy-on-write rule is carried by its annotation alone.
- **Run of record** (delta §19.9): 10,054 run, 19 failed, 463 s; agent lane
  93 of 93. The 19 are the 17 S128 carries, condition 65 (L1) and condition
  67 (L3). Condition 72's cell (L-7), accepted after the run, makes 20.
- **Carried on failing cells, no action** (delta §21.3): L1, a late save pairs
  one `mod` list with another body (B, `src/`); L3, a preamble quoting the
  hash marker (C, platform); L-7, a mixed `begin`'s definitions are not
  written (C, `src/`).
- **Settling target.** Met on every row. No failing test is attributed to the
  focus module.
- **Filed:** ACT-1142, ACT-1143, ACT-1144, ACT-1145.
- **Closed:** ACT-0966, ACT-1141.
- **Retired:** the S128 architecture review and the S128 types assessment,
  their inbound links pinned to `43a34ad3` by their owners.

### Lessons

- **A gate must refuse what it cannot classify.** The first L-6 preflight
  treated an argument whose expansion failed as admitted, and evaluation then
  published a `begin`'s earlier definitions. Independent review found it by
  reading source; the module matrix had no argument that failed to expand.
  Give a refusal matrix a failing-input row as well as accept and refuse rows.
- **Run the showcase adversarially.** `dev`'s exemplar assessment sent an
  empty puzzle and found an unbounded search (F-1), and the intake that
  followed found a data-loss path in `src/` (L2). Both predate S129. A
  user-facing pass that only replays the documented runs would have missed
  both.
- **A callee-first cascade needs a gate that does not need the whole build.**
  The workspace did not build between steps 3.1 and 3.6, and the suite's setup
  script needs the full build. A scratch nextest profile without the setup
  script gave each step a crate gate.
- **Design status lines decay the moment `dev` lands.** "Not in source" and
  "awaits review" went false within the sprint, several times, and three roles
  tripped over them. The design pass after implementation is part of the
  change-set, not a follow-up.
- **Use the harness's background mode, not `&`.** Two Codex runs launched with
  a shell `&` gave no completion notice and needed a watcher.
- **Phase 6b grows.** Four fix-now rulings led to a blocking review finding
  and a new pre-existing defect (L-7). Each correction went through evidence,
  review and a re-check, and the phase took about as long as Phase 5's
  cascade. Expect it when 6b touches `src/`.

### Allocation and audit cycle

- **Allocation.** Every dispatch matched the shared allocation. `arch`,
  `design`, `dev` and `qa` ran as primary-harness subagents. `spec`, `test`,
  `review`, `docs`, `training` and `audit` ran on gpt-6.1-sol through
  `codex_role.py`.
- **Audit cycle.**
  - The S128 `cranelisp-types` assessment was disposed in S129 and retired at
    the close.
  - The S129 `src/` assessment ([audits/src-s129.md](../../audits/src-s129.md))
    was disposed at the 6a checkpoint: R1 keeps ACT-1127 and ACT-1132, R2 is
    ACT-1142, R3 is ACT-1144, R4's small corrections were done and its
    consolidation is ACT-1145.
  - Calibration: R4's navigation findings were each confirmed against source;
    the 6a pass that followed found two defects the audit had not named.
- **Residuals no test holds** (delta §21.4): retention after a macro-expansion
  error; later `begin` members not processed after a non-module-load failure;
  a mixed `begin` that succeeds shows no definition echo; two of the 17 S128
  carries have no recorded grade.

## Phase approvals

| Transition | Checkpoint presented | User approval | State |
|---|---|---|---|
| Start → Phase 1 | `/sprint frame the next sprint` | 2026-12-12 | approved |
| Phase 1 → Phase 2 | Scope below; Phase 2: `arch` reviews the representation encapsulation, ACT-1141's public-API batches, R2's case and R4's contract | 2026-12-12, "yes" | approved |
| Phase 2 → Phase 3 | Review §2 contract; D1 to D4; Phase 3: `spec` (D1 wording), `arch` (R3 pass, SR-6 gate), `design` per surface, `qa` evidence plan | 2026-12-12, "approved contract and to move to phase 3" | approved |
| Phase 3 → Phase 4 | Designs for types, platform, intrinsics, primitives, backend, binary; rows SR-1 to SR-8, SR-3a–c, SR-4a, UI-1; `qa` delta ready (36 expected red at Wave 1); items for the user: SR-7, SR-8/ACT-1143, primitives trusted-base move, §C.6.2 COW rule carry, residuals | 2026-12-12, "carry on" (taken as approval, and as the default on the §C.6.2 COW rule: carried) | approved |
| Phase 4 → Phase 5 | Wave plan below | 2026-12-12, "yes" | approved |
| Phase 5 → Phase 6a | Acceptance: 10,037 run, 17 failed (carries only), 486 s; settling target met in evidence; baselines equal the approved rows; decisions: ACT-1141 closure by property, §C.6.2 copy-on-write carry | 2026-12-12, "accepted"; ACT-1141: "close it"; copy-on-write: "annotation is enough" | approved |
| Phase 6a → Phase 6b | 6a plans D1–D7, T1–T6, 6b-1; audit R1–R4; intake F-1, F-2 | 2026-12-12, "approved to proceed"; D6 "include"; F-1/F-2 to `qa` "agreed"; audit dispositions "agreed" | approved |
| Phase 6b → Phase 7 | re-check: 10,054 run, 19 failed (expected set), agent lane 93/93; decisions L-7 and its `spec` question. Earlier, 6b acceptance: 10,044 run, 19 failed (17 carries plus conditions 65 and 67), agent lane 93/93; decisions L-4, L-5, L-6, submit after consent | 2026-12-12, "approve moving"; L-7 "repro and carry"; `begin` members before a failure "stay" | approved |

## Scope

**Focus module: `cranelisp-types`.** The user chose it on 2026-12-12 with the
sum-type representation in the sprint.

**Baseline.** The S128 acceptance run on the final tree
([evidence delta §20](../../tests/plan/s128-evidence-delta.md)): 9,918 run, 23
failed. No source under `crates/`, `src/`, `stdlib/` or `tests/` has changed
since, so Phase 2 reuses that run.

### Settling target

1. **The sum-type representation, encapsulated
   ([ACT-1141](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/sprints/actions/ACT-1141-the-type-decides-tag-or-block.md)).**
   - The user's requirement (2026-12-12): the representation is encapsulated
     so its decisions can be revised. Keeping field-less tags below a
     threshold is one choice inside it, decidable later or switchable.
   - Producers and readers ask the representation; none outside it compares a
     word with `NULLARY_TAG_THRESHOLD`. Today 19 non-test files in six crates
     do.
   - `arch` designs the encapsulation and gates each public-API batch.
   - D1 (user, 2026-12-12, "agreed update the spec"): a type with both kinds
     whose field-less tags do not fit is held as blocks; `spec` rewords
     appendix C §C.6.2 and the qualifying statements.
   - D2 (user, 2026-12-12, "no need to test for the encapsulation - this
     design feature can be rationalised"): no second policy and no
     encapsulation measurement. The encapsulation rests on its structure:
     the threshold leaves the public API.
   - D3 (user, 2026-12-12, "agreed"): row SR-3, the platform reads the case
     from its schema, at ABI 14.
   - Done when ACT-1141's three conditions hold: R25 graded structural, every
     cell of `tests/generic_ctor_tag_threshold.rs` passing, and no reader
     outside a mixed type's own discriminant comparing with the threshold.
2. **Types audit R3** ([assessment](https://github.com/alilee/cranelisp/blob/43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454/audits/cranelisp-types-s128.md)): the
   crate's rustdoc and guidance state the current contract, with ACT-0966
   folded in (closed by `arch` in Wave 5; the file is deleted). `arch` owns it.
3. **Types audit R4:** `Type::unwrap_io` does what its contract says. `qa`
   takes the intake; `arch` chooses between the code and the contract.
4. **Standing conditions on `cranelisp-types`:** no failing test attributed to
   it; the public-API diff is exactly the approved batches.

### Types audit disposition (user, 2026-12-12)

- **R1:** disposed at S128 as R25 and ACT-1141.
- **R2, the unused linker parameter:** `arch` found no current use (review
  §6). D4 (user, 2026-12-12, "defer until related change"): carried by
  [ACT-1142](../actions/ACT-1142-remove-the-unused-linker-axis.md).
- **R3:** accepted, in scope (item 2). Its typecheck facade lead joins
  [ACT-1098](../actions/ACT-1098-typecheck-maintenance-economy-findings-from-the-s124-audit.md) R5.
- **R4:** accepted, in scope (item 3).

### Exclusions

The 17 failing cells other than R25's stay red with their owners
([S128 delta §17.2](../../tests/plan/s128-evidence-delta.md)).

- Typecheck: ACT-1134, the overloaded-call result, ACT-1135, ACT-1138.
  Candidate focus for S130.
- `src/`: ACT-1126, ACT-1127, ACT-1128, ACT-1132, ACT-1133.
- Backend: the long-list release.
- Platform: ACT-1139; ACT-1140, due by Phase H release scoping.
- R2's implementation.
- The undated carries listed in the [roadmap](../ROADMAP.md).

### External operations

None. Roles commit locally at close; no push.

## Evidence authority

`qa`'s [S129 evidence delta](../../tests/plan/s129-evidence-delta.md) owns the
conditions and their classes: acceptance 59, 62, 63; safety fences 60 and 61;
maintenance checks and diagnostic observers in its §4. Observers and
maintenance checks are reported, not gated on. Expected Wave 1 red set: 36
(delta §11).

## FIXME debt

None of the eight open legacy filings in `design/arch/fixmes/` targets this
scope.

## Architecture review (Phase 2)

[`arch`'s review](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/s129-architecture-review.md): the representation contract (§2), rows SR-1 to SR-6 and UI-1 (§3), sequencing (§4), measurements owed in the design window (§5), R2's subtraction (§6), R4 (§7), R3 and ACT-0966 (§8). User decisions D1 to D4 are in §9.

## Waves (Phase 4)

Allocation: `arch`, `dev`, `qa` as primary-harness subagents; `test` and
`review` through `codex_role.py`. Source-touching steps run one at a time.

### Wave 1: evidence

| Role | Surface | Task | Status |
|---|---|---|---|
| `test` | `tests/` | Delta §5.1–§5.3 and §5.5: fixtures, cells N1–N24, N26 restated, `// spec:` lines; focused run of the touched binaries | done: 271 run, 21 failed (13 new/restated reds, 6 ACT-1141, 2 carries) |
| `qa` | `tests/plan/` | Accept the delivery against delta §5.6; expected red set §11 (36) | done: accepted (delta §12); 21 of 36 confirmed focused, 15 carries on baseline |

### Wave 2: types, still building

| Role | Surface | Task | Status |
|---|---|---|---|
| `arch` | `cranelisp-types` | UI-1 with delta §7's failing module test first; `adt_layout_words` matches `primitives/Vec` by identity, with its cell; the five clippy warnings | done: types 359/359, clippy 0, workspace checks clean |

### Wave 3: the cascade (callee first)

The workspace does not build between SR-2 and the binary's step. Each crate's
own gate runs once its dependencies are migrated; no full run until the
chain ends. Intrinsics and backend are never built and run apart (SR-6
condition 5). Each step writes its delta §6 module cells and updates its
crate's `AGENTS.md` claims about the threshold.

| Step | Role | Surface | Task | Status |
|---|---|---|---|---|
| 3.1 | `arch` | `cranelisp-types` | SR-2: the threshold leaves the public API; the floor and inline-limit rustdoc (SR-3b, SR-8) | done: types 359/359, clippy 0; checklist in scratch `cascade/after-3.1.txt` |
| 3.2 | `dev` | `cranelisp-platform` | SR-3, SR-3a–c; ABI 14; the floor pin | done: 120/120; ABI 14; no public line added; one pre-existing clippy lint (S128 §17.3) |
| 3.3 | `dev` | `cranelisp-intrinsics` | SR-5, SR-6; list releases per ownership and disposal §5.1 | done: 484/484; four approved lines only; one fixture (`Vec` carrier as word 0) rebuilt after the falsifier fired |
| 3.4 | `dev` | `cranelisp-primitives` | Primitives §2.7: the one producer, `OPTION_REPR`, the list walk; trusted-base guard | done: 128/128, clippy 0; trusted base 15; no public line |
| 3.5 | `dev` | `cranelisp-backend` | SR-4, SR-4a; per-value `Pure` stamp; `CACHE_SCHEMA_VERSION` 43 → 44 in the same change-set | done: 637/637, clippy clean; public diff only SR-4a; CLIF golden deferred to 3.9 |
| 3.6 | `dev` | `src/` | The binary's design (`design/int/sum-type-words.md`); condition 61's agreement test; regenerate the three in-repo schemas at the REPL by that design's procedure | done: workspace builds; binary units 1,670/1,671 (the one is the ACT-1127 carry); agreement test with three planted swaps; three schemas regenerated and reloaded |
| 3.7 | `sprint` | — | Rebuild the runtime archive before link-mode evidence (SR-8) | done: prerequisite script exit 0; `libcranelisp_exe_bundle.a` newer than every types, intrinsics and primitives source |
| 3.8 | `test` | `tests/` | N25, after the generator writes the case; the code use of the removed threshold in `tests/trait_scrutinee_scalar_payload_0916.rs`; N26's and N23's adjustments | done: focused 176/176 across six binaries, no red |
| 3.9 | `qa` | — | Full run; Wave 1 reds green; no red outside the 17 carries | done (delta §13): 10,032 run, 22 failed, 571 s; all 19 S129 reds green; 17 carries; 2 maintenance (citation repaired; baselines owed at checkpoint); 3 wall-clock cells green alone; CLIF golden 14/14 unchanged |

### Wave 4: review and corrections

| Role | Surface | Task | Status |
|---|---|---|---|
| `review` | one per crate: types, platform, intrinsics, primitives, backend, `src/` | Read-only, run in parallel; each checks its surface's site list (SR-6 condition 1, backend §10, binary §8) against source | done: no important finding on types, platform, intrinsics, primitives, `src/`; backend 2 important (evidence) + 1 nit; 6 nits elsewhere |
| owners | as found | One prioritized correction basket; at most one finding-scoped re-review | done: backend 3 cells + `Construct` tightened; intrinsics null-carrier check removed with its cell; design docs current; no re-review |

### Wave 5: standing documents and acceptance

| Role | Surface | Task | Status |
|---|---|---|---|
| `arch` | `cranelisp-types`, `design/arch/` | R3 with ACT-0966; R25 regraded; `classify`-is-total text in `interfaces.md` and `concrete-boundary-type.md` §3.1; the stamp wording in `total-concreteness.md`; baselines regenerated once and compared with the approved rows | done: baselines types +18 −1, intrinsics +2 −2, backend +1 −1, others 0, every line in an approved row; R25 graded by property; ACT-0966 closed |
| `qa` | `tests/plan/`, annotation band | done (delta §14): 10,037 run, 17 failed (the carries only), 486 s; conditions 59–63 adequate; seven annotations restored. Acceptance run on the final tree; restore the seven cleared annotations as the [delta](../../tests/plan/s129-evidence-delta.md) maps them | pending |

## Dispatch log

| Wave | Agent | Surface | Model | Effort | Harness |
|---|---|---|---|---|---|
| Phase 2 | `arch` | architecture review | claude-fable-5-2 | medium | primary subagent; completed 2026-12-12 |
| Phase 3 | `spec` | D1 wording, `spec/` | gpt-6.1-sol | medium | `codex_role.py`, session 861b792d; completed: §4.2.1, §5.2.3, §12.1.4, §C.6.2, App. D record; seven annotations cleared to `Uncovered S129` |
| Phase 3 | `arch` | SR-1, `cranelisp-types` | claude-fable-5-2 | medium | primary subagent; completed: `sum_repr.rs` + 21 tests, six planted faults; crate 353/353 |
| Phase 3 | `design` | `cranelisp-platform` | claude-opus-5-5 | medium | primary subagent; completed: `platform.md` §4.5, §6.2; `platform-dlls.md`; three questions to `arch` |
| Phase 3 | `arch` | platform design questions | claude-fable-5-2 | medium | primary subagent; completed: rows SR-3a (construct checks field count), SR-3b (tag bound in ABI step rules), SR-3c (unparseable schema installs none); none escalated |
| Phase 3 | `design` | `cranelisp-platform`, finish against SR-3a–c | claude-opus-5-5 | medium | primary subagent, resumed; completed: no in-repo `construct` call refused; three crate tests to rework |
| Phase 3 | `design` | `cranelisp-intrinsics` | claude-opus-5-5 | medium | primary subagent; completed: §2.1 rewritten; SR-5/SR-6 lines; gdb census of 46 programs, no small word at any removed check; `Pure` witness made per value |
| Phase 3 | `arch` | SR-5/SR-6 gate; Option and archive-stamp leads | claude-fable-5-2 | medium | primary subagent; completed: SR-5/SR-6 approved with five conditions; SR-7 (`OPTION_REPR`) added; SR-8 (archive stamp) declined, ACT-1143 |
| Phase 3 | `arch` | SR-7, `cranelisp-types` | claude-fable-5-2 | medium | primary subagent; completed: `OPTION_REPR`, `TAG_NONE`, `TAG_SOME` + 2 tests, three planted faults caught; crate 355/355 |
| Phase 3 | `design` | `cranelisp-primitives` + `design/runtime/` | claude-opus-5-5 | medium | primary subagent; completed: §2.7; four `to_owned` sites listed with gdb tallies; two questions to `arch` |
| Phase 3 | `arch` | primitives questions | claude-fable-5-2 | medium | primary subagent; completed: one `adt.rs` producer approved (trusted base 16 → 15, three conditions); tag-arm discard confirmed, bare discard refused |
| Phase 3 | `design` | `cranelisp-primitives`, fold in `arch`'s answers | claude-opus-5-5 | medium | primary subagent, resumed; completed |
| Phase 3 | `design` | `cranelisp-backend` | claude-opus-5-5 | medium | primary subagent; completed: new `sum-representation.md`; gdb: 0 `sum_repr` misses over 4,448 classifications, `IO` glue 0 small words in 393,453 glue calls; one line beyond the rows to `arch` |
| Phase 3 | `arch` | `HeapCategory::classify` line | claude-fable-5-2 | medium | primary subagent; completed: row SR-4a approved (backend −1 +1) |
| Phase 3 | `design` | `cranelisp-backend`, fold in SR-4a | claude-opus-5-5 | medium | primary subagent, resumed; completed |
| Phase 3 | `design` | binary, `src/` | claude-opus-5-5 | medium | primary subagent; completed: new `sum-type-words.md`; one production `to_owned` site; REPL schema regeneration reproduced all three schemas byte for byte |
| Phase 3 | `qa` | evidence delta and readiness | claude-fable-5-2 | medium | primary subagent; completed: ready, Q-1 and Q-2 returned to `design` |
| Phase 3 | `design` | platform Q-1; intrinsics Q-2 | claude-opus-5-5 | medium | primary subagents, resumed; completed |
| Phase 3 | `qa` | fold Q-1, Q-2 into the delta | claude-fable-5-2 | medium | primary subagent, resumed; completed: ready, 36 expected red |
| W1 | `test` | `tests/` | gpt-6.1-sol | medium | `codex_role.py`, session 6b88d139; completed |
| W1 | `qa` | acceptance of Wave 1 | claude-fable-5-2 | medium | primary subagent; completed: accepted |
| W2 | `arch` | `cranelisp-types` | claude-fable-5-2 | medium | primary subagent; completed, red then green on each item |
| W3.1 | `arch` | `cranelisp-types`, SR-2 | claude-fable-5-2 | medium | primary subagent; completed |
| W3.2 | `dev` | `cranelisp-platform` | claude-opus-5-5 | medium | primary subagent; completed |
| W3.3 | `dev` | `cranelisp-intrinsics` | claude-opus-5-5 | medium | primary subagent; completed |
| W3.4 | `dev` | `cranelisp-primitives` | claude-opus-5-5 | medium | primary subagent; completed |
| W3.5 | `dev` | `cranelisp-backend` | claude-opus-5-5 | medium | primary subagent; completed |
| W3.6 | `dev` | `src/` | claude-opus-5-5 | medium | primary subagent; completed |
| W3.8 | `test` | `tests/` | gpt-6.1-sol | medium | `codex_role.py`, session 32e90b03; completed |
| W3.8 | `design` | binary doc currency | claude-opus-5-5 | medium | primary subagent, resumed; completed |
| W3.9 | `qa` | full run and acceptance of 3.8 | claude-fable-5-2 | medium | primary subagent; completed |
| W4 | `review` ×6 | types, platform, intrinsics, primitives, backend, `src/` | gpt-6.1-sol | medium | `codex_role.py`, parallel, read-only; completed |
| W4 | `dev` | `cranelisp-backend`, correction basket | claude-opus-5-5 | medium | primary subagent; completed: three cells, each red with its fix reverted; `Construct` non-empty by construction; 641/641; rustfmt clean |
| W4 | `dev` | `cranelisp-intrinsics`, correction basket | claude-opus-5-5 | medium | primary subagent; completed: 485/485, rustfmt clean |
| W5 | `arch` | types + `design/arch/` | claude-fable-5-2 | medium | primary subagent; completed |
| W5 | `qa` | acceptance run, annotations | claude-fable-5-2 | medium | primary subagent; completed |
| 6a | `docs` | `user/` assessment | gpt-6.1-sol | medium | `codex_role.py`; completed: D1–D7 plan, no defect |
| 6a | `training` | `examples/` assessment | gpt-6.1-sol | medium | `codex_role.py`; completed: 164/164 replay cells, T1–T6 plan |
| 6a | `audit` | `src/`, read-only | gpt-6.1-sol | medium | `codex_role.py`; completed: `audits/src-s129.md`, R1–R4 |
| 6a | `test` | five `// spec:` lines | gpt-6.1-sol | medium | `codex_role.py`; completed |
| 6a | `dev` | `stdlib/`, `exemplar/` assessment | claude-opus-5-5 | medium | primary subagent; completed: all documented runs clean; 6b-1 schema preamble; intake F-1, F-2 |
| 6a | `design` | platform and int design status currency | claude-opus-5-5 | medium | primary subagents; completed |
| 6a | `arch` | one `// spec:` line | claude-fable-5-2 | medium | primary subagent, resumed; completed |
| 6b | `docs` | `user/` D1–D7 | gpt-6.1-sol | medium | `codex_role.py`; completed: five pages, filtered samples 5/5, census 198 fences |
| 6b | `training` | `examples/` T1–T6 | gpt-6.1-sol | medium | `codex_role.py`; completed: replay 164/164, 253/253 exits |
| 6b | `design` | `design/int/` R4 small corrections | claude-opus-5-5 | medium | primary subagent; completed: S127 drive and `run_tests` corrected; two unbuilt items for `qa` |
| 6b | `qa` | intake F-1, F-2 | claude-fable-5-2 | medium | primary subagent; completed (delta §15): F-1 exemplar defect, small; F-2 runtime design limit. Resumed: delta §16, three defects (L1 split read, grade B; L2 held module's file emptied, grade A; L3 hash marker, grade C) |
| 6b | `test` | condition 64, F-1 red cells | gpt-6.1-sol | medium | `codex_role.py`; completed: two cells red on the missing response after about 20 s; control green |
| 6b | `test` | conditions 65, 66 red cells (L1 then L2) | gpt-6.1-sol | medium | `codex_role.py`, serial; completed: L1 red 5/5 on clause 2; L2 red on the file bytes; controls green |
| 6b | `qa` | accept conditions 64–66 cells; record rulings | claude-fable-5-2 | medium | primary subagent; completed (delta §17): all four accepted |
| 6b | `dev` | exemplar F-1 fix, F-2 limit in plan | claude-opus-5-5 | medium | primary subagent; completed: both cells and the new `tests.cl` case red, then green; runner 47; hard puzzle about 12 s and 10.2M allocations |
| 6b | `test` | exemplar runner count 46 → 47 | gpt-6.1-sol | medium | `codex_role.py`; completed: both runner cells pass |
| 6b | `dev` | `src/` L2 fix | claude-opus-5-5 | medium | primary subagent; completed: chokepoint and document-edit route guarded; cell and new module test red, then green; binary unit tier 1,672 with ACT-1127 the only red |
| 6b | `dev` | platform L3 failing module test (carry) | claude-opus-5-5 | medium | primary subagent; completed: `extract_layout_hash_ignores_marker_quoted_mid_line_in_preamble` red, control green; class `unanchored-marker-match` proposed for `qa` to ratify |
| 6b | `design` | `repl-lifecycle.md` §1.3.1 chokepoint | claude-opus-5-5 | medium | primary subagent; completed: both halves built; two unbuilt admission parts recorded |
| 6b | `review` | `exemplar/` F-1; `src/` L2 and 6b repairs | gpt-6.1-sol | medium | `codex_role.py`, two runs; completed: `src/` no finding; exemplar one advisory (many-solutions case accepts an unsolved grid) |
| 6b | `dev` | exemplar review advisory | claude-opus-5-5 | medium | primary subagent; completed: `is-solved` check, planted unchanged-grid fault caught (45 against 46) |
| 6b | `qa` | acceptance run; L3 class; two admission leads | claude-fable-5-2 | medium | primary subagent; completed (delta §18): 10,044 run, 19 failed (expected set), 474 s; agent lane 93/93; L-4, L-5, L-6 classified |
| 6b | `spec` | L-6: `/time` and `/mem` refuse a definition | gpt-6.1-sol | medium | `codex_role.py`; completed: §3.1 and §3.7 |
| 6b | `qa` | allocate L-4, L-5, L-6, submit-before-consent | claude-fable-5-2 | medium | primary subagent; completed (delta §19): conditions 68–71; one `test` brief; focused re-check |
| 6b | `spec` | L-6 scope: expansion and `begin` | gpt-6.1-sol | medium | `codex_role.py`; completed: §3.1, §3.7 |
| 6b | `test` | conditions 68, 70 cells; agent cell adjusted | gpt-6.1-sol | medium | `codex_role.py`; completed: three red, the control and the agent cell green |
| 6b | `qa` | accept held-correction cells | claude-fable-5-2 | medium | primary subagent, resumed; completed (delta §19.3.1): all five accepted, two clauses returned to `test` |
| 6b | `test` | two returned clauses | gpt-6.1-sol | medium | `codex_role.py`; edits only, runs nothing; completed |
| 6b | `dev` | `src/` conditions 68–71 | claude-opus-5-5 | medium | primary subagent; completed: M-68 to M-71 and three cells red, then green; touched `type_query.rs` and `process_form.rs` outside §19.6, so the re-check is a full run |
| 6b | `review` | `src/` conditions 68–71 | gpt-6.1-sol | medium | `codex_role.py`; completed: one blocking finding, a definition installed through `begin` after a failed expansion; one advisory, an unreachable fallback |
| 6b | `qa` | finding 1 reproduced; leads classified | claude-fable-5-2 | medium | primary subagent, resumed; completed (delta §19.8): finding 1 is a defect (`failure-collapse`, grade C); fallback unreachable; two-ancestor lead not a defect |
| 6b | `test` | finding-1 cell | gpt-6.1-sol | medium | `codex_role.py`; completed: cell 5 red on `/sig leaked` and the `(mdef)` file line |
| 6b | `qa` | accept cell 5 | claude-fable-5-2 | medium | primary subagent, resumed; completed: accepted |
| 6b | `dev` | `src/` finding 1, M-69 and M-70 additions, fallback, wording, doc comment | claude-opus-5-5 | medium | primary subagent, resumed; completed: cells 1–5 green; M-70 legs red, then green; M-69 two-holds test green before and after |
| 6b | `review` | finding-scoped re-review | gpt-6.1-sol | medium | `codex_role.py`; completed: no finding; finding 1 and advisory 2 closed |
| 6b | `qa` | full re-check after 68–71 | claude-fable-5-2 | medium | primary subagent; completed (delta §19.9): 10,054 run, 19 failed (expected set), 463 s; agent lane 93/93; 68–71 and finding 1 adequate; L-7 classified |
| 7 | `spec` | `begin` retention "stay" | gpt-6.1-sol | medium | `codex_role.py`; completed: §5.13.2 and REPL §15.4 |
| 7 | `audit` | retire `cranelisp-types-s128.md` | gpt-6.1-sol | medium | `codex_role.py`; completed: all four dispositions verified; file deleted |
| 7 | `arch` | pin s128 review links; S129 standing homes | claude-fable-5-2 | medium | primary subagent; completed: four links pinned; nothing moved; S129 policies homed |
| 7 | `design` | pin s128 review and ACT-1141 links (backend, intrinsics, int) | claude-opus-5-5 | medium | primary subagent; completed: nine links pinned |
| 7 | `qa` | L-7 brief; pin links; close summary | claude-fable-5-2 | medium | primary subagent; completed: condition 72; five links pinned; close summary §21; checker 0 |
| 7 | `test` | L-7 cell (condition 72) | gpt-6.1-sol | medium | `codex_role.py`; completed: red on the three file clauses |
| 7 | `qa` | accept L-7 cell; §5.13.2 band | claude-fable-5-2 | medium | primary subagent, resumed; completed: accepted; §5.13.2 marked partial |
| 6b | `design` | §1.3.1 after correction | claude-opus-5-5 | medium | primary subagent, resumed; completed |
| 6b | `design` | `repl-lifecycle.md` §1.3.1 after 68–71 | claude-opus-5-5 | medium | primary subagent; completed: built behaviour and the two open cases recorded |
| 6b | `arch` | backlog 0408 currency | claude-fable-5-2 | medium | primary subagent; completed: exemplar witnesses the serial cost only; the floor violation keeps an unmeasured F4 workload |
| 6b | `spec` | §10.12.7 item 1 boundary | gpt-6.1-sol | medium | `codex_role.py`; completed |
| 6b | `docs` | concurrency guide: compute limit | gpt-6.1-sol | medium | `codex_role.py`; completed |
| 6b | `arch` | `effect-concurrency.md` compute limit | claude-fable-5-2 | medium | primary subagent; completed: Appendix B bullet |
| 6b | `dev` | `cranelisp-platform` `Schema::parse` rustdoc | claude-opus-5-5 | medium | primary subagent; completed |
| 6b | `dev` | `src/` R4 small corrections | claude-opus-5-5 | medium | primary subagent; completed |
| 6b | `dev` | backend retired citations | claude-opus-5-5 | medium | primary subagent; completed |
| 6b | `dev` | typecheck retired citations | claude-opus-5-5 | medium | primary subagent; completed |
| 6b | `dev` | exemplar 6b-1 | claude-opus-5-5 | medium | primary subagent; completed: generated region byte-identical, smoke/user 0, tests 46, `main.cl` loads `web` |
| W4 | `design` | backend doc currency | claude-opus-5-5 | medium | primary subagent, resumed; completed |
| W4 | `design` | platform, primitives, intrinsics doc nits | claude-opus-5-5 | medium | primary subagents, resumed; completed |

## Notes

- 2026-12-12, Phase 6b → 7 rulings (user): L-7 "repro and carry" (`test`
  writes the failing cell; no fix); a REPL `begin`'s members that completed
  before a failing member "stay", for every failure, not only a module load
  (`spec` records it).
- 2026-12-12, L-7 (`qa` §19.9): any REPL `begin` holding a definition and an
  expression installs the definition but does not write it to the file
  (`src/main.rs::handle_compile_result` regenerates only when the turn's single
  result is defining). It predates S129. Grade C, small, owner `dev`(`src/`).
- 2026-12-12, unclassified lead from `qa` (§19.8 end), now L-7: an ordinary turn
  `(begin (mdef) (one))` keeps `leaked` defined, as language §5.13.2 allows,
  but the file at exit does not hold it. Whether REPL §15.1 requires the write
  is unread. One session, read once.
- 2026-12-12, after conditions 68–71, for the next `dev`(`src/`) pass:
  - review finding 1 (blocking: a failed expansion admits a `begin` that
    publishes earlier definitions);
  - review advisory 2 (remove the unreachable all-ancestors fallback);
  - the refusal's singular wording over a list of files;
  - the `CompilerSession` doc comment misplaced above `struct AncestorHeld`.

  For `qa` to classify: `settle_rebuild` may record only one of two newly
  failed ancestors, so the refusal names one at a time (not observed).
- 2026-12-12, L-6 scope: `qa` asked whether a `begin` holding a definition, and
  a macro expanding to one, count as definition forms. The language decides
  it: `def` is a macro expanding to `begin` (§5.5.2), and a REPL `begin` is a
  cluster of top-level forms (§5.13.2). So both are refused under the user's
  "no", with no new question; `spec` confirms the wording.
- 2026-12-12, Phase 6b → 7 checkpoint rulings (user): L-4 "fix now"; L-5 "fix
  now"; L-6 "no" (`/time` and `/mem` do not take a definition); submit refused
  before consent "fix now". Phase 7 is not yet approved; the corrections land
  in 6b and a short re-check returns to the user. The L-6 refusal sits in the
  same command branch as L-4, so it lands with the L-4 fix rather than
  carrying.
- 2026-12-12, Phase 6b (`design`, int): two parts of the ancestor-failure
  admission rule are unbuilt. Slash commands that run code (`/time`, `/mem`
  with an expression, `/run-tests`, `/run-all-tests`) check only the lock; the
  refusal names the refused modules' files but not the ancestor's. Both go to
  `qa` for classification at the final run.
- 2026-12-12, Phase 6b (`dev`, `src/` L2): a confirmed agent submit to a held
  module is still refused after consent (safe: admission and the chokepoint
  refuse it), where the document-edit route refuses before consent. This
  inconsistency is put to the user at the checkpoint.
- 2026-12-12, Phase 6b intake rulings (user): F-1 "now" — the exemplar's guess
  step stops at the first solution, giving up `par-map-reduce` there; §10.12.7
  item 1 "agreed" — it covers waiting, not computation between effects, and
  the limit is recorded by `spec`, `arch`, `docs` and the exemplar plan; L2
  "fix now"; L3 "carry" with a failing `dev` module test; L1 "carry" on its
  failing cell.
- 2026-12-12, Phase 6b (`dev`, exemplar): `extract_layout_hash`
  (`crates/cranelisp-platform/src/declare.rs`) takes the first `;; layout-hash:`
  anywhere in the file, so a schema preamble that quotes the marker reports the
  wrong hash. Goes to `qa` with the load-drive items for classification.
- 2026-12-12, Phase 6b (`design`, int): two S127 items are unbuilt and now
  worded as open, with no test or action holding them. The first is the
  declaration phase's single read: `retire_undeclared_children` and
  `read_saved_source` each read the file, so a save between them could pair one
  version's `mod` list with another's body. The second is the write
  chokepoint's save-route test. Both go to `qa` for classification. The §2.11
  heading and the unchecked §16.0 entries are added to ACT-1145.
- 2026-12-12, Phase 6b (`dev`, `src/`): left outside its brief, sprint-history
  narration in the touched comments, and two citations of FIXME 0176, which no
  longer exists in `design/arch/fixmes/`.
- 2026-12-12, Phase 6a → 6b rulings: D6 included; F-1 and F-2 to `qa` for
  attribution and minimal repros, fixed in 6b only if small, else carried with
  failing tests; audit R1 keeps ACT-1127 and ACT-1132, R2 stays ACT-1142, R3
  filed as ACT-1144, R4 small corrections in 6b and its consolidation filed as
  ACT-1145.
- 2026-12-12, Phase 6a plans (scratchpad): `docs` D1–D7, `training` T1–T6,
  `dev` 6b-1. `audit` `audits/src-s129.md` R1–R4. Exemplar intake from `dev`:
  F-1, an empty or near-empty puzzle never returns (exhaustive guess step);
  F-2, a compute-bound solve delays every other connection (17 s for `GET /`).
  Neither is attributed and neither is shown to be from S129.
- 2026-12-12, Phase 6a: `design`(platform) brought the platform design to the
  built ABI 14 contract. Owed: `dev`(platform) fixes `Schema::parse`'s rustdoc
  grammar (no case atom). For Phase 7, nine standing documents outside
  `sprints/` cite `sprints/s129-architecture-review.md`. Before the review
  retires, `arch` confirms `design/arch/interfaces.md` §Sum-type
  representation holds the standing policy, and the citations re-point to it
  or are pinned, as the S125–S127 packets were.
- 2026-12-12, Phase 5 → 6a, user rulings: ACT-1141 closes with R25 graded
  by property (its file is deleted at Phase 7); the §C.6.2 copy-on-write rule
  is carried by its annotation alone, with no action.
- 2026-12-12, Wave 5 (`arch`): six source comments outside types still cite
  the retired `typed-resolution-carrier.md` (backend `test_support.rs`,
  `compiler/apply.rs`, `compiler/literals.rs`; typecheck
  `traits/monomorphise.rs`, `program/support.rs`; `src/worker/tests.rs`).
  Lead for ACT-0971: `CompileContext` and `DisplayInfo` may have only
  test-support consumers. ACT-1141's closure is put to the user at the
  acceptance checkpoint: R25 is graded by property, with four properties
  asserted with named falsifiers (two approved in review §5; two arrive with
  SR-6).
- 2026-12-12, Wave 4 correction basket, by owner:
  - `dev`(backend), now: the trace baker's and the schema field rendering's
    `Vec` identity checks lack discriminating cells (important); the changed
    registry-error cell no longer reaches the registry's shape-error location
    (important; add a cell that passes classification and fails in the
    registry); `Construct::Fields(&[])` can bypass the case (nit; tighten if
    bounded).
  - `dev`(intrinsics), after backend: the stale null-carrier comment at
    `io/tests.rs` (nit), and removal of `read_select_branches`'s
    `vec_ptr == 0` check (`design`(intrinsics) decision).
  - `design`, now: `platform-dlls.md` release guidance and `platform.md`'s
    missing-key timing (platform); the s119 trusted-base `into_raw` locus
    (primitives); `read_select_branches`'s `vec_ptr == 0` check against the
    intrinsics reader table (intrinsics): decided, removal scheduled.
  - `arch`, Wave 5: `// spec:` traces on the new types tests, with `qa`
    confirming mappings; the intrinsics consumed-surface wording.
  - Pre-existing, not S129: `src/session_v4/nice_worker.rs` (last changed at `cc59af49`) is not rustfmt-clean; left as is.
  - No re-review allocated: the backend items are evidence additions, which
    `qa` judges at the Wave 5 acceptance.
- 2026-12-12, step 3.9: three wall-clock cells red in the full run, green
  alone (`concurrency_poll_capacity::…nplus1_parks`,
  `exemplar::s124_exemplar_tests_runner_lenient`,
  `trace_unrecorded_forms::s126_trace_work_margin_control`); suite 571 s
  against 439 s at S128 close, with another project loading the host. The
  Wave 5 run re-reads all four; a red there on a quiet host is intake.
- 2026-12-12, step 3.6, for `review` (`src/`): the display miss marker
  `<unrecorded-type:…>` was chosen by `dev`; two display fixtures register
  1,025 constructors as generic templates; `classify_result` adds one
  `result_large_err` (the crate carries 360 of that lint).
- 2026-12-12, step 3.5, for `review` (backend): three further bare-name
  `Vec` checks converted beyond §10 (trace baker choice, `vec_elem_type`,
  `vec_query_elem_from_fn_type`) plus the schema field rendering; two
  existing cells changed with moved behaviour
  (`a_registry_error_through_a_body_is_located_at_the_body`,
  `sequence_io_recursive_bind_keeps_the_matched_io_owned_until_release`).
- 2026-12-12, step 3.4, for `review` (primitives): `fieldless_value` is an
  `unsafe fn` (not in the design); three pre-existing test lints fixed.
  `design`(primitives) makes §5 and invariant 17 current (census retired) in
  Wave 5.
- 2026-12-12, step 3.3, for `review` (intrinsics): `dev` edited the
  consumed-surface note in `crates/cranelisp-intrinsics/src/lib.rs`, a facade
  doc `arch` approved; `io.rs::read_select_branches` keeps a `vec_ptr == 0`
  check outside the §2.1.1 table.
- 2026-12-12, step 3.1: mid-cascade crate gates cannot run the nextest
  setup script (it builds the runtime archive and platforms). Steps 3.1–3.5
  run their crate's lib tier with a scratch nextest config that omits the
  setup stanza; no repository file changes. The full run at 3.9 uses the
  repository config.
- 2026-12-12, Wave 1 acceptance (`qa`, delta §12): N23 and N24 turn green at
  step 3.5, not 3.2. Step 3.6 must not regenerate
  the stale fixture's schema in `platforms/schema-stale/`. Returned to `test`,
  none blocking: the stale fixture's lock file is untracked and not
  ignored (before the Wave 1 commit); N26's `error:` strip and N23's
  stdin-helper opt-in revisit with N25 at step 3.8.
- 2026-12-12, Phase 3: `arch` lead, in focus scope: `crates/cranelisp-types/src/heap.rs::adt_layout_words` matches `Vec` by bare name (conservative, not unsafe, by reading). `sprint` schedules `arch` to fix it with a unit test in Phase 5, with the regrade of R25 and the `classify`-is-total text in `interfaces.md` and `concrete-boundary-type.md` §3.1.
- 2026-12-12, Phase 3, for the Phase 3 → 4 checkpoint: primitives' trusted base moves a site (one `adt.rs` producer replaces the `option_int` and `build_runtime_list` adoptions; 16 → 15); primitives §2.4 requires the user to see it before implementation.
- 2026-12-12, Phase 3, for the Phase 3 → 4 checkpoint: SR-7 adds
  `OPTION_REPR`, `TAG_NONE`, `TAG_SOME` (types +3) and corrects review §2.4
  (`SList` was not the only runtime-known mixed type). SR-8 departs from
  review §5: no archive stamp in S129, carried by
  [ACT-1143](../actions/ACT-1143-linked-runtime-archive-not-stamped-against-the-compiler.md).
  Phase 5: `sprint` rebuilds the runtime archive after the intrinsics and
  primitives steps and before any link-mode evidence; the intrinsics and
  backend steps are not built and run apart (SR-6 condition 5).
- 2026-12-12, Phase 3: `design/runtime/s118-…` and `s119-…` are stale against SR-5/SR-6; `sprint` nominates the `design`(primitives) pass as their one writer this sprint.
- 2026-12-12, Phase 3: Phase 5 sequencing (SR-3c): the three in-repo platform schemas are regenerated at the REPL after the backend and binary steps, with no hand edit.
- 2026-12-12, Phase 3: SR-1 landed additively. Open on `cranelisp-types`:
  five pre-existing clippy warnings in `lifecycle.rs` and `module.rs` (the
  S128 audit's "owned observations for arch"); `sprint` routes them to
  `arch` with the R3 pass, to meet the standing condition. `qa` lead from
  `arch`: `SLIST_REPR` derives from the marshal tag constants, not from
  typecheck's registration of `SList`.
- 2026-12-12, Phase 2 → 3: the user approved the review's §2 contract and
  D1 to D4. Sequencing deviation from review §4: row UI-1 changes behaviour,
  so it lands in Phase 5 after `qa`'s failing test; row SR-1 is additive and
  lands in Phase 3.
- 2026-12-12, Phase 1: the user required the representation to be
  encapsulated, with the threshold optimisation revisable or switchable. The
  ACT-1141 Phase 3 question (a mixed type whose field-less tags do not fit)
  becomes a choice inside that encapsulation; `arch` states in Phase 2 whether
  it still needs a ruling in S129.
