# `src/` whole-context assessment — Sprint 129

**Date:** 2026-12-12. **Owner:** `audit`. Dated assessment for the coordinator
and user; no current product, design or method authority.

## Verdict

The acid test: a lean second implementation would retain the common compiler
session, staged publication, qualified resolution, code retention and thin
runtime client. It would not retain an unused generic axis, an operation whose
only effect is dropping its argument, or several contradictory accounts of
which mechanisms are built.

| Attribute | Grade | Assessment |
|---|---|---|
| Design quality | B | The compilation, REPL and watcher responsibilities are recognizable; execution and result ownership have useful common seams. Registration identity is not carried through every scheduler mutation. |
| Design realisation | C | Prepared publication and demand re-instantiation are live. Several active design statements still say delivered mechanisms are absent; residual registration windows remain explicitly unresolved. |
| Simplicity and volume | D | An unused linker parameter propagates through production readers and cross-context contracts; obsolete commit scaffolding and extensive migration prose add avoidable layers. |
| Duplication | C | Sum representation, result release and runtime execution substantially converge. Current source, master design, feature designs and entry guidance nevertheless maintain overlapping and sometimes inconsistent mechanism accounts. |
| Production-path coverage | C | Strong recent execution evidence and discriminating race hooks; three attributed carried failures remain, and one purported atomicity test observes no publication or live state. |
| Maintainability | C | Ordinary behavior has identifiable homes, but large orchestration modules, stale navigation and inherited generic propagation increase the reasoning needed for a change. |
| Memory freshness | C | Useful entry points coexist with false descriptions of pending implementation and bootstrap duplication. |

**Requirement fulfilment: substantially supported, incomplete.** Normal Run,
Link and REPL paths work in focused probes, and QA's final S129 run supports
the representation migration. The carried rebuild and capacity-diagnostic
failures prevent an unqualified conformance verdict. This audit is neither a
release certification nor an exhaustive requirement-to-test reconciliation.

**Maintenance economy: D.** Systemic avoidable weight remains across the
compiler's core generic interfaces, their binary consumers, explanatory
documents and evidence. The unused axis alone spans several contexts and six
binary files; local no-op scaffolding and stale authority amplify its cost.
Continued development is practicable. Correct behavior, prior approval and an
authorized deferral do not improve this grade or require immediate repair.

## Boundary, checkpoint and method

- Scope: `src/`, the compiler binary's compilation, CLI, REPL, session,
  persistence, cache, macro execution and developer tooling. The
  [bounded context](../design/arch/bounded-contexts.md#6-binary--int--src--cratescranelisp-exe-bundle)
  also includes exe-bundle, but this dispatch assesses `src/`; the linked
  artifact is exercised only at its client boundary. Runtime internals are
  outside this assessment.
- Checkpoint: `main` at `43a34ad3f5d1dcfb0b6ba6506c1d84c0009fa454`, plus
  the uncommitted S129 tree. The sorted `src/` file digest, hashing each
  repository-relative path, NUL and file bytes, was
  `af1d77f26c4a14f6c6987f7632acd66e5c2a3cbe57a66e13c63a58d5827c6a08`.
  This is a dirty-tree observation, not an atomic workspace snapshot.
- Governing inputs: root and applicable local guidance, the
  [delivery method](../sprints/METHOD.md#27-rolling-whole-context-audit),
  [audit contract](../.agents/skills/audit/SKILL.md), quality standards and
  document-maintenance support. Requirement-led reading preceded the design
  and source traces below.
- Read-only outside this assessment and the assigned scratch directory. No
  source remediation, action filing, build, nextest run, full suite, commit
  or remote operation. Existing QA results are explicitly secondary evidence.
- The S121 assessment was recovered with `git show
  07f46769^:audits/src-s121.md`. It is historical comparison only; its findings <!-- doc-check: literal reason="Historical report recovered from the stated Git checkpoint; absent from the current tree" -->
  were rechecked against current source.

## Required capability and posture

A user must be able to compile and run a project, produce an equivalent
standalone executable, or explore and change definitions interactively.
Names, imports, macros and errors must retain their specified meaning across
those routes. Reload and restart must preserve accepted source, expose useful
failures and permit recovery. The compiler must discover and run the specified
tests, report results, and continue after a test child ends. Optional agent
assistance must obey its documented activation and consent rules.

Authority comes from [modules](../spec/08-modules.md), especially §§8.1–8.8
and §8.11; [macros](../spec/09-macros.md); [IO](../spec/10-io.md);
[runtime semantics](../spec/12-runtime.md); [non-functional requirements](../spec/appendix-c-nfr.md);
and the [REPL/CLI specification](../repl/spec/index.md), especially invocation,
display, watching, persistence, test discovery, agent behavior and redefinition.
These requirements do not prescribe an empty linker parameter, a no-op commit
entry or the present number of maintained design accounts.

This is a pre-release 0.1.0 native compiler, operated locally, with persistent
source and compiled caches. Invalid native pointers can end a process, while
incorrect regeneration can lose user work. There is no service deployment,
database migration or independent operator control plane in this boundary.
Local changes are reversible; destabilizing an already working compiler has
a real cost, so maintenance findings are not instructions for a rewrite.

The smallest credible realization would have one mode-parameterized compiler
session; a module/dependency work graph; a staged check/compile/publication
boundary; code owners that retain published addresses; cache validation and
restoration; an input/display layer; and one source-preserving save/reload path.
The agent provider and test-child boundaries remain separate where they meet
external APIs or process termination. This is an economic counterfactual,
not a replacement architecture or new requirement.

## Realization, aggregate weight and path evidence

The census found 122 Rust files and 115,636 lines in `src/`: 24,526
line-comment lines, 7,612 blank lines and 83,498 other lines. Dedicated
`tests`/`*_tests` files contribute 32,340 lines; inline tests remain in the
other 83,296 file lines. These are reading-weight counts, not precise
production LOC or test coverage. `design/int/` has 31 Markdown files and
23,695 lines, including its memory, master and subordinate records. The master
alone has 7,692 lines. Size is not a quality threshold; R2–R4 identify actual
cost rather than inferring excess solely from these totals.

The largest production files include `session_v4/lifecycle.rs` (5,053 lines),
`scheduler.rs` (5,027), `worker.rs` (3,748), `process_form/dependency.rs`
(3,441), `save.rs` (3,215) and `session_v4/index_worker.rs` (2,823).
The 5,944-line worker test file aggregates many distinct publication and
planning scenarios. Its breadth makes risk attribution harder than tests
beside cohesive submodules, but does not establish that those cases duplicate
one another. No blanket test deletion or file-size refactor is recommended.

| Path or structure | Direct observation | Economic classification and limit |
|---|---|---|
| CLI → session → compilation | `main::run` constructs one `CompilerSession`, registers the entry, then selects execution, linking, test-child or REPL presentation. `cluster::process_cluster` and eval reach `process_form::process_cluster_once`. | Common language processing is directly required. Persistent workers and gap retry enable concurrent module compilation; a sequential replacement was not benchmarked, so concurrency is not certified as the uniquely cheapest implementation. |
| Check → compile → publish | `PreparedCommit` holds staging and decisions; `publish_prepared_generation_with` compiles under the target publication bracket, restores on error and installs authored records only after success. | Necessary enabling machinery for atomic replacement and safe native addresses. The no-op after publication has no corresponding obligation (R3). |
| Execution → observation → release | `ready_to_execute` waits for loads and installs platform releases; `ExecutionReady::run_program` calls intrinsics' driver. Run and the child test engine observe and release `OwnedProgramResult` before teardown. | Response to observed native lifetime/race faults. A raw address without its retained `Code` owner cannot substitute safely. The readiness token marks a completed settle, not an eternal guarantee against every future load. |
| Macro expansion | Shared form processing reaches the common expander and clause marshaller; `SList` reads use `SLIST_REPR`, while `Sexp` is read as its block-only type. | Required macro behavior plus necessary ownership adaptation. S129 removes a redundant small-word detector instead of adding another check. |
| Source save/reload | `regenerate_backing_file` refuses while locked; `write_backing_file` checks unseen disk changes before regeneration. `rebuild_from_file` separately waits for settle and takes a hold. | Source preservation is directly required; the remaining claim/hold interleaving is a real unresolved seam (R1). |
| Agent and test-child boundaries | Agent submissions use the existing command/eval route after validation and consent; document edits consult the session lock. Each test runs through the shared driver in the child. | Required human-facing behavior and process isolation. No live provider was contacted; the agent-free build and abnormal-child continuation were not re-executed here. |
| Trace controls | `trace_ring::LocalRing` supplies bounded buffers to the trace sinks; explicit exit flushing and retained code support diagnosis of native faults. | Response to observed risk, with common mechanics. This audit did not measure enabled/disabled trace overhead or prove the exit behavior on another OS. |
| Dependencies | Cargo dependencies provide codegen, concurrent maps, DLL loading, file events, line editing and TOML; the default agent adds optional HTTP/async dependencies behind a feature. | Present consumers justify the dependency categories. No build-size or dependency-removal claim follows without measurement. |

Source-directed sample traces support these paths; they do not establish every
interleaving, command or unsafe operation as correct.

### Executed observations and inherited evidence

Focused probes used the existing `target/debug/cranelisp`, SHA-256 <!-- doc-check: literal reason="Local built executable used for dated probes; not a committed artifact" -->
`ccb219afc654a1b21384c9ca49b54bce03d68ced9103a2c07c9c9a0a80cbf384`, with
environment-file loading disabled, an empty library search path, no agent,
and private scratch projects. No rebuild was performed, so the executable's
source identity is not independently established by these probes.

- `(defn main [] (primitives/pure 7))`: `--run --no-cache` exits 7 with empty
  stdout/stderr. `--link` succeeds; its executable also exits 7 with no output.
- A missing entry file exits 1, names its file and reports the missing source.
- REPL definition and application display the polymorphic function and
  `:primitives/Int 3`; a subsequent replacement completes and `/quit` exits 0.
- A generic type with 1,025 field-less constructors displays its last value
  as `:(user/Big primitives/Int) Big.C1024`, exiting 0 without a diagnostic.
- `rustfmt --check --edition 2024 src/session_v4/nice_worker.rs` exits 1,
  with three formatting hunks beginning at lines 1208, 1222 and 1266.

An initial Link invocation with `--no-cache` was refused as an invalid flag
combination; the successful Link probe omits it. This was probe setup, not a
compiler defect. Scratch transcripts and generated artifacts remain under
`/tmp/claude-501/s/156818899152/scratchpad/audit-src/`; they were not cleaned up.

QA's [S129 final evidence](../tests/plan/s129-evidence-delta.md#14-wave-5-the-acceptance-run-on-the-final-tree)
reports 10,037 run, 10,020 passed, 17 failed and one skipped in 486 seconds.
This audit read the record and selected corresponding source/tests; it did not
repeat that run. The record reports S129's representation cells green and
the carried failures unchanged. Bootstrap agreement tests and their planted
swaps are recorded there; no new detection-proof claim is made here.

## Findings and recommendations

Priorities below are assessment priorities, not release gates or QA defect
grades. Cost classes: **small** is a local edit/reconciliation; **medium**
is a bounded subsystem change with focused evidence; **large** crosses public
interfaces or several contexts. Every recommendation awaits disposition unless
an existing authorized disposition is stated explicitly.

### R1 — Reload registration protection remains incomplete

**Priority:** high for reconciliation; repair timing remains the user's.
**Evidence:** direct source plus existing failing evidence; additional paths
are inferences. **Cost:** medium. **Proposed owner:** `qa` intake/adequacy,
then `design` (int); coordinator routes implementation to `dev` (`src/`).

First sources opened were the actions' named scheduler/lifecycle/nice-worker
sites and the capacity test sources. In
[`rebuild_from_file`](../src/session_v4/lifecycle.rs), the settle wait and
`hold_for_rebuild` are separate operations; the boolean result of
`release_rebuild` is discarded. The carried
`a_load_claimed_before_the_rebuilds_hold_does_not_fail_the_rebuild` test in
[`nice_worker.rs`](../src/session_v4/nice_worker.rs) wins a real claim in the
window, then substitutes a direct `fail_generation` for the claimant's failed
prologue. It is narrower than an executing claimant and does not reproduce
the possible non-returning object wait. [ACT-1127](https://github.com/alilee/cranelisp/blob/0c1e874f/sprints/actions/ACT-1127-partial-module-after-refused-turn-retry.md)
already states both limits and the evidence owed.

The same distinction matters for
[ACT-1132](../sprints/actions/ACT-1132-scheduler-reports-not-gated-by-registration.md):
`record_structural_type_refusal`, `cache_static_closure` and `finish_restore`
still update by module identity without a registration parameter. That
supports the reported absence of protection, but this audit observed no stale
write through those paths. It does not promote all of them to reproduced
behavioral defects.

**Recommendation:** retain the existing carriers and their evidence limits;
have QA and design reconcile them as one registration-boundary problem before
the next repair. Favor a bounded structural solution where the owner finds it
adequate; do not prescribe more runtime rescans from this audit. ACT-1127's
user-authorized carry remains unchanged. The capacity-diagnostic failures
referenced by [ACT-1128](../sprints/actions/ACT-1128-generated-definition-chain-compile-cost.md)
remain separate; its profile-first performance question is not a demonstrated
cause of the registration fault.

### R2 — The unused linker axis still amplifies binary changes

**Priority:** moderate. **Evidence:** direct. **Cost:** large across contexts.
**Proposed owner:** `arch`, with sequential consumer work coordinated by `sprint`.

First opened the source named by
[ACT-1142](../sprints/actions/ACT-1142-remove-the-unused-linker-axis.md), then
its binary consumers. `SymbolTable.linker` is initialized to `None`; its
`LinkerStore` bound has no behavior. The binary fixes it to `()` in
[`code.rs`](../src/code.rs), while real JIT/linker retention travels through
the per-callable `Code` owner. Nevertheless `LinkerStore` occurs 30 times in
six binary files, and `SymbolTable<C, L>` occurs 22 times in display,
result ownership and cache-dependency readers. Signatures, explanatory prose
and upstream public contracts must all carry this unused distinction.

This is potential future extension weight, not a second necessary retention
mechanism. Removing the empty axis while retaining `Code` does not remove its
current retention behavior; ACT-1142's approved architectural account already
identifies the subtraction. This audit does not approve its API delta.

**Disposition already authorized:** the user deferred removal until the next
related signature change. **Recommendation:** reuse ACT-1142 and its trigger;
do not create a second action or reopen S129. The recurring maintenance cost
remains part of the current economy grade despite that reasonable timing choice.

### R3 — A retired commit operation and vacuous atomicity evidence remain

**Priority:** moderate. **Evidence:** direct source. **Cost:** small to medium.
**Proposed owner:** `design` (int) for the interior, `qa` for evidence claims;
`dev` (`src/`) for any approved subtraction.

[`cluster::insert_cluster`](../src/cluster.rs) returns `Ok(())` on both
branches and reads neither `_shared` nor `_target`. Its only operational
effect is dropping `ProcessedCluster`. One production caller in
[`worker.rs`](../src/worker.rs) invokes it after publication and readiness
notification. Ordinary scope exit can perform that destruction; no policy,
external boundary or error is enforced by the extra public function and `?`.

The local test `processed_cluster_failure_mode_atomicity_invariant` constructs
an empty carrier and drops it, with no assertion. It cannot detect a partial
live publication. `insert_cluster_installs_no_staged_record` in the worker
tests also spends a session fixture proving this no-op leaves a record alone.
These observations do not invalidate the independent real publication tests;
they identify evidence and scaffolding with negligible marginal discrimination.

**Recommendation:** at a publication-seam maintenance change, reconcile the
entry's public contract and remove or narrow this residue. Ask QA to remove
the empty-drop test's atomicity claim and judge whether the no-op test earns
retention after the operation is removed. Do not add a new atomicity suite
without first checking the existing worker publication cells. Public-surface
changes still require `arch` review. No behavior defect is alleged.

### R4 — Current navigation contradicts the delivered implementation

**Priority:** moderate. **Evidence:** direct source/document comparisons.
**Cost:** medium for bounded consolidation; individual corrections are small.
**Proposed owners:** `design` (int) for designs, `dev` (`src/`) for source
commentary and memory; `sprint` sequences their separate edits.

- [`design/int/AGENTS.md`](../design/int/AGENTS.md) and the
  [master's open-obligations section](../design/int/int.md#160-open-binaryint-obligations-verified-against-source-2026-09-21)
  describe the S127 load drive as not in source. The live
  [`process_form/dependency.rs`](../src/process_form/dependency.rs), settle
  and retire modules implement it, and S127/S129 evidence exercises it.
- The [sum-type design](../design/int/sum-type-words.md) and master still
  await review and the suite, while the sprint and QA record both completed.
  These status copies require coordination updates without explaining current
  compiler behavior. The master also describes `run_tests` as returning a
  report; the current engine writes child records and the supervisor returns
  the report.
- [`src/AGENTS.md`](../src/AGENTS.md)'s bootstrap paragraph says
  `register_synth_adt` mirrors typecheck's derivation. The implementation uses
  the shared `build_adt_entries` derivation; the S121 audit already credited
  this convergence. This memory falsely suggests a second layout author.
- Source has 19 `facades/` mentions in eight Rust files, including obsolete
  contract paths in cluster, cache and session entry commentary. The specific
  retired `typed-resolution-carrier.md` mention remains in
  [`worker/tests.rs`](../src/worker/tests.rs). These are source-comment
  observations, not a claim that every occurrence is a live broken Markdown link.
- The verified `nice_worker.rs` formatting differences are a small hygiene
  item, not evidence of a compiler behavior failure.

The cost is repeated reconciliation before someone can safely change the
normal path. A link checker can validate a destination without noticing that
its claim is false. Adding more status checkers is not the default remedy.

**Recommendation:** reconcile the named false claims, then fold completed
feature history into the master/subsystem homes where it adds missing current
intent; retire redundant status narratives instead of synchronizing them
forever. Preserve unresolved obligations and live citation anchors before
retirement. This is bounded consolidation, not a request to rewrite every
comment or delete documents by count. Include the small formatting correction
only when the source owner has the file reserved.

## Other observations, limits and prior-audit follow-through

- **Failing-count discrepancy:** the brief's five `src/` failures are not
  corroborated by QA's final run and its S128 §17.2 mapping. Those identify
  two capacity diagnostics plus the claim/hold test for `src/`; the two
  long-list release failures belong to backend. No additional two failing
  binary-runner tests were identified. `sprint` should ask `qa` to reconcile
  the brief with that mapping, without creating new defect work from a count.
- **Clippy:** roughly 360 `result_large_err` warnings is a dispatch/report
  observation, not a lint run performed here. The shared
  [`CranelispError`](../crates/cranelisp-types/src/error.rs) carries inline
  locations/platform errors through many binary `Result` signatures. There
  is no measured runtime or stack-cost attribution here. Do not box errors at
  hundreds of call sites merely from the count. At the next error-carrier
  change, `arch` can assess one representation change against API/ABI needs;
  a demonstrated stack/performance problem or loss of usable lint signal is
  the trigger for earlier investigation. Evidence needed is an actual lint
  inventory and, for performance, a profile. No committed backlog is proposed.
- **ACT-1133:** first read its cited runner-refusal test and diagnostic path.
  The refusal already names `discover-tests` and the referencing library
  function; the absent importing chain remains the action's usability
  question, not a new conformance defect. Keep its existing `dev`/`docs`
  alternatives rather than demanding an import-tracing subsystem now.
- **S121 F-1:** its missing production demand-instantiation consumer has
  changed: `worker::instantiate_captured_demands` calls
  `cranelisp_typecheck::instantiate_demands`. The named old
  `capture_instantiation_drivers`/`drive_t1_full_cure`/`extra_forms` replay
  sites are absent from `src/`. Do not carry the old implementation-gap
  finding forward as though it were still true.
- **S121 F-2:** the exact comment saying the declared REPL module was deleted
  is gone. R4 is the current, separately verified remaining drift.
- **S121 F-3:** publication has been decomposed into named preparation,
  guarded compilation, publication and recording helpers. Large files and
  substantial functions remain, but the old line spans are no longer useful
  scope. No general extraction campaign is justified by that historical row.
- No new behavior defect was established, so no missing permanent RED is
  disguised as a documentation finding. The audit does not close, re-grade
  or reattribute the existing defects. Requirement traceability, concurrency
  stress, allocator instrumentation, agent provider operation and portability
  remain bounded by the cited evidence, not proven by these probes.

## Disposition and handoff

| Recommendation | Proposed owner | Cost | Disposition |
|---|---|---|---|
| R1: reconcile the remaining registration windows and their evidence | `qa`, `design` (int), through `sprint` | medium | Pending; reuse ACT-1127/ACT-1132, preserving their distinct evidence limits and the authorized carry |
| R2: remove the unused axis at its existing trigger | `arch` | large, cross-context | User deferral already recorded in ACT-1142; no new implementation authorization |
| R3: subtract no-op publication residue and misleading evidence | `design` (int), `qa`, then `dev` (`src/`) | small–medium | Pending next-sprint user disposition; public delta through `arch` |
| R4: reconcile and consolidate current navigation | `design` (int), `dev` (`src/`) | medium; individual repairs small | Pending next-sprint user disposition |

**Next invocation:** return to `sprint` for the S129 checkpoint and the next
Phase-1 disposition with the user. Resolve the failing-count discrepancy with
`qa`; route accepted recommendations into existing or owner-current carriers.
The audit creates no action and does not block or advance the current phase.

## Assessment verification

The shared document checker completed with exit 0 and no findings, including
this assessment. A direct check also resolved every Markdown link's local path.
The `src/` digest remained unchanged after the probes and report authoring.
The only repository file authored by this audit is this assessment; scratch
artifacts remain at the location recorded above. No commit was made.
