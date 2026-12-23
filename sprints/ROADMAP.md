# Cranelisp Delivery Roadmap

Owner: sprint. This roadmap records delivery direction and future sequencing.
The [active sprint](SPRINT.md) owns current execution; [architecture guidance](../design/arch/AGENTS.md)
owns technical contracts, and the [test plan](../tests/plan/PLAN.md) owns assurance.

## Phases

| Phase | Description | Status |
|-------|-------------|--------|
| A | Extract: spec completion, architecture contracts, QA plan | COMPLETE |
| B | Scaffold: crate structure, interfaces, AGENTS.md files, experience specs | COMPLETE |
| C | Ring 0 — Core: expressions, types, functions, let, if, match | COMPLETE |
| D | Ring 1 — Heap: strings, ADTs, closures, reference counting | COMPLETE |
| E | Ring 2 — Abstraction: traits, modules, constrained polymorphism | COMPLETE |
| F | Ring 3 — Meta: macros, derive, standard library | COMPLETE |
| G | Ring 4 — Effects: IO, platforms, parallelism, REPL, caching | COMPLETE (S80 closeout; pre-H mainline cleared through S83; **full IO auto-parallelism wired + witnessed S85** — FIXME 0367 resolved, the deferral closed) |
| H | Release compiler: reliability, ownership/memory-model and release-performance work. | Active; S130 closed 2026-12-23, S131 next. Dev-tier optimisation follows Principle 27; future performance work follows its measured re-entry conditions below. |

## Sprints

The [active sprint](SPRINT.md) owns current scope, approvals, execution status
and remaining work. [Closed sprint records](archive/) own dated outcomes,
evidence and carries; a closed sprint does not imply an all-green release or
resolution of every carry. The current action and legacy-filing registers,
linked from root guidance, retain unresolved obligations.

Ordinary working history is recoverable from [the earlier roadmap](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/sprints/ROADMAP.md).
Sprint 26 has no standalone archive file; its pipeline-adapter outcome is
recorded in [Sprint 27's context](archive/sprint-27.md#context) and that historical
roadmap.

## Forward Plan

### Next sprint — S131

S130 closed on 2026-12-23 ([record](archive/sprint-130.md)): most language
questions are ruled, and nine known defects of grade A or B are carried by the
user's acceptance. Phase 1 of S131 chooses the scope, and should choose less
than S130 did: one module or one cause. The audit rotation resumes with
`cranelisp-backend`. Candidates, in the order `sprint` recommends:

1. **One compiled copy of each instance** (XM1, grade A):
   [ACT-1148](actions/ACT-1148-one-compiled-copy-of-each-instance.md). The user's
   ruling on Q-0069 opens S131 with it; a measured prototype comes before the
   build.
2. **Calls to functions of several forms, with trait defaults** (typecheck; LV2
   to LV5, OB1, AD1, GS20). One cause: every such call waits, even when one form
   already fits. Q-0106 rules what a default may infer, and the two are designed
   together.
   - First, `spec` answers whether the forms of one function are always one
     recursive group, and puts Q-0106's edge cases to the user as one question.
   - `design` sizes the change at 150 to 300 lines, at high risk. Nothing more is
     patched into `drain.rs` before it.
3. **Aliases and imports that change meaning** (AL1, grade A; AL2, IB1), once the
   user rules [Q-0089](questions/first/Q-0089-an-alias-that-changes-existing-paths.md)
   and [Q-0093](questions/first/Q-0093-which-modules-implementations-a-call-may-use.md).
4. **A redefinition that keeps old callers:**
   [ACT-1155](actions/ACT-1155-redefinition-that-keeps-old-callers.md), the interim
   the user ruled in Q-0099. The undo stack and the recursive recompile come later.
5. **Small defects with a failing test:** TC1, VC8, CX2, MB1, LO1, HK1, MX1, TN1,
   G1 and the lock's advice on a missing file; and the 12 rules without a cell
   ([S130 evidence delta §13.219](../tests/plan/s130-evidence-delta.md)).
   - TN1 needs a ruling first: how the name of a trait's method reads in a trace.
   - The undocumented `lambda` form needs one too: it stays or goes.
6. **Filed in S130:** ACT-1146, 1147, 1149, 1150, 1152, 1153 and 1154.
7. **Older carries:** [ACT-1138](actions/ACT-1138-typecheck-builtin-docstring-copy.md)
   and [ACT-1098](actions/ACT-1098-typecheck-maintenance-economy-findings-from-the-s124-audit.md)
   R5 (typecheck); ACT-1126, 1133, 1144 and 1145 (`src/`);
   [ACT-1140](actions/ACT-1140-link-a-platform-built-outside-the-workspace.md) and
   [ACT-1143](actions/ACT-1143-linked-runtime-archive-not-stamped-against-the-compiler.md)
   by Phase H release scoping;
   [ACT-1142](actions/ACT-1142-remove-the-unused-linker-axis.md) with a related change.

The questions in `questions/next/` and `questions/last/` are taken up with the
work that needs them, or withdrawn at the framing; five at most are put to the
user at once. At its close, S131 counts PP2's row once more (evidence delta
§13.219), and retires `sprints/s130-architecture-review.md` after its inbound
links are pinned.

Carried without a date:
- [ACT-1009](actions/ACT-1009-repl-restore-last-known-good.md), deferred by the
  user in S130;
- [ACT-1115](actions/ACT-1115-reanchoring-fallback-when-nothing-expanded.md);
- [ACT-1117](actions/ACT-1117-move-result-from-primitives-to-the-library.md): built;
  the language text still places `Result` in `primitives`, and `spec` brings the
  user the wording;
- [ACT-1120](actions/ACT-1120-scalar-ordering-primitive-for-ord-string.md), waiting
  on [Q-0003](questions/last/Q-0003-string-ordering-contract.md);
- [ACT-1128](actions/ACT-1128-generated-definition-chain-compile-cost.md): the
  profile of a slow generated chain;
- [ACT-1132](actions/ACT-1132-scheduler-reports-not-gated-by-registration.md),
  accepted by the user as a residual;
- ACT-1118 and ACT-1121.

LLVM stays excluded by user direction.

### Next increment — coverage assurance and shared standard

[ACT-0962](actions/ACT-0962-coverage-assurance-and-shared-standard.md) carries
trustworthy requirement-gap reporting and convergence through se-agentic across
Cranelisp, feedback-dev and magic. The action
owns the next increment's coverage scope and completion evidence.

### Future agent configuration and eval comparisons

[ACT-0960](actions/ACT-0960-agent-configuration-and-model-comparison.md) carries
project-TOML agent configuration, GPT/OpenAI integration and combined multi-model
eval reports. These are deferred to future sprints.

## Delivery history and retained direction

### Pre-Phase-H consolidation arc — COMPLETE (S86 + S87) — Phase H scope decided

The language-facing rebaseline and hygiene outcomes are retained in
[Sprint 86](archive/sprint-86.md) and [Sprint 87](archive/sprint-87.md).
Current user documentation, examples and the exemplar have their own root-linked
owners; the old rebaseline plan is not an additional maintenance checklist.

### Agentic-REPL track — capability ladder (S88 → S90; first track after the pre-H arc)

The capability ladder delivered in [S88](archive/sprint-88.md),
[S89](archive/sprint-89.md), [S90](archive/sprint-90.md) and
[S91](archive/sprint-91.md) is recorded in those outcomes. The
[embedded-agent architecture](../design/arch/repl-embedded-agent.md) owns the
capability model; current evaluation work is scoped in S122.
Self-tuning and automated curation remain deferred by user direction; the
existing log/trace is the manual-insight substrate. This is separate from
establishing repeatable evaluation.

### Phase H sequencing — the effect-concurrency track precedes `--release` (S87, user direction 2026-06-21)

The user ordered the agent track before effect concurrency, then the release
compiler work. Release optimizations must respect the settled concurrency and
ownership models; their contracts live in the architecture documents linked
below. The dated track sequence is preserved in the closed sprint records.

When `--release` is introduced, it must support `-o` / `--output` for selecting
the produced artifact path, as link mode does (user direction, 2026-09-22).
Output-path options belong to link/release artifact production, not ordinary
run or REPL execution. This is a release-work requirement, not a delivered CLI
mode.

### Effect-concurrency track — delivery sequence (ratified S92)

The [effect-concurrency contract](../design/arch/effect-concurrency.md) owns
the model and its current implementation limits. The original slice outcomes
and platform transitions are retained in [S92](archive/sprint-92.md),
[S93](archive/sprint-93.md), [S94](archive/sprint-94.md),
[S95](archive/sprint-95.md), [S96](archive/sprint-96.md),
[S97](archive/sprint-97.md) and [S98](archive/sprint-98.md).
The optional developer-facing strand inspector remains unscheduled; the
contract retains its observability context. Old ABI transition plans do not
specify the current platform contract.

### Compiler-internal concurrency race — ✅ RESOLVED (S93, the reactor gate)

The [Sprint 93 record](archive/sprint-93.md) owns the race correction and its
reactor-gate evidence. Subsequent concurrency, memory-model and usability
outcomes are in the closed S94–S107 records, including the
[S105 measurement outcome](archive/sprint-105.md) and
[S106 performance-track disposition](archive/sprint-106.md).

The suspended performance work has one current home: the
[performance backlog](../design/arch/backlog/performance.md), with retained
analysis and re-entry triggers. Its consolidation does not schedule it.
The later [`/learn` specification action](actions/ACT-0951-specify-learn-feature.md)
owns the prerequisite for tutorial-engine implementation; old Phase-H forecasts
do not supply that approval.

### Phase H — ownership-inference delivery sequence (designed S100, ratified at S100 close)

The ownership design and initial read/write-path delivery are recorded in
[S100](archive/sprint-100.md), [S101](archive/sprint-101.md),
[S102](archive/sprint-102.md) and [S103](archive/sprint-103.md). The later
[S104](archive/sprint-104.md) and [S105](archive/sprint-105.md) measurements
changed the parallel-floor premise; the old per-sprint forecasts are not
current acceptance gates.

The [ownership-inference contract](../design/arch/ownership-inference.md)
owns technical staging. The [performance backlog](../design/arch/backlog/performance.md)
owns suspended work and re-entry triggers. Multi-field scalar replacement and
register-resident loop locals remain possible future scope, subject to a new
sprint decision. No release backend implementation is authorized by this
roadmap; LLVM is outside the user's current direction.

### Testing-driven defect-fix umbrella — S108 ✅ CLOSED 2026-07-12

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 108 record](archive/sprint-108.md).

### Broad batch — written-type-var semantics + dotted-ctor + defect/audit hygiene — S109 ✅ CLOSED 2026-07-15

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 109 record](archive/sprint-109.md).

### Backend pure keyed-lookup consumer (0583 centrepiece) + src-audit hygiene drain — S110 ✅ CLOSED 2026-07-16

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 110 record](archive/sprint-110.md).

### vec-assoc COW ownership root + backend audit-drain + quasiquote normative + memory-safety-soundness finding — S111 ✅ CLOSED 2026-07-18

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 111 record](archive/sprint-111.md).

### The 0628/I-C compiler wave — corrected §5.1.2 multi-sig inference + the settled trait/impl kind model — S112 ✅ CLOSED 2026-07-19

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 112 record](archive/sprint-112.md).

### Reliability risk-first + the S112 defect-family drain — S113 ✅ CLOSED 2026-07-20

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 113 record](archive/sprint-113.md).

### The typed resolution carrier + full S113-ledger drain — S114 ✅ CLOSED 2026-07-20

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 114 record](archive/sprint-114.md).

### Stabilise — clean & green + the assertion ladder + the constructor-form ruling arc — S115 ✅ CLOSED 2026-07-22

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 115 record](archive/sprint-115.md).

### Safety First, Settled Syntax — S116 ✅ CLOSED 2026-07-23 (explicit carry)

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 116 record](archive/sprint-116.md).

### Conformance and Recovery — S117 ✅ CLOSED 2026-07-25

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 117 record](archive/sprint-117.md).

### Instrumented Ownership Closure — S118 ✅ CLOSED 2026-07-26 (descoped by user to the mechanism collapse)

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 118 record](archive/sprint-118.md).

### The Non-Concrete Release Contract — S119 ⚠️ CLOSED SHORT 2026-08-29 (user-directed; Phase 5 at zero waves)

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 119 record](archive/sprint-119.md).

### FIXME 0917 Provenance Correction and Role-System Proof — S120 ✅ CLOSED 2026-08-31

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 120 record](archive/sprint-120.md).

### Release rebaseline and FIXME closure — S121 CLOSED 2026-09-09

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 121 record](archive/sprint-121.md).

### Known-issue closure and REPL-agent evaluation — S122 CLOSED 2026-10-02

Delivered scope, evidence, accepted limitations and carries are retained in
[the Sprint 122 record](archive/sprint-122.md).

### Ownership answer, contained panics and agent on by default — S123 CLOSED 2026-11-16

Delivered scope, evidence, rulings and carries are retained in
[the Sprint 123 record](archive/sprint-123.md).

### Robust primitives, and the runtime boundary clean and green — S126 CLOSED 2026-12-04

Delivered scope, evidence, rulings and carries are retained in
[the Sprint 126 record](archive/sprint-126.md).

### The binary clean and green, and debt paydown — S125 CLOSED 2026-11-28

Delivered scope, evidence, rulings and carries are retained in
[the Sprint 125 record](archive/sprint-125.md).

### Type concreteness at codegen and the core/library boundary — S124 CLOSED 2026-11-22

Delivered scope, evidence, rulings and carries are retained in
[the Sprint 124 record](archive/sprint-124.md).

### Pipeline v3 migration — COMPLETE (Sprints 29-38)

Steps 1-10 + 14 delivered. Single-pipeline invariant established. ~2,100 lines of v1 code deleted. Steps 11-13 (concurrency) deferred indefinitely. Step 15 (new main.rs) retired — substantially delivered by Step 6. See the [post-migration assessment](../design/arch/archive/pipeline-v3-roadmap.md#post-migration-assessment-sprint-38-complete).

### Methodology migration — historical S63 schedule

The current [delivery method](METHOD.md), root role declaration and shared
role package replace the S63 migration schedule. Earlier progress is retained
in [the S63 record](archive/sprint-63.md) and the subsequent closed records.
The remaining legacy filing register drains under the current method;
retiring the old migration schedule does not close those obligations.

### Pipeline v4 migration — historical delivery

Root guidance identifies the scheduler-driven pipeline as the sole live
pipeline. The [S58 convergence outcome](archive/sprint-58.md) and later closed
records retain migration evidence. Current mechanisms live in the
[architecture](../design/arch/AGENTS.md) and integration designs; the old
migration forecast does not schedule further work.

### Ring 4 acceptance criteria gap analysis (verified 2026-04-16)

This was a dated S56-era assessment. Its detailed snapshot remains in the
[historical roadmap](https://github.com/alilee/cranelisp/blob/dc78ddbee3107043925505531798667dc61f7a03/sprints/ROADMAP.md).
Current assurance and unresolved evidence obligations are maintained by QA in
the [test plan](../tests/plan/PLAN.md); later Phase-G outcomes are in the closed
records. Removing the old snapshot does not certify today's suite.
